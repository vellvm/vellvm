(** * The denotation is monotone: expressions, on values

    What the proof that the denotation of an expression is monotone
    (Theory/ExpMonotoneK.v) uses of the values and says nothing of a
    world: the test of a value against the type it is used at, the
    types of the literals, and [getelementptr] on indices that refine.
    The relation on pointers is a parameter; what is asked of it is
    stated at the head of the section. *)

From Stdlib Require Import Program.Equality List String ZArith Lia.

From CTree Require Import
  CTree Eq Eq.WSim Interp.Fold Interp.Recursion Interp.WSimInterp Interp.WSimRec.

From ITree Require Import Basics.Basics.

From Vellvm Require Import
  Theory.EOURel
  Utils Syntax Params EOU
  Semantics.DynamicValues Semantics.MemoryBytes Semantics.LLVMEvents Semantics.Handlers
  Semantics.Attributes Semantics.Operations Semantics.Denotation
  Semantics.InterpretationStack
  Theory.Refinement.InterpRefinement
  Theory.ValueRefinement Theory.OperationFailure Theory.OperationMonotone Theory.AggregateMonotone
  Theory.BytesMonotone
  Theory.OperationTyped Theory.DenotationRelations Theory.DenotationRules Theory.FreezeMonotone
  Theory.PointerRefinement.

Import ListNotations.

Section Exp.
  Context {Pa : Params}.

  (** The relation on pointers, and what the expressions ask of it. *)
  Variable RP : ptr -> ptr -> Prop.
  Hypothesis RP_refl : forall p, RP p p.
  (* related pointers have one address *)
  Hypothesis RP_addr : forall p' p, RP p' p -> ptr_to_int p' = ptr_to_int p.
  (* and the pointers at one address with their provenances are related *)
  Hypothesis RP_int_to_ptr : forall p' p z,
      RP p' p ->
      eou_rel RP (int_to_ptr z (ptr_provenance p')) (int_to_ptr z (ptr_provenance p)).
  (* the pointers put together from related bytes are related, where
     the bytes of the source are those of a pointer *)
  Hypothesis RP_bytes : forall p' p dbs' dbs,
      RP p' p -> Forall2 (byte_refine RP) dbs' dbs ->
      valid_pointer_bytes p 0 (List.map (rebase_byte p) dbs) = raise_ret (NoPois true) ->
      eou_rel RP (int_to_ptr (ptr_to_int p') (bytes_prov p' dbs'))
                 (int_to_ptr (ptr_to_int p) (bytes_prov p dbs)).
  (* a pointer refines the pointer without provenance at its address *)
  Hypothesis RP_strip : forall p,
      exists q, int_to_ptr (ptr_to_int p) nil_prov = raise_ret q /\ RP p q.

  Abbreviation vref := (vref RP).
  Abbreviation vat := (vat RP).
  Abbreviation res_at := (res_at RP).
  Abbreviation test_opt := (test_opt RP).

  (** ** The test of a value against the type it is used at *)

  Lemma assert_typed_mono top v' v :
    test_opt top v' v ->
    eou_rel (res_at top) (assert_typed top v') (assert_typed top v).
  Proof.
    unfold assert_typed. destruct top as [t |]; cbn; [| now constructor].
    intros [R T].
    destruct (dvalue_is_canonical t v) eqn:C; [| apply ER_err].
    apply dvalue_is_canonical_iff in C. pose proof (T C) as C'.
    apply dvalue_is_canonical_iff in C'. rewrite C'. constructor. repeat split; auto.
  Qed.

  #[local] Arguments assert_typed : simpl never.

  Lemma vat_has' t v' v : vat t v' v -> dvalue_has_dtyp v' t.
  Proof. now intros (_ & H & _). Qed.
  Lemma vat_has t v' v : vat t v' v -> dvalue_has_dtyp v t.
  Proof. now intros (_ & _ & H). Qed.

  (* the integer and floating-point literals are built from the type *)
  Lemma int_literal_typed t x :
    rets (fun r => dvalue_has_dtyp r t) (denote_int_syntax_as_int t x).
  Proof.
    unfold denote_int_syntax_as_int. destruct t as [[] | |]; try apply rets_err.
    - cbn. apply rets_ret. constructor; cbn; [apply Pos.eqb_refl | reflexivity].
    - unfold coerce_integer_to_int. intros r E.
      match type of E with context [bind ?c (fun i' => ret (DVALUE_Iptr i'))] => destruct c end;
        cbn in E; inversion E. subst. now constructor.
    - cbn. apply rets_ret. constructor; cbn; [apply Pos.eqb_refl | reflexivity].
  Qed.

  Lemma float_literal_typed t f :
    rets (fun r => dvalue_has_dtyp r t) (denote_float_syntax_as_float t f).
  Proof.
    unfold denote_float_syntax_as_float.
    destruct t as [[| | | | [] | | | | | |] | |]; try apply rets_err.
    all: match goal with |- context [match ?c with _ => _ end] => destruct c end;
      [apply rets_ret; now constructor | apply rets_err].
  Qed.

  Lemma exp_dtyp_op top o rt :
    used_at top o = true -> op_dtyp o = Some rt -> exp_dtyp top o = Some rt.
  Proof.
    intros U E. destruct top as [t |]; cbn [exp_dtyp]; [| exact E]. f_equal.
    destruct o; cbn [used_at] in U; try (cbn in E; discriminate E);
      rewrite E in U; now apply dtyp_eqb_eq in U.
  Qed.

  Lemma has_NONE_metadata : dvalue_has_dtyp NONE (DTYPE_Base DTYPE_Metadata).
  Proof. now constructor. Qed.

  (* where the operands of [getelementptr] differ, the source's result
     is poison: the bounds check asks for it *)
  Lemma eval_gep_same_or_poison flags t pt p' p its vs' vs r :
    vat pt p' p -> Forall2 vref vs' vs ->
    Forall2 dvalue_has_dtyp vs' its -> Forall2 dvalue_has_dtyp vs its ->
    eval_gep flags t pt p its vs = raise_ret r ->
    (vref p' p /\ p <> DVALUE_Base DVALUE_Poison /\ vs' = vs) \/ r = DVALUE_Base DVALUE_Poison.
  Proof.
    intros Hp R T' T E. pose proof (proj1 Hp) as Rp. unfold eval_gep in E.
    destruct (gep_supported pt its) eqn:S; cbn [negb] in E; [| discriminate E].
    unfold gep_supported in S. destruct pt as [[] | |]; try discriminate S.
    destruct (gep_steps_mono t (refine_idxs S R T' T)) as [_ EQ].
    apply refine_at_base_inv in Hp as (b' & b & -> & -> & Rb & Tb' & Tb).
    unfold base_typed in Tb. destruct b; try discriminate Tb.
    - (* a pointer: the target has the same *)
      unfold handle_gep_ptr in E. cbn in E.
      destruct (gep_steps t vs) as [| | | [steps |]] eqn:Es; cbn in E; try discriminate E.
      + left. split; [exact Rp | split; [discriminate | exact (EQ _ eq_refl)]].
      + right. now inversion E.
    - (* poison *)
      right. destruct (gep_steps t vs) as [| | | [steps |]]; cbn in E; try discriminate E;
        now inversion E.
  Qed.

  (** Array, vector and string literals *)

  Lemma lit_elts_at_inv vf t es :
    lit_elts_at vf t es = true ->
    exists t0, t = DTYPE_Array vf (N.of_nat (length es)) t0
               /\ NO_VOID t0 /\ Forall (fun e => fst e = t0) es.
  Proof.
    unfold lit_elts_at. destruct t as [| | v n t0]; try discriminate. intros H.
    apply andb_prop in H as [H F]. apply andb_prop in H as [H NV].
    apply andb_prop in H as [V N]. apply Bool.eqb_prop in V. apply N.eqb_eq in N. subst.
    exists t0. repeat split.
    - destruct (NO_VOID_dec t0); [assumption | discriminate].
    - rewrite forallb_forall in F. apply Forall_forall. intros e HIN.
      now apply dtyp_eqb_eq, F.
  Qed.

  Lemma has_all t0 (es : list (dtyp * exp dtyp)) : forall vs,
      Forall (fun e => fst e = t0) es ->
      Forall2 dvalue_has_dtyp vs (map fst es) ->
      Forall (fun v => dvalue_has_dtyp v t0) vs /\ length vs = length es.
  Proof.
    induction es as [| e es IH]; intros vs F T; inversion T; subst; [split; constructor |].
    inversion F; subst. destruct (IH _ H4 H3) as [A L]. split; [constructor; auto | cbn; congruence].
  Qed.

  (* the literal, built in canonical form at the type read off the
     elements, at the type it is used at *)
  Lemma array_literal_ref vf top es vs' vs :
    match top with Some t => lit_elts_at vf t es = true | None => True end ->
    Forall2 vref vs' vs ->
    Forall2 dvalue_has_dtyp vs' (map fst es) ->
    test_opt top (canonicalize_agg (array_typ_of_texps vf es) vs')
                (canonicalize_agg (array_typ_of_texps vf es) vs).
  Proof.
    intros U R T'. unfold array_typ_of_texps.
    destruct top as [t |]; [| now apply canonicalize_array_mono].
    split; [now apply canonicalize_array_mono | intros _].
    apply lit_elts_at_inv in U as (t0 & -> & NV & F).
    destruct (has_all F T') as [A L].
    destruct es as [| [d e] es].
    - destruct vs'; [| discriminate L]. cbn.
      constructor; [exact NV | reflexivity | constructor | reflexivity].
    - inversion F; subst. cbn [fst] in *.
      apply canonicalize_array_typed; auto. rewrite L. now rewrite Nnat.Nat2N.id.
  Qed.

End Exp.

