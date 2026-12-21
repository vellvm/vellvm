(** * The denotation is monotone: expressions

    The denotation of an expression, for one expression on both sides,
    is related to itself by [mono_top] at the type the expression is
    used at: where the answers of the events are related the results
    are, and the source is undefined or fails where the target cannot
    follow.  The relation on pointers is a parameter; what the
    expressions ask of it is stated at the head of the section. *)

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
  Abbreviation ref_to := (ref_to RP).
  Abbreviation ref_opt := (ref_opt RP).
  Abbreviation gref := (gref RP).
  Abbreviation res_at := (res_at RP).
  Abbreviation L_top := (L_top RP).
  Abbreviation mono_top := (mono_top RP).
  Abbreviation vref_refl := (@vref_refl _ RP RP_refl).
  Abbreviation test_opt := (test_opt RP).
  Abbreviation ref_to_refl := (@ref_to_refl _ RP).
  Abbreviation ref_opt_refl := (@ref_opt_refl _ RP RP_refl).
  Abbreviation test_opt_refl := (@test_opt_refl _ RP RP_refl).
  Abbreviation gref_refl := (@gref_refl _ RP).
  Abbreviation ref_to_test := (@ref_to_test _ RP RP_refl).
  Abbreviation ref_opt_test := (@ref_opt_test _ RP RP_refl).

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

  (* a global, at the type of pointers or at none *)
  Lemma gref_opt top v' v :
    match top with Some t => dtyp_eqb t (DTYPE_Base DTYPE_Pointer) = true | None => True end ->
    gref v' v -> ref_opt top v' v.
  Proof.
    intros U H. destruct top as [t |]; [| exact (ref_to_vref RP_refl H)].
    apply dtyp_eqb_eq in U. now subst.
  Qed.

  #[local] Arguments assert_typed : simpl never.

  (* a literal: the same value on both sides *)
  Lemma literal_mono top v' v :
    test_opt top v' v -> mono_top (res_at top) (literal top v') (literal top v).
  Proof. intros H. unfold literal. tlift (res_at top). now apply assert_typed_mono. Qed.

  Lemma op_mono rt (c' c : EOU dvalue) :
    eou_rel vref c' c ->
    rets (fun r => dvalue_has_dtyp r rt) c' -> rets (fun r => dvalue_has_dtyp r rt) c ->
    mono_top (vat rt) (EOU_to_ctree c') (EOU_to_ctree c).
  Proof.
    intros H T' T. tlift (vat rt). exact (eou_rel_rets H T' T).
  Qed.

  Lemma vat_has' t v' v : vat t v' v -> dvalue_has_dtyp v' t.
  Proof. now intros (_ & H & _). Qed.
  Lemma vat_has t v' v : vat t v' v -> dvalue_has_dtyp v t.
  Proof. now intros (_ & _ & H). Qed.

  (* the result relation of an operation used at [top] *)
  Lemma used_at_op top o rt :
    op_dtyp o = Some rt ->
    match top with Some t => dtyp_eqb t rt = true | None => True end ->
    exp_dtyp top o = Some rt.
  Proof.
    intros E U. destruct top as [t |]; cbn; [| exact E].
    apply dtyp_eqb_eq in U. now subst.
  Qed.

  (* a computation that returns values of a type is related to itself *)
  Lemma self_typed t (c : EOU dvalue) :
    rets (fun r => dvalue_has_dtyp r t) c -> eou_rel (vat t) c c.
  Proof.
    intros H. destruct c; constructor.
    pose proof (H _ eq_refl). repeat split; auto. apply vref_refl.
  Qed.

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

  (* conversions: the pure ones are computed, the others are events of
     the memory, and a bitcast goes through the bytes *)
  Lemma RP_nil z : eou_rel RP (int_to_ptr z nil_prov) (int_to_ptr z nil_prov).
  Proof. destruct (int_to_ptr z nil_prov); constructor. apply RP_refl. Qed.

  Lemma convert_mono ct t_from t_to v' v :
    vat t_from v' v ->
    mono_top (vat t_to) (convert ct t_from v' t_to) (convert ct t_from v t_to).
  Proof.
    intros HV. destruct ct; cbn.
    - destruct (dtyp_eqb t_from t_to) eqn:Q.
      + apply dtyp_eqb_eq in Q. subst. tret. exact HV.
      + match goal with |- context [if ?c then _ else _] => destruct c end.
        * tlift (vat t_to). now apply (bitcast_mono RP_addr RP_nil RP_bytes).
        * apply mono_top_fail.
    - apply op_mono.
      + now apply convert_pure_mono.
      + apply convert_pure_typed. eapply vat_has'; eauto.
      + apply convert_pure_typed. eapply vat_has; eauto.
    - eapply mono_top_bind with (SS := ref_to t_to).
      + unfold conv, CTree.trigger. apply mono_top_event; cbn; auto.
        intros x. exists x. apply ref_to_refl.
      + intros r' r H. tlift (vat t_to). now apply (assert_typed_mono (Some t_to)), ref_to_test.
  Qed.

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

  Ltac rtype U := erewrite exp_dtyp_op by (first [exact U | reflexivity | eassumption]).
  Ltac no_type top E U :=
    destruct top as [? |];
    [cbn [used_at] in U; rewrite E in U; discriminate U
    | cbn [exp_dtyp]; rewrite E; cbn [res_at]].
  Ltac norm := cbn [res_at exp_dtyp] in *.
  Ltac has' := eapply vat_has'; eassumption.
  Ltac has := eapply vat_has; eassumption.

  Theorem denote_exp_mono :
    forall (o : exp dtyp) top,
      mono_top (res_at (exp_dtyp top o)) (denote_exp top o) (denote_exp top o).
  Proof.
    induction o; intros top; cbn [denote_exp];
      (destruct (used_at top _) eqn:U; cbn [negb]; [| apply mono_top_fail]).
    - (* an identifier *)
      replace (exp_dtyp top (EXP_Ident id)) with top by (now destruct top).
      unfold lookup_id. eapply mono_top_bind with (SS := ref_opt top).
      + destruct id; unfold gread, lread, CTree.trigger; apply mono_top_event; cbn; auto.
        * intros x. exists x. apply gref_refl.
        * intros x y H. apply gref_opt; [destruct top; [exact U | exact I] | exact H].
        * intros x. exists x. apply ref_opt_refl.
      + intros v' v H. tlift (res_at top). now apply assert_typed_mono, ref_opt_test.
    - destruct top as [t |]; [| apply mono_top_fail]. cbn [exp_dtyp].
      tlift (vat t). apply self_typed, int_literal_typed.
    - destruct top as [t |]; [| apply mono_top_fail]. cbn [exp_dtyp].
      tlift (vat t). apply self_typed, float_literal_typed.
    - replace (exp_dtyp top (EXP_Bool b)) with top by (now destruct top).
      destruct b; apply literal_mono, test_opt_refl.
    - replace (exp_dtyp top EXP_Null) with top by (now destruct top).
      apply literal_mono, test_opt_refl.
    - destruct top as [t |]; [| apply mono_top_fail]. cbn [exp_dtyp].
      tbind; [tlift (@Logic.eq dvalue); apply eou_rel_refl |].
      intros ? v <-. apply (literal_mono (Some t)), test_opt_refl.
    - (* a string: not built in canonical form *)
      replace (exp_dtyp top (EXP_Cstring elts)) with top by (now destruct top).
      tbind.
      { apply (mono_top_map_monad fst). intros [d e] HIN. apply (H (d, e) HIN (Some d)). }
      intros vs' vs (R & T' & T). apply literal_mono.
      assert (RA : vref (DVALUE_Array false vs') (DVALUE_Array false vs))
        by (now apply dvalue_refine_Array).
      destruct top as [t |]; [| exact RA]. split; [exact RA | intros HT].
      cbn [used_at] in U. apply lit_elts_at_inv in U as (t0 & -> & NV & F).
      destruct (has_all F T') as [A L].
      inversion HT as [| | | vf xs sz dt NV0 NP _ _]; subst.
      constructor; auto; [| rewrite L; now rewrite Nnat.Nat2N.id].
      unfold agg_is_poison in *.
      destruct (negb (dtyp_is_empty _)); cbn [andb] in *; [| reflexivity].
      destruct (forallb dvalue_is_poison vs') eqn:P'; [| reflexivity].
      now rewrite (elts_all_poison R P') in NP.
    - destruct top as [t |]; cbn [exp_dtyp op_dtyp res_at].
      + apply (literal_mono (Some t)), test_opt_refl.
      + tret. apply vref_refl.
    - destruct top as [t |]; cbn [exp_dtyp op_dtyp res_at].
      + apply (literal_mono (Some t)), test_opt_refl.
      + tret. apply vref_refl.
    - (* a struct *)
      replace (exp_dtyp top (EXP_Struct fields)) with top by (now destruct top).
      tbind.
      { apply (mono_top_map_monad fst). intros [d e] HIN. apply (H (d, e) HIN (Some d)). }
      intros vs' vs (R & T' & T). apply literal_mono.
      destruct top as [t |]; [| now apply canonicalize_struct_mono].
      cbn [used_at] in U. apply dtyp_eqb_eq in U. subst.
      split; [now apply canonicalize_struct_mono | intros _; now apply canonicalize_struct_typed].
    - (* a packed struct *)
      replace (exp_dtyp top (EXP_Packed_struct fields)) with top by (now destruct top).
      tbind; [tlift (@Logic.eq unit); apply eou_rel_refl |]. intros [] [] _.
      tbind.
      { apply (mono_top_map_monad fst). intros [d e] HIN. apply (H (d, e) HIN (Some d)). }
      intros vs' vs (R & T' & T). apply literal_mono.
      destruct top as [t |]; [| now apply canonicalize_struct_mono].
      cbn [used_at] in U. apply dtyp_eqb_eq in U. subst.
      split; [now apply canonicalize_struct_mono | intros _; now apply canonicalize_struct_typed].
    - (* an array *)
      replace (exp_dtyp top (EXP_Array elts)) with top by (now destruct top).
      tbind.
      { apply (mono_top_map_monad fst). intros [d e] HIN. apply (H (d, e) HIN (Some d)). }
      intros vs' vs (R & T' & T). apply literal_mono.
      apply array_literal_ref; auto. destruct top; [exact U | exact I].
    - (* a vector *)
      replace (exp_dtyp top (EXP_Vector elts)) with top by (now destruct top).
      tbind.
      { apply (mono_top_map_monad fst). intros [d e] HIN. apply (H (d, e) HIN (Some d)). }
      intros vs' vs (R & T' & T). apply literal_mono.
      apply array_literal_ref; auto. destruct top; [exact U | exact I].
    - rtype U.
      tbind; [apply (IHo1 (Some t)) | intros v1' v1 H1].
      tbind; [apply (IHo2 (Some t)) | intros v2' v2 H2].
      norm; apply op_mono; [now apply eval_iop_mono | apply eval_iop_typed; has' | apply eval_iop_typed; has].
    - destruct v as [dt op]. cbn [snd] in IHo. rtype U.
      tbind; [apply (IHo (Some dt)) | intros v' v H].
      norm; apply op_mono; [now apply eval_fneg_mono | apply eval_fneg_typed; has' | apply eval_fneg_typed; has].
    - rtype U.
      tbind; [apply (IHo1 (Some t)) | intros v1' v1 H1].
      tbind; [apply (IHo2 (Some t)) | intros v2' v2 H2].
      norm; apply op_mono;
        [apply eval_icmp_mono; [exact RP_addr | assumption | assumption]
        | apply eval_icmp_typed; has' | apply eval_icmp_typed; has].
    - rtype U.
      tbind; [apply (IHo1 (Some t)) | intros v1' v1 H1].
      tbind; [apply (IHo2 (Some t)) | intros v2' v2 H2].
      norm; apply op_mono; [now apply eval_fop_mono | apply eval_fop_typed; has' | apply eval_fop_typed; has].
    - rtype U.
      tbind; [apply (IHo1 (Some t)) | intros v1' v1 H1].
      tbind; [apply (IHo2 (Some t)) | intros v2' v2 H2].
      norm; apply op_mono; [now apply eval_fcmp_mono | apply eval_fcmp_typed; has' | apply eval_fcmp_typed; has].
    - rtype U.
      tbind; [apply (IHo (Some t_from)) | intros v' v H].
      norm; now apply convert_mono.
    - (* getelementptr *)
      destruct ptrval as [dt2 pv]. cbn [snd] in IHo. rtype U.
      tbind; [apply (IHo (Some dt2)) | intros p' p Hp].
      tbind.
      { apply (mono_top_map_monad fst). intros [d e] HIN. apply (H (d, e) HIN (Some d)). }
      intros vs' vs (R & T' & T). cbn [res_at exp_dtyp] in Hp |- *.
      pose proof (@eval_gep_mono _ RP RP_addr RP_int_to_ptr flags t dt2 p' p
                    (map fst idxs) vs' vs Hp R T' T) as G.
      eapply mono_top_bind; [apply mono_top_lift, (eou_rel_eqs G) |].
      intros r' r (HR & E' & E). cbn beta in HR.
      assert (Tr' : dvalue_has_dtyp r' (DTYPE_Base DTYPE_Pointer))
        by (now apply (eval_gep_typed flags t dt2 p' (map fst idxs) vs')).
      assert (Tr : dvalue_has_dtyp r (DTYPE_Base DTYPE_Pointer))
        by (now apply (eval_gep_typed flags t dt2 p (map fst idxs) vs)).
      destruct (gep_inbounds flags); [| tret; repeat split; assumption].
      eapply mono_top_bind with (SS := ref_to (DTYPE_Base DTYPE_Pointer)).
      + unfold in_bounds, CTree.trigger. apply mono_top_event; cbn; auto.
        * repeat split; auto. eapply eval_gep_same_or_poison; eauto.
        * intros x. exists x. apply ref_to_refl.
      + intros x' x Hx. tlift (vat (DTYPE_Base DTYPE_Pointer)).
        now apply (assert_typed_mono (Some (DTYPE_Base DTYPE_Pointer))), ref_to_test.
    - destruct vec as [vt ve], idx as [it ie]. cbn [snd] in *. rtype U.
      tbind; [apply (IHo (Some vt)) | intros v' v H].
      tbind; [apply (IHo0 (Some it)) | intros i' i Hi].
      norm; apply op_mono;
        [now apply extract_element_mono
        | apply extract_element_typed; has' | apply extract_element_typed; has].
    - destruct vec as [vt ve], elt as [et ee], idx as [it ie]. cbn [snd] in *.
      destruct (op_dtyp (OP_InsertElement (vt, ve) (et, ee) (it, ie))) as [rt |] eqn:E.
      + rtype U. cbn in E.
        destruct (dtyp_eqb (lane_dtyp vt) et) eqn:Q; inversion E; subst.
        apply dtyp_eqb_eq in Q. subst.
        tbind; [apply (IHo (Some rt)) | intros v' v H].
        tbind; [apply (IHo0 (Some (lane_dtyp rt))) | intros x' x Hx].
        tbind; [apply (IHo1 (Some it)) | intros i' i Hi].
        norm; apply op_mono;
          [apply insert_element_mono; [assumption | eapply vat_vref; eassumption | assumption]
          | apply insert_element_typed; has' | apply insert_element_typed; has].
      + no_type top E U.
        tbind; [apply (IHo (Some vt)) | intros v' v H].
        tbind; [apply (IHo0 (Some et)) | intros x' x Hx].
        tbind; [apply (IHo1 (Some it)) | intros i' i Hi].
        norm; tlift (dvalue_refine RP).
        apply insert_element_mono; [assumption | eapply vat_vref; eassumption | assumption].
    - destruct vec1 as [vt ve], vec2 as [vt2 ve2], idxmask as [mt me]. cbn [snd] in *.
      destruct (op_dtyp (OP_ShuffleVector (vt, ve) (vt2, ve2) (mt, me))) as [rt |] eqn:E.
      + rtype U. cbn in E. destruct mt as [| | [|] n mt]; inversion E; subst.
        tbind; [apply (IHo (Some vt)) | intros v1' v1 H1].
        tbind; [apply (IHo0 (Some vt2)) | intros v2' v2 H2].
        tbind; [apply (IHo1 (Some (DTYPE_Array true n mt))) | intros m' m Hm].
        norm; apply op_mono;
          [now apply shuffle_vector_mono
          | apply shuffle_vector_typed; has' | apply shuffle_vector_typed; has].
      + no_type top E U.
        tbind; [apply (IHo (Some vt)) | intros v1' v1 H1].
        tbind; [apply (IHo0 (Some vt2)) | intros v2' v2 H2].
        tbind; [apply (IHo1 (Some mt)) | intros m' m Hm].
        norm; tlift (dvalue_refine RP). now apply shuffle_vector_mono.
    - destruct vec as [dt e]. cbn [snd] in *.
      destruct (op_dtyp (OP_ExtractValue (dt, e) idxs)) as [rt |] eqn:E.
      + rtype U. cbn in E.
        tbind; [apply (IHo (Some dt)) | intros v' v H].
        norm; apply op_mono;
          [now apply eval_extract_value_mono
          | apply eval_extract_value_typed; [exact E | has']
          | apply eval_extract_value_typed; [exact E | has]].
      + no_type top E U.
        tbind; [apply (IHo (Some dt)) | intros v' v H].
        norm; tlift (dvalue_refine RP). now apply eval_extract_value_mono.
    - destruct vec as [dt e], elt as [et ee]. cbn [snd] in *.
      destruct (op_dtyp (OP_InsertValue (dt, e) (et, ee) idxs)) as [rt |] eqn:E.
      + rtype U. cbn in E.
        destruct (field_dtyp dt (map denote_int_syntax idxs)) as [ft |] eqn:F; [| discriminate E].
        destruct (dtyp_eqb ft et) eqn:Q; inversion E; subst. apply dtyp_eqb_eq in Q. subst.
        tbind; [apply (IHo (Some rt)) | intros v' v H].
        tbind; [apply (IHo0 (Some et)) | intros x' x Hx].
        norm; apply op_mono;
          [apply eval_insert_value_mono; [assumption | eapply vat_vref; eassumption]
          | eapply eval_insert_value_typed; [exact F | has' | has']
          | eapply eval_insert_value_typed; [exact F | has | has]].
      + no_type top E U.
        tbind; [apply (IHo (Some dt)) | intros v' v H].
        tbind; [apply (IHo0 (Some et)) | intros x' x Hx].
        norm; tlift (dvalue_refine RP). apply eval_insert_value_mono; [assumption | eapply vat_vref; eassumption].
    - destruct cnd as [ct ce], v1 as [t1 e1], v2 as [t2 e2]. cbn [snd] in *. rtype U.
      tbind; [apply (IHo (Some ct)) | intros c' c Hc].
      tbind; [apply (IHo0 (Some t1)) | intros x' x Hx].
      tbind; [apply (IHo1 (Some t2)) | intros y' y Hy].
      norm; apply op_mono;
        [now apply eval_select_mono
        | apply eval_select_typed; has' | apply eval_select_typed; has].
    - destruct v as [dt e]. cbn [snd] in *. rtype U.
      tbind; [apply (IHo (Some dt)) | intros v' v H].
      norm; now apply (freeze_mono RP_strip).
    - apply mono_top_fail.
    - (* metadata: the placeholder *)
      assert (R : res_at (exp_dtyp top (EXP_Metadata m)) NONE NONE).
      { destruct top as [t |]; cbn [exp_dtyp op_dtyp res_at]; [| apply vref_refl].
        cbn [used_at] in U. apply dtyp_eqb_eq in U. subst.
        repeat split; [apply vref_refl | apply has_NONE_metadata | apply has_NONE_metadata]. }
      destruct m; try (tret; exact R).
      destruct tv as [d e]. tbind; [apply (H d e eq_refl (Some d)) |].
      intros; tret; exact R.
    - (* splat *)
      destruct elt as [dt e]. cbn [snd] in *.
      replace (exp_dtyp top (EXP_Splat (dt, e))) with top by (now destruct top).
      destruct top as [[| | [|] sz t] |]; cbn [used_at] in U; try discriminate U.
      2: { eapply mono_top_bind with (SS := fun _ _ => False); [| intros ? ? []].
           apply (mono_top_lift (RR := fun _ _ => False)). apply ER_err. }
      apply andb_prop in U as [NV Q]. apply dtyp_eqb_eq in Q. subst.
      destruct (NO_VOID_dec t) as [NVt |]; [| discriminate NV].
      eapply mono_top_bind with (SS := fun a b => a = (sz, t) /\ b = (sz, t)).
      { apply mono_top_lift. cbn. constructor. auto. }
      intros ? ? [-> ->].
      tbind; [apply (IHo (Some t)) | intros v' v Hv]. norm.
      apply (literal_mono (Some (DTYPE_Array true sz t))). split.
      + apply canonicalize_array_mono, Forall2_repeat. eapply vat_vref; eassumption.
      + intros _. apply canonicalize_array_typed; auto.
        * apply Forall_forall. intros x HIN. apply repeat_spec in HIN. subst. has'.
        * apply repeat_length.
    - (* the address of a block *)
      replace (exp_dtyp top (EXP_BlockAddress fn blk)) with top by (now destruct top).
      eapply mono_top_bind with (SS := ref_opt top).
      + unfold gread, CTree.trigger; apply mono_top_event; cbn; auto.
        * intros x. exists x. apply gref_refl.
        * intros x y H. apply gref_opt; [destruct top; [exact U | exact I] | exact H].
      + intros v' v H. tlift (res_at top). now apply assert_typed_mono, ref_opt_test.
  Qed.

End Exp.

(** ** At the relation on pointers

    [ptr_refine] has the five things asked above, so the theorem holds
    of it with no hypothesis. *)

Corollary denote_exp_mono_ptr {Pa : Params} (o : exp dtyp) top :
  mono_top ptr_refine (res_at ptr_refine (exp_dtyp top o)) (denote_exp top o) (denote_exp top o).
Proof.
  apply denote_exp_mono.
  - apply ptr_refine_refl.
  - apply @ptr_refine_addr.
  - apply @ptr_refine_int_to_ptr.
  - apply @ptr_refine_bytes.
  - apply ptr_refine_strip.
Qed.
