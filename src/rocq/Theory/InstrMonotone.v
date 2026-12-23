(** * The denotation is monotone: instructions, on values

    What the proof that the instructions, the functions and the knot
    of the calls are monotone (Theory/InstrMonotoneK.v) uses of the
    values and says nothing of a world: the alignment of an access,
    the operand bundles, [cmpxchg], [switch], the arguments of a call
    and the test of a callee. *)

From Stdlib Require Import Program.Equality List String ZArith Lia.

From CTree Require Import
  CTree Eq Eq.WSim Interp.Fold Interp.Recursion Interp.WSimInterp Interp.WSimTranslate Interp.WSimRec
  Interp.WSimCatch.

From ITree Require Import Basics.Basics.

From Vellvm Require Import
  Theory.EOURel Utils.Tactics
  Utils Syntax Params EOU
  Semantics.DynamicValues Semantics.MemoryBytes Semantics.LLVMEvents Semantics.Handlers
  Semantics.Attributes Semantics.Operations Semantics.Denotation
  Semantics.InterpretationStack
  Theory.Refinement.InterpRefinement
  Theory.ValueRefinement Theory.OperationFailure Theory.OperationMonotone Theory.AggregateMonotone
  Theory.BytesMonotone
  Theory.OperationTyped Theory.DenotationRelations Theory.DenotationRules Theory.FreezeMonotone
  Theory.ExpMonotone Theory.AttributesMonotone.

Import ListNotations.

Section Instr.
  Context {Pa : Params}.

  Variable RP : ptr -> ptr -> Prop.
  Hypothesis RP_refl : forall p, RP p p.
  Hypothesis RP_addr : forall p' p, RP p' p -> ptr_to_int p' = ptr_to_int p.
  Hypothesis RP_int_to_ptr : forall p' p z,
      RP p' p ->
      eou_rel RP (int_to_ptr z (ptr_provenance p')) (int_to_ptr z (ptr_provenance p)).
  Hypothesis RP_bytes : forall p' p dbs' dbs,
      RP p' p -> Forall2 (byte_refine RP) dbs' dbs ->
      valid_pointer_bytes p 0 (List.map (rebase_byte p) dbs) = raise_ret (NoPois true) ->
      eou_rel RP (int_to_ptr (ptr_to_int p') (bytes_prov p' dbs'))
                 (int_to_ptr (ptr_to_int p) (bytes_prov p dbs)).
  Hypothesis RP_strip : forall p,
      exists q, int_to_ptr (ptr_to_int p) nil_prov = raise_ret q /\ RP p q.

  Abbreviation vref := (vref RP).
  Abbreviation vat := (vat RP).
  Abbreviation targs := (targs RP).

  Lemma poison_access_alignment dt anns msg :
    assert_access_alignment dt (DVALUE_Base DVALUE_Poison) anns msg = raise_ret tt.
  Proof. unfold assert_access_alignment. destruct (find_option ann_align anns); reflexivity. Qed.

  (** ** The alignment of an access: by the address *)

  Lemma vref_ptr_inv v' p :
    vref v' (DVALUE_Base (DVALUE_Pointer p)) ->
    exists p', v' = DVALUE_Base (DVALUE_Pointer p') /\ RP p' p.
  Proof.
    intros H. inversion H as [| b' b HB | |]; subst. inversion HB; subst. eauto.
  Qed.

  Lemma H_aligned p' p n : RP p' p -> ptr_aligned_to p' n = ptr_aligned_to p n.
  Proof. intros H. unfold ptr_aligned_to. now rewrite (RP_addr H). Qed.

  Lemma assert_aligned_to_mono a' a al msg :
    vref a' a -> dvalue_is_poison a = false ->
    eou_rel (fun _ _ => True) (assert_aligned_to a' al msg) (assert_aligned_to a al msg).
  Proof.
    intros H NP. unfold assert_aligned_to.
    destruct a as [[] | |]; try discriminate NP;
      try (apply (dvalue_refine_not_poison H) in NP; destruct NP as (? & -> & HB);
           try (inversion HB; subst); cbn; now constructor).
    apply vref_ptr_inv in H as (p' & -> & HP). destruct al; [| now constructor].
    erewrite H_aligned by exact HP. destruct (ptr_aligned_to _ _); now constructor.
  Qed.

  Lemma assert_access_alignment_mono dt a' a anns msg :
    vref a' a -> dvalue_is_poison a = false ->
    eou_rel (fun _ _ => True)
      (assert_access_alignment dt a' anns msg) (assert_access_alignment dt a anns msg).
  Proof.
    intros H NP. unfold assert_access_alignment.
    destruct (find_option ann_align anns); [now apply assert_aligned_to_mono |].
    destruct a as [[] | |]; try discriminate NP;
      try (apply (dvalue_refine_not_poison H) in NP; destruct NP as (? & -> & HB);
           try (inversion HB; subst); cbn; now constructor).
    apply vref_ptr_inv in H as (p' & -> & HP).
    erewrite H_aligned by exact HP. destruct (ptr_aligned_to _ _); now constructor.
  Qed.

  Lemma not_poison_tgt v' v :
    vref v' v -> dvalue_is_poison v = false -> dvalue_is_poison v' = false.
  Proof.
    intros H NP. destruct (dvalue_is_poison v') eqn:E; [| reflexivity].
    rewrite (dvalue_refine_is_poison H E) in NP. discriminate.
  Qed.

  Lemma ptr_address_mono v' v a :
    vref v' v -> dvalue_ptr_address v = Some a -> dvalue_ptr_address v' = Some a.
  Proof.
    intros H E. destruct v as [[] | |]; try discriminate E.
    apply vref_ptr_inv in H as (p' & -> & HP). cbn in *. now rewrite (RP_addr HP).
  Qed.

  Lemma bundle_uint_mono v' v n :
    vref v' v -> bundle_uint v = Some n -> bundle_uint v' = Some n.
  Proof.
    intros H E. destruct v as [[] | |]; try discriminate E.
    now rewrite (dvalue_refine_rigid H eq_refl).
  Qed.

  Lemma bundle_sint_mono v' v n :
    vref v' v -> bundle_sint v = Some n -> bundle_sint v' = Some n.
  Proof.
    intros H E. destruct v as [[] | |]; try discriminate E.
    now rewrite (dvalue_refine_rigid H eq_refl).
  Qed.

  Lemma vat_has' t v' v : vat t v' v -> dvalue_has_dtyp v' t.
  Proof. now intros (_ & H & _). Qed.
  Lemma vat_has t v' v : vat t v' v -> dvalue_has_dtyp v t.
  Proof. now intros (_ & _ & H). Qed.

  (** *** [cmpxchg] *)

  Lemma cmpxchg_result_vat t l' l b :
    vat t l' l ->
    vat (cmpxchg_dtyp t) (DVALUE_Struct false [l'; DVALUE_Base (DVALUE_I 1 b)])
                         (DVALUE_Struct false [l; DVALUE_Base (DVALUE_I 1 b)]).
  Proof.
    intros (R & T' & T).
    assert (TB : dvalue_has_dtyp (DVALUE_Base (DVALUE_I 1 b)) (DTYPE_Base (DTYPE_I 1)))
      by (constructor; reflexivity).
    assert (NP : forall x, agg_is_poison (cmpxchg_dtyp t) [x; DVALUE_Base (DVALUE_I 1 b)] = false).
    { intros x. unfold cmpxchg_dtyp, agg_is_poison. cbn.
      now rewrite !Bool.andb_false_r. }
    split; [| split].
    - apply dvalue_refine_Struct. repeat constructor; assumption.
    - constructor; [apply NP | repeat constructor; assumption].
    - constructor; [apply NP | repeat constructor; assumption].
  Qed.

  Lemma select_switch_mono s' s d sw :
    vref s' s -> dvalue_is_poison s = false ->
    eou_rel Logic.eq (select_switch s' d sw) (select_switch s d sw).
  Proof.
    intros H NP. destruct sw as [| [v id] sw]; [apply eou_rel_refl |].
    destruct s as [[] | |]; try discriminate NP; try (cbn; apply ER_err).
    apply dvalue_refine_rigid in H; [| reflexivity]. subst. apply eou_rel_refl.
  Qed.

  Lemma targs_fst args' args : targs args' args -> map fst args' = map fst args.
  Proof.
    induction 1 as [| a b l l' [HT _] _ IH]; cbn; [reflexivity |]. now rewrite HT, IH.
  Qed.

  (* the variadic arguments, as the struct that is stored *)
  Lemma targs_struct vs' vs :
    targs vs' vs ->
    vat (DTYPE_Struct true (map fst vs))
      (canonicalize_agg (DTYPE_Struct true (map fst vs)) (map snd vs'))
      (canonicalize_agg (DTYPE_Struct true (map fst vs)) (map snd vs)).
  Proof.
    intros H. split; [| split].
    - apply canonicalize_struct_mono.
      induction H as [| a b l l' [_ HV] _ IH]; cbn; constructor; [exact (vat_vref HV) | exact IH].
    - apply canonicalize_struct_typed.
      induction H as [| a b l l' [HT HV] _ IH]; cbn; constructor; [| exact IH].
      rewrite <- HT. exact (vat_has' HV).
    - apply canonicalize_struct_typed.
      induction H as [| a b l l' [HT HV] _ IH]; cbn; constructor; [| exact IH].
      rewrite <- HT. exact (vat_has HV).
  Qed.

  (** ** The knot of the calls *)

  Lemma check_callee_mono fv' fv :
    vref fv' fv -> eou_rel unit_rel (check_callee fv') (check_callee fv).
  Proof.
    intros H. unfold check_callee. destruct fv as [[] | |]; try (now constructor).
    apply vref_ptr_inv in H as (p' & -> & HP). cbv beta iota. rewrite (RP_addr HP).
    destruct (_ =? _)%Z; now constructor.
  Qed.

End Instr.
