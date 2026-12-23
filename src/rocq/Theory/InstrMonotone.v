(** * The denotation is monotone: instructions, functions and the knot

    The same program on values that refine: every instruction and
    terminator, the phi nodes, code, blocks and the body of a function
    ([denote_cfg_map_monoK]); the call frame, a function
    ([denote_function_monoK]) and the knot of the calls
    ([denote_mcfg_monoK]).  After [Theory/I2F/I2FInstr.v] and
    [Theory/I2F/I2FDenotation.v], which do the same across the two
    models.

    The first section is on values, over a relation on pointers: the
    alignment of an access, the operand bundles, [cmpxchg], [switch],
    the arguments of a call and the test of a callee.  The rest is on
    the trees, at the simulation indexed by a world, and uses the first
    at the relation [RP K w] of one world.  There:

    - an answer is not given again as the answer of the source: the
      source has a value that the target's refines, in a later world
      ([ref_totalK], as for the expressions);
    - an allocation answers two addresses that are related, so the
      body of a function runs at two related addresses of its variadic
      arguments, in the world the allocation led to;
    - no step says "the two answers are the same value, so the two
      sides are the same tree".  The denotation tests the metadata of a
      load and the attributes of the result of a call against their
      type before it uses them ([assert_typed]), so the source fails or
      the two are related at the type. *)

From Stdlib Require Import
  Program.Equality List String ZArith Lia.

From CTree Require Import
  CTree Eq Eq.WSim Interp.Fold Interp.Recursion Interp.WSimInterp Interp.WSimTranslate
  Interp.WSimRec Interp.WSimCatch.

From ITree Require Import
  Basics.Basics.

From Vellvm Require Import
  Theory.EOURel Utils.Tactics Utils Syntax Params EOU Semantics.DynamicValues
  Semantics.MemoryBytes Semantics.LLVMEvents Semantics.Handlers Semantics.Attributes
  Semantics.Operations Semantics.Denotation Semantics.InterpretationStack
  Theory.Refinement.InterpRefinement Theory.ValueRefinement Theory.OperationFailure
  Theory.OperationMonotone Theory.AggregateMonotone Theory.BytesMonotone Theory.OperationTyped
  Theory.DenotationRelations Theory.DenotationRules Theory.FreezeMonotone Theory.ExpMonotone
  Theory.AttributesMonotone Theory.WSimK.WSimK Theory.WSimK.WSimKRec Theory.WSimK.WSimKCatch
  Theory.World.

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

(* the rules at the signature with calls, as [tbind] and the others *)
Ltac cbind :=
  match goal with |- mono_cfgK ?K _ _ _ _ => eapply (mono_cfgK_bind (K := K)) end.
Ltac cubind :=
  match goal with
  | |- mono_cfgK ?K _ _ _ _ => eapply (mono_cfgK_bind (K := K) (SS := fun _ => unit_rel))
  end.
Ltac cweaken :=
  match goal with |- mono_cfgK ?K _ _ _ _ => eapply (mono_cfgK_weaken (K := K)) end.
Ltac cret := apply mono_cfgK_ret.
Ltac clift R := eapply (mono_cfgK_lift (RR := R)).
Ltac cfin :=
  first [ match goal with |- context [raiseUB _] => apply mono_cfgK_ub end
        | apply mono_cfgK_fail | apply mono_cfgK_ub
        | apply mono_cfgK_ret; first [exact I | assumption] ].
(* an event alone: its question, the answers of the source, and what
   the two answers give *)
Ltac cevent :=
  unfold CTree.trigger; apply mono_cfgK_event; unfold askK, ansK; cbn; auto;
  try solve [intros ? ? ? [_ ?]; assumption].
(* the continuation of a bind whose results are not used *)
Ltac cskip := let EX := fresh "EX" in intros ? ? ? EX _; later EX.

From Vellvm Require Import Theory.RefTotal.
Section InstrK.
  Context {Pa : Params}.
  Variable K : world.
  Context {KL : world_laws K}.

  Abbreviation mono_cfg := (mono_cfgK K).
  Abbreviation resK := (resK K).
  Abbreviation ref_toK := (ref_toK K).
  Abbreviation unitK := (fun _ : K => unit_rel).

  (* the relations of Theory/DenotationRelations.v, as families *)
  Definition targsK : K -> rel (list (dtyp * dvalue)) (list (dtyp * dvalue)) :=
    fun w => targs (RP K w).
  Definition ret_toK (t : dtyp) : K -> rel (exc + dvalue) (exc + dvalue) :=
    fun w => ret_to (RP K w) t.
  Definition optvK : K -> rel (option dvalue) (option dvalue) := fun w => optv (RP K w).
  Definition optpK : K -> rel (option ptr) (option ptr) := fun w => optp (RP K w).

  #[export] Instance Later_targs a b : Later (fun w => targs (RP K w) a b).
  Proof.
    intros w w' EX. apply Forall2_impl. intros x y [H1 H2].
    split; [exact H1 | eapply vat_later; eauto].
  Qed.
  #[export] Instance Later_targsK a b : Later (fun w => targsK w a b).
  Proof. apply Later_targs. Qed.

  #[export] Instance Later_ref_to' t v' v : Later (fun w => ref_to (RP K w) t v' v).
  Proof. apply Later_ref_to. Qed.

  #[export] Instance Later_ret_to t a b : Later (fun w => ret_to (RP K w) t a b).
  Proof.
    intros w w' EX H. destruct a, b; cbn in *; try contradiction;
      [eapply vref_later; eauto | eapply Later_ref_to'; eauto].
  Qed.
  #[export] Instance Later_ret_toK t a b : Later (fun w => ret_toK t w a b).
  Proof. apply Later_ret_to. Qed.

  #[export] Instance Later_optv a b : Later (fun w => optv (RP K w) a b).
  Proof.
    intros w w' EX H. destruct a, b; cbn in *; try contradiction;
      [eapply vref_later; eauto | exact I].
  Qed.
  #[export] Instance Later_optvK a b : Later (fun w => optvK w a b).
  Proof. apply Later_optv. Qed.

  #[export] Instance Later_optp a b : Later (fun w => optp (RP K w) a b).
  Proof.
    intros w w' EX H. destruct a, b; cbn in *; try contradiction;
      [eapply (RP_mono KL); eauto | exact I].
  Qed.
  #[export] Instance Later_optpK a b : Later (fun w => optpK w a b).
  Proof. apply Later_optp. Qed.

  (** ** The answers of the source *)

  Lemma ref_total' (w : K) t v' :
    exists v w', ext K w w' /\ ref_to (RP K w') t v' v.
  Proof. destruct (ref_totalK (K := K) w t v') as (w' & v & EX & H). eauto. Qed.

  Lemma vref_total (w : K) v' : exists v w', ext K w w' /\ vref (RP K w') v' v.
  Proof.
    destruct (ref_totalK (K := K) w (DTYPE_Base DTYPE_Pointer) v') as (w' & v & EX & H).
    exists v, w'. split; [exact EX | exact (ref_to_vref H)].
  Qed.

  Lemma ret_to_total (w : K) t x : exists y w', ext K w w' /\ ret_to (RP K w') t x y.
  Proof.
    destruct x as [e | v].
    - destruct (vref_total w e) as (y & w' & EX & H). exists (inl y), w'. auto.
    - destruct (ref_total' w t v) as (y & w' & EX & H). exists (inr y), w'. auto.
  Qed.

  Lemma optv_total (w : K) x : exists y w', ext K w w' /\ optv (RP K w') x y.
  Proof.
    destruct x as [v |].
    - destruct (vref_total w v) as (y & w' & EX & H). exists (Some y), w'. auto.
    - exists None, w. split; [apply (ext_refl KL) | exact I].
  Qed.

  Lemma gref_total' (w : K) v' : exists v w', ext K w w' /\ grefK K w' v' v.
  Proof. apply (gref_totalK (KL := KL)), (ref_totalK (K := K)). Qed.

  Lemma unit_total (w : K) : exists (y : unit) w', ext K w w' /\ True.
  Proof. exists tt, w. split; [apply (ext_refl KL) | exact I]. Qed.

  Ltac ctot :=
    let x := fresh "x" in
    intros x;
    first [ apply ref_total' | apply ret_to_total | apply optv_total | apply vref_total
          | apply unit_total | apply gref_total' ].

  Lemma denote_exp'_monoK top o w :
    mono_cfg (resK (exp_dtyp top o)) w (denote_exp' top o) (denote_exp' top o).
  Proof. unfold denote_exp'. apply mono_withCallK. now apply denote_exp_monoK. Qed.

  (** ** Events *)

  Lemma lwrite_monoK id t v' v w :
    ref_to (RP K w) t v' v ->
    mono_cfg unitK w (lwrite (E := CFGEtop) (B := DrawB) id t v')
                     (lwrite (E := CFGEtop) (B := DrawB) id t v).
  Proof. intros H. unfold lwrite. cevent. ctot.
  Qed.

  Lemma lwrite_opaque_monoK id v' v w :
    vref (RP K w) v' v ->
    mono_cfg unitK w (lwrite_opaque (E := CFGEtop) (B := DrawB) id v')
                     (lwrite_opaque (E := CFGEtop) (B := DrawB) id v).
  Proof. intros H. unfold lwrite_opaque. cevent. ctot. Qed.

  Lemma load_monoK dt a' a w :
    vref (RP K w) a' a ->
    mono_cfg (ref_toK dt) w (load (E := CFGEtop) (B := DrawB) dt a')
                            (load (E := CFGEtop) (B := DrawB) dt a).
  Proof. intros H. unfold load. cevent. ctot. Qed.

  (* what is stored refines what the source stores, at the type *)
  Lemma store_monoK dt a' a v' v w :
    vref (RP K w) a' a -> vat (RP K w) dt v' v ->
    mono_cfg unitK w (store (E := CFGEtop) (B := DrawB) dt a' v')
                     (store (E := CFGEtop) (B := DrawB) dt a v).
  Proof. intros H H'. unfold store. cevent. ctot. Qed.

  (* the two addresses are related, in the world the answer leads to *)
  Lemma alloca_monoK k dt n al w :
    mono_cfg (ref_toK (DTYPE_Base DTYPE_Pointer)) w
      (alloca (E := CFGEtop) (B := DrawB) k dt n al)
      (alloca (E := CFGEtop) (B := DrawB) k dt n al).
  Proof.
    unfold alloca. cevent; [ctot |]. intros ? ? ? [_ [? _]]; assumption.
  Qed.

  Lemma intrinsic_monoK dt f vs' vs va' va w :
    targs (RP K w) vs' vs -> optp (RP K w) va' va ->
    mono_cfg (ret_toK dt) w (intrinsic (E := CFGEtop) (B := DrawB) dt f vs' va')
                            (intrinsic (E := CFGEtop) (B := DrawB) dt f vs va).
  Proof. intros H HVA. unfold intrinsic. cevent. ctot. Qed.

  Lemma call_monoK dt cc fv' fv vs' vs w :
    vref (RP K w) fv' fv -> targs (RP K w) vs' vs ->
    mono_cfg (ret_toK dt) w (call (E := CFGEtop) (B := DrawB) dt cc fv' vs')
                            (call (E := CFGEtop) (B := DrawB) dt cc fv vs).
  Proof. intros H H'. unfold call. cevent. ctot. Qed.

  Lemma gread_monoK x w :
    mono_cfg (grefK K) w (gread (E := CFGEtop) (B := DrawB) x)
                         (gread (E := CFGEtop) (B := DrawB) x).
  Proof. unfold gread. cevent. ctot. Qed.

  Lemma stack_get_exc_monoK w :
    mono_cfg optvK w (stack_get_exc (E := CFGEtop) (B := DrawB))
                     (stack_get_exc (E := CFGEtop) (B := DrawB)).
  Proof. unfold stack_get_exc. cevent. ctot. Qed.

  Lemma stack_raise_monoK e' e w :
    vref (RP K w) e' e ->
    mono_cfg unitK w (stack_raise (E := CFGEtop) (B := DrawB) e')
                     (stack_raise (E := CFGEtop) (B := DrawB) e).
  Proof. intros H. unfold stack_raise. cevent. ctot. Qed.

  Lemma raiseLLVM_monoK {X Y} (RR : K -> rel X Y) e' e w :
    vref (RP K w) e' e ->
    mono_cfg RR w (raiseLLVM (E := CFGEtop) (B := DrawB) e')
                  (raiseLLVM (E := CFGEtop) (B := DrawB) e).
  Proof.
    intros H. unfold raiseLLVM, trigger_cast'. apply mono_cfgK_vis.
    - exact H.
    - intros [].
    - intros ? [].
  Qed.

  (** ** The checks that read memory *)

  Lemma assert_dereferenceable_monoK or_null n v' v msg w :
    vref (RP K w) v' v ->
    mono_cfg unitK w
      (assert_dereferenceable (E := CFGEtop) (B := DrawB) or_null n v' msg)
      (assert_dereferenceable (E := CFGEtop) (B := DrawB) or_null n v msg).
  Proof.
    intros H. unfold assert_dereferenceable.
    destruct v as [[] | |]; try cfin.
    apply vref_ptr_inv in H as (p' & -> & HP). cbv beta iota. rewrite (RP_addr KL _ _ _ HP).
    destruct (_ || _)%bool; [cret; exact I |].
    cbind; [apply load_monoK, dvalue_refine_Base, base_refine_Pointer; exact HP
           | intros; cret; exact I].
  Qed.

  Lemma assert_attrs_dereferenceable_monoK attrs v' v msg w :
    vref (RP K w) v' v ->
    mono_cfg unitK w
      (assert_attrs_dereferenceable (E := CFGEtop) (B := DrawB) attrs v' msg)
      (assert_attrs_dereferenceable (E := CFGEtop) (B := DrawB) attrs v msg).
  Proof.
    intros H. unfold assert_attrs_dereferenceable.
    destruct (find_option attr_dereferenceable attrs) as [[or_null n] |];
      [now apply assert_dereferenceable_monoK | cret; exact I].
  Qed.

  (** ** The attributes of an argument and of a result *)

  Lemma apply_attrs_monoK attrs msg t v' v w :
    vat (RP K w) t v' v ->
    mono_cfg (fun w => vat (RP K w) t) w
      (apply_attrs (E := CFGEtop) (B := DrawB) attrs msg t v')
      (apply_attrs (E := CFGEtop) (B := DrawB) attrs msg t v).
  Proof.
    intros H. unfold apply_attrs.
    cbind; [clift (fun w => vat (RP K w) t);
            apply (apply_value_attrs_mono (RP_addr KL w)); exact H |].
    tnext x' x HW.
    cubind; [apply assert_attrs_dereferenceable_monoK; exact (vat_vref HW) |].
    cskip. cret. exact HW.
  Qed.

  (* an answer is tested against its type: the source fails, or the
     two are related at the type *)
  Lemma assert_typed_testK dt v' v w :
    ref_to (RP K w) dt v' v ->
    eou_rel (vat (RP K w) dt) (assert_typed (Some dt) v') (assert_typed (Some dt) v).
  Proof.
    unfold assert_typed. intros [R T].
    destruct (dvalue_is_canonical dt v) eqn:C; [| apply ER_err].
    apply dvalue_is_canonical_iff in C. pose proof (T C) as C'.
    apply dvalue_is_canonical_iff in C'. rewrite C'. constructor. repeat split; auto.
  Qed.

  (** The result of a call: an answer, tested before its metadata and
      attributes are applied. *)
  Lemma check_call_return_monoK fattrs rattrs ranges loc dt args' args r' r w :
    ret_to (RP K w) dt r' r ->
    mono_cfg (ret_toK dt) w
      (check_call_return (E := CFGEtop) (B := DrawB) fattrs rattrs ranges loc dt args' r')
      (check_call_return (E := CFGEtop) (B := DrawB) fattrs rattrs ranges loc dt args r).
  Proof.
    intros H. unfold check_call_return.
    destruct r' as [e' | x'], r as [e | x]; cbn in H; try contradiction.
    - cubind; [| cskip; cret; exact H].
      clift (fun _ : K => unit_rel). unfold check_call_result.
      destruct (existsb fn_attr_is_nounwind fattrs); now constructor.
    - cubind.
      { clift (fun _ : K => unit_rel). unfold check_call_result.
        destruct (existsb fn_attr_is_noreturn fattrs); now constructor. }
      cskip.
      cbind; [clift (fun w => vat (RP K w) dt); apply assert_typed_testK; exact H |].
      tnext z' z HY.
      eapply (mono_cfgK_bind (K := K) (SS := ref_toK dt)); [| tnext q' q HQ; cret; exact HQ].
      cweaken; [| apply apply_attrs_monoK, value_metadata_range_vat; exact HY].
      intros ? ? ? _ HX. apply vat_ref_to. exact HX.
  Qed.

  (** ** The operand bundles of [llvm.assume] *)

  Definition bundle_check_monoK (c : assume_bundle_check (E := CFGEtop) (B := DrawB)) : Prop :=
    forall w loc vs' vs,
      Forall2 (vref (RP K w)) vs' vs -> mono_cfg unitK w (c loc vs') (c loc vs).

  Ltac cviol := unfold assume_violated, assume_malformed; cbv beta iota zeta; cfin.

  Lemma assume_nonnull_monoK : bundle_check_monoK assume_nonnull.
  Proof.
    intros w loc vs' vs F. unfold assume_nonnull.
    destruct F as [| p' p ? ? HP F]; [cviol |]. destruct F; [| cviol].
    destruct (dvalue_ptr_address p) as [a |] eqn:E; [| cviol].
    rewrite (ptr_address_mono (RP_addr KL w) HP E). destruct (a =? 0)%Z; [cviol | cret; exact I].
  Qed.

  Lemma assume_noundef_monoK : bundle_check_monoK assume_noundef.
  Proof.
    intros w loc vs' vs F. unfold assume_noundef.
    destruct F as [| v' v ? ? HV F]; [cviol |]. destruct F; [| cviol].
    destruct (dvalue_well_defined v) eqn:W; [| cviol].
    rewrite (vref_wd HV W). cret. exact I.
  Qed.

  Lemma assume_align_monoK : bundle_check_monoK assume_align.
  Proof.
    intros w loc vs' vs F. unfold assume_align.
    destruct F as [| p' p ? ? HP F]; [cviol |].
    destruct F as [| al' al off' off HA F]; [cviol |].
    destruct (dvalue_ptr_address p) as [a |] eqn:EP; [| cviol].
    destruct (bundle_uint al) as [n |] eqn:EA; [| cviol].
    rewrite (ptr_address_mono (RP_addr KL w) HP EP), (bundle_uint_mono HA EA).
    destruct F as [| o' o ? ? HO F]; cbv beta iota zeta.
    - match goal with |- context [if ?c then ret tt else _] => destruct c end;
        [cret; exact I | cviol].
    - destruct F; [| cviol].
      destruct (bundle_sint o) as [z |] eqn:EO; [| cviol].
      rewrite (bundle_sint_mono HO EO).
      match goal with |- context [if ?c then ret tt else _] => destruct c end;
        [cret; exact I | cviol].
  Qed.

  Lemma assume_dereferenceable_monoK or_null :
    bundle_check_monoK (assume_dereferenceable or_null).
  Proof.
    intros w loc vs' vs F. unfold assume_dereferenceable.
    destruct F as [| p' p ? ? HP F]; [cviol |].
    destruct F as [| sz' sz ? ? HS F]; [cviol |]. destruct F; [| cviol].
    destruct (dvalue_ptr_address p) as [a |] eqn:EP; [| cviol].
    destruct (bundle_uint sz) as [n |] eqn:ES; [| cviol].
    rewrite (ptr_address_mono (RP_addr KL w) HP EP), (bundle_uint_mono HS ES).
    destruct (n =? 0)%Z; [cret; exact I | now apply assert_dereferenceable_monoK].
  Qed.

  Lemma assume_bundle_checks_monoK :
    Forall (fun tc => bundle_check_monoK (snd tc))
      (assume_bundle_checks (E := CFGEtop) (B := DrawB)).
  Proof.
    unfold assume_bundle_checks.
    repeat (apply Forall_cons; [cbn [snd] |]); [.. | apply Forall_nil].
    - apply assume_nonnull_monoK.
    - apply assume_noundef_monoK.
    - apply assume_align_monoK.
    - apply assume_dereferenceable_monoK.
    - apply assume_dereferenceable_monoK.
  Qed.

  Lemma bundle_check_of_monoK f tag c :
    bundle_check (E := CFGEtop) (B := DrawB) f tag = Some c -> bundle_check_monoK c.
  Proof.
    unfold bundle_check. destruct (is_llvm_assume f); [| discriminate].
    destruct (find _ _) as [[t c0] |] eqn:E; [| discriminate].
    cbn [option_map snd]. intros [= <-]. apply find_some in E as [IN _].
    exact (proj1 (Forall_forall _ _) assume_bundle_checks_monoK _ IN).
  Qed.

  Lemma denote_operand_bundles_monoK loc f obs w :
    mono_cfg unitK w (denote_operand_bundles loc f obs) (denote_operand_bundles loc f obs).
  Proof.
    unfold denote_operand_bundles.
    eapply (mono_cfgK_bind (K := K) (SS := fun _ => Forall2 unit_rel)); [| intros; cret; exact I].
    apply (mono_cfgK_map_monad (K := K) (RR := fun _ => unit_rel)); [auto |].
    intros w1 ob _ _.
    eapply (mono_cfgK_bind (K := K) (SS := fun w => Forall2 (vref (RP K w)))).
    - apply (mono_cfgK_map_monad (K := K) (RR := fun w => vref (RP K w))).
      + intros ? ? ? ? EX H. eapply (vref_later (K := K)); eauto.
      + intros w2 [[t e] | m] _ _.
        * cweaken; [| apply (denote_exp'_monoK (Some t))].
          intros w3 x y _ HX. exact (vat_vref HX).
        * cret. apply np_vref. reflexivity.
    - tnext vs' vs HV.
      destruct (bundle_check (E := CFGEtop) (B := DrawB) f (ob_tag ob)) as [c |] eqn:E;
        [| cret; exact I].
      apply (bundle_check_of_monoK _ _ E). exact HV.
  Qed.

  (** ** Call arguments *)

  Lemma denote_call_args_monoK args msg w :
    mono_cfg targsK w (denote_call_args args msg) (denote_call_args args msg).
  Proof.
    unfold denote_call_args.
    apply (mono_cfgK_map_monad (K := K)
             (RR := fun w a b => fst a = fst b /\ vat (RP K w) (fst a) (snd a) (snd b))).
    - intros ? ? ? ? EX [H1 H2]. split; [exact H1 | eapply (vat_later (K := K)); eauto].
    - intros w1 [[t op] attrs] _ _.
      cbind; [apply (denote_exp'_monoK (Some t)) |]. tnext v' v HV.
      cbind; [apply apply_attrs_monoK; exact HV |]. tnext x' x HW.
      cret. split; [reflexivity | exact HW].
  Qed.

  (** ** Instructions: the tactics *)

  Ltac norm := unfold DenotationRules.resK in *; cbn [res_at exp_dtyp] in *.
  Ltac cop :=
    first [ apply lwrite_monoK; first [assumption | eapply vat_ref_to; eassumption]
          | apply load_monoK; assumption
          | apply alloca_monoK
          | apply stack_get_exc_monoK ].
  Ltac cstep := cbind; [solve [cop] | tnext ? ? ?].
  Ltac cgo := repeat first [cfin | solve [cop] | cstep].

  (** ** The instructions that use an answer of the memory *)

  Lemma assert_load_dereferenceable_monoK md v' v msg w :
    vref (RP K w) v' v ->
    mono_cfg unitK w
      (assert_load_dereferenceable (E := CFGEtop) (B := DrawB) md v' msg)
      (assert_load_dereferenceable (E := CFGEtop) (B := DrawB) md v msg).
  Proof.
    intros H. unfold assert_load_dereferenceable.
    destruct (load_metadata_dereferenceable md) as [[or_null n] |];
      [now apply assert_dereferenceable_monoK | cret; exact I].
  Qed.

  Lemma denote_load_monoK x dt p anns md va' va w :
    mono_cfg unitK w (denote_instr (x, INSTR_Load dt p anns, md) va')
                     (denote_instr (x, INSTR_Load dt p anns, md) va).
  Proof.
    destruct p as [du ptr], x;
      cbn -[apply_value_attrs value_metadata_range assert_load_dereferenceable
            assert_access_alignment assert_typed]; try cfin.
    cbind; [apply (denote_exp'_monoK (Some du)) |]. tnext a' a HA.
    norm. destruct HA as (HA & _ & _).
    destruct (dvalue_is_poison a) eqn:NP; [cfin |]. rewrite (not_poison_tgt HA NP).
    cubind; [clift (fun _ : K => unit_rel);
             eapply (assert_access_alignment_mono (RP_addr KL _)); eassumption |].
    cskip.
    cbind; [apply load_monoK; exact HA |]. tnext v0' v0 HV0.
    cbind; [clift (fun w => vat (RP K w) dt); apply assert_typed_testK; exact HV0 |].
    tnext v' v HV.
    cbind; [clift (fun w => vat (RP K w) dt);
            eapply (apply_value_attrs_mono (RP_addr KL _)), value_metadata_range_vat; exact HV |].
    tnext u' u HW.
    cubind; [apply assert_load_dereferenceable_monoK; exact (vat_vref HW) |].
    cskip. apply lwrite_monoK. apply vat_ref_to. exact HW.
  Qed.

  (* an operation on values of a type, with a result of a type *)
  Lemma cop_monoK rt (c' c : EOU dvalue) w :
    eou_rel (vref (RP K w)) c' c ->
    rets (fun r => dvalue_has_dtyp r rt) c' -> rets (fun r => dvalue_has_dtyp r rt) c ->
    mono_cfg (fun w => vat (RP K w) rt) w (EOU_to_ctree c') (EOU_to_ctree c).
  Proof. intros H T' T. clift (fun w => vat (RP K w) rt). exact (eou_rel_rets H T' T). Qed.

  (* what the memory answers, tested before an operation sees it *)
  Lemma loaded_typed_monoK t v' v w :
    ref_to (RP K w) t v' v ->
    mono_cfg (fun w => vat (RP K w) t) w (EOU_to_ctree (assert_typed (Some t) v'))
                                         (EOU_to_ctree (assert_typed (Some t) v)).
  Proof.
    intros H. clift (fun w => vat (RP K w) t).
    apply (assert_typed_mono _ (Some t)). exact H.
  Qed.

  (** *** [cmpxchg] *)

  Lemma denote_cmpxchg_monoK id cpx w :
    mono_cfg unitK w (denote_cmpxchg id cpx) (denote_cmpxchg id cpx).
  Proof.
    unfold denote_cmpxchg.
    destruct (c_ptr cpx) as [ptr_ty ptr_val], (c_cmp cpx) as [cmp_ty cmp_val],
             (c_new cpx) as [new_ty new_val].
    destruct (dtyp_eq_dec cmp_ty new_ty); [| cfin].
    cbind; [apply (denote_exp'_monoK (Some ptr_ty)) |]. tnext a' a HA.
    cbind; [apply (denote_exp'_monoK (Some cmp_ty)) |]. tnext c' c HC.
    cbind; [apply (denote_exp'_monoK (Some cmp_ty)) |]. tnext n' n HN.
    norm. destruct HA as (HA & _ & _).
    destruct (dvalue_is_poison a) eqn:NP; [cfin |]. rewrite (not_poison_tgt HA NP).
    cubind; [clift (fun _ : K => unit_rel);
             eapply (assert_aligned_to_mono (RP_addr KL _)); eassumption |].
    cskip.
    cbind; [apply load_monoK; exact HA |]. tnext l0' l0 HL0.
    cbind; [apply loaded_typed_monoK; exact HL0 |]. tnext l' l HL.
    eapply (mono_cfgK_bind (K := K) (SS := fun w => vat (RP K w) (cmp_dtyp cmp_ty))).
    { apply cop_monoK;
        [apply eval_icmp_mono; [exact (RP_addr KL _) | assumption | assumption]
        | apply eval_icmp_typed; eapply vat_has'; eassumption
        | apply eval_icmp_typed; eapply vat_has; eassumption]. }
    tnext d' d HD0. destruct HD0 as (HD & _ & _).
    destruct d as [[] | |]; try cfin.
    match type of HD with context [DVALUE_I ?sz _] => destruct sz end; try cfin.
    apply dvalue_refine_rigid in HD; [| reflexivity]. subst d'.
    match goal with |- context [if ?b then _ else _] => destruct b end.
    - cubind; [apply store_monoK; [assumption | eassumption] |]. cskip.
      apply lwrite_monoK. apply vat_ref_to. now apply cmpxchg_result_vat.
    - apply lwrite_monoK. apply vat_ref_to. now apply cmpxchg_result_vat.
  Qed.

  (** *** [atomicrmw] *)

  Lemma denote_atomic_rmw_operation_monoK op dt l' l v' v w :
    vat (RP K w) dt l' l -> vat (RP K w) dt v' v ->
    mono_cfg (fun w => vat (RP K w) dt) w (denote_atomic_rmw_operation op dt l' v')
                                          (denote_atomic_rmw_operation op dt l v).
  Proof.
    intros HL HV.
    pose proof (vat_has' HL) as TL'. pose proof (vat_has HL) as TL.
    pose proof (vat_has' HV) as TV'. pose proof (vat_has HV) as TV.
    destruct op; cbn [denote_atomic_rmw_operation]; try cfin;
      try (apply cop_monoK;
           [first [now apply eval_iop_mono | now apply eval_fop_mono]
           | first [now apply eval_iop_typed | now apply eval_fop_typed]
           | first [now apply eval_iop_typed | now apply eval_fop_typed]]).
    (* nand is left: the operand is a number, so the target's is the
       same, and the mask has no provenance *)
    - destruct v as [[] | |]; try cfin.
      pose proof (dvalue_refine_rigid (proj1 HV) eq_refl) as ->.
      match goal with |- context [eval_iop (Sub false false) dt ?m _] => set (ones := m) end.
      assert (TO : dvalue_has_dtyp ones dt).
      { inversion TV as [dv tb HB HC | | |]; subst. now constructor. }
      apply cop_monoK.
      + eapply eou_rel_bind.
        * exact (eou_rel_rets (eval_iop_mono And HL HV)
                   (eval_iop_typed And TL' TV') (eval_iop_typed And TL TV)).
        * intros y' y HY. apply eval_iop_mono; [| exact HY].
          repeat split; [apply np_vref; reflexivity | exact TO | exact TO].
      + eapply rets_bind_strong; [exact (eval_iop_typed And TL' TV') |].
        intros y HY. now apply eval_iop_typed.
      + eapply rets_bind_strong; [exact (eval_iop_typed And TL TV) |].
        intros y HY. now apply eval_iop_typed.
  Qed.

  Lemma denote_atomicrmw_monoK id armw w :
    mono_cfg unitK w (denote_atomicrmw id armw) (denote_atomicrmw id armw).
  Proof.
    unfold denote_atomicrmw.
    destruct (a_ptr armw) as [ptr_ty ptr_val], (a_val armw) as [a_ty a_exp].
    cbind; [apply (denote_exp'_monoK (Some ptr_ty)) |]. tnext a' a HA.
    cbind; [apply (denote_exp'_monoK (Some a_ty)) |]. tnext v' v HV.
    norm. destruct HA as (HA & _ & _).
    destruct (dvalue_is_poison a) eqn:NP; [cfin |]. rewrite (not_poison_tgt HA NP).
    cubind; [clift (fun _ : K => unit_rel);
             eapply (assert_aligned_to_mono (RP_addr KL _)); eassumption |].
    cskip.
    cbind; [apply load_monoK; exact HA |]. tnext l0' l0 HL0.
    cbind; [apply loaded_typed_monoK; exact HL0 |]. tnext l' l HL.
    cbind; [apply denote_atomic_rmw_operation_monoK; assumption |]. tnext s' s HS.
    cubind; [apply store_monoK; [assumption | assumption] |]. cskip.
    cubind; [apply lwrite_monoK; apply vat_ref_to; exact HL |]. cskip.
    cret. exact I.
  Qed.

  (** *** [va_arg] *)

  Lemma denote_va_arg_monoK x t e argty md va' va w :
    mono_cfg unitK w (denote_instr (x, INSTR_VAArg (t, e) argty, md) va')
                     (denote_instr (x, INSTR_VAArg (t, e) argty, md) va).
  Proof.
    assert (G : forall w p' p a' a,
               vat (RP K w) (DTYPE_Base DTYPE_Pointer) p' p ->
               ref_to (RP K w) (DTYPE_Base DTYPE_Pointer) a' a ->
               forall K1' K1 : dvalue -> CFGtop unit,
                 (forall w', ext K w w' ->
                        forall r' r, ref_to (RP K w') argty r' r ->
                                mono_cfg unitK w' (K1' r') (K1 r)) ->
                 mono_cfg unitK w
                   (args <- EOU_to_ctree (assert_typed (Some (DTYPE_Base DTYPE_Pointer)) a');;
                    retv <- load argty args;;
                    ix <- EOU_to_ctree (from_Z 1);;
                    args' <- EOU_to_ctree
                              (eval_gep gep_no_flags argty (DTYPE_Base DTYPE_Pointer) args
                                 [DTYPE_Base DTYPE_Iptr] [DVALUE_Base (DVALUE_Iptr ix)]);;
                    store (DTYPE_Base DTYPE_Pointer) p' args';; K1' retv)
                   (args <- EOU_to_ctree (assert_typed (Some (DTYPE_Base DTYPE_Pointer)) a);;
                    retv <- load argty args;;
                    ix <- EOU_to_ctree (from_Z 1);;
                    args' <- EOU_to_ctree
                              (eval_gep gep_no_flags argty (DTYPE_Base DTYPE_Pointer) args
                                 [DTYPE_Base DTYPE_Iptr] [DVALUE_Base (DVALUE_Iptr ix)]);;
                    store (DTYPE_Base DTYPE_Pointer) p args';; K1 retv)).
    { intros w0 p' p a0' a0 HP HA0 K1' K1 HK.
      cbind; [apply loaded_typed_monoK; exact HA0 |]. tnext a' a HA.
      cbind; [apply load_monoK; exact (vat_vref HA) |]. tnext r' r HR.
      cbind; [clift (fun _ : K => @Logic.eq iptr); apply eou_rel_refl |]. tnext ix' ix EQ.
      subst ix'.
      assert (TI : Forall2 dvalue_has_dtyp [DVALUE_Base (DVALUE_Iptr ix)] [DTYPE_Base DTYPE_Iptr])
        by (repeat constructor).
      eapply (mono_cfgK_bind (K := K) (SS := fun w => vat (RP K w) (DTYPE_Base DTYPE_Pointer))).
      { apply cop_monoK; [| apply eval_gep_typed | apply eval_gep_typed].
        eapply (@eval_gep_mono _ _ (RP_addr KL _) (RP_int_to_ptr KL _));
          [exact HA | | exact TI | exact TI].
        repeat constructor. }
      tnext g' g HG.
      cubind; [apply store_monoK; [exact (vat_vref HP) | exact HG] |]. cskip.
      apply HK; [eassumption | exact HR]. }
    destruct x; cbn -[assert_typed eval_gep from_Z];
      (cbind; [apply (denote_exp'_monoK (Some (DTYPE_Base DTYPE_Pointer))) |];
       tnext p' p HP; norm;
       cbind; [apply load_monoK; exact (vat_vref HP) |]; tnext a0' a0 HA0;
       apply (G _ p' p a0' a0 HP HA0); intros w' EX' r' r HR).
    - apply lwrite_monoK. exact HR.
    - cret. exact I.
  Qed.

  (** ** Every instruction *)

  Lemma denote_instr_monoK x i md va' va w :
    optp (RP K w) va' va ->
    mono_cfg unitK w (denote_instr (x, i, md) va') (denote_instr (x, i, md) va).
  Proof.
    intros HVA.
    destruct i;
      try match goal with
        | |- context [INSTR_Load] => apply denote_load_monoK
        | |- context [INSTR_AtomicCmpXchg] =>
            destruct x; cbn; first [apply denote_cmpxchg_monoK | cfin]
        | |- context [INSTR_AtomicRMW] =>
            destruct x; cbn; first [apply denote_atomicrmw_monoK | cfin]
        | |- context [INSTR_VAArg ?v _] => destruct v; apply denote_va_arg_monoK
        end.
    - destruct x; cbn; cgo.
    - (* an operation *)
      destruct x; cbn; try cfin. destruct (op_dtyp op) as [dt |] eqn:E; [| cfin].
      cbind; [apply (denote_exp'_monoK None) |]. tnext v' v HV.
      unfold DenotationRules.resK in HV. cbn [exp_dtyp] in HV. rewrite E in HV.
      cbn [res_at] in HV. cgo.
    - (* a call *)
      destruct fn as [dt f].
      destruct x; cbn -[denote_operand_bundles check_call_return denote_call_args];
        (cbind; [apply denote_call_args_monoK |]; tnext vs' vs HVS;
         cubind; [apply denote_operand_bundles_monoK |]; cskip;
         eapply (mono_cfgK_bind (K := K) (SS := ret_toK dt));
         [destruct (IntrinsicsDefinitions.intrinsic_exp f);
          [destruct (IntrinsicsDefinitions.marker_of_poison _ _ _);
           [cret; cbn; split; [apply np_vref; reflexivity | auto]
           | apply intrinsic_monoK; assumption]
          | cbind; [apply (denote_exp'_monoK None) |]; tnext fv' fv HF;
            apply call_monoK; [eapply res_at_vref; exact HF | assumption]]
         | tnext r' r HR];
         cbind; [apply check_call_return_monoK; exact HR |]; tnext q' q HQ;
         eapply (mono_cfgK_bind (K := K) (SS := ref_toK dt));
         [destruct q', q; unfold ret_toK, ret_to in HQ; cbn in HQ; try contradiction;
          [apply raiseLLVM_monoK; exact HQ | cret; exact HQ]
         | tnext u' u HW; cgo]).
    - (* alloca *)
      destruct x; cbn; try cfin.
      cubind; [| cskip; cret; exact I].
      destruct (find_option ann_num_elements anns) as [[t1 num_exp] |]; [| cgo].
      cbind; [apply (denote_exp'_monoK (Some t1)) |]. tnext n' n HN. norm.
      destruct (dvalue_is_poison n) eqn:NP; [cfin |].
      destruct HN as (HN & _ & _). rewrite (not_poison_tgt HN NP).
      pose proof (dvalue_refine_not_poison HN NP) as INV.
      eapply (mono_cfgK_bind (K := K)
                (SS := fun w b' b => base_refine (RP K w) b' b /\ b <> DVALUE_Poison)).
      { clift (fun w b' b => base_refine (RP K w) b' b /\ b <> DVALUE_Poison).
        destruct n as [b | |]; cbn; [| apply ER_err | apply ER_err].
        destruct INV as (b' & -> & HB). cbn. constructor. split; [exact HB |].
        intros ->. discriminate NP. }
      tnext b' b HBN. destruct HBN as [HB NB].
      replace (dvalue_base_int_unsigned b') with (dvalue_base_int_unsigned b)
        by (inversion HB; subst; try reflexivity; congruence).
      cgo.
    - (* store *)
      destruct val as [dt val], ptr as [du ptr], x; cbn; try cfin.
      cbind; [apply (denote_exp'_monoK (Some dt)) |]. tnext v' v HV.
      cbind; [apply (denote_exp'_monoK (Some du)) |]. tnext a' a HA.
      norm. destruct HA as (HA & _ & _).
      destruct (dvalue_is_poison a) eqn:NP.
      { apply dvalue_is_poison_true in NP. subst a. rewrite poison_access_alignment.
        cbn [EOU_to_ctree]. eapply mono_cfgK_src_ret. apply mono_cfgK_ub_bind. }
      cubind; [clift (fun _ : K => unit_rel);
               eapply (assert_access_alignment_mono (RP_addr KL _)); eassumption |].
      cskip.
      cubind; [| cskip; cret; exact I].
      pose proof (not_poison_tgt HA NP) as NP'.
      replace (match a' with DVALUE_Base DVALUE_Poison => _ | _ => store dt a' v' end)
        with (store (E := CFGEtop) (B := DrawB) dt a' v')
        by (destruct a' as [[] | |]; try reflexivity; discriminate NP').
      replace (match a with DVALUE_Base DVALUE_Poison => _ | _ => store dt a v end)
        with (store (E := CFGEtop) (B := DrawB) dt a v)
        by (destruct a as [[] | |]; try reflexivity; discriminate NP).
      apply store_monoK; [assumption | assumption].
    - (* fence *)
      destruct x; cbn; cgo.
    - (* landingpad *)
      destruct x; cbn; try cfin.
      cbind; [apply stack_get_exc_monoK |]. tnext oe' oe HO.
      destruct oe', oe; unfold optvK in HO; cbn in HO; try contradiction;
        [apply lwrite_opaque_monoK; exact HO | cfin].
  Qed.

  (** ** Terminators

      What a block returns: the block to jump to, or the returned
      value, with the type of the [ret] and related at it. *)
  Definition tv_relK : K -> rel (dtyp * dvalue) (dtyp * dvalue) :=
    fun w p q => fst p = fst q /\ ref_to (RP K w) (fst p) (snd p) (snd q).

  Definition blk_relK : K -> rel (block_id + dtyp * dvalue) (block_id + dtyp * dvalue) :=
    fun w => sum_rel Logic.eq (tv_relK w).

  #[export] Instance Later_tv_rel p q : Later (fun w => tv_relK w p q).
  Proof. intros w w' EX [H1 H2]. split; [exact H1 | eapply Later_ref_to'; eauto]. Qed.

  #[export] Instance Later_sum_rel {A B A' B'} (R1 : K -> rel A A') (R2 : K -> rel B B') a b :
    (forall x y, Later (fun w => R1 w x y)) -> (forall x y, Later (fun w => R2 w x y)) ->
    Later (fun w => sum_rel (R1 w) (R2 w) a b).
  Proof.
    intros H1 H2 w w' EX H. destruct a, b; cbn in *; try contradiction;
      [eapply H1; eauto | eapply H2; eauto].
  Qed.

  #[export] Instance Later_blk_rel p q : Later (fun w => blk_relK w p q).
  Proof.
    intros w w' EX H. destruct p, q; cbn in *; try contradiction;
      [exact H | eapply Later_tv_rel; eauto].
  Qed.

  Ltac cblk := cret; unfold blk_relK, tv_relK; cbn; first [reflexivity | assumption].

  Lemma denote_indirectbr_monoK iid t addr brs fn md w :
    mono_cfg blk_relK w (denote_terminator (iid, TERM_IndirectBr (t, addr) brs fn, md))
                        (denote_terminator (iid, TERM_IndirectBr (t, addr) brs fn, md)).
  Proof.
    cbn.
    cbind; [apply (denote_exp'_monoK (Some t)) |]. tnext a' a HA. norm.
    destruct HA as (HA & _ & _).
    destruct (dvalue_is_poison a) eqn:NP; [cfin |]. rewrite (not_poison_tgt HA NP).
    destruct fn as [f |]; [| cfin].
    eapply (mono_cfgK_bind (K := K) (SS := fun _ => @Logic.eq (list Z))).
    { cweaken; [| apply (mono_cfgK_map_monad (K := K) (RR := fun _ => @Logic.eq Z))].
      - intros w1 zs' zs _ F. induction F; [reflexivity | now subst].
      - auto.
      - intros w1 b _ _. cbind; [apply gread_monoK |]. tnext ba' ba HB.
        destruct (dvalue_ptr_address ba) as [z |] eqn:E; [| cfin].
        rewrite (ptr_address_mono (RP_addr KL _) (ref_to_vref (proj1 HB)) E). cret. reflexivity. }
    tnext zs0 zs EQ. subst zs0.
    destruct (dvalue_ptr_address a) as [z |] eqn:E; [| cfin].
    rewrite (ptr_address_mono (RP_addr KL _) HA E).
    destruct (indirectbr_target z (combine brs zs)); [cblk | cfin].
  Qed.

  Lemma denote_terminator_monoK iid t md w :
    mono_cfg blk_relK w (denote_terminator (iid, t, md)) (denote_terminator (iid, t, md)).
  Proof.
    destruct t;
      try match goal with
        | |- context [TERM_IndirectBr ?v _ _] => destruct v; apply denote_indirectbr_monoK
        end.
    - (* ret *)
      destruct v as [dt e]; cbn.
      cbind; [apply (denote_exp'_monoK (Some dt)) |]. tnext v' v HV. norm.
      cret. unfold blk_relK, tv_relK. cbn. split; [reflexivity | apply vat_ref_to; exact HV].
    - cbn. cret. unfold blk_relK, tv_relK. cbn.
      split; [reflexivity | split; [apply np_vref; reflexivity | auto]].
    - (* br *)
      destruct v as [dt e]; cbn.
      cbind; [apply (denote_exp'_monoK (Some dt)) |]. tnext c' c HC. norm.
      destruct HC as (HC & _ & _).
      destruct c as [[] | |]; try cfin.
      match type of HC with context [DVALUE_I ?sz _] => destruct sz end; try cfin.
      apply dvalue_refine_rigid in HC; [| reflexivity]. subst.
      match goal with |- context [if ?b then _ else _] => destruct b end; cblk.
    - cbn. cblk.
    - (* switch *)
      destruct v as [dt e]; cbn.
      cbind; [apply (denote_exp'_monoK (Some dt)) |]. tnext s' s HS. norm.
      destruct HS as (HS & _ & _).
      destruct (dvalue_is_poison s) eqn:NP; [cfin |]. rewrite (not_poison_tgt HS NP).
      eapply (mono_cfgK_bind (K := K) (SS := fun _ => @Logic.eq block_id)).
      { clift (fun _ : K => @Logic.eq block_id).
        eapply eou_rel_bind; [apply eou_rel_refl |].
        intros sw ? <-. eapply select_switch_mono; eassumption. }
      tnext b0 b EQ. subst b0. cblk.
    - (* resume *)
      destruct v as [dt e]; cbn.
      cbind; [apply (denote_exp'_monoK None) |]. tnext x' x HX.
      apply raiseLLVM_monoK. eapply res_at_vref; exact HX.
    - (* invoke *)
      destruct fnptrval as [dt f];
        cbn -[denote_operand_bundles check_call_return denote_call_args].
      cbind; [apply denote_call_args_monoK |]. tnext vs' vs HVS.
      cubind; [apply denote_operand_bundles_monoK |]. cskip.
      cbind; [apply (denote_exp'_monoK None) |]. tnext fv' fv HF.
      cbind; [apply call_monoK; [eapply res_at_vref; exact HF | exact HVS] |]. tnext r' r HR.
      cbind; [apply check_call_return_monoK; exact HR |]. tnext q' q HQ.
      destruct q', q; unfold ret_toK, ret_to in HQ; cbn in HQ; try contradiction.
      + cubind; [apply stack_raise_monoK; exact HQ |]. cskip. cblk.
      + cubind; [destruct iid; first [apply lwrite_monoK; exact HQ | cret; exact I] |].
        cskip. cblk.
    - (* unreachable *)
      cbn. cfin.
  Qed.

  (** ** Phi nodes *)

  Definition phi_relK : K -> rel (local_id * (dtyp * dvalue)) (local_id * (dtyp * dvalue)) :=
    fun w p q => fst p = fst q /\ fst (snd p) = fst (snd q)
                 /\ vat (RP K w) (fst (snd p)) (snd (snd p)) (snd (snd q)).

  Lemma phi_rel_later w w' p q : ext K w w' -> phi_relK w p q -> phi_relK w' p q.
  Proof.
    intros EX (H1 & H2 & H3). repeat split; auto.
    all: eapply (vat_later (K := K)) in H3; [destruct H3 as (? & ? & ?); eassumption | exact EX].
  Qed.

  Lemma denote_phi_monoK from phi w :
    mono_cfg phi_relK w (denote_phi from phi) (denote_phi from phi).
  Proof.
    destruct phi as [[id []] md]; cbn.
    destruct (assoc from args); [| cfin].
    cbind; [apply (denote_exp'_monoK (Some t)) |]. tnext v' v HV. norm.
    cret. unfold phi_relK. cbn. split; [reflexivity | split; [reflexivity | exact HV]].
  Qed.

  Lemma denote_phis_monoK from phis w :
    mono_cfg unitK w (denote_phis from phis) (denote_phis from phis).
  Proof.
    unfold denote_phis.
    cbind; [apply (mono_cfgK_map_monad (K := K) (RR := phi_relK));
            [intros; eapply phi_rel_later; eauto | intros; apply denote_phi_monoK] |].
    intros w0 dvs' dvs _ HD.
    eapply (mono_cfgK_bind (K := K) (SS := fun _ => Forall2 unit_rel)); [| intros; cret; exact I].
    eenough (G : forall w1, ext K w0 w1 -> mono_cfg (fun _ => Forall2 unit_rel) w1 _ _);
      [apply G, (ext_refl KL) |].
    induction HD as [| [id' [t' v']] [id [t v]] l' l (E & ET & HV) _ IH]; intros w1 EX1; cbn.
    - cret. constructor.
    - cbn in E, ET, HV. subst.
      pose proof (vat_later (K := K) _ _ EX1 HV) as HV1.
      cubind; [apply lwrite_monoK; apply vat_ref_to; exact HV1 |]. intros w2 ? ? EX2 _.
      cbind; [apply IH; eapply (ext_trans KL); eauto |]. intros w3 xs ys EX3 HX.
      cret. constructor; [exact I | exact HX].
  Qed.

  (** ** Code, blocks, and the body of a function

      The two addresses of the variadic arguments are related at the
      world the body starts in, and so at every later one. *)

  Lemma denote_code_monoK (c : code dtyp) va' va : forall w,
      optp (RP K w) va' va -> mono_cfg unitK w (denote_code c va') (denote_code c va).
  Proof.
    unfold denote_code. induction c as [| i c IH]; intros w HVA; cbn.
    - cret. exact I.
    - cbind; [destruct i as [[x i] md]; apply denote_instr_monoK, HVA |]. cskip.
      apply IH, HVA.
  Qed.

  Lemma denote_block_monoK (b : block dtyp) from va' va w :
    optp (RP K w) va' va ->
    mono_cfg blk_relK w (denote_block b from va') (denote_block b from va).
  Proof.
    intros HVA. unfold denote_block.
    cbind; [apply denote_phis_monoK |]. cskip.
    cbind; [apply denote_code_monoK; exact HVA |]. cskip.
    destruct (blk_term b) as [[iid t] md]. apply denote_terminator_monoK.
  Qed.

  Definition ocfg_relK :
    K -> rel (block_id * block_id + dtyp * dvalue) (block_id * block_id + dtyp * dvalue) :=
    fun w => sum_rel Logic.eq (tv_relK w).

  (* an iteration starts in a world later than that of the loop *)
  Lemma denote_ocfg_map_monoK bmap x va' va w :
    optp (RP K w) va' va ->
    mono_cfg ocfg_relK w (denote_ocfg_map bmap va' x) (denote_ocfg_map bmap va x).
  Proof.
    intros HVA. unfold mono_cfgK, denote_ocfg_map.
    eapply (@wsimK_iterS _ _ _ _ _ _ _ _ _ Logic.eq) with
      (Ra := fun w1 a a' => a = a' /\ ext K w w1) (Rb := ocfg_relK).
    - intros; reflexivity.
    - intros ? ? ? -> ->. reflexivity.
    - auto.
    - intros w1 [from src] ? [<- EX1].
      match goal with
      | |- wsimK _ _ _ _ _ _ _ (Active ?t) (Active ?s) =>
          change (mono_cfgK K (fun w' => sum_rel (fun a a' => a = a' /\ ext K w w')
                                           (ocfg_relK w')) w1 t s)
      end.
      later EX1.
      destruct (RM.find src bmap) as [b |].
      + cbind; [apply denote_block_monoK; exact HVA |].
        intros w2 [bid | dv] [bid' | dv'] EX2 HR; unfold blk_relK in HR; cbn in HR;
          try contradiction.
        * subst. cret. cbn. split; [reflexivity | eapply (ext_trans KL); eauto].
        * cret. cbn. exact HR.
      + cret. cbn. reflexivity.
    - split; [reflexivity | apply (ext_refl KL)].
  Qed.

  Lemma denote_cfg_map_monoK bmap (f : cfg dtyp) va' va w :
    optp (RP K w) va' va ->
    mono_cfg tv_relK w (denote_cfg_map bmap f va') (denote_cfg_map bmap f va).
  Proof.
    intros HVA. unfold denote_cfg_map.
    cbind; [apply denote_ocfg_map_monoK; exact HVA |].
    intros w1 [bid | dv] [bid' | dv'] _ HR; unfold ocfg_relK in HR; cbn in HR;
      try contradiction.
    - apply mono_cfgK_fail.
    - cret. exact HR.
  Qed.

  (** ** The call frame *)

  Lemma pop_call_frame_monoK w :
    mono_cfg unitK w (pop_call_frame (E := CFGEtop) (B := DrawB))
                     (pop_call_frame (E := CFGEtop) (B := DrawB)).
  Proof.
    unfold pop_call_frame, stack_pop, mem_pop.
    cubind; [cevent; ctot |]. cskip. cevent. ctot.
  Qed.

  (* the parameters bound to their arguments: what [StackPush] asks *)
  Definition bs_relK :
    K -> rel (list (local_id * (dtyp * dvalue))) (list (local_id * (dtyp * dvalue))) :=
    fun w => Forall2 (fun a b => fst a = fst b /\ fst (snd a) = fst (snd b)
                              /\ ref_to (RP K w) (fst (snd a)) (snd (snd a)) (snd (snd b))).

  #[export] Instance Later_bs_rel a b : Later (fun w => bs_relK w a b).
  Proof.
    intros w w' EX. apply Forall2_impl. intros x y (H1 & H2 & H3).
    split; [exact H1 | split; [exact H2 | eapply Later_ref_to'; eauto]].
  Qed.

  Lemma combine_monoK (xs : list local_id) w :
    forall args' args,
      targs (RP K w) args' args ->
      eou_rel (fun p q => bs_relK w (fst p) (fst q) /\ targs (RP K w) (snd p) (snd q))
        (combine_lists_varargs xs args') (combine_lists_varargs xs args).
  Proof.
    unfold bs_relK, DenotationRelations.targs.
    induction xs as [| x xs IH]; intros args' args HA.
    - destruct HA as [| a b l l' Hab HL]; cbn; constructor; cbn.
      + split; constructor.
      + split; [constructor | now constructor].
    - destruct HA as [| a b l l' Hab HL]; cbn; [constructor |].
      destruct (IH _ _ HL) as [[bs' vs'] [bs vs] [HB HV] | | |]; cbn; constructor.
      cbn in *. split; [| exact HV]. constructor; [| exact HB].
      destruct Hab as [HT HV']. cbn.
      split; [reflexivity | split; [exact HT | apply vat_ref_to; exact HV']].
  Qed.

  (* The frame is pushed, and the address of the variadic arguments is
     what an allocation answers: the two are related, in the world the
     allocation led to. *)
  Lemma push_call_frame_monoK df args' args w :
    targs (RP K w) args' args ->
    mono_cfg (fun w => RP K w) w (push_call_frame df args') (push_call_frame df args).
  Proof.
    intros HA. unfold push_call_frame.
    cbind; [clift (fun w (p q : list (local_id * (dtyp * dvalue)) * list (dtyp * dvalue)) =>
                     bs_relK w (fst p) (fst q) /\ targs (RP K w) (snd p) (snd q));
            apply combine_monoK; exact HA |].
    intros w1 [bs' vs'] [bs vs] EX1 [HB HV]; cbn [fst snd] in HB, HV. cbv beta iota zeta.
    rewrite (targs_fst HV). unfold mem_push, stack_push.
    cubind; [cevent; ctot |]. cskip.
    cubind; [unfold CTree.trigger; apply mono_cfgK_event; unfold askK, ansK; cbn;
             [exact HB | ctot | auto] |]. cskip.
    cbind; [apply alloca_monoK |]. tnext pa' pa HVA.
    cubind; [apply store_monoK;
             [exact (ref_to_vref HVA) | apply targs_struct; exact HV] |]. cskip.
    destruct pa as [[] | |]; try cfin.
    apply ref_to_vref, vref_ptr_inv in HVA as (p' & -> & HP). cret. exact HP.
  Qed.

  (** ** Functions *)

  Lemma apply_args_attrs_monoK msg :
    forall args' args w, targs (RP K w) args' args ->
    forall attrss,
      mono_cfg targsK w (apply_args_attrs (E := CFGEtop) (B := DrawB) attrss msg args')
                        (apply_args_attrs (E := CFGEtop) (B := DrawB) attrss msg args).
  Proof.
    induction args' as [| [t' v'] l' IH]; intros args w HA attrss;
      inversion HA as [| ? [t v] ? l [ET HV] HL]; subst; cbn [apply_args_attrs].
    - cret. constructor.
    - cbn in ET, HV. subst t'. change (targs (RP K w) l' l) in HL.
      destruct attrss as [| a r]; cbv beta iota zeta;
        (cbind; [apply apply_attrs_monoK; exact HV |]; tnext x' x HW;
         cbind; [apply IH; exact HL |]; tnext ws' ws HWS;
         cret; constructor; [split; [reflexivity | exact HW] | exact HWS]).
  Qed.

  (* an unwind that is caught *)
  Ltac split_top e :=
    destruct e as [e | [e | [e | [[e | e] | [e | [e | [e | [e | e]]]]]]]].
  Ltac split_cfg e :=
    destruct e as [e | e]; [| split_top e].

  Lemma mono_cfgK_run_exc {X Y} (RR : K -> rel X Y) (t : CFGtop X) (s : CFGtop Y) w :
    mono_cfg RR w t s ->
    mono_cfg (fun w => sum_rel (vref (RP K w)) (RR w)) w (run_exc t) (run_exc s).
  Proof.
    unfold mono_cfgK. intros SIM.
    change (run_exc t) with (catch_ev (fun X => @exc_of_event Pa X) t).
    change (run_exc s) with (catch_ev (fun X => @exc_of_event Pa X) s).
    apply (@wsimK_catch_ev _ _ _ _ _ _ _ _ _ Logic.eq (KL_cfg K RR)
             (fun w => sum_rel (vref (RP K w)) (RR w))); auto.
    - intros w1 Z Z' e f HA.
      split_cfg e; split_cfg f; cbn in HA; try contradiction; cbn; auto.
      destruct e, f. exact HA.
    - intros Z e O. split_cfg e; cbn in O; try contradiction; reflexivity.
    - intros Z e U. split_cfg e; cbn in U; try contradiction; reflexivity.
  Qed.

  (* a function, on arguments that refine, at every world *)
  Definition fd_monoK (f : function_denotation) : Prop :=
    forall w cc dt args' args,
      targs (RP K w) args' args -> mono_cfg (ret_toK dt) w (f cc dt args') (f cc dt args).

  (** The body runs at the two addresses of the variadic arguments,
      which are related. *)
  Theorem denote_function_monoK df : fd_monoK (denote_function df).
  Proof.
    unfold denote_function.
    destruct (dc_param_attrs (df_prototype df)) as [ret_attrs args_attrs].
    intros w cc dt args' args HA.
    cubind; [clift (fun _ : K => unit_rel);
             eapply eou_rel_mono; [| apply eou_rel_refl]; intros; exact I |]. cskip.
    cbind; [apply apply_args_attrs_monoK; exact HA |]. tnext a' a HA'.
    cbind; [apply push_call_frame_monoK; exact HA' |]. tnext pv' pv HV.
    cbind; [apply mono_cfgK_run_exc, denote_cfg_map_monoK; exact HV |]. tnext rv' rv HR.
    cubind; [apply pop_call_frame_monoK |]. cskip.
    eapply (mono_cfgK_bind (K := K) (SS := ret_toK dt)).
    { destruct rv' as [e' | [t' v']], rv as [e | [t v]]; cbn in HR; try contradiction.
      - cret. exact HR.
      - destruct HR as [E HV']. cbn in E, HV'. subst t'.
        destruct (dtyp_eqb t dt) eqn:EQ; [| cfin].
        apply dtyp_eqb_eq in EQ. subst t. cret. exact HV'. }
    tnext q' q HQ. apply check_call_return_monoK; exact HQ.
  Qed.

  (** ** The knot of the calls *)

  Lemma callee_monoK a' a w :
    vref (RP K w) a' a ->
    mono_cfg (fun _ => @Logic.eq Z) w (callee (E := CFGEtop) (B := DrawB) a')
                                      (callee (E := CFGEtop) (B := DrawB) a).
  Proof.
    intros H. unfold callee. cevent.
    intros k. exists k, w. split; [apply (ext_refl KL) | reflexivity].
  Qed.

  (* a table of functions, each monotone *)
  Definition table_monoK (fd : fn_table function_denotation) : Prop :=
    forall z f, fn_table_find z fd = Some f -> fd_monoK f.

  Lemma mono_call_bodyK fd A B (d' : CallE A) (d : CallE B) w :
    table_monoK fd ->
    ask_Call (RP K w) d' d ->
    mono_cfg (fun w' => ans_Call (RP K w') d' d) w (call_body fd d') (call_body fd d).
  Proof.
    intros HT HA. destruct d' as [dt' cc' fv' args'], d as [dt cc fv args].
    destruct HA as (-> & -> & HV & HAs). unfold call_body. cbn.
    cubind; [clift (fun _ : K => unit_rel); apply (check_callee_mono (RP_addr KL w)); exact HV |].
    cskip.
    cbind; [apply callee_monoK; exact HV |]. tnext k0 k EQ. subst k0.
    destruct (fn_table_find k fd) as [f |] eqn:E.
    - apply (HT _ _ E). exact HAs.
    - unfold CTree.map, external_call.
      eapply (mono_cfgK_bind (K := K)
                (SS := fun w (a b : unit * dvalue) =>
                         fst a = fst b /\ ref_to (RP K w) dt (snd a) (snd b))).
      + unfold CTree.trigger. apply mono_cfgK_event; unfold askK, ansK; cbn.
        * unfold Ro_top; auto.
        * intros [u0 x0].
          match goal with
          | |- exists _ _, ext K ?w0 _ /\ _ =>
              destruct (ref_total' w0 dt x0) as (y0 & wy & EX' & H)
          end.
          exists (u0, y0), wy. cbn. auto.
        * intros ? ? ? [_ H]; exact H.
      + intros w3 ? ? _ [_ H]. cret. cbn. exact H.
  Qed.

  (** A table of monotone functions gives a monotone program, once the
      calls are resolved. *)
  Theorem denote_mcfg_monoK fd dt fv' fv args' args w :
    table_monoK fd -> vref (RP K w) fv' fv -> targs (RP K w) args' args ->
    mono_topK K (ret_toK dt) w (denote_mcfg fd dt fv' args') (denote_mcfg fd dt fv args).
  Proof.
    intros HT HV HA.
    change (denote_mcfg fd dt fv' args')
      with (interp_mrecS (call_body fd) (call_body fd (Call dt CC_Ccc fv' args'))).
    change (denote_mcfg fd dt fv args)
      with (interp_mrecS (call_body fd) (call_body fd (Call dt CC_Ccc fv args))).
    unfold mono_topK.
    apply (@wsimK_interp_mrecS _ _ _ _ _ _ _ _ _ Logic.eq
             ltac:(intros ? ? ? -> ->; reflexivity)
             (KL_cfg K (ret_toK dt)) (KL_top K (ret_toK dt))
             (ext_oom (@oom_top Pa)) (ext_ub (@ub_top Pa)) (@oom_top Pa) (@ub_top Pa)
             (call_body fd) (call_body fd)).
    - auto.
    - intros w1 Z Z' d [d' | f] H; [now exists d' | destruct H].
    - intros w1 Z Z' e [d' | f] H; [destruct H | now exists f].
    - intros; cbn; tauto.
    - intros w1 Z Z' d d' HA1.
      change (mono_cfgK K (fun w' x y => ext K w1 w' /\ ans_Call (RP K w') d d' x y) w1
                (call_body fd d) (call_body fd d')).
      cweaken; [| apply mono_call_bodyK; [exact HT | exact HA1]].
      intros; split; assumption.
    - intros Z d H; exact H.
    - intros Z e H; exact H.
    - intros Z d H; exact H.
    - intros Z e H; exact H.
    - apply (@mono_call_bodyK fd _ _ (Call dt CC_Ccc fv' args') (Call dt CC_Ccc fv args) w HT).
      cbn. auto.
  Qed.


End InstrK.
