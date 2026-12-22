(** * The denotation is monotone: instructions, functions and the knot

    The same program on values that refine: every instruction and
    terminator, the phi nodes, code, blocks and the body of a function
    ([denote_cfg_map_mono]); the call frame, a function
    ([denote_function_mono]) and the knot of the calls
    ([denote_mcfg_mono]).  After [Theory/I2F/I2FInstr.v] and
    [Theory/I2F/I2FDenotation.v], which do the same across the two
    models. *)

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
  Abbreviation ref_to := (ref_to RP).
  Abbreviation ref_opt := (ref_opt RP).
  Abbreviation gref := (gref RP).
  Abbreviation res_at := (res_at RP).
  Abbreviation targs := (targs RP).
  Abbreviation ret_to := (ret_to RP).
  Abbreviation optv := (optv RP).
  Abbreviation optp := (optp RP).
  Abbreviation L_cfg := (L_cfg RP).
  Abbreviation mono_top := (mono_top RP).
  Abbreviation mono_cfg := (mono_cfg RP).
  Abbreviation vref_refl := (@vref_refl _ RP RP_refl).
  Abbreviation ref_to_refl := (@ref_to_refl _ RP).

  Lemma denote_exp'_mono top o :
    mono_cfg (res_at (exp_dtyp top o)) (denote_exp' top o) (denote_exp' top o).
  Proof. unfold denote_exp'. apply mono_withCall. now apply denote_exp_mono. Qed.

  (** ** Events *)

  Ltac cbind := eapply mono_cfg_bind.
  Ltac cubind := eapply mono_cfg_bind with (SS := unit_rel).
  Ltac cret := apply mono_cfg_ret.
  Ltac clift R := refine (mono_cfg_lift (RR := R) _).
  Ltac cevent :=
    unfold CTree.trigger; apply mono_cfg_event; cbn; auto.
  Ltac cfin :=
    first [ match goal with |- context [raiseUB _] => apply mono_cfg_ub end
          | apply mono_cfg_fail | apply mono_cfg_ub
          | apply mono_cfg_ret; first [exact I | assumption] ].

  Lemma ret_to_refl t (x : exc + dvalue) : ret_to t x x.
  Proof. destruct x; cbn; [apply vref_refl | apply ref_to_refl]. Qed.

  Lemma optv_refl (x : option dvalue) : optv x x.
  Proof. destruct x; cbn; [apply vref_refl | exact I]. Qed.

  Lemma lwrite_mono id t v' v :
    ref_to t v' v ->
    mono_cfg unit_rel (lwrite (E := CFGEtop) (B := DrawB) id t v')
                      (lwrite (E := CFGEtop) (B := DrawB) id t v).
  Proof. intros H. unfold lwrite. cevent. intros; exists tt; auto. Qed.

  Lemma lwrite_opaque_mono id v' v :
    vref v' v ->
    mono_cfg unit_rel (lwrite_opaque (E := CFGEtop) (B := DrawB) id v')
                      (lwrite_opaque (E := CFGEtop) (B := DrawB) id v).
  Proof. intros H. unfold lwrite_opaque. cevent. intros; exists tt; auto. Qed.

  Lemma load_mono dt a' a :
    vref a' a ->
    mono_cfg (ref_to dt) (load (E := CFGEtop) (B := DrawB) dt a')
                         (load (E := CFGEtop) (B := DrawB) dt a).
  Proof. intros H. unfold load. cevent. intros x; exists x; apply ref_to_refl. Qed.

  Lemma store_mono dt a' a v' v :
    vref a' a -> vat dt v' v ->
    mono_cfg unit_rel (store (E := CFGEtop) (B := DrawB) dt a' v')
                      (store (E := CFGEtop) (B := DrawB) dt a v).
  Proof.
    intros H H'. unfold store, CTree.trigger. apply mono_cfg_event; cbn; auto.
    - repeat split; auto. now left.
    - intros; exists tt; auto.
  Qed.

  Lemma alloca_mono k dt n al :
    mono_cfg (ref_to (DTYPE_Base DTYPE_Pointer))
      (alloca (E := CFGEtop) (B := DrawB) k dt n al)
      (alloca (E := CFGEtop) (B := DrawB) k dt n al).
  Proof.
    unfold alloca, CTree.trigger. apply mono_cfg_event; cbn; auto.
    - intros x; exists x; reflexivity.
    - intros x ? <-. apply ref_to_refl.
  Qed.

  Lemma intrinsic_mono dt f vs' vs va' va :
    targs vs' vs -> optp va' va ->
    mono_cfg (ret_to dt) (intrinsic (E := CFGEtop) (B := DrawB) dt f vs' va')
                         (intrinsic (E := CFGEtop) (B := DrawB) dt f vs va).
  Proof. intros H HVA. unfold intrinsic. cevent. intros x; exists x; apply ret_to_refl. Qed.

  Lemma call_mono dt cc fv' fv vs' vs :
    vref fv' fv -> targs vs' vs ->
    mono_cfg (ret_to dt) (call (E := CFGEtop) (B := DrawB) dt cc fv' vs')
                         (call (E := CFGEtop) (B := DrawB) dt cc fv vs).
  Proof. intros H H'. unfold call. cevent. intros x; exists x; apply ret_to_refl. Qed.

  Lemma gread_mono x :
    mono_cfg gref (gread (E := CFGEtop) (B := DrawB) x) (gread (E := CFGEtop) (B := DrawB) x).
  Proof. unfold gread. cevent. intros y; exists y; apply ref_to_refl. Qed.

  Lemma stack_get_exc_mono :
    mono_cfg optv (stack_get_exc (E := CFGEtop) (B := DrawB))
                  (stack_get_exc (E := CFGEtop) (B := DrawB)).
  Proof. unfold stack_get_exc. cevent. intros x; exists x; apply optv_refl. Qed.

  Lemma stack_raise_mono e' e :
    vref e' e ->
    mono_cfg unit_rel (stack_raise (E := CFGEtop) (B := DrawB) e')
                      (stack_raise (E := CFGEtop) (B := DrawB) e).
  Proof. intros H. unfold stack_raise. cevent. intros; exists tt; auto. Qed.

  Lemma raiseLLVM_mono {X Y} (RR : rel X Y) e' e :
    vref e' e ->
    mono_cfg RR (raiseLLVM (E := CFGEtop) (B := DrawB) e')
                (raiseLLVM (E := CFGEtop) (B := DrawB) e).
  Proof.
    intros H. unfold raiseLLVM, trigger_cast'. apply mono_cfg_vis.
    - exact H.
    - intros [].
    - intros [].
  Qed.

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

  (** ** The checks that read memory

      [dereferenceable] reads the bytes it promises.  Poison of the
      source is undefined, a pointer of the source has the address of
      the target's, and on anything else the source fails. *)

  Lemma assert_dereferenceable_mono or_null n v' v msg :
    vref v' v ->
    mono_cfg unit_rel
      (assert_dereferenceable (E := CFGEtop) (B := DrawB) or_null n v' msg)
      (assert_dereferenceable (E := CFGEtop) (B := DrawB) or_null n v msg).
  Proof.
    intros H. unfold assert_dereferenceable.
    destruct v as [[] | |]; try cfin.
    apply vref_ptr_inv in H as (p' & -> & HP). cbv beta iota. rewrite (RP_addr HP).
    destruct (_ || _)%bool; [cret; exact I |].
    cbind; [apply load_mono, dvalue_refine_Base, base_refine_Pointer; exact HP
           | intros; cret; exact I].
  Qed.

  Lemma assert_attrs_dereferenceable_mono attrs v' v msg :
    vref v' v ->
    mono_cfg unit_rel
      (assert_attrs_dereferenceable (E := CFGEtop) (B := DrawB) attrs v' msg)
      (assert_attrs_dereferenceable (E := CFGEtop) (B := DrawB) attrs v msg).
  Proof.
    intros H. unfold assert_attrs_dereferenceable.
    destruct (find_option attr_dereferenceable attrs) as [[or_null n] |];
      [now apply assert_dereferenceable_mono | cret; exact I].
  Qed.

  (** ** The attributes of an argument and of a result *)

  Lemma apply_attrs_mono attrs msg t v' v :
    vat t v' v ->
    mono_cfg (vat t) (apply_attrs (E := CFGEtop) (B := DrawB) attrs msg t v')
                     (apply_attrs (E := CFGEtop) (B := DrawB) attrs msg t v).
  Proof.
    intros H. unfold apply_attrs.
    cbind; [clift (vat t); apply (apply_value_attrs_mono RP_addr); exact H | intros w' w HW].
    cubind; [apply assert_attrs_dereferenceable_mono; exact (vat_vref HW) | intros _ _ _].
    cret. exact HW.
  Qed.

  (* on one value the two sides are the same tree *)
  Lemma apply_attrs_same attrs msg t v :
    mono_cfg Logic.eq (apply_attrs (E := CFGEtop) (B := DrawB) attrs msg t v)
                      (apply_attrs (E := CFGEtop) (B := DrawB) attrs msg t v).
  Proof.
    unfold apply_attrs.
    cbind; [clift (@Logic.eq dvalue); apply eou_rel_refl | intros w' w ->].
    cubind; [apply assert_attrs_dereferenceable_mono, vref_refl | intros _ _ _].
    cret. reflexivity.
  Qed.

  (* an answer is tested: the two are related at the type and pass, or
     they are the same value *)
  Lemma assert_typed_ref_to dt v' v :
    ref_to dt v' v ->
    eou_rel (ref_to dt) (assert_typed (Some dt) v') (assert_typed (Some dt) v).
  Proof.
    intros [H | ->].
    - eapply eou_rel_mono; [| apply assert_typed_mono with (top := Some dt)].
      + intros x' x HX. left. exact HX.
      + destruct H as (R & T' & T). split; [exact R | intros _; exact T'].
    - eapply eou_rel_mono; [| apply eou_rel_refl]. intros x' x ->. now right.
  Qed.

  (** The result of a call.  The two answers are related at the type,
      and then so are the results; or they are the same value, and the
      two sides are the same tree. *)
  Lemma check_call_return_mono fattrs rattrs ranges loc dt args' args r' r :
    ret_to dt r' r ->
    mono_cfg (ret_to dt)
      (check_call_return (E := CFGEtop) (B := DrawB) fattrs rattrs ranges loc dt args' r')
      (check_call_return (E := CFGEtop) (B := DrawB) fattrs rattrs ranges loc dt args r).
  Proof.
    intros H. unfold check_call_return.
    destruct r' as [e' | w'], r as [e | w]; cbn in H; try contradiction.
    - cubind; [| intros _ _ _; cret; exact H].
      clift (fun _ _ : unit => True). unfold check_call_result.
      destruct (existsb fn_attr_is_nounwind fattrs); now constructor.
    - rename H into HW. cubind.
      { clift (fun _ _ : unit => True). unfold check_call_result.
        destruct (existsb fn_attr_is_noreturn fattrs); now constructor. }
      intros _ _ _.
      cbind; [clift (ref_to dt); apply assert_typed_ref_to; exact HW | clear w' w HW; intros w' w HW].
      eapply mono_cfg_bind with (SS := ref_to dt); [| intros x' x HX; cret; exact HX].
      destruct HW as [HW | ->].
      + eapply mono_cfg_weaken;
          [| apply apply_attrs_mono, (value_metadata_range_vat (RP := RP)); exact HW].
        intros x' x HX. now left.
      + eapply mono_cfg_weaken; [| apply apply_attrs_same].
        intros x' x ->. now right.
  Qed.

  (** ** The operand bundles of [llvm.assume]

      Where a check of the source passes, the questions it asked have
      the same answer on the target; where it does not, the source is
      undefined or fails. *)

  Definition bundle_check_mono (c : assume_bundle_check (E := CFGEtop) (B := DrawB)) : Prop :=
    forall loc vs' vs, Forall2 vref vs' vs -> mono_cfg unit_rel (c loc vs') (c loc vs).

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

  Ltac cviol := unfold assume_violated, assume_malformed; cbv beta iota zeta; cfin.

  Lemma assume_nonnull_mono : bundle_check_mono assume_nonnull.
  Proof.
    intros loc vs' vs F. unfold assume_nonnull.
    destruct F as [| p' p ? ? HP F]; [cviol |]. destruct F; [| cviol].
    destruct (dvalue_ptr_address p) as [a |] eqn:E; [| cviol].
    rewrite (ptr_address_mono HP E). destruct (a =? 0)%Z; [cviol | cret; exact I].
  Qed.

  Lemma assume_noundef_mono : bundle_check_mono assume_noundef.
  Proof.
    intros loc vs' vs F. unfold assume_noundef.
    destruct F as [| v' v ? ? HV F]; [cviol |]. destruct F; [| cviol].
    destruct (dvalue_well_defined v) eqn:W; [| cviol].
    rewrite (vref_wd HV W). cret. exact I.
  Qed.

  Lemma assume_align_mono : bundle_check_mono assume_align.
  Proof.
    intros loc vs' vs F. unfold assume_align.
    destruct F as [| p' p ? ? HP F]; [cviol |].
    destruct F as [| al' al off' off HA F]; [cviol |].
    destruct (dvalue_ptr_address p) as [a |] eqn:EP; [| cviol].
    destruct (bundle_uint al) as [n |] eqn:EA; [| cviol].
    rewrite (ptr_address_mono HP EP), (bundle_uint_mono HA EA).
    destruct F as [| o' o ? ? HO F]; cbv beta iota zeta.
    - match goal with |- context [if ?c then ret tt else _] => destruct c end;
        [cret; exact I | cviol].
    - destruct F; [| cviol].
      destruct (bundle_sint o) as [z |] eqn:EO; [| cviol].
      rewrite (bundle_sint_mono HO EO).
      match goal with |- context [if ?c then ret tt else _] => destruct c end;
        [cret; exact I | cviol].
  Qed.

  Lemma assume_dereferenceable_mono or_null :
    bundle_check_mono (assume_dereferenceable or_null).
  Proof.
    intros loc vs' vs F. unfold assume_dereferenceable.
    destruct F as [| p' p ? ? HP F]; [cviol |].
    destruct F as [| sz' sz ? ? HS F]; [cviol |]. destruct F; [| cviol].
    destruct (dvalue_ptr_address p) as [a |] eqn:EP; [| cviol].
    destruct (bundle_uint sz) as [n |] eqn:ES; [| cviol].
    rewrite (ptr_address_mono HP EP), (bundle_uint_mono HS ES).
    destruct (n =? 0)%Z; [cret; exact I | now apply assert_dereferenceable_mono].
  Qed.

  Lemma assume_bundle_checks_mono :
    Forall (fun tc => bundle_check_mono (snd tc))
      (assume_bundle_checks (E := CFGEtop) (B := DrawB)).
  Proof.
    unfold assume_bundle_checks.
    repeat (apply Forall_cons; [cbn [snd] |]); [.. | apply Forall_nil].
    - apply assume_nonnull_mono.
    - apply assume_noundef_mono.
    - apply assume_align_mono.
    - apply assume_dereferenceable_mono.
    - apply assume_dereferenceable_mono.
  Qed.

  Lemma bundle_check_of_mono f tag c :
    bundle_check (E := CFGEtop) (B := DrawB) f tag = Some c -> bundle_check_mono c.
  Proof.
    unfold bundle_check. destruct (is_llvm_assume f); [| discriminate].
    destruct (find _ _) as [[t c0] |] eqn:E; [| discriminate].
    cbn [option_map snd]. intros [= <-]. apply find_some in E as [IN _].
    exact (proj1 (Forall_forall _ _) assume_bundle_checks_mono _ IN).
  Qed.

  Lemma denote_operand_bundles_mono loc f obs :
    mono_cfg unit_rel (denote_operand_bundles loc f obs) (denote_operand_bundles loc f obs).
  Proof.
    unfold denote_operand_bundles.
    eapply mono_cfg_bind with (SS := Forall2 unit_rel); [| intros; cret; exact I].
    apply mono_cfg_map_monad. intros ob _.
    eapply mono_cfg_bind with (SS := Forall2 vref).
    - apply mono_cfg_map_monad. intros [[t e] | m] _.
      + eapply mono_cfg_weaken; [| apply (denote_exp'_mono (Some t))].
        intros x y HX. exact (vat_vref HX).
      + cret. apply vref_refl.
    - intros vs' vs HV.
      destruct (bundle_check (E := CFGEtop) (B := DrawB) f (ob_tag ob)) as [c |] eqn:E;
        [| cret; exact I].
      exact (bundle_check_of_mono _ _ E _ HV).
  Qed.

  (** ** Call arguments *)

  Lemma denote_call_args_mono args msg :
    mono_cfg targs (denote_call_args args msg) (denote_call_args args msg).
  Proof.
    unfold denote_call_args, DenotationRelations.targs.
    apply mono_cfg_map_monad. intros [[t op] attrs] _.
    cbind; [apply (denote_exp'_mono (Some t)) | intros v' v HV].
    cbind; [apply apply_attrs_mono; exact HV | intros w' w HW].
    cret. split; [reflexivity | exact HW].
  Qed.

  (** ** Instructions: the tactics *)

  Ltac cop :=
    first [ apply lwrite_mono; first [assumption | eapply vat_ref_to; eassumption]
          | apply load_mono; assumption
          | apply alloca_mono
          | apply stack_get_exc_mono ].
  Ltac cstep := cbind; [solve [cop] | intros ? ? ?].
  Ltac cgo := repeat first [cfin | solve [cop] | cstep].


  (** ** The instructions that use an answer of the memory *)

  Lemma assert_load_dereferenceable_mono md v' v msg :
    vref v' v ->
    mono_cfg unit_rel
      (assert_load_dereferenceable (E := CFGEtop) (B := DrawB) md v' msg)
      (assert_load_dereferenceable (E := CFGEtop) (B := DrawB) md v msg).
  Proof.
    intros H. unfold assert_load_dereferenceable.
    destruct (load_metadata_dereferenceable md) as [[or_null n] |];
      [now apply assert_dereferenceable_mono | cret; exact I].
  Qed.

  (* The metadata of a load rewrite what the memory answers.  The two
     answers are related at the type, and then so are the results; or
     they are the same value, and so are the results. *)
  Lemma load_metadata_mono attrs ranges msg dt v' v :
    ref_to dt v' v ->
    eou_rel (ref_to dt)
      (apply_value_attrs attrs msg dt (value_metadata_range ranges dt v'))
      (apply_value_attrs attrs msg dt (value_metadata_range ranges dt v)).
  Proof.
    intros [H | ->].
    - eapply eou_rel_mono;
        [| apply (apply_value_attrs_mono RP_addr), (value_metadata_range_vat (RP := RP)); exact H].
      intros x' x HX. now left.
    - eapply eou_rel_mono; [| apply eou_rel_refl]. intros x' x ->. now right.
  Qed.

  Lemma denote_load_mono x dt p anns md va' va :
    mono_cfg unit_rel (denote_instr (x, INSTR_Load dt p anns, md) va')
                      (denote_instr (x, INSTR_Load dt p anns, md) va).
  Proof.
    destruct p as [du ptr], x;
      cbn -[apply_value_attrs value_metadata_range assert_load_dereferenceable
            assert_access_alignment assert_typed]; try cfin.
    cbind; [apply (denote_exp'_mono (Some du)) | intros a' a HA].
    cbn in HA. destruct HA as (HA & _ & _).
    destruct (dvalue_is_poison a) eqn:NP; [cfin |]. rewrite (not_poison_tgt HA NP).
    cubind; [clift (fun _ _ : unit => True); apply assert_access_alignment_mono; assumption
            | intros _ _ _].
    cbind; [apply load_mono; exact HA | intros v0' v0 HV0].
    cbind; [clift (ref_to dt); apply assert_typed_ref_to; exact HV0 | intros v' v HV].
    cbind; [clift (ref_to dt); apply load_metadata_mono; exact HV | intros w' w HW].
    cubind; [apply assert_load_dereferenceable_mono; exact (ref_to_vref RP_refl HW)
            | intros _ _ _].
    apply lwrite_mono; exact HW.
  Qed.

  (* an operation on values of a type, with a result of a type *)
  Lemma cop_mono rt (c' c : EOU dvalue) :
    eou_rel vref c' c ->
    rets (fun r => dvalue_has_dtyp r rt) c' -> rets (fun r => dvalue_has_dtyp r rt) c ->
    mono_cfg (vat rt) (EOU_to_ctree c') (EOU_to_ctree c).
  Proof. intros H T' T. clift (vat rt). exact (eou_rel_rets H T' T). Qed.

  Lemma vat_has' t v' v : vat t v' v -> dvalue_has_dtyp v' t.
  Proof. now intros (_ & H & _). Qed.
  Lemma vat_has t v' v : vat t v' v -> dvalue_has_dtyp v t.
  Proof. now intros (_ & _ & H). Qed.

  (* what the memory answers, tested before an operation sees it *)
  Lemma loaded_typed_mono t v' v :
    ref_to t v' v ->
    mono_cfg (vat t) (EOU_to_ctree (assert_typed (Some t) v'))
                     (EOU_to_ctree (assert_typed (Some t) v)).
  Proof.
    intros H. clift (vat t).
    apply (@assert_typed_mono _ RP (Some t)), (ref_to_test RP_refl). exact H.
  Qed.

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

  Lemma denote_cmpxchg_mono id cpx :
    mono_cfg unit_rel (denote_cmpxchg id cpx) (denote_cmpxchg id cpx).
  Proof.
    unfold denote_cmpxchg.
    destruct (c_ptr cpx) as [ptr_ty ptr_val], (c_cmp cpx) as [cmp_ty cmp_val],
             (c_new cpx) as [new_ty new_val].
    destruct (dtyp_eq_dec cmp_ty new_ty); [| cfin].
    cbind; [apply (denote_exp'_mono (Some ptr_ty)) | intros a' a HA].
    cbind; [apply (denote_exp'_mono (Some cmp_ty)) | intros c' c HC].
    cbind; [apply (denote_exp'_mono (Some cmp_ty)) | intros n' n HN].
    cbn in HA, HC, HN. destruct HA as (HA & _ & _).
    destruct (dvalue_is_poison a) eqn:NP; [cfin |]. rewrite (not_poison_tgt HA NP).
    cubind; [clift (fun _ _ : unit => True); apply assert_aligned_to_mono; assumption
            | intros _ _ _].
    cbind; [apply load_mono; exact HA | intros l0' l0 HL0].
    cbind; [apply loaded_typed_mono; exact HL0 | intros l' l HL].
    eapply mono_cfg_bind with (SS := vat (cmp_dtyp cmp_ty)).
    { apply cop_mono;
        [apply eval_icmp_mono; [exact RP_addr | assumption | assumption]
        | apply eval_icmp_typed; eapply vat_has'; eassumption
        | apply eval_icmp_typed; eapply vat_has; eassumption]. }
    intros d' d (HD & _ & _).
    destruct d as [[] | |]; try cfin.
    match type of HD with context [DVALUE_I ?sz _] => destruct sz end; try cfin.
    apply dvalue_refine_rigid in HD; [| reflexivity]. subst d'.
    match goal with |- context [if ?b then _ else _] => destruct b end.
    - cubind; [apply store_mono; assumption | intros _ _ _].
      apply lwrite_mono. left. now apply cmpxchg_result_vat.
    - apply lwrite_mono. left. now apply cmpxchg_result_vat.
  Qed.

  (** *** [atomicrmw] *)

  Lemma denote_atomic_rmw_operation_mono op dt l' l v' v :
    vat dt l' l -> vat dt v' v ->
    mono_cfg (vat dt) (denote_atomic_rmw_operation op dt l' v')
                      (denote_atomic_rmw_operation op dt l v).
  Proof.
    intros HL HV.
    pose proof (vat_has' HL) as TL'. pose proof (vat_has HL) as TL.
    pose proof (vat_has' HV) as TV'. pose proof (vat_has HV) as TV.
    destruct op; cbn [denote_atomic_rmw_operation]; try cfin;
      try (apply cop_mono;
           [first [now apply eval_iop_mono | now apply eval_fop_mono]
           | first [now apply eval_iop_typed | now apply eval_fop_typed]
           | first [now apply eval_iop_typed | now apply eval_fop_typed]]).
    (* nand is left: the operand is a number, so the target's is the same *)
    - destruct v as [[] | |]; try cfin.
      pose proof (dvalue_refine_rigid (proj1 HV) eq_refl) as ->.
      match goal with |- context [eval_iop (Sub false false) dt ?m _] => set (ones := m) end.
      assert (TO : dvalue_has_dtyp ones dt).
      { inversion TV as [dv tb HB HC | | |]; subst. now constructor. }
      apply cop_mono.
      + eapply eou_rel_bind.
        * exact (eou_rel_rets (eval_iop_mono And HL HV)
                   (eval_iop_typed And TL' TV') (eval_iop_typed And TL TV)).
        * intros y' y HY. apply eval_iop_mono; [| exact HY].
          repeat split; [apply vref_refl | exact TO | exact TO].
      + eapply rets_bind_strong; [exact (eval_iop_typed And TL' TV') |].
        intros y HY. now apply eval_iop_typed.
      + eapply rets_bind_strong; [exact (eval_iop_typed And TL TV) |].
        intros y HY. now apply eval_iop_typed.
  Qed.

  Lemma denote_atomicrmw_mono id armw :
    mono_cfg unit_rel (denote_atomicrmw id armw) (denote_atomicrmw id armw).
  Proof.
    unfold denote_atomicrmw.
    destruct (a_ptr armw) as [ptr_ty ptr_val], (a_val armw) as [a_ty a_exp].
    cbind; [apply (denote_exp'_mono (Some ptr_ty)) | intros a' a HA].
    cbind; [apply (denote_exp'_mono (Some a_ty)) | intros v' v HV].
    cbn in HA, HV. destruct HA as (HA & _ & _).
    destruct (dvalue_is_poison a) eqn:NP; [cfin |]. rewrite (not_poison_tgt HA NP).
    cubind; [clift (fun _ _ : unit => True); apply assert_aligned_to_mono; assumption
            | intros _ _ _].
    cbind; [apply load_mono; exact HA | intros l0' l0 HL0].
    cbind; [apply loaded_typed_mono; exact HL0 | intros l' l HL].
    cbind; [apply denote_atomic_rmw_operation_mono; assumption | intros s' s HS].
    cubind; [apply store_mono; assumption | intros _ _ _].
    cubind; [apply lwrite_mono; left; exact HL | intros _ _ _].
    cret. exact I.
  Qed.

  (** *** [va_arg] *)

  Lemma denote_va_arg_mono x t e argty md va' va :
    mono_cfg unit_rel (denote_instr (x, INSTR_VAArg (t, e) argty, md) va')
                      (denote_instr (x, INSTR_VAArg (t, e) argty, md) va).
  Proof.
    assert (G : forall p' p a' a,
               vat (DTYPE_Base DTYPE_Pointer) p' p -> ref_to (DTYPE_Base DTYPE_Pointer) a' a ->
               forall K' K : dvalue -> CFGtop unit,
                 (forall r' r, ref_to argty r' r -> mono_cfg unit_rel (K' r') (K r)) ->
                 mono_cfg unit_rel
                   (args <- EOU_to_ctree (assert_typed (Some (DTYPE_Base DTYPE_Pointer)) a');;
                    retv <- load argty args;;
                    ix <- EOU_to_ctree (from_Z 1);;
                    args' <- EOU_to_ctree
                              (eval_gep gep_no_flags argty (DTYPE_Base DTYPE_Pointer) args
                                 [DTYPE_Base DTYPE_Iptr] [DVALUE_Base (DVALUE_Iptr ix)]);;
                    store (DTYPE_Base DTYPE_Pointer) p' args';; K' retv)
                   (args <- EOU_to_ctree (assert_typed (Some (DTYPE_Base DTYPE_Pointer)) a);;
                    retv <- load argty args;;
                    ix <- EOU_to_ctree (from_Z 1);;
                    args' <- EOU_to_ctree
                              (eval_gep gep_no_flags argty (DTYPE_Base DTYPE_Pointer) args
                                 [DTYPE_Base DTYPE_Iptr] [DVALUE_Base (DVALUE_Iptr ix)]);;
                    store (DTYPE_Base DTYPE_Pointer) p args';; K retv)).
    { intros p' p a0' a0 HP HA0 K' K HK.
      cbind; [apply loaded_typed_mono; exact HA0 | intros a' a HA].
      cbind; [apply load_mono; exact (vat_vref HA) | intros r' r HR].
      cbind; [clift (@Logic.eq iptr); apply eou_rel_refl | intros ix' ix ->].
      assert (TI : Forall2 dvalue_has_dtyp [DVALUE_Base (DVALUE_Iptr ix)] [DTYPE_Base DTYPE_Iptr])
        by (repeat constructor).
      eapply mono_cfg_bind with (SS := vat (DTYPE_Base DTYPE_Pointer)).
      { apply cop_mono; [| apply eval_gep_typed | apply eval_gep_typed].
        apply (@eval_gep_mono _ RP RP_addr RP_int_to_ptr); [exact HA | | exact TI | exact TI].
        repeat constructor. }
      intros g' g HG.
      cubind; [apply store_mono; [exact (vat_vref HP) | exact HG] | intros _ _ _].
      apply HK. exact HR. }
    destruct x; cbn -[assert_typed eval_gep from_Z];
      (cbind; [apply (denote_exp'_mono (Some (DTYPE_Base DTYPE_Pointer))) | intros p' p HP];
       cbn in HP;
       cbind; [apply load_mono; exact (vat_vref HP) | intros a0' a0 HA0];
       apply (G p' p a0' a0 HP HA0); intros r' r HR).
    - apply lwrite_mono. exact HR.
    - cret. exact I.
  Qed.

  (** ** Every instruction *)

  Lemma denote_instr_mono x i md va' va :
    optp va' va ->
    mono_cfg unit_rel (denote_instr (x, i, md) va') (denote_instr (x, i, md) va).
  Proof.
    intros HVA.
    destruct i;
      try match goal with
        | |- context [INSTR_Load] => apply denote_load_mono
        | |- context [INSTR_AtomicCmpXchg] =>
            destruct x; cbn; first [apply denote_cmpxchg_mono | cfin]
        | |- context [INSTR_AtomicRMW] =>
            destruct x; cbn; first [apply denote_atomicrmw_mono | cfin]
        | |- context [INSTR_VAArg ?v _] => destruct v; apply denote_va_arg_mono
        end.
    - destruct x; cbn; cgo.
    - (* an operation *)
      destruct x; cbn; try cfin. destruct (op_dtyp op) as [dt |] eqn:E; [| cfin].
      cbind; [apply (denote_exp'_mono None) | intros v' v HV].
      cbn [exp_dtyp] in HV. rewrite E in HV. cgo.
    - (* a call *)
      destruct fn as [dt f].
      destruct x; cbn -[denote_operand_bundles check_call_return denote_call_args];
        (cbind; [apply denote_call_args_mono | intros vs' vs HVS];
         cubind; [apply denote_operand_bundles_mono | intros _ _ _];
         eapply mono_cfg_bind with (SS := ret_to dt);
         [destruct (IntrinsicsDefinitions.intrinsic_exp f);
          [destruct (IntrinsicsDefinitions.marker_of_poison _ _ _);
           [cret; cbn; now right | apply intrinsic_mono; assumption]
          | cbind; [apply (denote_exp'_mono None) | intros fv' fv HF];
            apply call_mono; [eapply res_at_vref; exact HF | assumption]]
         | intros r' r HR];
         cbind; [apply check_call_return_mono; exact HR | intros q' q HQ];
         eapply mono_cfg_bind with (SS := ref_to dt);
         [destruct q', q; cbn in HQ; try contradiction;
          [apply raiseLLVM_mono; exact HQ | cret; exact HQ]
         | intros w' w HW; cgo]).
    - (* alloca *)
      destruct x; cbn; try cfin.
      cubind; [| intros _ _ _; cret; exact I].
      destruct (find_option ann_num_elements anns) as [[t1 num_exp] |]; [| cgo].
      cbind; [apply (denote_exp'_mono (Some t1)) | intros n' n HN]. cbn in HN.
      destruct (dvalue_is_poison n) eqn:NP; [cfin |].
      destruct HN as (HN & _ & _). rewrite (not_poison_tgt HN NP).
      pose proof (dvalue_refine_not_poison HN NP) as INV.
      eapply mono_cfg_bind with (SS := fun b' b => base_refine RP b' b /\ b <> DVALUE_Poison).
      { clift (fun b' b => base_refine RP b' b /\ b <> DVALUE_Poison).
        destruct n as [b | |]; cbn; [| apply ER_err | apply ER_err].
        destruct INV as (b' & -> & HB). cbn. constructor. split; [exact HB |].
        intros ->. discriminate NP. }
      intros b' b [HB NB].
      replace (dvalue_base_int_unsigned b') with (dvalue_base_int_unsigned b)
        by (inversion HB; subst; try reflexivity; congruence).
      cgo.
    - (* store *)
      destruct val as [dt val], ptr as [du ptr], x; cbn; try cfin.
      cbind; [apply (denote_exp'_mono (Some dt)) | intros v' v HV].
      cbind; [apply (denote_exp'_mono (Some du)) | intros a' a HA].
      cbn in HV, HA. destruct HA as (HA & _ & _).
      destruct (dvalue_is_poison a) eqn:NP.
      { apply dvalue_is_poison_true in NP. subst a. rewrite poison_access_alignment.
        cbn [EOU_to_ctree]. eapply mono_cfg_src_ret. apply mono_cfg_ub_bind. }
      cubind; [clift (fun _ _ : unit => True); apply assert_access_alignment_mono; assumption
              | intros _ _ _].
      cubind; [| intros _ _ _; cret; exact I].
      pose proof (not_poison_tgt HA NP) as NP'.
      replace (match a' with DVALUE_Base DVALUE_Poison => _ | _ => store dt a' v' end)
        with (store (E := CFGEtop) (B := DrawB) dt a' v')
        by (destruct a' as [[] | |]; try reflexivity; discriminate NP').
      replace (match a with DVALUE_Base DVALUE_Poison => _ | _ => store dt a v end)
        with (store (E := CFGEtop) (B := DrawB) dt a v)
        by (destruct a as [[] | |]; try reflexivity; discriminate NP).
      apply store_mono; assumption.
    - (* fence *)
      destruct x; cbn; cgo.
    - (* landingpad *)
      destruct x; cbn; try cfin.
      cbind; [apply stack_get_exc_mono | intros oe' oe HO].
      destruct oe', oe; cbn in HO; try contradiction;
        [apply lwrite_opaque_mono; exact HO | cfin].
  Qed.

  (** ** Terminators

      What a block returns: the block to jump to, or the returned
      value, with the type of the [ret] and related at it. *)
  Definition tv_rel : rel (dtyp * dvalue) (dtyp * dvalue) :=
    fun p q => fst p = fst q /\ ref_to (fst p) (snd p) (snd q).

  Definition blk_rel : rel (block_id + dtyp * dvalue) (block_id + dtyp * dvalue) :=
    sum_rel Logic.eq tv_rel.

  Ltac cblk := cret; cbn; first [reflexivity | assumption].

  Lemma select_switch_mono s' s d sw :
    vref s' s -> dvalue_is_poison s = false ->
    eou_rel Logic.eq (select_switch s' d sw) (select_switch s d sw).
  Proof.
    intros H NP. destruct sw as [| [v id] sw]; [apply eou_rel_refl |].
    destruct s as [[] | |]; try discriminate NP; try (cbn; apply ER_err).
    apply dvalue_refine_rigid in H; [| reflexivity]. subst. apply eou_rel_refl.
  Qed.

  (* The address of a listed block is read at [gref]; where the
     source's is a pointer the target's has its address. *)
  Lemma denote_indirectbr_mono iid t addr brs fn md :
    mono_cfg blk_rel (denote_terminator (iid, TERM_IndirectBr (t, addr) brs fn, md))
                     (denote_terminator (iid, TERM_IndirectBr (t, addr) brs fn, md)).
  Proof.
    cbn.
    cbind; [apply (denote_exp'_mono (Some t)) | intros a' a HA]. cbn in HA.
    destruct HA as (HA & _ & _).
    destruct (dvalue_is_poison a) eqn:NP; [cfin |]. rewrite (not_poison_tgt HA NP).
    destruct fn as [f |]; [| cfin].
    eapply mono_cfg_bind with (SS := @Logic.eq (list Z)).
    { eapply mono_cfg_weaken; [| apply mono_cfg_map_monad with (RR := @Logic.eq Z)].
      - intros zs' zs F. induction F; [reflexivity | now subst].
      - intros b _. cbind; [apply gread_mono | intros ba' ba HB].
        destruct (dvalue_ptr_address ba) as [z |] eqn:E; [| cfin].
        rewrite (ptr_address_mono (ref_to_vref RP_refl HB) E). cret. reflexivity. }
    intros ? zs ->.
    destruct (dvalue_ptr_address a) as [z |] eqn:E; [| cfin].
    rewrite (ptr_address_mono HA E).
    destruct (indirectbr_target z (combine brs zs)); [cblk | cfin].
  Qed.

  Lemma denote_terminator_mono iid t md :
    mono_cfg blk_rel (denote_terminator (iid, t, md)) (denote_terminator (iid, t, md)).
  Proof.
    destruct t;
      try match goal with
        | |- context [TERM_IndirectBr ?v _ _] => destruct v; apply denote_indirectbr_mono
        end.
    - (* ret *)
      destruct v as [dt e]; cbn.
      cbind; [apply (denote_exp'_mono (Some dt)) | intros v' v HV]. cbn in HV.
      cret. cbn. split; [reflexivity | left; exact HV].
    - cbn. cret. cbn. split; [reflexivity | apply ref_to_refl].
    - (* br *)
      destruct v as [dt e]; cbn.
      cbind; [apply (denote_exp'_mono (Some dt)) | intros c' c HC]. cbn in HC.
      destruct HC as (HC & _ & _).
      destruct c as [[] | |]; try cfin.
      match type of HC with context [DVALUE_I ?sz _] => destruct sz end; try cfin.
      apply dvalue_refine_rigid in HC; [| reflexivity]. subst.
      match goal with |- context [if ?b then _ else _] => destruct b end; cblk.
    - cbn. cblk.
    - (* switch *)
      destruct v as [dt e]; cbn.
      cbind; [apply (denote_exp'_mono (Some dt)) | intros s' s HS]. cbn in HS.
      destruct HS as (HS & _ & _).
      destruct (dvalue_is_poison s) eqn:NP; [cfin |]. rewrite (not_poison_tgt HS NP).
      eapply mono_cfg_bind with (SS := @Logic.eq block_id).
      { clift (@Logic.eq block_id).
        eapply eou_rel_bind; [apply eou_rel_refl |].
        intros sw ? <-. now apply select_switch_mono. }
      intros ? ? ->. cblk.
    - (* resume *)
      destruct v as [dt e]; cbn.
      cbind; [apply (denote_exp'_mono None) | intros x' x HX].
      apply raiseLLVM_mono. eapply res_at_vref; exact HX.
    - (* invoke *)
      destruct fnptrval as [dt f];
        cbn -[denote_operand_bundles check_call_return denote_call_args].
      cbind; [apply denote_call_args_mono | intros vs' vs HVS].
      cubind; [apply denote_operand_bundles_mono | intros _ _ _].
      cbind; [apply (denote_exp'_mono None) | intros fv' fv HF].
      cbind; [apply call_mono; [eapply res_at_vref; exact HF | exact HVS] | intros r' r HR].
      cbind; [apply check_call_return_mono; exact HR | intros q' q HQ].
      destruct q', q; cbn in HQ; try contradiction.
      + cubind; [apply stack_raise_mono; exact HQ | intros _ _ _; cblk].
      + cubind; [destruct iid; first [apply lwrite_mono; exact HQ | cret; exact I]
                | intros _ _ _; cblk].
    - (* unreachable *)
      cbn. cfin.
  Qed.

  (** ** Phi nodes *)

  Lemma denote_phi_mono from phi :
    mono_cfg (fun p q => fst p = fst q /\ fst (snd p) = fst (snd q)
                         /\ vat (fst (snd p)) (snd (snd p)) (snd (snd q)))
      (denote_phi from phi) (denote_phi from phi).
  Proof.
    destruct phi as [[id []] md]; cbn.
    destruct (assoc from args); [| cfin].
    cbind; [apply (denote_exp'_mono (Some t)) | intros v' v HV].
    cret. cbn. split; [reflexivity | split; [reflexivity | exact HV]].
  Qed.

  Lemma denote_phis_mono from phis :
    mono_cfg unit_rel (denote_phis from phis) (denote_phis from phis).
  Proof.
    unfold denote_phis.
    cbind; [apply mono_cfg_map_monad; intros; apply denote_phi_mono | intros dvs' dvs HD].
    eapply mono_cfg_bind with (SS := Forall2 unit_rel); [| intros; cret; exact I].
    induction HD as [| [id' [t' v']] [id [t v]] l' l (E & ET & HV) _ IH]; cbn.
    - cret. constructor.
    - cbn in E, ET, HV. subst.
      cubind; [apply lwrite_mono; eapply vat_ref_to; exact HV | intros u' u _].
      cbind; [exact IH | intros xs ys HX].
      cret. constructor; [exact I | exact HX].
  Qed.

  (** ** Code, blocks, and the body of a function *)

  Section Body.
    Variables va' va : option ptr.
    Hypothesis HVA : optp va' va.

    Lemma denote_code_mono (c : code dtyp) :
      mono_cfg unit_rel (denote_code c va') (denote_code c va).
    Proof.
      unfold denote_code. induction c as [| i c IH]; cbn.
      - cret. exact I.
      - cbind; [destruct i as [[x i] md]; apply denote_instr_mono, HVA |]. intros _ _ _. exact IH.
    Qed.

    Lemma denote_block_mono (b : block dtyp) from :
      mono_cfg blk_rel (denote_block b from va') (denote_block b from va).
    Proof.
      unfold denote_block.
      cbind; [apply denote_phis_mono |]. intros _ _ _.
      cbind; [apply denote_code_mono |]. intros _ _ _.
      destruct (blk_term b) as [[iid t] md]. apply denote_terminator_mono.
    Qed.

    Definition ocfg_rel :
      rel (block_id * block_id + dtyp * dvalue) (block_id * block_id + dtyp * dvalue) :=
      sum_rel Logic.eq tv_rel.

    Lemma denote_ocfg_map_mono bmap x :
      mono_cfg ocfg_rel (denote_ocfg_map bmap va' x) (denote_ocfg_map bmap va x).
    Proof.
      unfold mono_cfg, DenotationRelations.mono_cfg, denote_ocfg_map.
      eapply wsim_iterS with (Ra := Logic.eq) (Rb := ocfg_rel);
        [auto | | reflexivity].
      intros [from src] ? <-.
      destruct (RM.find src bmap) as [b |].
      - eapply wsim_bind with (SS := blk_rel); [| apply denote_block_mono].
        intros [bid | dv] [bid' | dv'] HR; cbn in HR; try contradiction.
        + subst. apply wsim_ret. cbn. reflexivity.
        + apply wsim_ret. cbn. exact HR.
      - apply wsim_ret. cbn. reflexivity.
    Qed.

    Lemma denote_cfg_map_mono bmap (f : cfg dtyp) :
      mono_cfg tv_rel (denote_cfg_map bmap f va') (denote_cfg_map bmap f va).
    Proof.
      unfold denote_cfg_map.
      cbind; [apply denote_ocfg_map_mono |].
      intros [bid | dv] [bid' | dv'] HR; cbn in HR; try contradiction.
      - apply mono_cfg_fail.
      - cret. exact HR.
    Qed.
  End Body.

  (** ** The call frame *)

  Ltac cask H :=
    unfold CTree.trigger; apply mono_cfg_event;
    [H | intros; exists tt; cbn; auto | intros; exact I].

  Lemma pop_call_frame_mono :
    mono_cfg unit_rel (pop_call_frame (E := CFGEtop) (B := DrawB))
                      (pop_call_frame (E := CFGEtop) (B := DrawB)).
  Proof.
    unfold pop_call_frame, stack_pop, mem_pop.
    cubind; [cask ltac:(exact I) | intros _ _ _]. cask ltac:(exact I).
  Qed.

  (* the parameters bound to their arguments: what [StackPush] asks *)
  Definition bs_rel : rel (list (local_id * (dtyp * dvalue))) (list (local_id * (dtyp * dvalue))) :=
    Forall2 (fun a b => fst a = fst b /\ fst (snd a) = fst (snd b)
                        /\ ref_to (fst (snd a)) (snd (snd a)) (snd (snd b))).

  Lemma combine_mono (xs : list local_id) :
    forall args' args,
      targs args' args ->
      eou_rel (fun p q => bs_rel (fst p) (fst q) /\ targs (snd p) (snd q))
        (combine_lists_varargs xs args') (combine_lists_varargs xs args).
  Proof.
    unfold DenotationRelations.targs.
    induction xs as [| x xs IH]; intros args' args HA.
    - destruct HA as [| a b l l' Hab HL]; cbn; constructor; cbn.
      + split; constructor.
      + split; [constructor | now constructor].
    - destruct HA as [| a b l l' Hab HL]; cbn; [constructor |].
      destruct (IH _ _ HL) as [[bs' vs'] [bs vs] [HB HV] | | |]; cbn; constructor.
      cbn in *. split; [| exact HV]. constructor; [| exact HB].
      destruct Hab as [HT HV']. cbn. repeat split; auto. left. exact HV'.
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

  (* The frame is pushed, and the address of the variadic arguments is
     what an allocation answers: the two are related, and need not be
     the same. *)
  Lemma push_call_frame_mono df args' args :
    targs args' args ->
    mono_cfg RP (push_call_frame df args') (push_call_frame df args).
  Proof.
    intros HA. unfold push_call_frame.
    cbind; [clift (fun p q : list (local_id * (dtyp * dvalue)) * list (dtyp * dvalue) =>
                     bs_rel (fst p) (fst q) /\ targs (snd p) (snd q));
            apply combine_mono; exact HA |].
    intros [bs' vs'] [bs vs] [HB HV]; cbn in HB, HV. cbv beta iota zeta.
    rewrite (targs_fst HV). unfold mem_push, stack_push.
    cubind; [cask ltac:(exact I) | intros _ _ _].
    cubind; [cask ltac:(exact HB) | intros _ _ _].
    cbind; [apply alloca_mono | intros va' va HVA].
    cubind; [apply store_mono; [exact (ref_to_vref RP_refl HVA) | apply targs_struct; exact HV]
            | intros _ _ _].
    destruct va as [[] | |]; try cfin.
    destruct HVA as [HVA | ->]; [| cret; apply RP_refl].
    apply vat_vref, vref_ptr_inv in HVA as (p' & -> & HP). cret. exact HP.
  Qed.

  (** ** Functions *)

  Lemma apply_args_attrs_mono msg :
    forall args' args, targs args' args ->
    forall attrss,
      mono_cfg targs (apply_args_attrs (E := CFGEtop) (B := DrawB) attrss msg args')
                     (apply_args_attrs (E := CFGEtop) (B := DrawB) attrss msg args).
  Proof.
    unfold DenotationRelations.targs.
    induction 1 as [| [t' v'] [t v] l' l [ET HV] _ IH]; intros attrss; cbn [apply_args_attrs].
    - cret. constructor.
    - cbn in ET, HV. subst t'.
      destruct attrss as [| a r]; cbv beta iota zeta;
        (cbind; [apply apply_attrs_mono; exact HV | intros w' w HW];
         cbind; [apply IH | intros ws' ws HWS];
         cret; constructor; [split; [reflexivity | exact HW] | exact HWS]).
  Qed.

  (* an unwind that is caught *)
  Ltac split_top e :=
    destruct e as [e | [e | [e | [[e | e] | [e | [e | [e | [e | e]]]]]]]].
  Ltac split_cfg e :=
    destruct e as [e | e]; [| split_top e].

  Lemma mono_cfg_run_exc {X Y} (RR : rel X Y) (t : CFGtop X) (s : CFGtop Y) :
    mono_cfg RR t s -> mono_cfg (sum_rel vref RR) (run_exc t) (run_exc s).
  Proof.
    unfold mono_cfg, DenotationRelations.mono_cfg. intros SIM.
    change (run_exc t) with (catch_ev (fun X => @exc_of_event Pa X) t).
    change (run_exc s) with (catch_ev (fun X => @exc_of_event Pa X) s).
    apply (@wsim_catch_ev _ _ _ _ _ _ _ _ (L_cfg RR) (sum_rel vref RR)); auto.
    - intros Z Z' e f HA.
      split_cfg e; split_cfg f; cbn in HA; try contradiction; cbn; auto.
      destruct e, f. exact HA.
    - intros Z e O. split_cfg e; cbn in O; try contradiction; reflexivity.
    - intros Z e U. split_cfg e; cbn in U; try contradiction; reflexivity.
  Qed.

  (* a function, on arguments that refine *)
  Definition fd_mono (f : function_denotation) : Prop :=
    forall cc dt args' args,
      targs args' args -> mono_cfg (ret_to dt) (f cc dt args') (f cc dt args).

  (** The body runs at the two addresses of the variadic arguments,
      which are related. *)
  Theorem denote_function_mono df : fd_mono (denote_function df).
  Proof.
    unfold denote_function.
    destruct (dc_param_attrs (df_prototype df)) as [ret_attrs args_attrs].
    intros cc dt args' args HA.
    cubind; [clift (fun _ _ : unit => True);
             eapply eou_rel_mono; [| apply eou_rel_refl]; auto | intros _ _ _].
    cbind; [apply apply_args_attrs_mono; exact HA | intros a' a HA'].
    cbind; [apply push_call_frame_mono; exact HA' | intros va' va HV].
    cbind; [apply mono_cfg_run_exc, denote_cfg_map_mono; exact HV
           | intros rv' rv HR].
    cubind; [apply pop_call_frame_mono | intros _ _ _].
    eapply mono_cfg_bind with (SS := ret_to dt).
    { destruct rv' as [e' | [t' v']], rv as [e | [t v]]; cbn in HR; try contradiction.
      - cret. exact HR.
      - destruct HR as [E HV']. cbn in E, HV'. subst t'.
        destruct (dtyp_eqb t dt) eqn:EQ; [| cfin].
        apply dtyp_eqb_eq in EQ. subst t. cret. exact HV'. }
    intros q' q HQ. apply check_call_return_mono; exact HQ.
  Qed.

  (** ** The knot of the calls *)

  Lemma check_callee_mono fv' fv :
    vref fv' fv -> eou_rel unit_rel (check_callee fv') (check_callee fv).
  Proof.
    intros H. unfold check_callee. destruct fv as [[] | |]; try (now constructor).
    apply vref_ptr_inv in H as (p' & -> & HP). cbv beta iota. rewrite (RP_addr HP).
    destruct (_ =? _)%Z; now constructor.
  Qed.

  Lemma callee_mono a' a :
    vref a' a ->
    mono_cfg (@Logic.eq Z) (callee (E := CFGEtop) (B := DrawB) a')
                           (callee (E := CFGEtop) (B := DrawB) a).
  Proof. intros H. unfold callee. cevent. intros k; exists k; reflexivity. Qed.

  (* a table of functions, each monotone *)
  Definition table_mono (fd : fn_table function_denotation) : Prop :=
    forall z f, fn_table_find z fd = Some f -> fd_mono f.

  Lemma mono_call_body fd A B (d' : CallE A) (d : CallE B) :
    table_mono fd ->
    ask_Call RP d' d ->
    mono_cfg (ans_Call RP d' d) (call_body fd d') (call_body fd d).
  Proof.
    intros HT HA. destruct d' as [dt' cc' fv' args'], d as [dt cc fv args].
    destruct HA as (-> & -> & HV & HAs). unfold call_body. cbn.
    cubind; [clift unit_rel; apply check_callee_mono; exact HV | intros _ _ _].
    cbind; [apply callee_mono; exact HV | intros k ? <-].
    destruct (fn_table_find k fd) as [f |] eqn:E.
    - apply (HT _ _ E). exact HAs.
    - unfold CTree.map, external_call.
      eapply mono_cfg_bind with (SS := @Logic.eq (unit * dvalue)).
      + unfold CTree.trigger. apply mono_cfg_event; cbn;
          [unfold Ro_top; auto | intros x; exists x; reflexivity | auto].
      + intros x ? <-. cret. cbn. apply ref_to_refl.
  Qed.

  (** A table of monotone functions gives a monotone program, once the
      calls are resolved. *)
  Theorem denote_mcfg_mono fd dt fv' fv args' args :
    table_mono fd -> vref fv' fv -> targs args' args ->
    mono_top (ret_to dt) (denote_mcfg fd dt fv' args') (denote_mcfg fd dt fv args).
  Proof.
    intros HT HV HA.
    change (denote_mcfg fd dt fv' args')
      with (interp_mrecS (call_body fd) (call_body fd (Call dt CC_Ccc fv' args'))).
    change (denote_mcfg fd dt fv args)
      with (interp_mrecS (call_body fd) (call_body fd (Call dt CC_Ccc fv args))).
    apply (wsim_interp_mrecS_sum (ask_Call RP) (ans_Call RP) (ask_top RP) (ans_top RP)
             (@oom_top Pa) (@ub_top Pa) (call_body fd) (call_body fd)).
    - intros A B d' d HD. now apply mono_call_body.
    - apply (@mono_call_body fd _ _ (Call dt CC_Ccc fv' args') (Call dt CC_Ccc fv args) HT).
      cbn. auto.
  Qed.

End Instr.
