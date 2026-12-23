(** * Infinite to finite: instructions, terminators, phi nodes

    The leaves of the denotation above expressions, at the signature
    with calls.  The checks that read memory, the attributes, operand
    bundles, call arguments; then the instructions, the terminators and
    the phi nodes. *)

From Stdlib Require Import Program.Equality List String ZArith.

From ITree Require Import Basics.HeterogeneousRelations.

From Vellvm Require Import Utils.Tactics Theory.EOURel.

From CTree Require Import
  CTree
  Eq
  Eq.WSim
  Interp.Fold
  Interp.Recursion
  Interp.WSimInterp
  Interp.WSimRec.

From ITree Require Import
  Basics.Basics.

From Vellvm Require Import
  Utils
  Syntax
  Params
  EOU
  Implementations.DataLayout
  Implementations.ParamsV
  Semantics.DynamicValues
  Semantics.LLVMEvents
  Semantics.Handlers
  Semantics.Attributes
  Semantics.Operations
  Semantics.IntrinsicsDefinitions
  Semantics.Denotation
  Semantics.InterpretationStack
  Theory.Refinement.InterpRefinement
  Theory.I2F.I2FRelations
  Theory.I2F.I2FBasics
  Theory.I2F.I2FValues
  Theory.I2F.I2FAttributes
  Theory.I2F.I2FExp
  Theory.I2F.I2FFreeze
  Theory.I2F.I2FDenotation
  Theory.WSimK.WSimK.

Import ListNotations.

Section I2F.
  Variable dl : data_layout.

  Abbreviation PI := (PInf dl).
  Abbreviation PF := (PFin dl).

  (** ** More rules *)

  (* a pure computation: [F2I_cfg_lift], kept under the name the tactics use *)
  Lemma F2I_cfg_liftI {X Y} (RR : X -> Y -> Prop) (c : EOU X) (c' : EOU Y) :
    eou_rel RR c c' ->
    F2I_cfg (dl := dl) RR (EOU_to_ctree c) (EOU_to_ctree c').
  Proof. intros H. apply F2I_cfg_lift. exact H. Qed.

  Lemma F2I_cfg_raise {X Y} (RR : rel X Y) s s' :
    F2I_cfg (dl := dl) RR
      (raise (E := @CFGEtop PF) (B := @DrawB PF) FK_unclassified s)
      (raise (E := @CFGEtop PI) (B := @DrawB PI) FK_unclassified s').
  Proof.
    refine (F2I_cfg_lift (dl := dl) (c := raise_error s) (c' := raise_error s') _).
    constructor.
  Qed.

  (* undefined behaviour of the source *)
  Lemma F2I_cfg_ub {X Y} (RR : rel X Y) (t : @CFGtop PF X) s :
    F2I_cfg (dl := dl) RR t (raiseUB (E := @CFGEtop PI) (B := @DrawB PI) s).
  Proof. unfold raiseUB, trigger_cast'. apply wsimK_ub_vis; unit_ord. exact I. Qed.

  Lemma F2I_cfg_map_monad {A X Y} (RR : rel X Y)
    (f : A -> @CFGtop PF X) (g : A -> @CFGtop PI Y) (l : list A) :
    (forall a, In a l -> F2I_cfg (dl := dl) RR (f a) (g a)) ->
    F2I_cfg (dl := dl) (Forall2 RR) (map_monad f l) (map_monad g l).
  Proof.
    induction l as [| a l IH]; intros HIN; cbn.
    - apply F2I_cfg_ret. constructor.
    - eapply F2I_cfg_bind; [apply HIN; now left |].
      intros x y HXY.
      eapply F2I_cfg_bind; [apply IH; intros; apply HIN; now right |].
      intros xs ys HXS. apply F2I_cfg_ret. now constructor.
  Qed.

  Ltac cbind := eapply F2I_cfg_bind.
  Ltac cubind := eapply F2I_cfg_bind with (SS := unit_rel).
  Ltac cret := apply F2I_cfg_ret.
  Ltac clift R := refine (F2I_cfg_liftI (RR := R) _).
  Ltac cevent :=
    unfold CTree.trigger; apply F2I_event; cbn; auto;
    try (intros; apply F2I_dvalue_total); try (intros; exists tt; auto).
  (* the lemma is chosen by the shape of the goal where it shows: trying
     [F2I_cfg_raise] on a goal that is undefined behaviour can make the
     unification that fails very slow *)
  Ltac cfin :=
    first [ match goal with |- context [raiseUB _] => apply F2I_cfg_ub end
          | apply F2I_cfg_raise | apply F2I_cfg_ub
          | apply F2I_cfg_ret; first [exact I | assumption | repeat constructor; assumption] ].

  (* the two relations on sums *)
  Lemma F2I_exc_I (r : @exc PF + @dvalue PF) (r' : @exc PI + @dvalue PI) :
    F2I_exc_dvalue (dl := dl) r r' ->
    HeterogeneousRelations.sum_rel (@I2F_dvalue dl) (@I2F_dvalue dl) r r'.
  Proof.
    destruct r, r'; cbn; intros H; try contradiction; constructor; exact H.
  Qed.

  (** ** The checks that read memory *)

  Lemma F2I_assert_dereferenceable or_null n v w msg :
    F2I_dvalue (dl := dl) v w ->
    F2I_cfg (dl := dl) unit_rel
      (assert_dereferenceable (Pa := PF) (E := @CFGEtop PF) (B := @DrawB PF) or_null n v msg)
      (assert_dereferenceable (Pa := PI) (E := @CFGEtop PI) (B := @DrawB PI) or_null n w msg).
  Proof.
    intros H. pose proof H as H'. unfold assert_dereferenceable.
    inversion H as [b b' HB | |]; subst;
      [inversion HB as [q p HP | | | | | | |]; subst | |]; cbn; try cfin.
    pose proof (I2F_Addr_ptr_to_int _ _ HP) as E. cbn in E. rewrite E.
    match goal with |- context [if ?c then _ else _] => destruct c end.
    - cret. exact I.
    - eapply F2I_cfg_bind with (SS := @F2I_dvalue dl);
        [unfold load; cevent | intros; cret; exact I].
  Qed.

  Lemma F2I_assert_attrs_dereferenceable attrs v w msg :
    F2I_dvalue (dl := dl) v w ->
    F2I_cfg (dl := dl) unit_rel
      (assert_attrs_dereferenceable (Pa := PF) (E := @CFGEtop PF) (B := @DrawB PF) attrs v msg)
      (assert_attrs_dereferenceable (Pa := PI) (E := @CFGEtop PI) (B := @DrawB PI) attrs w msg).
  Proof.
    intros H. unfold assert_attrs_dereferenceable.
    destruct (find_option attr_dereferenceable attrs) as [[] |];
      [apply F2I_assert_dereferenceable; exact H | cret; exact I].
  Qed.

  Lemma F2I_assert_load_dereferenceable md v w msg :
    F2I_dvalue (dl := dl) v w ->
    F2I_cfg (dl := dl) unit_rel
      (assert_load_dereferenceable (Pa := PF) (E := @CFGEtop PF) (B := @DrawB PF) md v msg)
      (assert_load_dereferenceable (Pa := PI) (E := @CFGEtop PI) (B := @DrawB PI) md w msg).
  Proof.
    intros H. unfold assert_load_dereferenceable.
    destruct (load_metadata_dereferenceable md) as [[] |];
      [apply F2I_assert_dereferenceable; exact H | cret; exact I].
  Qed.

  (** ** Attributes *)

  Lemma F2I_apply_attrs attrs msg dt v w :
    F2I_dvalue (dl := dl) v w ->
    F2I_cfg (dl := dl) (@F2I_dvalue dl)
      (apply_attrs (Pa := PF) attrs msg dt v) (apply_attrs (Pa := PI) attrs msg dt w).
  Proof.
    intros H. unfold apply_attrs.
    cbind. { clift (@I2F_dvalue dl). apply I2F_apply_value_attrs. exact H. }
    intros v' w' HV.
    cubind; [apply F2I_assert_attrs_dereferenceable; exact HV | intros _ _ _].
    cret. exact HV.
  Qed.

  Lemma F2I_apply_args_attrs : F2I_args_attrs dl.
  Proof.
    intros attrss msg args args' H. revert attrss.
    induction H as [| [t1 v1] [t2 v2] l l' [HT HV] _ IH]; intros attrss;
      cbn [apply_args_attrs].
    - cret. constructor.
    - cbn in HT, HV. subst t2.
      destruct attrss as [| attrs rest]; cbv beta iota;
        (cbind; [apply F2I_apply_attrs; exact HV | intros x y HXY];
         cbind; [apply IH | intros xs ys HXS];
         cret; constructor; [split; [reflexivity | exact HXY] | exact HXS]).
  Qed.

  Lemma F2I_check_call_return : F2I_call_return dl.
  Proof.
    intros fattrs ret_attrs ranges loc ret_t args args' res res' HA H.
    unfold check_call_return.
    cubind.
    { clift (fun (_ _ : unit) => True).
      apply I2F_check_call_result; [apply F2I_Forall2; exact HA | apply F2I_exc_I; exact H]. }
    intros _ _ _.
    destruct res as [e | v], res' as [e' | v']; cbn in H; try contradiction; cbv beta iota.
    - cret. exact H.
    - cbind; [clift (@I2F_dvalue dl); apply I2F_assert_typed; exact H
             | clear v v' H; intros v v' H].
      cbind; [apply F2I_apply_attrs, I2F_value_metadata_range; exact H | intros x y HXY].
      cret. exact HXY.
  Qed.

  Lemma F2I_exc_total (x : @exc PF + @dvalue PF) : exists y, F2I_exc_dvalue (dl := dl) x y.
  Proof.
    destruct x as [e | v].
    - destruct (F2I_dvalue_total e) as [w H]. exists (inl w). exact H.
    - destruct (F2I_dvalue_total v) as [w H]. exists (inr w). exact H.
  Qed.

  Lemma F2I_opt_total (x : option (@dvalue PF)) : exists y, opt_rel (@F2I_dvalue dl) x y.
  Proof.
    destruct x as [v |].
    - destruct (F2I_dvalue_total v) as [w H]. exists (Some w). exact H.
    - exists None. exact I.
  Qed.

  (** ** The events of instructions *)

  Ltac cside := first [assumption | exact I | repeat split; assumption | reflexivity].

  Lemma F2I_lwrite id t v w :
    F2I_dvalue (dl := dl) v w ->
    F2I_cfg (dl := dl) unit_rel
      (lwrite (E := @CFGEtop PF) (B := @DrawB PF) id t v)
      (lwrite (E := @CFGEtop PI) (B := @DrawB PI) id t w).
  Proof. intros H. unfold lwrite. cevent. Qed.

  Lemma F2I_lwrite_opaque id v w :
    F2I_dvalue (dl := dl) v w ->
    F2I_cfg (dl := dl) unit_rel
      (lwrite_opaque (E := @CFGEtop PF) (B := @DrawB PF) id v)
      (lwrite_opaque (E := @CFGEtop PI) (B := @DrawB PI) id w).
  Proof. intros H. unfold lwrite_opaque. cevent. Qed.

  Lemma F2I_load dt a a' :
    F2I_dvalue (dl := dl) a a' ->
    F2I_cfg (dl := dl) (@F2I_dvalue dl)
      (load (E := @CFGEtop PF) (B := @DrawB PF) dt a)
      (load (E := @CFGEtop PI) (B := @DrawB PI) dt a').
  Proof. intros H. unfold load. cevent. Qed.

  Lemma F2I_store dt a a' v v' :
    F2I_dvalue (dl := dl) a a' -> F2I_dvalue (dl := dl) v v' ->
    F2I_cfg (dl := dl) unit_rel
      (store (E := @CFGEtop PF) (B := @DrawB PF) dt a v)
      (store (E := @CFGEtop PI) (B := @DrawB PI) dt a' v').
  Proof. intros H H'. unfold store. cevent. Qed.

  Lemma F2I_alloca k dt n al :
    F2I_cfg (dl := dl) (@F2I_dvalue dl)
      (alloca (Pa := PF) (E := @CFGEtop PF) (B := @DrawB PF) k dt n al)
      (alloca (Pa := PI) (E := @CFGEtop PI) (B := @DrawB PI) k dt n al).
  Proof. unfold alloca. cevent. Qed.

  Lemma F2I_intrinsic dt f vs vs' va va' :
    F2I_targs (dl := dl) vs vs' -> opt_rel (@F2I_Addr dl) va va' ->
    F2I_cfg (dl := dl) (@F2I_exc_dvalue dl)
      (intrinsic (E := @CFGEtop PF) (B := @DrawB PF) dt f vs va)
      (intrinsic (E := @CFGEtop PI) (B := @DrawB PI) dt f vs' va').
  Proof. intros H H'. unfold intrinsic. cevent. apply F2I_exc_total. Qed.

  Lemma F2I_call dt cc fv fv' vs vs' :
    F2I_dvalue (dl := dl) fv fv' -> F2I_targs (dl := dl) vs vs' ->
    F2I_cfg (dl := dl) (@F2I_exc_dvalue dl)
      (call (E := @CFGEtop PF) (B := @DrawB PF) dt cc fv vs)
      (call (E := @CFGEtop PI) (B := @DrawB PI) dt cc fv' vs').
  Proof. intros H H'. unfold call. cevent. apply F2I_exc_total. Qed.

  Lemma F2I_stack_get_exc :
    F2I_cfg (dl := dl) (opt_rel (@F2I_dvalue dl))
      (stack_get_exc (Pa := PF) (E := @CFGEtop PF) (B := @DrawB PF))
      (stack_get_exc (Pa := PI) (E := @CFGEtop PI) (B := @DrawB PI)).
  Proof. unfold stack_get_exc. cevent. apply F2I_opt_total. Qed.

  Lemma F2I_raiseLLVM {X Y} (RR : rel X Y) e e' :
    F2I_dvalue (dl := dl) e e' ->
    F2I_cfg (dl := dl) RR
      (raiseLLVM (E := @CFGEtop PF) (B := @DrawB PF) e)
      (raiseLLVM (E := @CFGEtop PI) (B := @DrawB PI) e').
  Proof.
    intros H. unfold raiseLLVM, trigger_cast'. apply F2I_cfg_vis.
    - exact H.
    - intros [].
    - intros [].
  Qed.

  (** ** Expressions, with calls in the signature

      [withCall] embeds the events of expressions and preserves the
      refinement ([F2I_withCall]). *)

  Lemma F2I_denote_exp' τ e :
    F2I_cfg (dl := dl) (@F2I_dvalue dl)
      (denote_exp' (Pa := PF) τ e) (denote_exp' (Pa := PI) τ e).
  Proof.
    unfold denote_exp'. apply F2I_withCall, F2I_denote_exp, F2I_freeze_all.
  Qed.

  (** ** Operand bundles *)

  Definition F2I_bundle_check
    (c1 : @assume_bundle_check PF (@CFGEtop PF) (@DrawB PF))
    (c2 : @assume_bundle_check PI (@CFGEtop PI) (@DrawB PI)) : Prop :=
    forall loc vs ws, Forall2 (@F2I_dvalue dl) vs ws ->
      F2I_cfg (dl := dl) unit_rel (c1 loc vs) (c2 loc ws).

  (* the questions a check asks have the same answer on related values *)
  Lemma F2I_ptr_address v w :
    F2I_dvalue (dl := dl) v w -> @dvalue_ptr_address PI w = @dvalue_ptr_address PF v.
  Proof. intros H. apply I2F_dvalue_ptr_address. exact H. Qed.

  Lemma F2I_bundle_uint v w :
    F2I_dvalue (dl := dl) v w -> @bundle_uint PI w = @bundle_uint PF v.
  Proof. intros H. apply I2F_bundle_uint. exact H. Qed.

  Lemma F2I_bundle_sint v w :
    F2I_dvalue (dl := dl) v w -> @bundle_sint PI w = @bundle_sint PF v.
  Proof. intros H. apply I2F_bundle_sint. exact H. Qed.

  Lemma F2I_well_defined v w :
    F2I_dvalue (dl := dl) v w -> @dvalue_well_defined PI w = @dvalue_well_defined PF v.
  Proof. intros H. apply I2F_dvalue_well_defined. exact H. Qed.

  (* split the operands into the shapes the check matches on, ask every
     question of the finite side, and close the identical branches *)
  Ltac f2i_assume_check :=
    do 4 (try (match goal with
               | H : Forall2 _ ?l _ |- _ => is_var l; inversion H; subst; clear H
               end));
    repeat match goal with
      | H : _ |- _ =>
          progress (rewrite ?(F2I_ptr_address H), ?(F2I_bundle_uint H),
                     ?(F2I_bundle_sint H), ?(F2I_well_defined H))
      end;
    repeat (break_match_goal; cbn -[assert_dereferenceable assume_violated assume_malformed]);
    try (apply F2I_assert_dereferenceable; assumption);
    try (cret; exact I);
    unfold assume_violated, assume_malformed; cfin.

  Lemma F2I_assume_nonnull : F2I_bundle_check assume_nonnull assume_nonnull.
  Proof. intros loc vs ws F; unfold assume_nonnull; f2i_assume_check. Qed.

  Lemma F2I_assume_noundef : F2I_bundle_check assume_noundef assume_noundef.
  Proof. intros loc vs ws F; unfold assume_noundef; f2i_assume_check. Qed.

  Lemma F2I_assume_align : F2I_bundle_check assume_align assume_align.
  Proof. intros loc vs ws F; unfold assume_align; f2i_assume_check. Qed.

  Lemma F2I_assume_dereferenceable or_null :
    F2I_bundle_check (assume_dereferenceable or_null) (assume_dereferenceable or_null).
  Proof. intros loc vs ws F; unfold assume_dereferenceable; f2i_assume_check. Qed.

  (* the two tables of checks agree tag by tag *)
  Lemma F2I_assume_bundle_checks :
    Forall2 (fun '(t1, c1) '(t2, c2) => t1 = t2 /\ F2I_bundle_check c1 c2)
      (assume_bundle_checks (Pa := PF) (E := @CFGEtop PF) (B := @DrawB PF))
      (assume_bundle_checks (Pa := PI) (E := @CFGEtop PI) (B := @DrawB PI)).
  Proof.
    unfold assume_bundle_checks.
    repeat (apply Forall2_cons; [cbn; split; [reflexivity |] |]); [..| apply Forall2_nil].
    - apply F2I_assume_nonnull.
    - apply F2I_assume_noundef.
    - apply F2I_assume_align.
    - apply F2I_assume_dereferenceable.
    - apply F2I_assume_dereferenceable.
  Qed.

  Lemma F2I_find_bundle_check tag
    (l1 : list (string * @assume_bundle_check PF (@CFGEtop PF) (@DrawB PF)))
    (l2 : list (string * @assume_bundle_check PI (@CFGEtop PI) (@DrawB PI))) :
    Forall2 (fun '(t1, c1) '(t2, c2) => t1 = t2 /\ F2I_bundle_check c1 c2) l1 l2 ->
    match option_map snd (find (fun '(t, _) => String.eqb t tag) l1),
          option_map snd (find (fun '(t, _) => String.eqb t tag) l2) with
    | Some c1, Some c2 => F2I_bundle_check c1 c2
    | None, None => True
    | _, _ => False
    end.
  Proof.
    induction 1 as [| [t1 c1] [t2 c2] l1 l2 [-> Hc] F IH]; cbn; auto.
    destruct (String.eqb t2 tag); cbn; auto.
  Qed.

  Lemma F2I_bundle_check_of f tag :
    match bundle_check (Pa := PF) (E := @CFGEtop PF) (B := @DrawB PF) f tag,
          bundle_check (Pa := PI) (E := @CFGEtop PI) (B := @DrawB PI) f tag with
    | Some c1, Some c2 => F2I_bundle_check c1 c2
    | None, None => True
    | _, _ => False
    end.
  Proof.
    unfold bundle_check.
    destruct (is_llvm_assume f);
      [apply F2I_find_bundle_check, F2I_assume_bundle_checks | exact I].
  Qed.

  Lemma F2I_denote_operand_bundles loc f obs :
    F2I_cfg (dl := dl) unit_rel
      (denote_operand_bundles (Pa := PF) loc f obs)
      (denote_operand_bundles (Pa := PI) loc f obs).
  Proof.
    unfold denote_operand_bundles.
    eapply F2I_cfg_bind with (SS := Forall2 unit_rel); [| intros; cret; exact I].
    apply F2I_cfg_map_monad. intros ob _.
    eapply F2I_cfg_bind with (SS := Forall2 (@F2I_dvalue dl)).
    - apply F2I_cfg_map_monad. intros [[t e] | m] _; cbn.
      + apply F2I_denote_exp'.
      + cret. repeat constructor.
    - intros vs ws HV.
      pose proof (F2I_bundle_check_of f (ob_tag ob)) as HC.
      destruct (bundle_check (Pa := PF) (E := @CFGEtop PF) (B := @DrawB PF) f (ob_tag ob)),
               (bundle_check (Pa := PI) (E := @CFGEtop PI) (B := @DrawB PI) f (ob_tag ob));
        try contradiction; [apply HC; exact HV | cret; exact I].
  Qed.

  Lemma F2I_denote_call_args args msg :
    F2I_cfg (dl := dl) (@F2I_targs dl)
      (denote_call_args (Pa := PF) args msg) (denote_call_args (Pa := PI) args msg).
  Proof.
    unfold denote_call_args, F2I_targs.
    apply F2I_cfg_map_monad. intros [[t op] attrs] _.
    cbind; [apply F2I_denote_exp' | intros v w HV].
    cbind; [apply F2I_apply_attrs; exact HV | intros v' w' HV'].
    cret. split; [reflexivity | exact HV'].
  Qed.

  Lemma F2I_is_poison v w :
    F2I_dvalue (dl := dl) v w -> @dvalue_is_poison PI w = @dvalue_is_poison PF v.
  Proof. intros H. apply I2F_dvalue_is_poison. exact H. Qed.

  Lemma F2I_base_int_unsigned (b : @dvalue_base PF) (b' : @dvalue_base PI) :
    I2F_dvalue_base b b' -> @dvalue_base_int_unsigned PI b' = @dvalue_base_int_unsigned PF b.
  Proof. intros H. apply I2F_dvalue_base_int_unsigned. exact H. Qed.

  (** ** Instructions *)

  Ltac cop :=
    first [ apply F2I_denote_exp'
          | apply F2I_lwrite; cside
          | apply F2I_load; cside
          | apply F2I_store; cside
          | apply F2I_alloca
          | apply F2I_stack_get_exc ].
  Ltac cstep := cbind; [solve [cop] | intros ? ? ?].
  Ltac cgo := repeat first [cfin | solve [cop] | cstep].

  Lemma F2I_atomic_rmw_operation op dt pv pv' v v' :
    F2I_dvalue (dl := dl) pv pv' -> F2I_dvalue (dl := dl) v v' ->
    F2I_cfg (dl := dl) (@F2I_dvalue dl)
      (denote_atomic_rmw_operation (Pa := PF) op dt pv v)
      (denote_atomic_rmw_operation (Pa := PI) op dt pv' v').
  Proof.
    intros HP HV. destruct op; cbn -[eval_iop eval_fop]; try cfin;
      try (clift (@I2F_dvalue dl);
           first [apply I2F_eval_iop | apply I2F_eval_fop]; assumption).
    inversion HV as [b b' HB | |]; subst; [inversion HB; subst | |];
      cbn -[eval_iop eval_fop]; try cfin.
    clift (@I2F_dvalue dl).
    eapply eou_rel_bind; [apply I2F_eval_iop; assumption |].
    intros; apply I2F_eval_iop; [repeat constructor | assumption].
  Qed.

  Lemma F2I_from_Z_cfg z :
    F2I_cfg (dl := dl) (@I2F_Iptr dl)
      (EOU_to_ctree (@from_Z (@IPTR PF) z)) (EOU_to_ctree (@from_Z (@IPTR PI) z)).
  Proof. clift (@I2F_Iptr dl). apply I2F_from_Z. Qed.

  Lemma F2I_denote_instr i va va' :
    opt_rel (@F2I_Addr dl) va va' ->
    F2I_cfg (dl := dl) unit_rel
      (denote_instr (Pa := PF) i va) (denote_instr (Pa := PI) i va').
  Proof.
    intros HR. destruct i as [[x i] md]. destruct i.
    - destruct x; cbn; cgo.
    - (* an operation *)
      destruct x; cbn; try cfin. destruct (op_dtyp op); cgo.
    - (* a call *)
      destruct x, fn; cbn;
        (cbind; [apply F2I_denote_call_args | intros vs vs' HVS];
         cubind; [apply F2I_denote_operand_bundles | intros _ _ _];
         eapply F2I_cfg_bind with (SS := @F2I_exc_dvalue dl);
         [destruct (intrinsic_exp e);
          [destruct (marker_of_poison _ _ _);
           [cret; cbn; repeat constructor | apply F2I_intrinsic; assumption]
          | cbind; [apply F2I_denote_exp' | intros fv fv' HF]; apply F2I_call; assumption]
         | intros r r' HRr];
         cbind; [apply F2I_check_call_return; [apply F2I_targs_snd; exact HVS | exact HRr]
                | intros q q' HQ];
         eapply F2I_cfg_bind with (SS := @F2I_dvalue dl);
         [destruct q, q'; cbn in HQ; try contradiction;
          [apply F2I_raiseLLVM; exact HQ | cret; exact HQ]
         | intros; cgo]).
    - (* alloca *)
      destruct x; cbn; cgo.
      cubind; [| intros _ _ _; cret; exact I].
      destruct (find_option ann_num_elements anns) as [[t1 num_exp] |]; [| cgo].
      cbind; [apply F2I_denote_exp' | intros n n' HN].
      rewrite (F2I_is_poison HN). destruct (dvalue_is_poison n); [cfin |].
      cbind; [clift (@I2F_dvalue_base dl); apply I2F_dvalue_to_dvalue_base; exact HN
             | intros b b' HB].
      rewrite (F2I_base_int_unsigned HB). cgo.
    - (* load *)
      destruct x; cbn; cgo. destruct ptr.
      cbind; [apply F2I_denote_exp' | intros a a' HA].
      rewrite (F2I_is_poison HA). destruct (dvalue_is_poison a); [cfin |].
      cubind; [clift (fun _ _ : unit => True); apply I2F_assert_access_alignment; exact HA
              | intros _ _ _].
      cbind; [apply F2I_load; exact HA | intros v0 v0' HV0].
      cbind; [clift (@I2F_dvalue dl); apply (I2F_assert_typed (Some t)); exact HV0 | intros v v' HV].
      cbind; [clift (@I2F_dvalue dl);
              apply I2F_apply_value_attrs, I2F_value_metadata_range; exact HV
             | intros w w' HW'].
      cubind; [apply F2I_assert_load_dereferenceable; exact HW' | intros _ _ _].
      apply F2I_lwrite. exact HW'.
    - (* store *)
      destruct val, ptr, x; cbn; try cfin.
      cbind; [apply F2I_denote_exp' | intros v v' HV].
      cbind; [apply F2I_denote_exp' | intros a a' HA].
      cubind; [clift (fun _ _ : unit => True); apply I2F_assert_access_alignment; exact HA
              | intros _ _ _].
      cubind; [| intros _ _ _; cret; exact I].
      pose proof HA as HA'.
      inversion HA as [b b' HB | |]; subst; [inversion HB; subst | |]; cbn;
        first [cfin | apply F2I_store; assumption].
    - (* fence *)
      destruct x; cbn; cgo.
    - (* cmpxchg *)
      destruct x; cbn; try cfin. unfold denote_cmpxchg.
      destruct (c_ptr c), (c_cmp c), (c_new c).
      destruct (dtyp_eq_dec _ _); [| cfin].
      cbind; [apply F2I_denote_exp' | intros pv pv' HP].
      cbind; [apply F2I_denote_exp' | intros cv cv' HC].
      cbind; [apply F2I_denote_exp' | intros nv nv' HN].
      rewrite (F2I_is_poison HP). destruct (dvalue_is_poison pv); [cfin |].
      cubind; [clift (fun _ _ : unit => True); apply I2F_assert_aligned_to; exact HP
              | intros _ _ _].
      cbind; [apply F2I_load; exact HP | intros lv lv' HL].
      cbind; [clift (@I2F_dvalue dl); apply I2F_assert_typed; exact HL
             | clear lv lv' HL; intros lv lv' HL].
      cbind; [clift (@I2F_dvalue dl); apply I2F_eval_icmp; [exact HL | exact HC]
             | intros r r' HRr].
      inversion HRr as [b b' HB | |]; subst; [inversion HB; subst | |]; cbn; try cfin.
      repeat (break_match_goal; try cfin).
      + cubind; [apply F2I_store; assumption | intros _ _ _].
        apply F2I_lwrite. repeat constructor; assumption.
      + apply F2I_lwrite. repeat constructor; assumption.
    - (* atomicrmw *)
      destruct x; cbn; try cfin. unfold denote_atomicrmw.
      destruct (a_ptr a), (a_val a).
      cbind; [apply F2I_denote_exp' | intros pv pv' HP].
      cbind; [apply F2I_denote_exp' | intros av av' HA].
      rewrite (F2I_is_poison HP). destruct (dvalue_is_poison pv); [cfin |].
      cubind; [clift (fun _ _ : unit => True); apply I2F_assert_aligned_to; exact HP
              | intros _ _ _].
      cbind; [apply F2I_load; exact HP | intros lv lv' HL].
      cbind; [clift (@I2F_dvalue dl); apply I2F_assert_typed; exact HL
             | clear lv lv' HL; intros lv lv' HL].
      cbind; [apply F2I_atomic_rmw_operation; assumption | intros sv sv' HS].
      cubind; [apply F2I_store; assumption | intros _ _ _].
      cubind; [apply F2I_lwrite; assumption | intros _ _ _].
      cret. exact I.
    - (* va_arg *)
      destruct x, va_list_and_arg_list; cbn -[eval_gep assert_typed];
        (cbind; [apply F2I_denote_exp' | intros p p' HP];
         cbind; [apply F2I_load; exact HP | intros args args' HA];
         cbind; [clift (@I2F_dvalue dl); apply I2F_assert_typed; exact HA
                | clear args args' HA; intros args args' HA];
         cbind; [apply F2I_load; exact HA | intros rv rv' HRv];
         eapply F2I_cfg_bind with (SS := @I2F_Iptr dl);
         [exact (F2I_from_Z_cfg 1%Z) | intros ix ix' HI];
         cbind; [clift (@I2F_dvalue dl);
                 apply I2F_eval_gep; [exact HA | repeat constructor; exact HI]
                | intros g g' HG];
         cubind; [apply F2I_store; assumption | intros _ _ _];
         cgo).
    - (* landingpad *)
      destruct x; cbn; try cfin.
      cbind; [apply F2I_stack_get_exc | intros oe oe' HO].
      destruct oe, oe'; cbn in HO; try contradiction;
        [apply F2I_lwrite_opaque; exact HO | cfin].
  Qed.

  (** ** Terminators *)

  Ltac cblk := cret; cbn; first [reflexivity | assumption | repeat constructor].

  Lemma F2I_denote_terminator t :
    F2I_cfg (dl := dl) (@blk_rel dl)
      (denote_terminator (Pa := PF) t) (denote_terminator (Pa := PI) t).
  Proof.
    destruct t as [[iid t] md]. destruct t.
    - (* ret *)
      destruct v; cbn. cbind; [apply F2I_denote_exp' | intros v v' HV].
      cret. cbn. split; [reflexivity | exact HV].
    - cbn. cret. cbn. split; [reflexivity | repeat constructor].
    - (* br *)
      destruct v; cbn. cbind; [apply F2I_denote_exp' | intros c c' HC].
      inversion HC as [b b' HB | |]; subst; [inversion HB; subst | |]; cbn; try cfin.
      repeat (break_match_goal; try cfin); cblk.
    - cbn. cblk.
    - (* switch *)
      destruct v; cbn. cbind; [apply F2I_denote_exp' | intros s s' HS].
      rewrite (F2I_is_poison HS). destruct (dvalue_is_poison s); [cfin |].
      eapply F2I_cfg_bind with (SS := @Logic.eq block_id).
      { clift (@Logic.eq block_id).
        eapply eou_rel_bind
          with (RA := Forall2 (prod_rel (@I2F_dvalue dl) (@Logic.eq block_id))).
        - apply eou_rel_map_monad. intros [[sz x] id] _; cbn. now repeat constructor.
        - intros sw1 sw2 HSW.
          erewrite I2F_select_switch; [apply eou_rel_refl | exact HS | exact HSW]. }
      intros ? ? ->. cblk.
    - (* indirectbr: both sides read the same block addresses, and
         related pointers have the same address *)
      destruct v; cbn. cbind; [apply F2I_denote_exp' | intros a a' HA].
      rewrite (F2I_is_poison HA). destruct (dvalue_is_poison a); [cfin |].
      destruct fn; [| cfin].
      eapply F2I_cfg_bind with (SS := Forall2 (fun x y : Z => y = x)).
      { apply F2I_cfg_map_monad. intros b _.
        eapply F2I_cfg_bind with (SS := @F2I_dvalue dl); [unfold gread; cevent |].
        intros v w HV. rewrite (F2I_ptr_address HV).
        destruct (dvalue_ptr_address v); [cret; reflexivity | cfin]. }
      intros addrs addrs' HAD.
      assert (addrs' = addrs) by (induction HAD; congruence). subst.
      rewrite (F2I_ptr_address HA).
      destruct (dvalue_ptr_address a); [| cfin].
      destruct (indirectbr_target _ _); [cblk | cfin].
    - (* resume *)
      destruct v; cbn. cbind; [apply F2I_denote_exp' | intros x x' HX].
      apply F2I_raiseLLVM. exact HX.
    - (* invoke *)
      destruct fnptrval; cbn.
      cbind; [apply F2I_denote_call_args | intros vs vs' HVS].
      cubind; [apply F2I_denote_operand_bundles | intros _ _ _].
      cbind; [apply F2I_denote_exp' | intros fv fv' HF].
      cbind; [apply F2I_call; assumption | intros r r' HRr].
      cbind; [apply F2I_check_call_return; [apply F2I_targs_snd; exact HVS | exact HRr]
             | intros q q' HQ].
      destruct q, q'; cbn in HQ; try contradiction.
      + cubind; [unfold stack_raise; cevent | intros _ _ _; cblk].
      + cubind; [destruct iid; first [apply F2I_lwrite; exact HQ | cret; exact I]
                | intros _ _ _; cblk].
    - (* unreachable *)
      cbn. cfin.
  Qed.

  (** ** Phi nodes *)

  Lemma F2I_denote_phi from phi :
    F2I_cfg (dl := dl)
      (fun p q => fst p = fst q /\ fst (snd p) = fst (snd q)
                  /\ F2I_dvalue (dl := dl) (snd (snd p)) (snd (snd q)))
      (denote_phi (Pa := PF) from phi) (denote_phi (Pa := PI) from phi).
  Proof.
    destruct phi as [[id []] md]; cbn.
    destruct (assoc from args); [| cfin].
    cbind; [apply F2I_denote_exp' | intros v v' HV].
    cret. repeat split; exact HV.
  Qed.

  Lemma F2I_denote_phis from phis :
    F2I_cfg (dl := dl) unit_rel
      (denote_phis (Pa := PF) from phis) (denote_phis (Pa := PI) from phis).
  Proof.
    unfold denote_phis.
    cbind; [apply F2I_cfg_map_monad; intros; apply F2I_denote_phi | intros dvs dvs' HD].
    eapply F2I_cfg_bind with (SS := Forall2 unit_rel); [| intros; cret; exact I].
    induction HD as [| [id [t v]] [id' [t' v']] l l' (E & ET & HV) _ IH]; cbn.
    - cret. constructor.
    - cbn in E, ET, HV. subst.
      cubind; [apply F2I_lwrite; exact HV | intros u u' _].
      cbind; [exact IH | intros xs ys HX].
      cret. constructor; [exact I | exact HX].
  Qed.

  (** ** Blocks and functions, with nothing left but the two facts above *)

  Theorem F2I_denote_block_all b from v1 v2 :
    opt_rel (@F2I_Addr dl) v1 v2 ->
    F2I_cfg (dl := dl) (@blk_rel dl)
      (denote_block (Pa := PF) b from v1) (denote_block (Pa := PI) b from v2).
  Proof.
    intros HV. apply F2I_denote_block.
    - apply F2I_denote_phis.
    - apply F2I_denote_code. apply Forall_forall. intros i _.
      apply F2I_denote_instr. exact HV.
    - apply F2I_denote_terminator.
  Qed.

  Lemma F2I_canonicalize_agg : F2I_canonicalize dl.
  Proof.
    intros dt vs vs' HF. apply I2F_canonicalize_agg, F2I_Forall2. exact HF.
  Qed.

  Theorem F2I_denote_function_all (df : definition dtyp (cfg dtyp)) :
    F2I_fd (denote_function (Pa := PF) df) (denote_function (Pa := PI) df).
  Proof.
    apply F2I_denote_function.
    - apply F2I_canonicalize_agg.
    - apply F2I_apply_args_attrs.
    - apply F2I_check_call_return.
    - intros v1 v2 b from HV. now apply F2I_denote_block_all.
  Qed.

End I2F.
