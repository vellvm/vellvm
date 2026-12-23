(** * Infinite to finite: the pass of the intrinsics

    The intrinsics that have a semantics outside the memory model: the
    integer ones are functions of integers, the same in the two models;
    those on floats do not look at pointers; [va_start] and [va_copy]
    ask the memory.  Any other event goes through unchanged.
    Together: [F2I_intrinsics_handlers]. *)

From Stdlib Require Import Program.Equality List String ZArith.

From ExtLib Require Import Structures.Maps.

From CTree Require Import
  CTree
  Eq
  Eq.WSim
  Interp.Fold
  Interp.Recursion
  Interp.WSimInterp
  Interp.WSimRec.

From ITree Require Import
  Basics.Basics
  Basics.HeterogeneousRelations.

From Vellvm Require Import
  Theory.EOURel
  Utils
  Syntax
  Params
  Integers
  EOU
  Implementations.DataLayout
  Implementations.Provenance
  Implementations.Pointer
  Implementations.IPtrInfinite
  Implementations.IPtrFinite
  Implementations.Memory
  Implementations.ParamsV
  Interfaces.Memory
  Semantics.DynamicValues
  Semantics.LLVMEvents
  Semantics.Handlers
  Semantics.IntrinsicsDefinitions
  Semantics.Denotation
  Semantics.InterpretationStack
  Theory.Refinement.InterpRefinement
  Theory.I2F.I2FRelations
  Theory.I2F.I2FBasics
  Theory.I2F.I2FValues
  Theory.I2F.I2FMemS
  Theory.I2F.I2FMemory
  Theory.I2F.I2FExp
  Theory.I2F.I2FDenotation
  Theory.I2F.I2FInstr
  Theory.WSimK.WSimK.

Import ListNotations.

(** ** The functions on base values

    Target first, as in [I2FValues]. *)

(* the first argument, by cases on how it is related *)
Ltac i2f_arg Hargs :=
  destruct Hargs as [ | ? ? ? ? Hd Hargs]; [constructor | destruct Hd].

Section Pure.
  Variable dl : data_layout.

  Abbreviation BR := (CTree.Utils.Utils.sum_rel (@I2F_dvalue_base dl) (@I2F_dvalue_base dl)).

  Lemma I2F_llvm_fabs args1 args2 :
    Forall2 (@I2F_dvalue_base dl) args2 args1 ->
    eou_rel BR (llvm_fabs args2) (llvm_fabs args1).
  Proof.
    intros Hargs; unfold llvm_fabs.
    i2f_arg Hargs; destruct Hargs; cbn; repeat constructor.
  Qed.

  Lemma I2F_llvm_maxnum args1 args2 :
    Forall2 (@I2F_dvalue_base dl) args2 args1 ->
    eou_rel BR (llvm_maxnum args2) (llvm_maxnum args1).
  Proof.
    intros Hargs; unfold llvm_maxnum.
    i2f_arg Hargs; i2f_arg Hargs; destruct Hargs; cbn; repeat constructor.
  Qed.

  Lemma I2F_llvm_minimum args1 args2 :
    Forall2 (@I2F_dvalue_base dl) args2 args1 ->
    eou_rel BR (llvm_minimum args2) (llvm_minimum args1).
  Proof.
    intros Hargs; unfold llvm_minimum.
    i2f_arg Hargs; i2f_arg Hargs; destruct Hargs; cbn; repeat constructor.
  Qed.

  Lemma I2F_llvm_assume args1 args2 :
    Forall2 (@I2F_dvalue_base dl) args2 args1 ->
    eou_rel BR (llvm_assume args2) (llvm_assume args1).
  Proof.
    intros Hargs; unfold llvm_assume.
    destruct Hargs as [| a1 a2 l1 l2 Ha Hargs]; [constructor |].
    inversion Ha; subst; destruct Hargs; cbn;
      repeat break_match_goal; try constructor; repeat constructor.
  Qed.

  Lemma I2F_llvm_vellvm_internal_throw args1 args2 :
    Forall2 (@I2F_dvalue_base dl) args2 args1 ->
    eou_rel BR (llvm_vellvm_internal_throw args2) (llvm_vellvm_internal_throw args1).
  Proof.
    intros Hargs; unfold llvm_vellvm_internal_throw.
    destruct Hargs; [apply ER_ret; repeat constructor | constructor].
  Qed.

  (** ** The integer intrinsics: functions of the integers of their
      arguments, whatever the model *)

  Lemma I2F_dvalue_to_ival v1 v2 :
    @I2F_dvalue dl v2 v1 -> @dvalue_to_ival (PInf dl) v1 = @dvalue_to_ival (PFin dl) v2.
  Proof.
    intros Hv.
    destruct Hv as [b b' Hb | p s1 s2 Hs | v s1 s2 Hs]; [destruct Hb; reflexivity | reflexivity |].
    destruct v; [ | reflexivity]; cbn.
    induction Hs as [ | x y l l' Hxy Hl IH]; [reflexivity | cbn; rewrite IH].
    destruct Hxy as [b b' Hb | | ]; [destruct Hb | | ]; reflexivity.
  Qed.

  Lemma I2F_dvalues_to_ivals vs1 vs2 :
    Forall2 (@I2F_dvalue dl) vs2 vs1 ->
    @dvalues_to_ivals (PInf dl) vs1 = @dvalues_to_ivals (PFin dl) vs2.
  Proof.
    intros Hvs.
    induction Hvs as [ | x y l l' Hxy Hl IH]; [reflexivity | cbn].
    now rewrite (I2F_dvalue_to_ival Hxy), IH.
  Qed.

  Abbreviation XR := (@F2I_exc_dvalue dl).

  Lemma I2F_llvm_int_intrinsic f t args1 args2 :
    Forall2 (@I2F_dvalue dl) args2 args1 ->
    eou_rel XR (@llvm_int_intrinsic (PFin dl) f t args2) (@llvm_int_intrinsic (PInf dl) f t args1).
  Proof.
    intros Hargs. unfold llvm_int_intrinsic.
    rewrite (I2F_dvalues_to_ivals Hargs).
    destruct (dvalues_to_ivals args2) as [args | ]; [ | constructor].
    destruct (existsb is_iv_poison args); [repeat constructor |].
    destruct (f t args) as [[] | ]; cbn; repeat constructor.
  Qed.

  Lemma I2F_pure_base_to_pure
    (f1 : @pure_base_function (PInf dl)) (f2 : @pure_base_function (PFin dl)) :
    (forall args1 args2, Forall2 (@I2F_dvalue_base dl) args2 args1 ->
       eou_rel BR (f2 args2) (f1 args1)) ->
    forall args1 args2,
      Forall2 (@I2F_dvalue dl) args2 args1 ->
      eou_rel XR (pure_base_to_pure f2 args2) (pure_base_to_pure f1 args1).
  Proof.
    intros Hf args1 args2 Hargs. unfold pure_base_to_pure.
    eapply eou_rel_bind.
    { eapply eou_rel_map_monad2; [exact Hargs | intros; apply I2F_dvalue_to_dvalue_base; auto]. }
    intros args1' args2' Hargs'.
    eapply eou_rel_bind; [apply Hf; auto |].
    intros [a1 | a1] [a2 | a2] Hans; cbn in Hans; try contradiction;
      apply ER_ret; exact (@I2F_dvalue_Base dl _ _ Hans).
  Qed.

  (* a function at its signature, asked at the same types *)
  Lemma I2F_at_sig sg t tys
    (f1 : @pure_function (PInf dl)) (f2 : @pure_function (PFin dl)) args1 args2 :
    eou_rel XR (f2 args2) (f1 args1) ->
    eou_rel XR (at_sig sg t tys f2 args2) (at_sig sg t tys f1 args1).
  Proof. intros H. unfold at_sig. destruct (sg t tys); [exact H | constructor]. Qed.

End Pure.

Section I2F.
  Variable dl : data_layout.

  Abbreviation PI := (PInf dl).
  Abbreviation PF := (PFin dl).
  Abbreviation XD := (@F2I_exc_dvalue dl).

  (* a function of the values *)
  Lemma F2I_pure_to_semantic (f : @pure_function PF) (f' : @pure_function PI) args args' va va' :
    eou_rel XD (f args) (f' args') ->
    F2I_top (dl := dl) XD
      (pure_to_semantic (E := @MCFGEtop PF) (B := @DrawB PF) f args va)
      (pure_to_semantic (E := @MCFGEtop PI) (B := @DrawB PI) f' args' va').
  Proof.
    intros H. unfold pure_to_semantic.
    exact (@F2I_top_lift dl _ _ XD _ _ H).
  Qed.

  (** ** [va_start], [va_copy], [va_end] *)

  Lemma F2I_llvm_va_start args args' va va' :
    Forall2 (@F2I_dvalue dl) args args' ->
    opt_rel (@F2I_Addr dl) va va' ->
    F2I_top (dl := dl) XD
      (llvm_va_start (E := @MCFGEtop PF) (B := @DrawB PF) args va)
      (llvm_va_start (E := @MCFGEtop PI) (B := @DrawB PI) args' va').
  Proof.
    intros Hargs Hva. unfold llvm_va_start.
    destruct Hargs as [| a a' l l' Ha Hargs]; [apply F2I_top_raise |].
    destruct Hargs; [| apply F2I_top_raise].
    destruct va as [p |], va' as [p' |]; cbn in Hva; try contradiction;
      [| apply F2I_top_raise].
    assert (ST : F2I_top (dl := dl) XD
              (store (E := @MCFGEtop PF) (B := @DrawB PF) DTYPE_Pointer a
                 (DVALUE_Base (DVALUE_Pointer p));; Ret (inr (DVALUE_Base DVALUE_None)))
              (store (E := @MCFGEtop PI) (B := @DrawB PI) DTYPE_Pointer a'
                 (DVALUE_Base (DVALUE_Pointer p'));; Ret (inr (DVALUE_Base DVALUE_None)))).
    { eapply F2I_top_bind with (SS := fun _ _ => True).
      - unfold store, CTree.trigger. apply F2I_top_vis.
        + cbn. repeat split; auto. constructor. constructor. exact Hva.
        + intros []. exists tt. exact I.
        + intros x y _. apply F2I_top_ret. exact I.
      - intros _ _ _. apply F2I_top_ret. cbn. repeat constructor. }
    red in Ha. destruct Ha as [b b' Hb | |]; try exact ST.
    destruct Hb; try exact ST.
    unfold raiseUB, trigger_cast'. apply wsimK_ub_vis; unit_ord. exact I.
  Qed.

  Lemma F2I_llvm_va_copy args args' va va' :
    Forall2 (@F2I_dvalue dl) args args' ->
    F2I_top (dl := dl) XD
      (llvm_va_copy (E := @MCFGEtop PF) (B := @DrawB PF) args va)
      (llvm_va_copy (E := @MCFGEtop PI) (B := @DrawB PI) args' va').
  Proof.
    intros Hargs. unfold llvm_va_copy.
    destruct Hargs as [| dst dst' l l' Hdst Hargs]; [apply F2I_top_raise |].
    destruct Hargs as [| src src' l1 l1' Hsrc Hargs]; [apply F2I_top_raise |].
    destruct Hargs; [| apply F2I_top_raise].
    eapply F2I_top_bind with (SS := @F2I_dvalue dl).
    - unfold load, CTree.trigger. apply F2I_top_vis.
      + cbn. split; auto.
      + intros x. apply F2I_dvalue_total.
      + intros x y Hxy. apply F2I_top_ret. exact Hxy.
    - intros v v' Hv.
      eapply F2I_top_bind with (SS := @F2I_dvalue dl);
        [apply F2I_top_lift, I2F_assert_typed; exact Hv | clear v v' Hv; intros v v' Hv].
      eapply F2I_top_bind with (SS := fun _ _ => True).
      + unfold store, CTree.trigger. apply F2I_top_vis.
        * cbn. repeat split; auto.
        * intros []. exists tt. exact I.
        * intros x y _. apply F2I_top_ret. exact I.
      + intros _ _ _. apply F2I_top_ret. cbn. repeat constructor.
  Qed.

  Lemma F2I_llvm_va_end args args' va va' :
    F2I_top (dl := dl) XD
      (llvm_va_end (E := @MCFGEtop PF) (B := @DrawB PF) args va)
      (llvm_va_end (E := @MCFGEtop PI) (B := @DrawB PI) args' va').
  Proof. unfold llvm_va_end. apply F2I_top_ret. cbn. repeat constructor. Qed.

  (** ** The handler *)

  Ltac pure_base L :=
    apply F2I_pure_to_semantic, I2F_pure_base_to_pure;
    [exact L | apply F2I_targs_snd_flip; assumption].
  Ltac pure_base_sig L :=
    apply F2I_pure_to_semantic, I2F_at_sig, I2F_pure_base_to_pure;
    [exact L | apply F2I_targs_snd_flip; assumption].

  Lemma F2I_handle_intrinsics A B (e : @IntrinsicE PF A) (f : @IntrinsicE PI B) :
    @ask_Intrinsic dl _ _ e f ->
    F2I_top (dl := dl) (@ans_Intrinsic dl _ _ e f)
      (handle_intrinsics (E := @MCFGEtop PF) (B := @DrawB PF) e)
      (handle_intrinsics (E := @MCFGEtop PI) (B := @DrawB PI) f).
  Proof.
    intros H. destruct e as [t fn args va], f as [t' fn' args' va'].
    cbn in H. destruct H as (-> & -> & Hargs & Hva).
    pose proof (F2I_targs_snd Hargs) as Hsnd.
    cbn -[named_intrinsic_semantics]. rewrite (F2I_targs_fst Hargs).
    unfold named_intrinsic_semantics.
    assert (PASS : F2I_top (dl := dl) XD
              (CTree.trigger (E := @MCFGEtop PF) (B := @DrawB PF) (inr1 (inl1 (Intrinsic t' fn' args va))))
              (CTree.trigger (E := @MCFGEtop PI) (B := @DrawB PI) (inr1 (inl1 (Intrinsic t' fn' args' va'))))).
    { unfold CTree.trigger. apply F2I_top_vis.
      - cbn. repeat split; auto.
      - intros x. apply F2I_exc_total.
      - intros x y Hxy. apply F2I_top_ret. exact Hxy. }
    destruct (lookup_intrinsic fn') as [[] |];
      cbn -[pure_base_to_semantic pure_to_semantic at_sig llvm_va_start llvm_va_end llvm_va_copy];
      try exact PASS.
    - apply F2I_pure_to_semantic, I2F_at_sig, I2F_llvm_int_intrinsic, F2I_targs_snd_flip.
      exact Hargs.
    - pure_base_sig (@I2F_llvm_fabs dl).
    - pure_base_sig (@I2F_llvm_maxnum dl).
    - pure_base_sig (@I2F_llvm_minimum dl).
    - pure_base (@I2F_llvm_vellvm_internal_throw dl).
    - pure_base (@I2F_llvm_assume dl).
    - apply F2I_llvm_va_start; auto.
    - apply F2I_llvm_va_end.
    - apply F2I_llvm_va_copy; auto.
  Qed.

  (* every answer to the target is related to one to the source *)
  Lemma ans_top_total A B (e : @MCFGEtop PF A) (f : @MCFGEtop PI B) :
    @ask_top dl _ _ e f -> forall x, exists y, @ans_top dl _ _ e f x y.
  Proof.
    intros H.
    destruct e as [e | [e | [e | [[e | e] | [e | [e | [e | [e | e]]]]]]]];
      destruct f as [f | [f | [f | [[f | f] | [f | [f | [f | [f | f]]]]]]]];
      cbn in H; try contradiction;
      destruct e, f; cbn in H |- *; try contradiction; intros x;
      first [ apply F2I_dvalue_total | apply F2I_exc_total | apply F2I_opt_total
            | exists tt; exact I
            | (* the function a pointer calls *)
              exists x; reflexivity
            | (* an external call *)
              destruct x as [[] v];
              destruct (F2I_dvalue_total (dl := dl) v) as [y Hy];
              exists (tt, y); split; [exact I | exact Hy]
            | destruct x ].
  Qed.

  Theorem F2I_intrinsics_handlers_all : @F2I_intrinsics_handlers dl.
  Proof.
    intros A B e f H.
    pose proof (ans_top_total _ _ H) as TOT.
    assert (PASS : F2I_top (dl := dl) (@ans_top dl _ _ e f)
              (CTree.trigger (B := @DrawB PF) e) (CTree.trigger (B := @DrawB PI) f)).
    { unfold CTree.trigger. apply F2I_top_vis.
      - exact H.
      - exact TOT.
      - intros x y Hxy. apply F2I_top_ret. exact Hxy. }
    destruct e as [e | [e | e]]; destruct f as [f | [f | f]];
      cbn in H; try contradiction; try exact PASS.
    exact (@F2I_handle_intrinsics _ _ e f H).
  Qed.

End I2F.
