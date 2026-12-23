(** * The interpreter refines the model

    [late_refines_model_main] (ImplRefinesModel.v) is a simulation at
    the angel's world.  Here the angel's world is forgotten, for the
    lens under which an external call sees nothing of the state: the
    implementation by late binding refines the model at the world
    [unit] ([wsim_unit]), where the label relation says nothing of the
    answers of the angel, and so does the interpreter, which is the
    implementation with its choices resolved
    ([interpreter_gen_refines]).

    The two proofs go through [wsim] of the ctrees library
    (Theory/WSimK/WSimKForget.v): forgetting a world gives it
    ([wsimK_wsim]), and so does the composition with the strong
    simulation of the interpreter ([ssim_wsim_trans]).

    It rests on what [late_refines_model_main] rests on: the
    hypothesis about the lifetime markers
    (notes/series-x-design-log.md, entry 24). *)

From Stdlib Require Import List ZArith String Lia Bool.
From ITree Require Import Basics.HeterogeneousRelations.
From CTree Require Import CTree Eq Eq.WSim Interp.Fold Interp.WSimRec.
From Vellvm Require Import
  Utils Syntax Params EOU DynamicValues
  Semantics.LLVMEvents Semantics.Interfaces.Memory
  Semantics.Implementations.Memory Semantics.Handlers.Memory Semantics.Handlers.MemoryLate
  Theory.ValueRefinement Theory.PointerRefinement
  Theory.DenotationRelations Semantics.IntrinsicsDefinitions.
From Vellvm Require Import Semantics.Handlers Semantics.InterpretationStack Semantics.TopLevel
  Theory.HandlersMonotone Theory.Refinement.InterpRefinement Theory.Refinement.ExecRefinement.
From Vellvm Require Import Theory.WSimK.WSimK Theory.WSimK.WSimKForget.
From Vellvm Require Import Theory.World Theory.DenotationRelations Theory.DenotationRules Theory.HandlersMonotone Theory.TopLevelMonotone.
From Vellvm Require Import
  Theory.ImplRefinesModel.ProvenanceLaws
  Theory.ImplRefinesModel.LateRel
  Theory.ImplRefinesModel.HandlersLate
  Theory.ImplRefinesModel.HeapObject
  Theory.ImplRefinesModel.AngelWorld
  Theory.ImplRefinesModel.LockstepMemory
  Theory.ImplRefinesModel.MemoryEventsLate
  Theory.ImplRefinesModel.IntrinsicsLate
  Theory.ImplRefinesModel.ImplRefinesModel.

Import ListNotations.

Existing Instance MemoryModelStateV.
Existing Instance MemoryModelPrimitivesV.


Section Bottom.
  Context {Pa : Params}.
  Context {PL : ProvenanceLaws (P := PROV)}.
  #[local] Existing Instance no_obs.

  Notation i32 := (DTYPE_I 32%positive).

  (** ** The labels, with no world

      Without a world, two pointers are related when they are one
      address: that is what the relation on pointers of every world of
      the angel says of them, besides what it says of their
      provenances.  Questions are related at that relation.  Of the
      two results only the values that [main] returns are related.

      An answer to an external call is the same answer on the two
      sides: that is related at every world, the relation on pointers
      of the angel's world being reflexive.  The model's own event,
      the question to the angel, is related to nothing: it is angelic,
      and the simulation answers it. *)
  Definition same_addr (p' p : ptr) : Prop := ptr_to_int p' = ptr_to_int p.

  Lemma ptr_relK_same_addr w p' p : ptr_relK w p' p -> same_addr p' p.
  Proof. intros [H _]. exact H. Qed.

  Definition ask_bottom [A B] (e : MCFGEbot obs A) (f : MCFGEmodel B) : Prop :=
    match f with
    | inl1 _ => False
    | inr1 f =>
        sum_ask (ask_ExternalCall same_addr (fun _ _ => True))
          (sum_ask (@ask_any OOME)
             (sum_ask (ask_Exc same_addr)
                (sum_ask (@ask_any UBE) (@ask_any FailureE)))) e f
    end.

  Lemma ask_bottom_at w A B (e : MCFGEbot obs A) (f : MCFGEmodel B) :
    ask_lateK angel_world ask_call0 w e f -> ask_bottom e f.
  Proof.
    destruct f as [f | f]; [intros [] |].
    destruct e as [e | [e | [e | [e | e]]]], f as [f | [f | [f | [f | f]]]];
      cbn; try (intros []; fail); auto.
    - apply ask_ExternalCall_sub, ptr_relK_same_addr.
    - apply ask_Exc_sub, ptr_relK_same_addr.
  Qed.

  Definition rcv_bottom [A B] (e : MCFGEbot obs A) (f : MCFGEmodel B) : A -> B -> Prop :=
    match f with
    | inl1 _ => fun _ _ => False
    | inr1 f =>
        sum_rcv (@ans_ExternalCall_same _ obs)
          (sum_rcv (@ans_none OOME OOME)
             (sum_rcv (@ans_none _ _)
                (sum_rcv (@ans_none UBE UBE) (@ans_none FailureE FailureE)))) e f
    end.

  Definition L_bottom : lrel (MCFGEbot obs) MCFGEmodel (ResL dvalue) (Res dvalue) :=
    {| RR := fun a b => ref_to same_addr i32 (snd a) (snd b);
       Rask := ask_bottom;
       Rrcv := rcv_bottom |}.

  Lemma rcv_bottom_ex w A B (e : MCFGEbot obs A) (f : MCFGEmodel B) x y w' :
    rcv_lateK angel_world rcv_call0 w e f x y w' -> exists y', rcv_bottom e f x y'.
  Proof.
    destruct f as [f | f]; [intros [] |].
    destruct e as [e | [e | [e | [e | e]]]], f as [f | [f | [f | [f | f]]]];
      cbn; try (intros []; fail).
    destruct e, f; unfold rcv_call0; cbn; try (intros []; fail); try (intros [_ []]; fail);
      intros H.
    - exists x. reflexivity.
    - exists y. exact I.
    - exists y. exact I.
  Qed.

  Lemma rcv_bottom_back w A B (e : MCFGEbot obs A) (f : MCFGEmodel B) x y :
    rcv_bottom e f x y -> exists w', rcv_lateK angel_world rcv_call0 w e f x y w'.
  Proof.
    destruct f as [f | f]; [intros [] |].
    destruct e as [e | [e | [e | [e | e]]]], f as [f | [f | [f | [f | f]]]];
      cbn; try (intros []; fail).
    destruct e, f; cbn; try (intros []; fail); intros H; exists w.
    - subst y. split; [reflexivity |]. destruct x as [xo xv]. cbn.
      split; [reflexivity |]. split; [apply dvalue_refine_refl, ptr_relK_refl | auto].
    - split; [reflexivity | exact I].
    - split; [reflexivity | exact I].
  Qed.

  (** ** C36, at the world [unit] *)

  Hypothesis marker_named : forall w t name args' args va' va,
      lookup_intrinsic name = Some Intr_lifetime_start
      \/ lookup_intrinsic name = Some Intr_lifetime_end ->
      ask_Intrinsic (ptr_relK w) (Intrinsic t name args' va') (Intrinsic t name args va) ->
      forall p' p, In (DVALUE_Base (DVALUE_Pointer p')) (List.map snd args') ->
              In (DVALUE_Base (DVALUE_Pointer p)) (List.map snd args) -> p' = p.

  (** The implementation by late binding refines the model. *)
  Theorem late_refines_model_bottom args prog :
    wsim_unit L_bottom (@oom_ext Pa no_obs) ub_bot (@no_ang _) ang_bot
      (Active (interp_mcfg_late
                 (denote_gen i32 (Name "main") (build_main_args args) prog)
                 (late_init initial_fused_state)))
      (Active (model_gen i32 (Name "main") (build_main_args args) prog)).
  Proof.
    apply wsim_wsim_unit. eapply wsimK_wsim;
      [| | | | exact (late_refines_model_main marker_named ext_late_no_obs args prog)].
    - intros w a b [_ H]. eapply ref_to_sub; [apply ptr_relK_same_addr | exact H].
    - intros w A B e f H. eapply ask_bottom_at. exact H.
    - intros w A B e f x y w' H. eapply rcv_bottom_ex. exact H.
    - intros w A B e f x y H. now apply rcv_bottom_back.
  Qed.

  (** The interpreter refines the model: it is the implementation with
      its choices resolved by a scheduler. *)
  Corollary interpreter_refines_model ss args prog :
    wsim_unit L_bottom (@oom_ext Pa no_obs) ub_bot (@no_ang _) ang_bot
      (Active (interpreter_gen ss i32 (Name "main") (build_main_args args) prog))
      (Active (model_gen i32 (Name "main") (build_main_args args) prog)).
  Proof.
    apply wsim_wsim_unit.
    eapply ssim_wsim_trans; [| apply wsim_unit_wsim, late_refines_model_bottom].
    apply interpreter_gen_refines.
  Qed.
End Bottom.
