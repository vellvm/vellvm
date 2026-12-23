(** * The implementation against the model: the handlers

    The pairing of C36: the target is the implementation of the angel
    by late binding ([interp_mcfg_late], with the table of candidates
    beside the model's memory state), the source is the model
    ([interp_mcfg]).  The two are instances of one fused pass, so this
    is Theory/HandlersMonotone.v at the implementation's instance: the
    globals, the locals, the stack and the pass are proved there.

    What is left is asked of the world, as hypotheses of the section:
    a relation [SRL w] between the implementation's memory state and
    the model's, and that the implementation's handlers of the memory
    and of its intrinsics refine the model's for it ([memory_lateK],
    [intrinsic_lateK]); and the external calls, as in
    Theory/HandlersMonotone.v ([fused_ext_lateK]).  The first two are
    the content of C36, and are for the angel's world
    (ImplRefinesModel.v). *)

From Stdlib Require Import List String ZArith.
From CTree Require Import CTree Eq Eq.WSim Interp.Fold.
From ITree Require Import Basics.Basics Basics.HeterogeneousRelations.
From Vellvm Require Import
  Utils Syntax Params EOU
  Interfaces.Memory Implementations.Memory
  Semantics.DynamicValues Semantics.LLVMEvents Semantics.Handlers
  Semantics.Handlers.MemoryLate
  Semantics.Denotation Semantics.InterpretationStack
  Theory.Refinement.InterpRefinement
  Theory.ValueRefinement
  Theory.DenotationRelations Theory.HandlersMonotone
  Theory.MemRel.MemRel Theory.MemRel.MemRelModel.

From Vellvm Require Import Theory.WSimK.WSimK.
From Vellvm Require Import Theory.World Theory.DenotationRelations Theory.DenotationRules Theory.HandlersMonotone.
From Vellvm Require Import
  Theory.ImplRefinesModel.LateRel.

Existing Instance MemoryModelStateV.
Existing Instance MemoryModelPrimitivesV.

From Vellvm Require Import Theory.RefTotal.
Section LateK.
  Context {Pa : Params} {Ob : ExtObs}.
  Variable K : world.
  Context {KL : world_laws K}.


  Variable ask_call : K -> forall [A B], ExternalCallE obs A -> ExternalCallE obs B -> Prop.
  Variable rcv_call :
    K -> forall [A B], ExternalCallE obs A -> ExternalCallE obs B -> A -> B -> K -> Prop.

  (* the implementation's memory state against the model's *)
  Variable SRL : K -> LateS -> state -> Prop.

  (** ** The events: the target has none of the angel's *)

  Definition ask_lateK (w : K) [A B] (e : MCFGEbot obs A) (f : MCFGEmodel B) : Prop :=
    match f with inl1 _ => False | inr1 f => ask_extK K ask_call w e f end.

  Definition rcv_lateK (w : K) [A B] (e : MCFGEbot obs A) (f : MCFGEmodel B)
    (x : A) (y : B) (w' : K) : Prop :=
    match f with inl1 _ => False | inr1 f => rcv_extK K rcv_call w e f x y w' end.

  Definition mono_lateK {X Y} (RR : K -> rel X Y) (w : K)
    (t : MCFGbot X) (s : MCFGmodel Y) : Prop :=
    mono_tgtK K (F' := MCFGEbot obs) ask_lateK rcv_lateK (@oom_ext Pa Ob) (@no_ang _) RR w t s.

  (** ** From the relation on computations to the handlers

      The implementation's handler resolves the event against the
      table and runs the model's computation for the event it gets.  So
      it refines the model's handler when the two computations are
      related by [late_rel], from the table after the resolution, with
      a postcondition that gives a later world. *)

  Definition late_post (w : K) {X Y} (RA : K -> rel X Y)
    : state -> Candidates -> X -> state -> Y -> Prop :=
    fun σ1 tb x1 σ2 x2 => exists w', ext K w w' /\ SRL w' (σ1, tb) σ2 /\ RA w' x1 x2.

  Lemma late_run_relK {X Y} (RA : K -> rel X Y) w (m' : memM X) (m : memM Y) σ' tb σ :
    late_rel (late_post w RA) m' σ' tb m σ ->
    mono_lateK (st_refK K SRL w RA) w
      (CTree.bind (late_run (memM_tree late_reading m') tb σ')
         (fun r => Ret ((fst r, fst (snd r)), snd (snd r))))
      (memM_angel (E := MCFGEmodel) (B := ModelB) m σ).
  Proof.
    intros H. unfold mono_lateK, mono_tgtK.
    eapply wsimK_Seq_r; [apply equ_Seq_active; apply Equ.bind_ret_r |].
    eapply wsimK_bind
      with (SS := fun w' (a : state * (Candidates * X)) (b : state * Y) =>
                    SRL w' (fst a, fst (snd a)) (fst b) /\ ext K w w' /\ RA w' (snd (snd a)) (snd b));
      [apply (ext_trans KL) | |].
    - intros w1 [σ1 [tb1 x]] [σ2 y] (HS & EX & HR). cbn in *.
      apply wsimK_ret; [apply (ext_refl KL) |]. cbn. repeat split; assumption.
    - eapply (late_rel_adequateK (ext_refl KL) (ext_trans KL)) with (Φ := late_post w RA);
        [| | | | | | exact H]; cbn; auto; try (intros; exact I); try (intros ? []; fail).
      intros ? ? ? ? ? (w' & EX & HS & HR). exists w'. cbn. repeat split; assumption.
  Qed.

  Lemma late_memory_relK {A B} (RA : K -> rel A B) w (e : MemoryE A) (f : MemoryE B) σ' tb σ :
    late_rel (late_post w RA)
      (handle_memoryM (fst (resolve_memory tb σ' e))) σ' (snd (resolve_memory tb σ' e))
      (handle_memoryM f) σ ->
    mono_lateK (st_refK K SRL w RA) w
      (late_memory e (σ', tb))
      (handle_memory (E := MCFGEmodel) (B := ModelB) memM_angel f σ).
  Proof.
    intros H. unfold late_memory, handle_memory.
    destruct (resolve_memory tb σ' e) as [e1 tb1]. cbn in H.
    eapply wsimK_Seq_l; [| apply late_run_relK; exact H].
    apply equ_Seq_active. upto_bind_eq. intros [σ1 [tb2 x]]. reflexivity.
  Qed.

  Lemma late_intrinsic_relK {A B} (RA : K -> rel A B) w
    (e : IntrinsicE A) (f : IntrinsicE B) σ' tb σ :
    late_rel (late_post w RA)
      (handle_intrinsicM (fst (resolve_intrinsic tb σ' e))) σ' (snd (resolve_intrinsic tb σ' e))
      (handle_intrinsicM f) σ ->
    mono_lateK (st_refK K SRL w RA) w
      (late_intrinsic e (σ', tb))
      (handle_intrinsic (E := MCFGEmodel) (B := ModelB) memM_angel f σ).
  Proof.
    intros H. unfold late_intrinsic, handle_intrinsic.
    destruct (resolve_intrinsic tb σ' e) as [e1 tb1]. cbn in H.
    eapply wsimK_Seq_l; [| apply late_run_relK; exact H].
    apply equ_Seq_active. upto_bind_eq. intros [σ1 [tb2 x]]. reflexivity.
  Qed.

  (** ** What is asked of the world *)

  Hypothesis memory_lateK : forall w A B (e : MemoryE A) (f : MemoryE B) m' m,
      ask_Memory (RP K w) (RG K w) e f -> SRL w m' m ->
      mono_lateK (st_refK K SRL w (fun w' => ans_Memory (RP K w') (RG K w') e f)) w
        (late_memory e m')
        (handle_memory (E := MCFGEmodel) (B := ModelB) memM_angel f m).

  Hypothesis intrinsic_lateK : forall w A B (e : IntrinsicE A) (f : IntrinsicE B) m' m,
      ask_Intrinsic (RP K w) e f -> SRL w m' m ->
      mono_lateK (st_refK K SRL w (fun w' => ans_Intrinsic (RP K w') e f)) w
        (late_intrinsic e m')
        (handle_intrinsic (E := MCFGEmodel) (B := ModelB) memM_angel f m).

  Hypothesis fused_ext_lateK :
    forall w A B (e : ExternalCallE unit A) (f : ExternalCallE unit B) σ' σ,
      ask_ExternalCall (RP K w) Ro_top e f -> fused_refK K SRL w σ' σ ->
      mono_lateK (hres K SRL w (fun w' => ans_ExternalCall (RP K w') e f)) w
        (fused_ext fst late_upd e σ') (fused_ext (fun σ => σ) (fun σ _ => σ) f σ).

  (** The implementation against the model: C36, at a world, from what
      is asked of the memory. *)
  Theorem interp_mcfg_lateK {X Y} (RR : K -> rel X Y) w
    (t : MCFGtop X) (s : MCFGtop Y) σ' σ :
    mono_topK K RR w t s -> fused_refK K SRL w σ' σ ->
    mono_lateK (res_refK K SRL RR) w (interp_mcfg_late t σ') (interp_mcfg s σ).
  Proof.
    intros SIM HRs. unfold mono_lateK, interp_mcfg_late.
    eapply mono_fusedK with (view' := fst) (upd' := late_upd)
      (hmem' := fun T e => late_memory e) (hintr' := fun T e => late_intrinsic e);
      try eassumption.
    - intros w0 A B e f H. exact H.
    - intros Z e O. exact O.
    - intros Z e [].
  Qed.

End LateK.
