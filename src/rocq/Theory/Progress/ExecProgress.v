(** * Progress of the executable semantics

    The executable semantics never reaches [Stuck].

    [Stuck] is "no behaviour"; the model has it in two places: an access
    through a ghost pointer, and a [freeze] whose drawn value is rejected.
    The executable semantics makes no ghost and draws the default value,
    which is accepted ([default_dvalue_draw_ok]).

    The statement is [NoStuck.nostuck]: no [Stuck] node is reachable.  It
    does not say that the tree is productive (see [NoStuck]). *)

From Stdlib Require Import
  ZArith
  List
  String.

From CTree Require Import
  CTree
  Eq
  Interp.Fold
  Interp.FoldCTree
  Interp.FoldStateT.

From ITree Require Import
  Basics.Basics.
Import Basics.Monads.

From Vellvm Require Import
  Utils
  Syntax
  Params
  Semantics.EOU
  Semantics.DynamicValues
  Semantics.LLVMEvents
  Semantics.Operations
  Semantics.IntrinsicsDefinitions
  Semantics.Interfaces.Memory
  Semantics.Implementations.Memory
  Semantics.Handlers
  Semantics.InterpretationStack
  Semantics.TopLevel
  Theory.FreezeFacts
  Theory.Progress.MemoryProgress.

From CTree Require Import
  Interp.NoStuck.

Import EquNotations.

Section withParams.
  Context {Pa : Params}.
  Existing Instance MemoryModelPrimitivesV.

  (** ** The answers of the executable scheduler *)

  (* [freeze]: the default value of the type, if it has one *)
  Definition ch_draw : forall Y, DrawB Y -> Datatypes.option Y :=
    fun Y '(Draw dt) =>
      match default_dvalue_of_dtyp dt with
      | raise_ret v => Datatypes.Some v
      | _ => Datatypes.None
      end.

  Definition ch_model (ss : stack_sched) : forall Y, ModelB Y -> Datatypes.option Y :=
    fun Y c =>
      match c with
      | inl1 c => @ch_draw _ c
      | inr1 c => Datatypes.Some (mem_answer ss c)
      end.

  (* the executable semantics has no choice left *)
  Definition ch_none : forall Y, void1 Y -> Datatypes.option Y :=
    fun Y c => match c with end.

  Lemma exec_sched_answer ss Y (c : ModelB Y) x :
    @ch_model ss _ c = Datatypes.Some x ->
    nostuck ch_none (eq x) (exec_sched ss c).
  Proof.
    revert x. destruct c as [[dt] | c]; intros x; cbn.
    - destruct (default_dvalue_of_dtyp dt); try discriminate.
      intros [= <-]. now apply nostuck_ret.
    - intros [= <-]. unfold mem_sched. now apply nostuck_ret.
  Qed.

  (** ** [freeze]

      The value drawn by the scheduler is the default of the type, which
      the model accepts ([default_dvalue_draw_ok]): the filter after the
      choice is passed. *)
  Lemma draw_value_nostuck {E} `{FailureE -< E} dt :
    nostuck ch_draw (fun _ => True) (draw_value dt : ctree E DrawB dvalue).
  Proof.
    unfold draw_value, draw.
    destruct (default_dvalue_of_dtyp dt) eqn:DEF;
      try (apply nostuck_vis; intros []).
    match type of DEF with
    | _ = raise_ret ?x => eapply nostuck_bind with (S := eq x)
    end.
    - apply nostuck_branch. cbn. now rewrite DEF.
    - intros ? <-. rewrite (default_dvalue_draw_ok _ DEF).
      now apply nostuck_ret.
  Qed.

  (** ** The pass for pure intrinsics

      It answers no choice and adds none: the choices of the tree are
      passed on. *)

  Ltac nsg :=
    repeat (cbn;
            match goal with
            | |- forall _, _ => intros
            | |- nostuck _ _ (Ret _) => apply nostuck_ret; cbn; auto
            | |- nostuck _ _ (trigger_cast' _) => apply nostuck_vis; intros []
            | |- nostuck _ _ (Vis _ _) => apply nostuck_vis
            | |- nostuck _ _ (trigger _) => apply nostuck_vis
            | |- nostuck _ _ (raise _) => apply nostuck_vis; intros []
            | |- nostuck _ _ (raiseUB _) => apply nostuck_vis; intros []
            | |- nostuck _ _ (raiseOOM _) => apply nostuck_vis; intros []
            | |- nostuck _ _ (CTree.bind _ _) => eapply nostuck_bind_weak
            | |- nostuck _ _ (match ?x with _ => _ end) => destruct x
            | |- nostuck _ _ (let (_, _) := ?x in _) => destruct x
            end).

  Lemma nostuck_EOU_to_ctree {X} (x : EOU X) :
    nostuck ch_draw (fun _ => True) (EOU_to_ctree x : MCFGtop X).
  Proof. destruct x; nsg. Qed.

  Lemma intrinsic_semantics_nostuck t name
    (f : list dvalue -> Datatypes.option ptr -> MCFGtop (dvalue + dvalue)) args va :
    named_intrinsic_semantics t name = Datatypes.Some f ->
    nostuck ch_draw (fun _ => True) (f args va).
  Proof.
    unfold named_intrinsic_semantics.
    destruct (lookup_intrinsic name) as [fam |]; [| discriminate].
    destruct fam; cbn; intros [= <-];
      unfold pure_base_to_semantic, pure_to_semantic;
      try apply nostuck_EOU_to_ctree.
    - unfold llvm_va_start, store. nsg.
    - unfold llvm_va_end. nsg.
    - unfold llvm_va_copy, load, store. nsg.
  Qed.

  Lemma interp_intrinsics_nostuck {R} (Q : R -> Prop) (t : MCFGtop R) :
    nostuck ch_draw Q t ->
    nostuck ch_draw Q (interp_intrinsics t).
  Proof.
    intros Ht. unfold interp_intrinsics, interp.
    eapply (nostuck_fold_ctree ch_draw ch_draw); [| | exact Ht].
    - intros Y e.
      eapply nostuck_bind_weak;
        [| intros; apply nostuck_step, nostuck_ret; exact I].
      destruct e as [e | [e | e]]; cbn.
      + unfold E_trigger. nsg.
      + destruct e as [t' fname args varargs]. cbn.
        destruct (named_intrinsic_semantics t' fname) eqn:SEM.
        * eapply intrinsic_semantics_nostuck; eassumption.
        * cbn. nsg.
      + unfold F_trigger. nsg.
    - intros Y c x H. now apply nostuck_branch.
  Qed.

  (** ** The model's handlers, under those answers *)

  Section Model.
    Variable ss : stack_sched.
    Hypothesis NG : no_ghost_sched ss.

    #[local] Abbreviation chm := (ch_model ss).

    Lemma nostuck_trigger_cast {X} (Q : X -> Prop) (e : MCFGEbot void) :
      nostuck chm Q (trigger_cast' e : MCFGbot X).
    Proof. apply nostuck_vis. intros []. Qed.

    (* The memory monad: [safe] says that no answer but a ghost leads to
       [Mstuck]; the scheduler's answers are not ghosts. *)
    Lemma nostuck_memM_model {X} (Q : state -> X -> Prop) (m : memM X) σ :
      safe Q σ m ->
      nostuck chm (fun sx => Q (fst sx) (snd sx)) (memM_model m σ : MCFGbot _).
    Proof.
      induction 1; cbn.
      - now apply nostuck_ret.
      - apply nostuck_trigger_cast.
      - apply nostuck_trigger_cast.
      - apply nostuck_trigger_cast.
      - assumption.
      - assumption.
      - eapply nostuck_bind with (S := eq (mem_answer ss (NextKey _ size align))).
        + eapply nostuck_br; [reflexivity | now apply nostuck_ret].
        + intros ? <-. apply H0.
      - eapply nostuck_bind with (S := eq (mem_answer ss (Place pk _ size align))).
        + eapply nostuck_br; [reflexivity | now apply nostuck_ret].
        + intros ? <-. apply H0. now apply mem_answer_not_a_ghost.
      - eapply nostuck_bind with (S := eq (mem_answer ss (FreshProv _))).
        + eapply nostuck_br; [reflexivity | now apply nostuck_ret].
        + intros ? <-. apply H0.
      - assumption.
    Qed.

    (* The state invariant: no ghost in the memory. *)
    Definition gf_fused (s : FusedS) : Prop := ghost_free (fst s).

    Ltac ns :=
      repeat (cbn;
              match goal with
              | |- forall _, _ => intros
              | |- nostuck _ _ (Ret _) => apply nostuck_ret; cbn; auto
              | |- nostuck _ _ (trigger_cast' _) => apply nostuck_trigger_cast
              | |- nostuck _ _ (Vis _ _) => apply nostuck_vis
              | |- nostuck _ _ (trigger _) => apply nostuck_vis
              | |- nostuck _ _ (raise _) => apply nostuck_trigger_cast
              | |- nostuck _ _ (raiseUB _) => apply nostuck_trigger_cast
              | |- nostuck _ _ (raiseOOM _) => apply nostuck_trigger_cast
              | |- nostuck _ _ (CTree.bind _ _) => eapply nostuck_bind_weak
              | |- nostuck _ _ (match ?x with _ => _ end) => destruct x
              | |- nostuck _ _ (let (_, _) := ?x in _) => destruct x
              end).

    Lemma handler_nostuck Y (e : MCFGEtop Y) s :
      gf_fused s ->
      nostuck chm (fun sx => gf_fused (fst sx)) (interp_vellvm_h e s).
    Proof.
      unfold gf_fused. destruct s as [m [ls g]]. cbn. intros GF.
      destruct e as [e | [e | [e | [[e | e] | [e | [e | [e | [e | [e | e]]]]]]]]].
      all: cbn.
      all: unfold fused_trigger, fused_intrinsic, fused_global, fused_local,
             fused_stack, fused_memory, on_mem, on_genv, on_ls.
      - ns.
      - eapply nostuck_bind;
          [apply nostuck_memM_model, handle_intrinsicM_safe; exact GF |].
        intros [m' r] GF'. ns.
      - unfold handle_global_debug, handle_global, update_globals_ref. ns.
      - unfold handle_local_stack, handle_local_debug, handle_local, update_locals_ref. ns.
      - unfold handle_stack. ns.
      - eapply nostuck_bind;
          [apply nostuck_memM_model, handle_memoryM_safe; exact GF |].
        intros [m' r] GF'. ns.
      - ns.
      - ns.
      - ns.
      - ns.
      - ns.
    Qed.

    (* The handler the model runs: a step after each event. *)
    Lemma stepping_nostuck Y (e : MCFGEtop Y) s :
      gf_fused s ->
      nostuck chm (fun sx => gf_fused (fst sx)) (stepping_h e s).
    Proof.
      intros GF. unfold stepping_h.
      eapply nostuck_bind; [apply handler_nostuck, GF |].
      intros x Hx. apply nostuck_step, nostuck_ret, Hx.
    Qed.

    (* A choice of the tree being interpreted is passed on as it is. *)
    Lemma draw_nostuck Y (c : DrawB Y) x s :
      @ch_draw _ c = Datatypes.Some x ->
      nostuck chm (fun sy => fst sy = s /\ snd sy = x)
        (mbr (M := stateT FusedS MCFGbot) c s).
    Proof.
      intros H. unfold mbr, MonadBr_stateT. cbn.
      eapply nostuck_bind with (S := eq x).
      - apply nostuck_branch. exact H.
      - intros ? <-. apply nostuck_ret. auto.
    Qed.

    (** The model, followed along the scheduler's answers. *)
    Lemma interp_state_nostuck {R} (Q : R -> Prop) (t : ctree MCFGEtop DrawB R) s :
      nostuck ch_draw Q t ->
      gf_fused s ->
      nostuck chm (fun sx => gf_fused (fst sx) /\ Q (snd sx))
        (interp_state stepping_h t s).
    Proof.
      intros Ht Is.
      apply (nostuck_fold_state ch_draw chm stepping_h
               (fun _ c => mbr (M := stateT FusedS MCFGbot) c) gf_fused
               stepping_nostuck).
      - intros Y c x s' _ H. now apply draw_nostuck.
      - exact Ht.
      - exact Is.
    Qed.

    (** The executable semantics. *)
    Theorem interp_mcfg_exec_nostuck {R} (Q : R -> Prop) (t : MCFGtop R) s :
      nostuck ch_draw Q t ->
      gf_fused s ->
      nostuck ch_none (fun sx => gf_fused (fst sx) /\ Q (snd sx))
        (interp_mcfg_exec ss t s).
    Proof.
      intros Ht Is. unfold interp_mcfg_exec, interp_mcfg.
      apply (nostuck_fold_ctree chm ch_none
               (fun _ e => CTree.trigger e) (exec_sched ss)).
      - intros Y e. apply nostuck_vis. intros; now apply nostuck_ret.
      - intros Y c x H. now apply exec_sched_answer.
      - apply interp_state_nostuck; [now apply interp_intrinsics_nostuck | exact Is].
    Qed.

    (** From the initial state. *)
    Lemma initial_gf_fused : gf_fused initial_fused_state.
    Proof. apply initial_state_ghost_free. Qed.

    Theorem interpreter_gen_nostuck ret_typ entry arg_gen prog :
      nostuck ch_draw (fun _ => True) (denote_gen ret_typ entry arg_gen prog) ->
      nostuck ch_none (fun _ => True) (interpreter_gen ss ret_typ entry arg_gen prog).
    Proof.
      intros H. unfold interpreter_gen.
      eapply nostuck_True.
      apply interp_mcfg_exec_nostuck; [exact H | apply initial_gf_fused].
    Qed.

  End Model.

End withParams.
