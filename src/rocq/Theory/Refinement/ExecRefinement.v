(** * The executable semantics refines the model

    [interp_mcfg_exec] is [interp_mcfg] with its choices ([freeze]'s, and
    the memory model's addresses and provenances) resolved by a scheduler,
    so it is strongly simulated by it: every behaviour of the executable
    semantics is a behaviour of the model. *)

From CTree Require Import
  CTree
  Eq
  Eq.Main.SSim
  Eq.Main.SBisim
  Interp.Fold
  Interp.FoldStateT
  Interp.Refine.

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
  Semantics.Handlers
  Semantics.InterpretationStack
  Semantics.TopLevel.

Import SSimNotations.
Import SBisimNotations.

Section withParams.
  Context {Pa : Params} {Ob : ExtObs}.

  (** The scheduler answers each choice with one of its branches or, for a
      [Draw] at a type with no default value, not at all. *)
  Lemma exec_sched_ssim ss Z (c : ModelB Z) :
    exec_sched ss c ≲ (branch c : MCFGbot Z).
  Proof.
    destruct c as [c | c]; cbn.
    - destruct c as [dt]. cbn.
      destruct (default_dvalue_of_dtyp dt) as [s | s | s | v];
        try apply ssim_stuck.
      eapply ssim_br_r with (x := v).
      now apply ssim_ret.
    - unfold mem_sched. eapply ssim_br_r. now apply ssim_ret.
  Qed.

  (** Every behaviour of the executable semantics is one of the
      implementation by late binding, whose choices it resolves.  That
      the implementation refines the model, in which the provenance of
      an [inttoptr] pointer is the answer of an angel, is another
      statement, about the handlers of the memory
      (notes/vellvm-refinement.md, C36). *)
  Theorem interp_mcfg_exec_refines ss {R} (t : MCFGtop R) s :
    interp_mcfg_exec ss t s ≲ interp_mcfg_late t s.
  Proof.
    apply refine_ctree_ssim. intros. apply exec_sched_ssim.
  Qed.

  (** For a whole program. *)
  Corollary interpreter_gen_refines ss ret_typ entry arg_gen prog :
    interpreter_gen ss ret_typ entry arg_gen prog
    ≲ interp_mcfg_late (denote_gen ret_typ entry arg_gen prog)
        (late_init initial_fused_state).
  Proof. apply interp_mcfg_exec_refines. Qed.

  (** The executable semantics as one fold: scheduling commutes with the
      interpretation of events ([refine_interp_state], in the ctrees library), so
      [interp_mcfg_exec] is the interpreter whose handlers are those of the
      implementation with their choices resolved, and which resolves the choices of
      the denotation ([freeze]) as it meets them. *)
  Definition exec_h ss : MCFGEtop ~> stateT FusedL MCFGexec :=
    fun _ e s => refine (exec_sched ss) (stepping_h_late e s).

  Definition exec_g ss : DrawB ~> stateT FusedL MCFGexec :=
    fun _ c s => refine (exec_sched ss) (mbr (M := stateT FusedL MCFGbot) c s).

  Theorem interp_mcfg_exec_fold ss {R} (t : MCFGtop R) s :
    interp_mcfg_exec ss t s
    ≃ fold_state (exec_h ss) (exec_g ss) (interp_intrinsics t) s.
  Proof.
    apply refine_interp_state.
  Qed.

End withParams.
