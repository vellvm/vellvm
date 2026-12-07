(** * The memory model, scheduled, is a function

    [memM_model] turns the choices of a memory computation into branches of
    the tree, and a scheduler ([mem_sched]) resolves them by [refine].  Here:
    the result is, up to strong bisimilarity, the outcome computed by the
    function [mem_run] ([Theory/MemoryProgress.v]).  So what is proved of
    [mem_run] — in particular that it is not stuck — holds of the trees of
    the executable semantics' memory handlers. *)

From Coinduction Require Import all.

From CTree Require Import
  CTree
  Eq
  Eq.Main.SBisim
  Interp.Fold
  Interp.FoldCTree.

From Vellvm Require Import
  Utils
  Syntax
  Params
  Semantics.EOU
  Semantics.DynamicValues
  Semantics.LLVMEvents
  Semantics.Interfaces.Memory
  Semantics.Implementations.Memory
  Semantics.Handlers.Memory
  Semantics.InterpretationStack
  Theory.Progress.MemoryProgress.

Import EquNotations.
Import SBisimNotations.

Section MemoryExec.
  Context {Pa : Params}.
  Context {E B D : Type -> Type}.
  Context `{FailureE -< E} `{UBE -< E} `{OOME -< E} `{MemB -< B}.

  (** The tree of an outcome. *)
  Definition out_tree {X} (o : mem_out X) : ctree E D (state * X) :=
    match o with
    | MO_ret σ x => Ret (σ, x)
    | MO_oom s => raiseOOM s
    | MO_ub s => raiseUB s
    | MO_err s => raise s
    | MO_stuck => Stuck
    end.

  Lemma refine_trigger_cast (g : B ~> ctree E D) {X} (e : E void) :
    refine g (trigger_cast' e : ctree E B X) ≃ (trigger_cast' e : ctree E D X).
  Proof.
    unfold trigger_cast'. rewrite refine_vis.
    unfold CTree.trigger. rewrite bind_vis.
    apply sbisim_vis_id; [constructor |].
    intros [].
  Qed.

  Lemma refine_stuck (g : B ~> ctree E D) {X} :
    refine g (Stuck : ctree E B X) ≅ Stuck.
  Proof. now rewrite unfold_refine. Qed.

  Variable ss : stack_sched.
  Variable g : B ~> ctree E D.
  Hypothesis g_mem : forall T (c : MemB T),
      g (subevent _ c) ≅ Ret (mem_answer ss c).

  Lemma refine_branch_mem {T X} (c : MemB T) (k : T -> ctree E B X) :
    refine g (CTree.bind (branch c) k) ≃ refine g (k (mem_answer ss c)).
  Proof.
    rewrite refine_bind. unfold branch.
    rewrite refine_br, g_mem, Equ.bind_ret_l, sbisim_guard, refine_ret, Equ.bind_ret_l.
    reflexivity.
  Qed.

  Theorem refine_memM_model : forall {X} (m : memM X) σ,
      refine g (memM_model m σ : ctree E B _) ≃ out_tree (mem_run ss m σ).
  Proof.
    intros X m. induction m as [x | s | s | s | | k IH | σ' k IH | c k IH];
      intros σ; cbn.
    - now rewrite refine_ret.
    - apply refine_trigger_cast.
    - apply refine_trigger_cast.
    - apply refine_trigger_cast.
    - now rewrite refine_stuck.
    - apply IH.
    - apply IH.
    - destruct c; cbn; try apply IH.
      all: rewrite refine_branch_mem; apply IH.
  Qed.

  (** Progress, for trees: the scheduled tree of a memory or intrinsic
      event run from a state with no ghost is the tree of an outcome that is
      not [MO_stuck] — a result in a state with no ghost, or one of the
      three visible failures. *)
  Theorem memory_event_progress : forall T (e : MemoryE T) σ,
      no_ghost_sched ss -> ghost_free σ ->
      exists o, out_ok (fun σ' _ => ghost_free σ') o /\
           refine g (memM_model (handle_memoryM e) σ : ctree E B _) ≃ out_tree o.
  Proof.
    intros. eexists; split; [| apply refine_memM_model].
    now apply mem_run_memory_progress.
  Qed.

  Theorem intrinsic_event_progress : forall T (e : IntrinsicE T) σ,
      no_ghost_sched ss -> ghost_free σ ->
      exists o, out_ok (fun σ' _ => ghost_free σ') o /\
           refine g (memM_model (handle_intrinsicM e) σ : ctree E B _) ≃ out_tree o.
  Proof.
    intros. eexists; split; [| apply refine_memM_model].
    now apply mem_run_intrinsic_progress.
  Qed.

End MemoryExec.

(** The scheduler of the executable semantics is such a [g]. *)
Lemma exec_sched_mem {Pa : Params} ss T (c : MemB T) :
  exec_sched ss (subevent _ c) ≅ Ret (mem_answer ss c).
Proof. reflexivity. Qed.
