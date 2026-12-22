(** * The choices of the memory model under a scheduler

    A scheduler ([mem_sched]) resolves the branches of the memory model
    by [refine].  Here: what [refine] does to a failure and to a branch
    of the memory. *)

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
  Semantics.InterpretationStack.

Import EquNotations.
Import SBisimNotations.

Section MemoryExec.
  Context {Pa : Params} {Ob : ExtObs}.
  Context {E B D : Type -> Type}.
  Context `{FailureE -< E} `{UBE -< E} `{OOME -< E} `{MemB -< B}.

  Lemma refine_trigger_cast (g : B ~> ctree E D) {X} (e : E void) :
    refine g (trigger_cast' e : ctree E B X) ≃ (trigger_cast' e : ctree E D X).
  Proof.
    unfold trigger_cast'. rewrite refine_vis.
    unfold CTree.trigger. rewrite bind_vis.
    apply sbisim_vis_id; [constructor |].
    intros [].
  Qed.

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

End MemoryExec.

(** The scheduler of the executable semantics is such a [g]. *)
Lemma exec_sched_mem {Pa : Params} {Ob : ExtObs} ss T (c : MemB T) :
  exec_sched ss (subevent _ c) ≅ Ret (mem_answer ss c).
Proof. reflexivity. Qed.
