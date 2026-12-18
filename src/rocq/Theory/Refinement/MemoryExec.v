(** * The memory model, scheduled, is a function

    [memM_model] turns the choices of a memory computation into branches of
    the tree, and a scheduler ([mem_sched]) resolves them by [refine].  Here:
    the result is, up to strong bisimilarity, the tree of the outcome
    computed by the function [mem_run].  An outcome is a result or one of
    the three visible failures: the scheduled memory model is never
    [Stuck]. *)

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

(** ** Running with a scheduler

    [mem_run ss m σ]: the outcome of [m] from [σ] when its choices are
    answered by the scheduler [mem_answer ss]. *)
Section MemRun.
  Context {Pa : Params} {Ob : ExtObs}.
  Existing Instance MemoryModelPrimitivesV.

  Variant mem_out (X : Type) : Type :=
    | MO_ret (σ : state) (x : X)
    | MO_oom (s : string)
    | MO_ub (s : string)
    | MO_err (s : string).
  Arguments MO_ret {X}.
  Arguments MO_oom {X}.
  Arguments MO_ub {X}.
  Arguments MO_err {X}.

  Fixpoint mem_run (ss : stack_sched) {X} (m : memM X) (σ : state) : mem_out X :=
    match m with
    | Mret x => MO_ret σ x
    | Moom s => MO_oom s
    | Mub s => MO_ub s
    | Merr s => MO_err s
    | Mget k => mem_run ss (k σ) σ
    | Mput σ' k => mem_run ss (k tt) σ'
    | Mchoose (Cnext_key size align) k =>
        let mem := σ.(state_memory_stack).(Memory_stack_memory) in
        mem_run ss (k (proj1_sig (mem_answer ss (NextKey mem size align)))) σ
    | Mchoose (Cplace pk size align) k =>
        let mem := σ.(state_memory_stack).(Memory_stack_memory) in
        mem_run ss (k (proj1_sig (mem_answer ss (Place pk mem size align)))) σ
    | Mchoose Cfresh_prov k =>
        let p := proj1_sig (mem_answer ss (FreshProv σ.(state_provenance))) in
        mem_run ss (k p) (with_provenance σ p)
    | Mangel Aexposed_prov k =>
        let v := proj1_sig (mem_answer ss (FreshProv σ.(state_provenance))) in
        mem_run ss (k (Datatypes.Some v)) (with_prov_variable σ v)
    end.

End MemRun.

Arguments MO_ret {Pa X}.
Arguments MO_oom {Pa X}.
Arguments MO_ub {Pa X}.
Arguments MO_err {Pa X}.

Section MemoryExec.
  Context {Pa : Params} {Ob : ExtObs}.
  Context {E B D : Type -> Type}.
  Context `{FailureE -< E} `{UBE -< E} `{OOME -< E} `{MemB -< B}.

  (** The tree of an outcome. *)
  Definition out_tree {X} (o : mem_out X) : ctree E D (state * X) :=
    match o with
    | MO_ret σ x => Ret (σ, x)
    | MO_oom s => raiseOOM s
    | MO_ub s => raiseUB s
    | MO_err s => raise s
    end.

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

  Theorem refine_memM_model : forall {X} (m : memM X) σ,
      refine g (memM_model m σ : ctree E B _) ≃ out_tree (mem_run ss m σ).
  Proof.
    intros X m. induction m as [x | s | s | s | k IH | σ' k IH | c k IH | a k IH];
      intros σ; cbn.
    - now rewrite refine_ret.
    - apply refine_trigger_cast.
    - apply refine_trigger_cast.
    - apply refine_trigger_cast.
    - apply IH.
    - apply IH.
    - destruct c; cbn; rewrite refine_branch_mem; apply IH.
    - destruct a; cbn. rewrite refine_branch_mem; apply IH.
  Qed.

End MemoryExec.

(** The scheduler of the executable semantics is such a [g]. *)
Lemma exec_sched_mem {Pa : Params} {Ob : ExtObs} ss T (c : MemB T) :
  exec_sched ss (subevent _ c) ≅ Ret (mem_answer ss c).
Proof. reflexivity. Qed.
