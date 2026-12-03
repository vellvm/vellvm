(* begin hide *)
From ITree Require Import
     Basics.CategoryOps.

From CTree Require Import
     CTree
     Interp.Fold.

From ExtLib Require Import
     Structures.Monads.

From Vellvm Require Import
     Utils
     Semantics.LLVMEvents
     Semantics.DynamicValues
     Params
     Interfaces.Memory
     Implementations.Memory.

From Vellvm Require Import
  Handlers.

Import MonadNotation.
#[local] Abbreviation stateT := ITree.Basics.Basics.Monads.stateT.
#[local] Open Scope monad_scope.
(* end hide *)

Section withParams.
  Context {Pa : Params}.
  Existing Instance MemoryModelPrimitivesV.

  (**
   Interpretation of the trees produced by the denotation of _VIR_ programs.

   The interpreter of events runs in TWO passes rather than one per event
   family:
   - [interp_intrinsics] first: the semantic functions of pure intrinsics
     may themselves emit [MemoryE]/[IntrinsicE] events, which the second
     pass consumes — so this layer cannot be folded into a handler whose
     target signature has no [MemoryE].
   - a single fused [interp_state] pass over the product of the global,
     local/stack and memory states, dispatching every remaining event
     family to the per-family handlers from [Handlers/].

   Neither pass resolves a choice.  The first leaves the choices of the
   denotation ([DrawB]) in the tree; the second adds those of the memory
   model ([MemB], see [memM_model]).  So [interp_mcfg] is the _model_.
   The executable semantics, [interp_mcfg_exec], refines it by resolving
   all of them with a scheduler ([exec_sched]), in a third pass.

   The fused pass replaces the previous chain
   [interp_global ∘ interp_local_stack ∘ interp_memory]:
   each of those was a full structural rebuild of the tree emitting ~one
   [Tau] per node, so one source event was traversed and re-allocated
   once per layer (see perf/README.md). Per-family interpreters
   ([interp_global], [interp_local_stack], ...) remain available in
   [Handlers/] as the building blocks for layered, spec-side reasoning;
   a future propositional model stack can (and should) stay layered.
   *)

  (** The choices of the model: the value [freeze] gives to poison, and the
      addresses and provenances of the memory model. *)
  Definition ModelB := DrawB +' MemB.
  Definition MCFGbot := ctree MCFGEbot ModelB.

  (* Product of the three threaded states. *)
  Definition FusedS := (state * ((stack_frame * stack) * global_env))%type.

  Definition Res X := (FusedS * X)%type.

  (* Lift a handler acting on one component of [FusedS]. *)
  Definition on_mem {T} (f : stateT state MCFGbot T)
    : stateT FusedS MCFGbot T :=
    fun '(m, rest) => '(m', r) <- f m;; ret ((m', rest), r).

  Definition on_ls {T} (f : stateT (stack_frame * stack) MCFGbot T)
    : stateT FusedS MCFGbot T :=
    fun '(m, (ls, g)) => '(ls', r) <- f ls;; ret ((m, (ls', g)), r).

  Definition on_genv {T} (f : stateT global_env MCFGbot T)
    : stateT FusedS MCFGbot T :=
    fun '(m, (ls, g)) => '(g', r) <- f g;; ret ((m, (ls, g')), r).

  (* Events not interpreted here (external calls, aborts, debug) are
     re-emitted unchanged. *)
  Definition fused_trigger {F} `{F -< MCFGEbot}
    : forall T, F T -> stateT FusedS MCFGbot T :=
    fun _ e s => r <- trigger e;; ret (s, r).

  Definition fused_intrinsic : IntrinsicE ~> stateT FusedS MCFGbot :=
    fun T e => on_mem (handle_intrinsic memM_model e).
  Definition fused_global : GlobalE ~> stateT FusedS MCFGbot :=
    fun T e => on_genv (handle_global_debug e).
  Definition fused_local : LocalE ~> stateT FusedS MCFGbot :=
    fun T e => on_ls (handle_local_stack handle_local_debug e).
  Definition fused_stack : StackE ~> stateT FusedS MCFGbot :=
    fun T e => on_ls (handle_stack e).
  Definition fused_memory : MemoryE ~> stateT FusedS MCFGbot :=
    fun T e => on_mem (handle_memory memM_model e).

  Definition interp_vellvm_h : MCFGEtop ~> stateT FusedS MCFGbot :=
    case_ (fused_trigger (F := ExternalCallE))
   (case_ fused_intrinsic
   (case_ fused_global
   (case_ (case_ fused_local fused_stack)
   (case_ fused_memory
   (case_ (fused_trigger (F := OOME))
   (case_ (fused_trigger (F := LLVMExcE))
   (case_ (fused_trigger (F := UBE))
   (case_ (fused_trigger (F := DebugE))
          (fused_trigger (F := FailureE)))))))))).

  Definition stepping_h : MCFGEtop ~> stateT FusedS MCFGbot :=
    fun T e s => CTree.bind (interp_vellvm_h e s) (fun x : FusedS * T => Step (Ret x)).

  Definition interp_mcfg' {R} (t: MCFGtop R) g l m : MCFGbot (Res R) :=
    interp_state stepping_h (interp_intrinsics t) (m, (l, g)).
  
  Definition interp_mcfg {R} (t: MCFGtop R) s : MCFGbot (Res R) :=
    interp_state stepping_h (interp_intrinsics t) s.

  (** The executable semantics: the model, with its choices resolved. *)
  Definition MCFGexec := ctree MCFGEbot void1.

  (* [freeze] gives the default value of the type ([draw_default]); memory
     is allocated by a bump allocator ([mem_sched]). *)
  Definition exec_sched (ss : stack_sched) : ModelB ~> MCFGexec :=
    fun _ c =>
      match c with
      | inl1 c => draw_default c
      | inr1 c => mem_sched ss c
      end.

  (* [ss]: how stack objects are placed (see [mem_sched]); [SS_place] for
     the ordinary executable semantics. *)
  Definition interp_mcfg_exec (ss : stack_sched) {R} (t: MCFGtop R) s : MCFGexec (Res R) :=
    refine (exec_sched ss) (interp_mcfg t s).

End withParams.

