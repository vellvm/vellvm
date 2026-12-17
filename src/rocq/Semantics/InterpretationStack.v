(* begin hide *)
From ITree Require Import
     Basics.CategoryOps.

From CTree Require Import
     CTree
     Interp.Fold
     Interp.WSimInterp
     Interp.StatefulRecursion.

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

  (* Product of the three threaded states. *)
  Definition FusedS := (state * ((stack_frame * stack) * global_env))%type.

  (** What an external call observes of the state, and how the state it
      answers with is put back: a lens on [FusedS].  The semantics is
      parameterized by it.  [no_obs]: an external call neither sees nor
      changes the state. *)
  Class ExtObs := {
      obs : Type;
      obs_get : FusedS -> obs;
      obs_put : obs -> FusedS -> FusedS
    }.

  Definition no_obs : ExtObs :=
    {| obs := unit; obs_get := fun _ => tt; obs_put := fun _ σ => σ |}.

  (** The other extreme: an external call sees the whole state and the
      state it answers with replaces it.  This is for exercising what is
      parameterized by the lens, not a model of an external call: it
      shows the caller's locals and its private memory, and lets the
      callee change them. *)
  Definition full_obs : ExtObs :=
    {| obs := FusedS; obs_get := fun σ => σ; obs_put := fun σ _ => σ |}.

  Context {Ob : ExtObs}.

  Definition MCFGbot := ctree (MCFGEbot obs) ModelB.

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

  (* Events not interpreted here (aborts) are re-emitted unchanged.
     For the external calls, see [fused_ext]. *)
  Definition fused_trigger {F} `{F -< MCFGEbot obs}
    : forall T, F T -> stateT FusedS MCFGbot T :=
    fun _ e s => r <- trigger e;; ret (s, r).

  (* An external call is asked again with what it observes of the state,
     and the observation it answers with is put back.  The output events
     have no state. *)
  Definition fused_ext : ExternalCallE unit ~> stateT FusedS MCFGbot :=
    fun T e =>
      match e in ExternalCallE _ T return stateT FusedS MCFGbot T with
      | ExternalCall _ t f args => fun σ =>
          '(o, v) <- trigger (ExternalCall (obs_get σ) t f args);;
          ret (obs_put o σ, (tt, v))
      | IO_stdout str => fun σ =>
          r <- trigger (IO_stdout (O := obs) str);; ret (σ, r)
      | IO_stderr str => fun σ =>
          r <- trigger (IO_stderr (O := obs) str);; ret (σ, r)
      end.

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
    case_ fused_ext
   (case_ fused_intrinsic
   (case_ fused_global
   (case_ (case_ fused_local fused_stack)
   (case_ fused_memory
   (case_ (fused_trigger (F := OOME))
   (case_ (fused_trigger (F := LLVMExcE))
   (case_ (fused_trigger (F := UBE))
          (fused_trigger (F := FailureE))))))))).

  Definition stepping_h : MCFGEtop ~> stateT FusedS MCFGbot :=
    stepping (fun T e => interp_vellvm_h e).

  Definition interp_mcfg' {R} (t: MCFGtop R) g l m : MCFGbot (Res R) :=
    interp_state stepping_h (interp_intrinsics t) (m, (l, g)).
  
  Definition interp_mcfg {R} (t: MCFGtop R) s : MCFGbot (Res R) :=
    interp_state stepping_h (interp_intrinsics t) s.

  (** ** The model with the angel

      [interp_mcfg] reads the provenance of an [inttoptr] pointer by late
      binding.  In the model it is the answer of an angel
      ([ProvE], [memM_angel]): the same stack over that handler, on trees
      that have the event.  The handlers that do not touch the memory are
      those of [interp_mcfg].

      The theorems of the development are about [interp_mcfg] for now;
      that it refines [interp_mcfg_angel] is still to prove (C36). *)
  Definition MCFGEangel := ProvE +' MCFGEbot obs.
  Definition MCFGangel := ctree MCFGEangel ModelB.

  Definition on_mem_angel {T} (f : stateT state MCFGangel T)
    : stateT FusedS MCFGangel T :=
    fun '(m, rest) => '(m', r) <- f m;; ret ((m', rest), r).

  Definition interp_vellvm_h_angel : MCFGEtop ~> stateT FusedS MCFGangel :=
    fun T e =>
      match e with
      | inr1 (inl1 i) => on_mem_angel (handle_intrinsic memM_angel i)
      | inr1 (inr1 (inr1 (inr1 (inl1 m)))) => on_mem_angel (handle_memory memM_angel m)
      | _ => fun s => translate inr1 (interp_vellvm_h e s)
      end.

  Definition stepping_h_angel : MCFGEtop ~> stateT FusedS MCFGangel :=
    stepping (fun T e => interp_vellvm_h_angel e).

  Definition interp_mcfg_angel {R} (t: MCFGtop R) s : MCFGangel (Res R) :=
    interp_state stepping_h_angel (interp_intrinsics t) s.

  (** The same two passes on a tree whose calls are not resolved yet
      ([CFGtop]): the body of a function, or a program that is not linked.
      A call is left in the tree, with the state it is made in; it answers
      with the state in which it returns ([lift_call]).  Resolving the
      calls of these trees gives the model: see
      Theory/Refinement/CallInterp.v. *)
  Definition CFGbot := ctree (CFGEbot FusedS obs) ModelB.

  (* the handler of [interp_intrinsics], at the signature of the model *)
  Definition intrinsics_h : MCFGEtop ~> ctree MCFGEtop DrawB :=
    stepping1 (fun T e =>
      interp_intrinsics_h (E := ExternalCallE unit)
        (F := GlobalE +' (LocalE +' StackE) +' MemoryE +' OOME +' LLVMExcE +' UBE +' FailureE)
        DrawB e).

  Definition interp_cfg {R} (t : CFGtop R) s : CFGbot (Res R) :=
    interp_state (lift_call stepping_h)
      (interp (keep_call (D := CallE) intrinsics_h) t) s.

  (** The executable semantics: the model, with its choices resolved. *)
  Definition MCFGexec := ctree (MCFGEbot obs) void1.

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

