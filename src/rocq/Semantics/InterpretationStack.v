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
  Handlers
  Handlers.MemoryLate.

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

   There are two stacks, which differ in the memory alone.

   - [interp_mcfg] is the _model_.  Neither pass resolves a choice: the
     first leaves the choices of the denotation ([DrawB]) in the tree,
     the second adds those of the memory model ([MemB]), and the
     provenance of an [inttoptr] pointer is the answer of an angel, an
     event of the tree ([ProvE], [memM_angel]).
   - [interp_mcfg_late] is an implementation of the angel by late
     binding (Handlers/MemoryLate.v).  Its trees have no [ProvE], and
     its memory state has the table of candidates next to the model's.
     The executable semantics, [interp_mcfg_exec], is this one with
     the choices resolved by a scheduler ([exec_sched]), in a third
     pass.

   So the fused pass is defined once ([fused_h]), for a memory state
   [M] of which the model's is a part, a signature [F] that holds the
   events left in the tree, and the two handlers of the memory.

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

  (* Product of the three threaded states, for a memory state [M]. *)
  Definition Fused (M : Type) := (M * ((stack_frame * stack) * global_env))%type.

  (* That of the model *)
  Definition FusedS := Fused state.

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

  (** ** The fused pass *)
  Section Fused.
    (* The memory state, and the model's state in it *)
    Context {M : Type} (view : M -> state) (upd : state -> M -> M).
    (* The events left in the tree *)
    Context {F : Type -> Type} {inj : MCFGEbot obs -< F}.
    Abbreviation T' := (ctree F ModelB).
    (* an event of the bottom signature is one of [F] *)
    #[local] Instance sub_F {G} `{sub : G -< MCFGEbot obs} : G -< F :=
      fun T e => @inj T (@sub T e).
    (* The handlers of the memory *)
    Variable hmem : MemoryE ~> stateT M T'.
    Variable hintr : IntrinsicE ~> stateT M T'.

    (* Lift a handler acting on one component of the state. *)
    Definition on_mem {T} (f : stateT M T' T) : stateT (Fused M) T' T :=
      fun '(m, rest) => '(m', r) <- f m;; ret ((m', rest), r).

    Definition on_ls {T} (f : stateT (stack_frame * stack) T' T)
      : stateT (Fused M) T' T :=
      fun '(m, (ls, g)) => '(ls', r) <- f ls;; ret ((m, (ls', g)), r).

    Definition on_genv {T} (f : stateT global_env T' T)
      : stateT (Fused M) T' T :=
      fun '(m, (ls, g)) => '(g', r) <- f g;; ret ((m, (ls, g')), r).

    (* Events not interpreted here (aborts) are re-emitted unchanged.
       For the external calls, see [fused_ext]. *)
    Definition fused_trigger {G} `{G -< MCFGEbot obs}
      : forall T, G T -> stateT (Fused M) T' T :=
      fun _ e s => r <- trigger (subevent _ e : MCFGEbot obs _);; ret (s, r).

    (* What an external call observes of the state, and the state with
       what it answers put back *)
    Definition fused_get (σ : Fused M) : obs :=
      obs_get (view (fst σ), snd σ).
    Definition fused_put (o : obs) (σ : Fused M) : Fused M :=
      let '(m, rest) := obs_put o (view (fst σ), snd σ) in (upd m (fst σ), rest).

    (* An external call is asked again with what it observes of the state,
       and the observation it answers with is put back.  The output events
       have no state. *)
    Definition fused_ext : ExternalCallE unit ~> stateT (Fused M) T' :=
      fun T e =>
        match e in ExternalCallE _ T return stateT (Fused M) T' T with
        | ExternalCall _ t f args => fun σ =>
            '(o, v) <- trigger (subevent _ (ExternalCall (fused_get σ) t f args) : MCFGEbot obs _);;
            ret (fused_put o σ, (tt, v))
        | IO_stdout str => fun σ =>
            r <- trigger (subevent _ (IO_stdout (O := obs) str) : MCFGEbot obs _);; ret (σ, r)
        | IO_stderr str => fun σ =>
            r <- trigger (subevent _ (IO_stderr (O := obs) str) : MCFGEbot obs _);; ret (σ, r)
        end.

    Definition fused_intrinsic : IntrinsicE ~> stateT (Fused M) T' :=
      fun T e => on_mem (hintr e).
    Definition fused_global : GlobalE ~> stateT (Fused M) T' :=
      fun T e => on_genv (handle_global_debug e).
    Definition fused_local : LocalE ~> stateT (Fused M) T' :=
      fun T e => on_ls (handle_local_stack handle_local_debug e).
    Definition fused_stack : StackE ~> stateT (Fused M) T' :=
      fun T e => on_ls (handle_stack e).
    Definition fused_memory : MemoryE ~> stateT (Fused M) T' :=
      fun T e => on_mem (hmem e).

    Definition fused_h : MCFGEtop ~> stateT (Fused M) T' :=
      case_ fused_ext
     (case_ fused_intrinsic
     (case_ fused_global
     (case_ (case_ fused_local fused_stack)
     (case_ fused_memory
     (case_ (fused_trigger (G := OOME))
     (case_ (fused_trigger (G := LLVMExcE))
     (case_ (fused_trigger (G := UBE))
            (fused_trigger (G := FailureE))))))))).

    Definition fused_stepping_h : MCFGEtop ~> stateT (Fused M) T' :=
      stepping (fun T e => fused_h e).
  End Fused.

  (** ** The model *)

  (* The events of the model's trees: the angel of [inttoptr], and what
     the fused pass does not interpret. *)
  Definition MCFGEmodel := ProvE +' MCFGEbot obs.
  Definition MCFGmodel := ctree MCFGEmodel ModelB.

  Definition Res X := (FusedS * X)%type.

  Definition interp_vellvm_h : MCFGEtop ~> stateT FusedS MCFGmodel :=
    fused_h (fun σ => σ) (fun σ _ => σ)
      (fun T e => handle_memory memM_angel e)
      (fun T e => handle_intrinsic memM_angel e).

  Definition stepping_h : MCFGEtop ~> stateT FusedS MCFGmodel :=
    stepping (fun T e => interp_vellvm_h e).

  Definition interp_mcfg' {R} (t: MCFGtop R) g l m : MCFGmodel (Res R) :=
    interp_state stepping_h (interp_intrinsics t) (m, (l, g)).

  Definition interp_mcfg {R} (t: MCFGtop R) s : MCFGmodel (Res R) :=
    interp_state stepping_h (interp_intrinsics t) s.

  (** The same two passes on a tree whose calls are not resolved yet
      ([CFGtop]): the body of a function, or a program that is not linked.
      A call is left in the tree, with the state it is made in; it answers
      with the state in which it returns ([lift_call]).  Resolving the
      calls of these trees gives the model: see
      Theory/Refinement/CallInterp.v. *)
  Definition CFGbot := ctree (callS FusedS CallE +' MCFGEmodel) ModelB.

  (* the handler of [interp_intrinsics], at the signature of the model *)
  Definition intrinsics_h : MCFGEtop ~> ctree MCFGEtop DrawB :=
    stepping1 (fun T e =>
      interp_intrinsics_h (E := ExternalCallE unit)
        (F := GlobalE +' (LocalE +' StackE) +' MemoryE +' OOME +' LLVMExcE +' UBE +' FailureE)
        DrawB e).

  Definition interp_cfg {R} (t : CFGtop R) s : CFGbot (Res R) :=
    interp_state (lift_call stepping_h)
      (interp (keep_call (D := CallE) intrinsics_h) t) s.

  (** ** The implementation by late binding

      The same stack over the handlers of Handlers/MemoryLate.v.  An
      external call observes the model's part of the state. *)
  Definition MCFGbot := ctree (MCFGEbot obs) ModelB.

  Definition FusedL := Fused LateS.
  Definition ResL X := (FusedL * X)%type.

  Definition late_upd (σ : state) (m : LateS) : LateS := (σ, snd m).

  Definition interp_vellvm_h_late : MCFGEtop ~> stateT FusedL MCFGbot :=
    fused_h fst late_upd (fun T e => late_memory e) (fun T e => late_intrinsic e).

  Definition stepping_h_late : MCFGEtop ~> stateT FusedL MCFGbot :=
    stepping (fun T e => interp_vellvm_h_late e).

  Definition interp_mcfg_late {R} (t: MCFGtop R) s : MCFGbot (ResL R) :=
    interp_state stepping_h_late (interp_intrinsics t) s.

  (* The state of the implementation that has the model's state [s] and
     no provenance variable *)
  Definition late_init (s : FusedS) : FusedL := ((fst s, IntMaps.empty), snd s).

  (** The executable semantics: the implementation, with its choices
      resolved. *)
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
  Definition interp_mcfg_exec (ss : stack_sched) {R} (t: MCFGtop R) s : MCFGexec (ResL R) :=
    refine (exec_sched ss) (interp_mcfg_late t s).

End withParams.

#[export] Hint Extern 1 (_ -< MCFGEmodel) => unfold MCFGEmodel : typeclass_instances.
