From ExtLib Require Import
  Structures.Functor
  Structures.Monad.

From CTree Require Import CTree Interp.Fold.

Import ITree.Basics.Basics.Monads.
Import MonadNotation.
#[local] Open Scope monad_scope.

(** [ctree] counterparts of the utilities in [ITreeUtil.v].  The latter is
    kept for the itree-based theory ([rutt_cutoff.v]), which imports it
    directly; [Utils.v] exports this file. *)

Definition void_elim {A} : void -> A :=
  fun v => match v: void with end.

(** An event with no answer can be used at any return type: the
    continuation is never run. *)
Definition trigger_cast' {E B : Type -> Type} {A : Type} (e : E void) : ctree E B A :=
  Vis e void_elim.

Abbreviation trigger_cast e := (trigger_cast' (subevent _ e)).

(** * Interpretation into a state monad

    The ctree library defines the following in [CTree.Interp.FoldStateT].
    That file (like [FoldCTree], [Refine] and [RecursionFacts]) is compiled
    with [Unset Universe Checking], and requiring it in a file that checks
    universes fails with a universe inconsistency.  So that the definitions
    of the semantics stay universe-checked, the instances and [interp_state]
    are copied here, word for word: they are convertible with the library's,
    whose lemmas therefore apply to them in the (unchecked) theory files.
    To be removed once the library is fixed. *)

#[global] Instance MonadBr_stateT {S M C} {MM : Monad M} {AM : MonadBr C M}:
  MonadBr C (stateT S M) :=
  fun X c s => f <- mbr c;; ret (s,f).

#[global] Instance MonadTrigger_stateT {E S M} {MM : Monad M} {MT: MonadTrigger E M} :
  MonadTrigger E (stateT S M) :=
  fun _ e s => v <- mtrigger e;; ret (s, v).

#[global] Instance MonadStuck_stateT {S M} {MS: MonadStuck M} : MonadStuck (stateT S M) :=
  fun _ _ => @mstuck M _ _.

#[global] Instance MonadStep_stateT {S M} {MM : Monad M} {MS : MonadStep M} : MonadStep (stateT S M) :=
  fun s => _ <- mstep;; ret (s,tt).

Definition interp_state {E C M S}
  `{FM : Functor M, MM : Monad M, IM : MonadIter M, BM : MonadBr C M, MV : MonadStuck M, MS : MonadStep M}
  (h : E ~> stateT S M) :
  ctree E C ~> stateT S M := interp h.

Arguments interp_state {E C M S FM MM IM BM MV MS} h [T].

#[global] Typeclasses Opaque interp_state.
