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

(** [interp_state] and the [stateT] instances it needs. *)
From CTree Require Export Interp.FoldStateT.

(** An event with no answer has every postcondition. *)
From CTree Require Import Eq.HasPost.
Import HasPostNotations.

Lemma has_post_trigger_cast {E B : Type -> Type} {X} (e : E void) (Q : X -> Prop) :
  (trigger_cast' e : ctree E B X) ⤳ Q.
Proof. apply has_post_vis_void. Qed.
