From CTree Require Import
  CTree
  Interp.Fold.

From Vellvm Require Import
  Utils
  Syntax
  Params
  Semantics.EOU
  Semantics.LLVMEvents
  Semantics.DynamicValues.

(** * Scheduler for [DrawB]
    [DrawB] (an arbitrary dvalue of a given type, for [freeze]) is a choice
    of the model, i.e. a branching node of its tree.  The executable
    semantics is obtained by _refining_ the model with a scheduler that
    resolves every such choice ([CTree.Interp.Fold.refine]): here, the
    canonical default value of the type.

    The scheduler only ever answers with a value or with [Stuck], never
    with an event, so that it is simulated by the branch it resolves
    whatever it picks (see [refine_ctree_ssim] in CTree.Interp.Refine).
    That the default is a value [freeze] accepts ([Freeze.draw_ok]), so
    that the executable semantics does not get stuck there, is a separate
    property.
*)

Section PARAMS.
  Context {Pa : Params}.

  (* At the types with no default value (see [default_dvalue_of_dtyp]) the
     scheduler has no answer: it is stuck, which the OCaml driver reports
     as a failure (see [single_step] in ml/interpreter.ml). *)
  Definition draw_default {E B} : DrawB ~> ctree E B :=
    fun T '(Draw τ) =>
      match default_dvalue_of_dtyp τ with
      | raise_ret v => Ret v
      | _ => Stuck
      end.

  (** Resolve every [Draw] choice; the result has no choice left. *)
  Definition refine_draw {E} : ctree E DrawB ~> ctree E void1 :=
    refine draw_default.

End PARAMS.
