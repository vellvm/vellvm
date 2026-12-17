(** * A relation on pure computations

    Two computations of [EOU] are related, source first, when their results
    are, up to the cuts of refinement: the source may have undefined
    behaviour or fail, and the target may run out of memory, whatever the
    other does. *)

From Vellvm Require Import
  Semantics.EOU.

Variant eou_rel {X1 X2} (RR : X1 -> X2 -> Prop) : EOU X1 -> EOU X2 -> Prop :=
| ER_ret x1 x2 : RR x1 x2 -> eou_rel RR (raise_ret x1) (raise_ret x2)
| ER_ub s e2   : eou_rel RR (raise_ub s) e2
| ER_err s e2  : eou_rel RR (raise_error s) e2
| ER_oom e1 s  : eou_rel RR e1 (raise_oom s).

#[export] Hint Constructors eou_rel : core.
