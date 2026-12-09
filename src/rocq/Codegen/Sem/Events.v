(** * The event signature shared by every Codegen IR. *)

From Stdlib Require Import String.
From ITree Require Import ITree.

Variant CgE : Type -> Type :=
| CgUB   (msg : string) : CgE void
| CgOOM  (msg : string) : CgE void
| CgFail (msg : string) : CgE void.

(** Abort with one of the three events. *)
Definition cg_abort {E A} `{CgE -< E} (e : CgE void) : itree E A :=
  ITree.bind (trigger e) (fun v : void => match v with end).
Definition ub {E A} `{CgE -< E} msg : itree E A := cg_abort (CgUB msg).
Definition oom {E A} `{CgE -< E} msg : itree E A := cg_abort (CgOOM msg).
Definition fail {E A} `{CgE -< E} msg : itree E A := cg_abort (CgFail msg).

(** Lift an option into a tree, failing with [CgFail] (or [CgUB]) on [None]. *)
Definition of_opt {E A} `{CgE -< E} (msg : string) (o : option A) : itree E A :=
  match o with Some x => Ret x | None => fail msg end.
Definition of_opt_ub {E A} `{CgE -< E} (msg : string) (o : option A) : itree E A :=
  match o with Some x => Ret x | None => ub msg end.
