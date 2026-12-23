(** * Facts used by the rules for the monotonicity of the denotation

    What the rules at a world (Theory/DenotationRulesK.v) and the
    proofs after them use that says nothing of a world: a related pair
    of computations with what each returns, and the relation on
    [unit]. *)

From Stdlib Require Import Program.Equality List String ZArith Lia.

From CTree Require Import
  CTree Eq Eq.WSim Interp.Fold Interp.Recursion Interp.WSimInterp Interp.WSimTranslate
  Interp.WSimRec.

From ITree Require Import Basics.Basics.

From Vellvm Require Import
  Theory.EOURel
  Utils Syntax Params EOU
  Semantics.DynamicValues Semantics.LLVMEvents Semantics.Handlers
  Semantics.Operations Semantics.Denotation Semantics.InterpretationStack
  Theory.Refinement.InterpRefinement
  Theory.ValueRefinement Theory.OperationFailure Theory.OperationMonotone Theory.OperationTyped Theory.DenotationRelations.

Import ListNotations.

(* a computation related to another, with what each returns *)
Lemma eou_rel_rets {A1 A2} (R : A1 -> A2 -> Prop) (P1 : A1 -> Prop) (P2 : A2 -> Prop)
  (c1 : EOU A1) (c2 : EOU A2) :
  eou_rel R c1 c2 -> rets P1 c1 -> rets P2 c2 ->
  eou_rel (fun x y => R x y /\ P1 x /\ P2 y) c1 c2.
Proof.
  intros H H1 H2. destruct H; constructor.
  repeat split; auto.
Qed.

(* a computation related to another, with the fact that each returns *)
Lemma eou_rel_eqs {A1 A2} (R : A1 -> A2 -> Prop) (c1 : EOU A1) (c2 : EOU A2) :
  eou_rel R c1 c2 ->
  eou_rel (fun x y => R x y /\ c1 = raise_ret x /\ c2 = raise_ret y) c1 c2.
Proof. intros H. destruct H; constructor. repeat split; auto. Qed.

Definition unit_rel : rel unit unit := fun _ _ => True.

