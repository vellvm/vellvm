(** * Dominators by Kleene iteration. *)

From Stdlib Require Import List String Bool PArith.
From Stdlib Require Import FSets.FMapPositive MSets.MSetPositive.
From Vellvm.Codegen Require Import Lib.Res Sem.FunSem IR.MIR.
Import ListNotations.
Open Scope bool_scope.

Abbreviation domset := (PositiveMap.tree PositiveSet.t).

Section Dom.
  Context {opc R : Type}.

  Definition block_ids (f : mfun opc R) : list bid := map fst (PositiveMap.elements (mf_blocks f)).

  Definition set_of (l : list positive) : PositiveSet.t :=
    fold_left (fun s x => PositiveSet.add x s) l PositiveSet.empty.

  Definition dget (D : domset) (b : bid) : PositiveSet.t :=
    match PositiveMap.find b D with Some s => s | None => PositiveSet.empty end.

  Definition dom_step (f : mfun opc R) (all : PositiveSet.t) (D : domset) : domset :=
    fold_left (fun acc b =>
      let s := if Pos.eqb b (mf_entry f) then PositiveSet.singleton b
               else PositiveSet.add b
                      (match preds f b with
                       | [] => PositiveSet.empty
                       | p :: ps => fold_left (fun s q => PositiveSet.inter s (dget D q)) ps (dget D p)
                       end) in
      PositiveMap.add b s acc) (block_ids f) (PositiveMap.empty _).

  Definition dom_eq (f : mfun opc R) (D D' : domset) : bool :=
    forallb (fun b => PositiveSet.equal (dget D b) (dget D' b)) (block_ids f).

  Fixpoint dom_iter (fuel : nat) (f : mfun opc R) (all : PositiveSet.t) (D : domset) : res domset :=
    match fuel with
    | O => Error "dominators: no fixpoint"
    | S fuel =>
        let D' := dom_step f all D in
        if dom_eq f D D' then OK D else dom_iter fuel f all D'
    end.

  Definition dominators (f : mfun opc R) : res domset :=
    let bs := block_ids f in
    let all := set_of bs in
    let n := List.length bs in
    dom_iter (S (n * n)) f all
      (fold_left (fun acc b => PositiveMap.add b (if Pos.eqb b (mf_entry f) then PositiveSet.singleton b else all) acc)
         bs (PositiveMap.empty _)).

  Definition dominates (D : domset) (a b : bid) : bool := PositiveSet.mem a (dget D b).
End Dom.
