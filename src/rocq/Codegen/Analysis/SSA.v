(** * Machine SSA form: the check, run on the scheduled code. *)

From Stdlib Require Import List String Bool PArith Arith.
From Stdlib Require Import FSets.FMapPositive MSets.MSetPositive.
From Vellvm.Codegen Require Import Lib.Res Sem.FunSem IR.MIR Analysis.Dom.
Import ListNotations.
Open Scope bool_scope.

Section SSA.
  Context {opc : Type}.
  Abbreviation mf := (mfun opc vreg).

  (** Where a vreg is defined: parameter, phi of a block, or instruction [i] of a block. *)
  Inductive defsite := DParam | DPhi (b : bid) | DInstr (b : bid) (i : nat).

  Definition def_sites (f : mf) : list (vreg * defsite) :=
    map (fun p => (p, DParam)) (mf_params f) ++
    flat_map (fun '(b, blk) =>
      map (fun '(d, _) => (d, DPhi b)) (mb_phis blk) ++
      flat_map (fun '(i, ins) => map (fun d => (d, DInstr b i)) (instr_defs ins))
               (combine (seq 0 (List.length (mb_body blk))) (mb_body blk))) (PositiveMap.elements (mf_blocks f)).

  Fixpoint nodup_pos (l : list positive) : bool :=
    match l with [] => true | x :: l => negb (existsb (Pos.eqb x) l) && nodup_pos l end.

  Fixpoint reach (fuel : nat) (f : mf) (seen : PositiveSet.t) (work : list bid) : PositiveSet.t :=
    match fuel with
    | O => seen
    | S fuel =>
        match work with
        | [] => seen
        | b :: work =>
            if PositiveSet.mem b seen then reach fuel f seen work else
            let succs := match PositiveMap.find b (mf_blocks f) with
                         | Some blk => mterm_succs (mb_term blk) | None => [] end in
            reach fuel f (PositiveSet.add b seen) (succs ++ work)
        end
    end.

  (** Is a use at block [b], position [i] (instruction index; [len] = terminator) dominated? *)
  Definition dom_use (D : domset) (site : option defsite) (b : bid) (i : nat) : bool :=
    match site with
    | Some DParam => true
    | Some (DPhi b') => dominates D b' b
    | Some (DInstr b' j) => if Pos.eqb b b' then Nat.ltb j i else dominates D b' b
    | None => false
    end.

  Definition site_of (f : mf) (v : vreg) : option defsite :=
    option_map snd (find (fun '(x, _) => Pos.eqb x v) (def_sites f)).

  Definition check_mssa (f : mf) : res unit :=
    let ids := block_ids f in
    let nb := List.length ids in
    let ok_targets := forallb (fun '(_, blk) =>
                        forallb (fun s => existsb (Pos.eqb s) ids) (mterm_succs (mb_term blk)))
                        (PositiveMap.elements (mf_blocks f)) in
    if negb (existsb (Pos.eqb (mf_entry f)) ids) then Error "ssa: no entry block" else
    if negb ok_targets then Error "ssa: bad branch target" else
    if negb (nodup_pos (map fst (def_sites f))) then Error "ssa: multiple definitions" else
    let R := reach (S (nb * nb)) f PositiveSet.empty [mf_entry f] in
    if negb (forallb (fun b => PositiveSet.mem b R) ids) then Error "ssa: unreachable block" else
    if negb (match preds f (mf_entry f) with [] => true | _ => false end) then Error "ssa: entry has predecessors" else
    if negb (match PositiveMap.find (mf_entry f) (mf_blocks f) with Some blk => match mb_phis blk with [] => true | _ => false end | None => true end)
    then Error "ssa: phi in the entry block" else
    do D <- dominators f;
    let ok := forallb (fun '(b, blk) =>
      let ps := preds f b in
      forallb (fun '(_, args) =>
        nodup_pos (map fst args) && (List.length args =? List.length ps)%nat &&
        forallb (fun p => existsb (fun '(q, _) => Pos.eqb p q) args) ps &&
        forallb (fun '(p, r) => dom_use D (site_of f r) p (S (List.length (mb_body (match PositiveMap.find p (mf_blocks f) with Some x => x | None => blk end))))) args)
        (mb_phis blk) &&
      forallb (fun '(i, ins) => forallb (fun u => dom_use D (site_of f u) b i) (instr_uses ins))
        (combine (seq 0 (List.length (mb_body blk))) (mb_body blk)) &&
      forallb (fun u => dom_use D (site_of f u) b (List.length (mb_body blk))) (term_uses (mb_term blk)))
      (PositiveMap.elements (mf_blocks f)) in
    if ok then OK tt else Error "ssa: use not dominated by its definition".
End SSA.
