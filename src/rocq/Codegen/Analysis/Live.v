(** * Liveness of vregs (live-in after the phis, live-out) by Kleene iteration. *)

From Stdlib Require Import List String Bool PArith Arith.
From Stdlib Require Import FSets.FMapPositive MSets.MSetPositive.
From Vellvm.Codegen Require Import Lib.Res Sem.FunSem IR.MIR Analysis.Dom.
Import ListNotations.
Open Scope bool_scope.

Abbreviation vset := PositiveSet.t.

Record live_info := { l_in : PositiveMap.tree vset; l_out : PositiveMap.tree vset }.

Section Live.
  Context {opc : Type}.
  Abbreviation mf := (mfun opc vreg).

  Definition sget (m : PositiveMap.tree vset) (b : bid) : vset :=
    match PositiveMap.find b m with Some s => s | None => PositiveSet.empty end.

  Definition block_of (f : mf) (b : bid) : option (mblock opc vreg) := PositiveMap.find b (mf_blocks f).

  Definition phidefs (f : mf) (b : bid) : vset :=
    match block_of f b with Some blk => set_of (map fst (mb_phis blk)) | None => PositiveSet.empty end.

  (** Arguments of the phis of [s] on the edge from [p]. *)
  Definition phiargs (f : mf) (s p : bid) : vset :=
    match block_of f s with
    | Some blk =>
        set_of (flat_map (fun '(_, args) => map snd (filter (fun '(q, _) => Pos.eqb q p) args)) (mb_phis blk))
    | None => PositiveSet.empty
    end.

  Definition transfer (i : minstr opc vreg) (live : vset) : vset :=
    PositiveSet.union (PositiveSet.diff live (set_of (instr_defs i))) (set_of (instr_uses i)).

  Definition live_in_of (blk : mblock opc vreg) (out : vset) : vset :=
    fold_right transfer (PositiveSet.union out (set_of (term_uses (mb_term blk)))) (mb_body blk).

  Definition live_out_of (f : mf) (L_in : PositiveMap.tree vset) (b : bid) : vset :=
    match block_of f b with
    | Some blk =>
        fold_left (fun acc s => PositiveSet.union acc
                     (PositiveSet.union (PositiveSet.diff (sget L_in s) (phidefs f s)) (phiargs f s b)))
                  (mterm_succs (mb_term blk)) PositiveSet.empty
    | None => PositiveSet.empty
    end.

  Definition live_step (f : mf) (L : live_info) : live_info :=
    let outs := fold_left (fun acc b => PositiveMap.add b (live_out_of f (l_in L) b) acc)
                  (block_ids f) (PositiveMap.empty _) in
    let ins := fold_left (fun acc '(b, blk) => PositiveMap.add b (live_in_of blk (sget outs b)) acc)
                 (PositiveMap.elements (mf_blocks f)) (PositiveMap.empty _) in
    {| l_in := ins; l_out := outs |}.

  Definition live_eq (f : mf) (L L' : live_info) : bool :=
    forallb (fun b => PositiveSet.equal (sget (l_in L) b) (sget (l_in L') b)
                      && PositiveSet.equal (sget (l_out L) b) (sget (l_out L') b)) (block_ids f).

  Fixpoint live_iter (fuel : nat) (f : mf) (L : live_info) : res live_info :=
    match fuel with
    | O => Error "liveness: no fixpoint"
    | S fuel => let L' := live_step f L in if live_eq f L L' then OK L else live_iter fuel f L'
    end.

  (** All vregs of [f]. *)
  Definition all_vregs (f : mf) : vset :=
    PositiveMap.fold (fun _ blk s =>
      let s := fold_left (fun s '(d, args) => PositiveSet.union (PositiveSet.add d s) (set_of (map snd args)))
                 (mb_phis blk) s in
      let s := fold_left (fun s i => PositiveSet.union s (set_of (instr_defs i ++ instr_uses i))) (mb_body blk) s in
      PositiveSet.union s (set_of (term_uses (mb_term blk)))) (mf_blocks f) (set_of (mf_params f)).

  Definition liveness (f : mf) : res live_info :=
    live_iter (S (2 * List.length (block_ids f) * PositiveSet.cardinal (all_vregs f)))
      f {| l_in := PositiveMap.empty _; l_out := PositiveMap.empty _ |}.

  (** Live sets after each instruction of a block, in order. *)
  Definition live_afters (L : live_info) (b : bid) (blk : mblock opc vreg) : list vset :=
    let out := PositiveSet.union (sget (l_out L) b) (set_of (term_uses (mb_term blk))) in
    fst (fold_right (fun i '(acc, live) => (live :: acc, transfer i live)) ([], out) (mb_body blk)).

  Definition live_after (L : live_info) (f : mf) (b : bid) (i : nat) : vset :=
    match block_of f b with
    | Some blk => nth i (live_afters L b blk) PositiveSet.empty
    | None => PositiveSet.empty
    end.

  Definition maxpressure (f : mf) (L : live_info) : nat :=
    let defs_p := PositiveMap.fold (fun b blk m =>
      let m := Nat.max m (PositiveSet.cardinal (PositiveSet.union (sget (l_in L) b) (phidefs f b))) in
      fold_left (fun m '(i, live) =>
        Nat.max m (PositiveSet.cardinal (PositiveSet.union live (set_of (instr_defs i)))))
        (combine (mb_body blk) (live_afters L b blk)) m) (mf_blocks f) 0 in
    Nat.max defs_p (PositiveSet.cardinal (PositiveSet.union (set_of (mf_params f)) (sget (l_in L) (mf_entry f)))).
End Live.
