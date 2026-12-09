(** * The SSA register allocator of Hack and Goos (IPL 2006): colour in dominance order. *)

From Stdlib Require Import List String Bool PArith Arith.
From Stdlib Require Import FSets.FMapPositive MSets.MSetPositive.
From Vellvm.Codegen Require Import Lib.Res Sem.FunSem IR.MIR Target.Desc Analysis.Dom Analysis.Live.
Import ListNotations.
Open Scope bool_scope.

Section HG.
  Context (T : TargetData).
  Abbreviation mf := (mfun (opc T) vreg).
  Abbreviation coloring := (PositiveMap.tree (preg T)).

  Definition hg_assign (σ : coloring) (v : vreg) (avoid : vset) : res coloring :=
    let taken := PositiveSet.fold (fun u acc =>
                   match PositiveMap.find u σ with Some r => r :: acc | None => acc end)
                   (PositiveSet.remove v avoid) [] in
    match find (fun r => negb (existsb (preg_eqb T r) taken)) (alloc_regs T) with
    | Some r => OK (PositiveMap.add v r σ)
    | None => Error "hg_color: out of registers"
    end.

  Fixpoint insert_by {A} (key : A -> nat * positive) (x : A) (l : list A) : list A :=
    match l with
    | [] => [x]
    | y :: l => let '(a, b) := key x in let '(c, d) := key y in
                if (a <? c)%nat || ((a =? c)%nat && Pos.ltb b d) then x :: y :: l
                else y :: insert_by key x l
    end.

  (** Blocks sorted by the number of their dominators: a dominator comes first. *)
  Definition dom_order (f : mf) (D : domset) : list bid :=
    fold_right (insert_by (fun b => (PositiveSet.cardinal (dget D b), b))) [] (block_ids f).

  Definition hg_block (f : mf) (L : live_info) (σ : coloring) (b : bid) : res coloring :=
    match block_of f b with
    | None => OK σ
    | Some blk =>
        let pd := phidefs f b in
        let entry := PositiveSet.union (sget (l_in L) b) pd in
        do σ <- fold_left (fun acc '(v, _) => do σ <- acc; hg_assign σ v entry) (mb_phis blk) (OK σ);
        fold_left (fun acc '(i, live) =>
          do σ <- acc;
          fold_left (fun acc v => do σ <- acc; hg_assign σ v live) (instr_defs i) (OK σ))
          (combine (mb_body blk) (live_afters L b blk)) (OK σ)
    end.

  Definition hg_color_map (f : mf) : res coloring :=
    do L <- liveness f;
    do D <- dominators f;
    let pin := PositiveSet.union (set_of (mf_params f)) (sget (l_in L) (mf_entry f)) in
    do σ <- fold_left (fun acc v => do σ <- acc; hg_assign σ v pin) (mf_params f) (OK (PositiveMap.empty _));
    fold_left (fun acc b => do σ <- acc; hg_block f L σ b) (dom_order f D) (OK σ).

  Definition hg_color (f : mf) : res (vreg -> preg T) :=
    do σ <- hg_color_map f;
    OK (fun v => match PositiveMap.find v σ with Some r => r | None => zero T end).
End HG.
