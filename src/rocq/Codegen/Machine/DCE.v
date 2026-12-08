(** * Dead code elimination on machine SSA. *)

From Stdlib Require Import List Bool PArith.
From Stdlib Require Import FSets.FMapPositive MSets.MSetPositive.
From Vellvm.Codegen Require Import Sem.FunSem IR.MIR Analysis.Dom.
Import ListNotations.
Open Scope bool_scope.

Section DCE.
  Context {opc : Type}.
  Abbreviation mf := (mfun opc vreg).

  Definition used_vregs (f : mf) : PositiveSet.t :=
    PositiveMap.fold (fun _ blk s =>
      let s := fold_left (fun s '(_, args) => PositiveSet.union s (set_of (map snd args))) (mb_phis blk) s in
      let s := fold_left (fun s i => PositiveSet.union s (set_of (instr_uses i))) (mb_body blk) s in
      PositiveSet.union s (set_of (term_uses (mb_term blk)))) (mf_blocks f) PositiveSet.empty.

  Definition dead_instr (U : PositiveSet.t) (i : minstr opc vreg) : bool :=
    match i with
    | MOp _ d _ | MCopy d _ | MFrameAddr d _ | MSlotLoad d _ => negb (PositiveSet.mem d U)
    | _ => false
    end.

  Definition dce_once (f : mf) : mf :=
    let U := used_vregs f in
    mkMFun (mf_params f) (mf_objs f) (mf_nslots f) (mf_entry f)
      (PositiveMap.map (fun blk =>
         mkMBlock (filter (fun '(d, _) => PositiveSet.mem d U) (mb_phis blk))
                  (filter (fun i => negb (dead_instr U i)) (mb_body blk)) (mb_term blk)) (mf_blocks f)).

  Definition ninstrs (f : mf) : nat :=
    PositiveMap.fold (fun _ blk n => n + List.length (mb_phis blk) + List.length (mb_body blk)) (mf_blocks f) 0.

  Fixpoint dce_iter (fuel : nat) (f : mf) : mf :=
    match fuel with O => f | S fuel => dce_iter fuel (dce_once f) end.

  Definition dce (f : mf) : mf := dce_iter (S (ninstrs f)) f.
End DCE.
