(** * Pseudo expansion: [li] becomes [addi]/[slli]; copies become [addi d, s, 0] (self-copies vanish). *)

From Stdlib Require Import ZArith List String Bool.
From Stdlib Require Import FSets.FMapPositive.
From Vellvm.Codegen Require Import Lib.Res Sem.FunSem IR.MIR Target.Desc.
Import ListNotations.
Open Scope Z_scope.

Section Expand.
  Context (T : TargetData).
  Abbreviation mi := (minstr (opc T) (preg T)).

  Definition addi (c : Z) (d s : preg T) : res mi :=
    match mk_addi T c with Some o => OK (MOp o d [s]) | None => Error "li: addi out of range" end.

  (** [d := c] by [addi]/[slli]: high part recursively, then shift by 11 and add the low 11 bits. *)
  Fixpoint li_seq (fuel : nat) (c : Z) (d : preg T) : res (list mi) :=
    if (-2048 <=? c) && (c <? 2048) then do i <- addi c d (zero T); OK [i] else
    match fuel with
    | O => Error "li: constant too large"
    | S fuel =>
        do hi <- li_seq fuel (c / 2048) d;
        do lo <- addi (c mod 2048) d d;
        OK (hi ++ [MOp (mk_slli T 11) d [d]; lo])
    end.

  Definition expand_instr (i : mi) : res (list mi) :=
    do _ <- match i with
            | MOp _ d _ | MCopy d _ => if preg_eqb T d (zero T) then Error "write to zero" else OK tt
            | _ => OK tt
            end;
    match i with
    | MOp o d [] =>
        match li_imm T o with Some c => li_seq 7 c d | None => OK [i] end
    | MCopy d s =>
        if preg_eqb T d s then OK [] else do i <- addi 0 d s; OK [i]
    | MOp _ _ _ | MLoad _ _ _ | MStore _ _ _ | MCallP _ _ => OK [i]
    | _ => Error "pseudo instruction after frame lowering"
    end.

  Definition expand (f : mfun (opc T) (preg T)) : res (mfun (opc T) (preg T)) :=
    do bs <- res_map (fun '(b, blk) =>
             do body <- res_map expand_instr (mb_body blk);
             OK (b, mkMBlock (mb_phis blk) (List.concat body) (mb_term blk))) (fun_blocks f);
    OK (mkMFun (mf_params f) (mf_objs f) (mf_nslots f) (mf_entry f)
               (fold_left (fun m '(b, blk) => PositiveMap.add b blk m) bs (PositiveMap.empty _))).
End Expand.
