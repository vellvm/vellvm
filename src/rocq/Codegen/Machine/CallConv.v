(** * Calling convention: arguments and results in fixed registers. *)

From Stdlib Require Import List String Bool PArith ZArith.
From Stdlib Require Import FSets.FMapPositive.
From Vellvm.Codegen Require Import Lib.Res Sem.FunSem IR.MIR Target.Desc Machine.Parmove.
Import ListNotations.

Section CallConv.
  Context (T : TargetData).
  Abbreviation mf := (mfun (opc T) (preg T)).

  Definition arg_moves (dsts srcs : list (preg T)) : res (list (minstr (opc T) (preg T))) :=
    if (List.length srcs <=? List.length (arg_regs T))%nat
    then OK (map (fun '(d, s) => MCopy d s) (parmove (preg_eqb T) (tmp0 T) (combine dsts srcs)))
    else Error "more arguments than argument registers".

  Fixpoint cc_body (site : positive) (l : list (minstr (opc T) (preg T)))
    : res (list (minstr (opc T) (preg T)) * positive) :=
    match l with
    | [] => OK ([], site)
    | MCall d g args :: l =>
        do mv <- arg_moves (arg_regs T) args;
        do '(l', site') <- cc_body (Pos.succ site) l;
        OK (mv ++ [MCallP g site; MCopy d (ret_reg T)] ++ l', site')
    | i :: l => do '(l', site') <- cc_body site l; OK (i :: l', site')
    end.

  Definition callconv (f : mf) : res mf :=
    do pm <- arg_moves (mf_params f) (firstn (List.length (mf_params f)) (arg_regs T));
    do '(bs, _) <- fold_left (fun acc '(b, blk) =>
         do '(bs, site) <- acc;
         do '(body, site) <- cc_body site (mb_body blk);
         let body := if Pos.eqb b (mf_entry f) then pm ++ body else body in
         let '(body, t) := match mb_term blk with
                           | MRet r => (body ++ [MCopy (ret_reg T) r], MRetP)
                           | t => (body, t) end in
         OK (PositiveMap.add b (mkMBlock (mb_phis blk) body t) bs, site))
       (fun_blocks f) (OK (PositiveMap.empty _, 1%positive));
    OK (mkMFun [] (mf_objs f) (mf_nslots f) (mf_entry f) bs).
End CallConv.
