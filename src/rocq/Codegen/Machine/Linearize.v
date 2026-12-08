(** * Linearisation: blocks in a fixed order, jumps to the next block dropped. *)

From Stdlib Require Import ZArith List String Bool PArith.
From Stdlib Require Import FSets.FMapPositive.
From Vellvm.Codegen Require Import Lib.Res Sem.FunSem IR.MIR IR.Asm Target.Desc.
Import ListNotations.

Section Linearize.
  Context {opc R : Type}.
  Abbreviation mf := (mfun opc R).

  (** Entry first, then the other blocks in ascending [bid]. *)
  Definition block_order (f : mf) : list bid :=
    mf_entry f :: filter (fun b => negb (Pos.eqb b (mf_entry f))) (map fst (fun_blocks f)).

  Definition lin_term (t : mterm opc R) (next : option bid) : res (list (ainstr opc R)) :=
    let jmp b := match next with Some n => if Pos.eqb n b then [] else [AJmp b] | None => [AJmp b] end in
    match t with
    | MJmp b => OK (jmp b)
    | MBr o ss bt bf => OK (ABr o ss bt :: jmp bf)
    | MRetP => OK [ARet]
    | MOom => OK [AOom]
    | MRet _ => Error "MRet after call lowering"
    end.

  Definition lin_instr (i : minstr opc R) : res (ainstr opc R) :=
    match i with
    | MOp o d ss => OK (AOp o d ss)
    | MLoad o d b => OK (ALoad o d b)
    | MStore o s b => OK (AStore o s b)
    | MCallP g site => OK (ACall g site)
    | _ => Error "pseudo instruction at linearisation"
    end.

  Fixpoint lin_blocks (f : mf) (order : list bid) : res (list (ainstr opc R)) :=
    match order with
    | [] => OK []
    | b :: rest =>
        do blk <- match PositiveMap.find b (mf_blocks f) with
                  | Some blk => OK blk | None => Error "linearize: missing block" end;
        do _ <- if forallb (fun s => match PositiveMap.find s (mf_blocks f) with Some _ => true | None => false end)
                           (mterm_succs (mb_term blk))
                then OK tt else Error "unknown branch target";
        do body <- res_map lin_instr (mb_body blk);
        do t <- lin_term (mb_term blk) (hd_error rest);
        do tl <- lin_blocks f rest;
        OK (ALabel b :: body ++ t ++ tl)
    end.

  Definition linearize (f : mf) (F : Z) : res (afun opc R) :=
    do code <- lin_blocks f (block_order f); OK (mkAFun F code).
End Linearize.
