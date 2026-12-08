(** * SSA destruction after colouring: parallel copies on edges, splitting critical ones. *)

From Stdlib Require Import List Bool PArith String.
From Stdlib Require Import FSets.FMapPositive.
From Vellvm.Codegen Require Import Sem.FunSem IR.MIR Target.Desc Machine.Parmove Lib.Res.
Import ListNotations.

Section PhiElim.
  Context (T : TargetData).
  Abbreviation mf := (mfun (opc T) (preg T)).
  Abbreviation mb := (mblock (opc T) (preg T)).

  Definition edge_moves (b : mb) (p : bid) : list (minstr (opc T) (preg T)) :=
    let ms := flat_map (fun '(d, args) =>
                match find (fun '(q, _) => Pos.eqb q p) args with
                | Some (_, s) => [(d, s)] | None => [] end) (mb_phis b) in
    map (fun '(d, s) => MCopy d s) (parmove (preg_eqb T) (tmp0 T) ms).

  Definition max_bid (f : mf) : bid := fold_left Pos.max (map fst (fun_blocks f)) 1%positive.

  (** Process the edge [p -> s] (one successor slot): returns the new target of the slot. *)
  Definition lower_edge (f : mf) (blocks : PositiveMap.tree mb) (next : bid) (p s : bid) (jmp : bool)
    : PositiveMap.tree mb * bid * bid :=
    match PositiveMap.find s (mf_blocks f) with
    | Some sb =>
        match mb_phis sb with
        | [] => (blocks, next, s)
        | _ =>
            let seq := edge_moves sb p in
            if jmp then
              match PositiveMap.find p blocks with
              | Some pb => (PositiveMap.add p (mkMBlock [] (mb_body pb ++ seq) (mb_term pb)) blocks, next, s)
              | None => (blocks, next, s)
              end
            else (PositiveMap.add next (mkMBlock [] seq (MJmp s)) blocks, Pos.succ next, next)
        end
    | None => (blocks, next, s)
    end.

  Definition phi_elim_core (f : mf) : mf :=
    let blocks := PositiveMap.map (fun b => mkMBlock [] (mb_body b) (mb_term b)) (mf_blocks f) in
    let '(blocks, _) := fold_left (fun '(blocks, next) '(p, pb) =>
      match mb_term pb with
      | MJmp s => let '(blocks, next, _) := lower_edge f blocks next p s true in (blocks, next)
      | MBr o ss bt bf =>
          let '(blocks, next, bt') := lower_edge f blocks next p bt false in
          let '(blocks, next, bf') := lower_edge f blocks next p bf false in
          match PositiveMap.find p blocks with
          | Some b => (PositiveMap.add p (mkMBlock [] (mb_body b) (MBr o ss bt' bf')) blocks, next)
          | None => (blocks, next)
          end
      | _ => (blocks, next)
      end) (fun_blocks f) (blocks, Pos.succ (max_bid f)) in
    mkMFun (mf_params f) (mf_objs f) (mf_nslots f) (mf_entry f) blocks.

  (** Precondition: entry has no phis; phi destinations distinct and not [tmp0];
      [tmp0] is never read (phi argument, instruction or terminator use). *)
  Fixpoint nodupb (l : list (preg T)) : bool :=
    match l with [] => true | x :: l => negb (existsb (preg_eqb T x) l) && nodupb l end.
  Definition not_tmp0 (r : preg T) : bool := negb (preg_eqb T r (tmp0 T)).
  Definition phi_elim_ok (f : mf) : bool :=
    match PositiveMap.find (mf_entry f) (mf_blocks f) with
    | Some b => match mb_phis b with [] => true | _ => false end
    | None => true
    end &&
    forallb (fun '(_, b) =>
      let ds := map fst (mb_phis b) in
      nodupb ds &&
      forallb not_tmp0 ds &&
      forallb (fun '(_, args) => forallb (fun '(_, s) => not_tmp0 s) args) (mb_phis b) &&
      forallb (fun i => forallb not_tmp0 (instr_uses i)) (mb_body b) &&
      forallb not_tmp0 (term_uses (mb_term b))) (fun_blocks f).

  Definition phi_elim (f : mf) : res mf :=
    if phi_elim_ok f then OK (phi_elim_core f) else Error "phi_elim: precondition"%string.
End PhiElim.
