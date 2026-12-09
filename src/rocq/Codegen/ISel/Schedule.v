(** * Scheduling: emit the selected DAG nodes in stored order as MIR over vregs. *)

From Stdlib Require Import ZArith List String Bool PArith.
From Stdlib Require Import FSets.FMapPositive.
From Vellvm.Codegen Require Import Lib.Res Sem.FunSem IR.SDag IR.MIR Target.Desc.
Import ListNotations.
Open Scope bool_scope.

Section Schedule.
  Context (T : TargetData).
  Abbreviation opc := (opc T).

  Definition vr_of (nv : PositiveMap.tree vreg) (i : nid) : res vreg :=
    match PositiveMap.find i nv with Some r => OK r | None => Error "schedule: operand" end.

  Definition sched_node (nv : PositiveMap.tree vreg) (next : vreg) (i : nid) (n : snode opc)
    : res (PositiveMap.tree vreg * vreg * list (minstr opc vreg)) :=
    let d := next in
    let nv' := PositiveMap.add i d nv in
    match n_op n, n_args n with
    | SCopyFromReg r, [] => OK (PositiveMap.add i r nv, next, [])
    | SCopyToReg r, [v] => do x <- vr_of nv v; OK (nv, next, [MCopy r x])
    | SFrameIndex k, [] => OK (nv', Pos.succ next, [MFrameAddr d k])
    | SCall f, args => do xs <- res_map (vr_of nv) args; OK (nv', Pos.succ next, [MCall d f xs])
    | SMach o, args =>
        do xs <- res_map (vr_of nv) args;
        match ld_spec T o, st_spec T o, xs with
        | Some _, _, [b] => OK (nv', Pos.succ next, [MLoad o d b])
        | None, Some _, [s; b] => OK (nv, next, [MStore o s b])
        | None, None, xs => OK (nv', Pos.succ next, [MOp o d xs])
        | _, _, _ => Error "schedule: bad memory operands"
        end
    | _, _ => Error "schedule: unselected node"
    end.

  Definition sched_block (next : vreg) (b : sblock opc) : res (mblock opc vreg * vreg) :=
    let dg := sb_dag b in
    do '(nv, next, code) <- fold_left (fun acc i =>
         do '(nv, next, code) <- acc;
         match PositiveMap.find i (d_nodes dg) with
         | Some n => do '(nv, next, c) <- sched_node nv next i n; OK (nv, next, code ++ c)
         | None => Error "schedule: missing node"
         end) (d_order dg) (OK (PositiveMap.empty _, next, []));
    do t <- match d_term dg with
            | STRet v => do x <- vr_of nv v; OK (MRet x)
            | STBr b => OK (MJmp b)
            | STMach o args bt bf => do xs <- res_map (vr_of nv) args; OK (MBr o xs bt bf)
            | _ => Error "schedule: unselected terminator"
            end;
    OK (mkMBlock (sb_phis b) code t, next).

  (** First vreg above every vreg of [f]. *)
  Definition sf_vmax (f : sfun opc) : vreg :=
    let mx := fold_left Pos.max (sf_params f) 1%positive in
    let mx := PositiveMap.fold (fun r _ m => Pos.max r m) (sf_vty f) mx in
    let mx := PositiveMap.fold (fun _ b m =>
                fold_left (fun m '(d, args) => fold_left (fun m '(_, r) => Pos.max r m) args (Pos.max d m))
                          (sb_phis b) m) (sf_blocks f) mx in
    Pos.succ mx.

  (** Side conditions of [Scheduleproof.schedule_correct]: no node twice in an evaluation order;
      copies and phi arguments on vregs below [sf_vmax]; no block writes a vreg it also reads. *)
  Fixpoint nodup_b (seen : PositiveMap.tree unit) (l : list positive) : bool :=
    match l with
    | [] => true
    | x :: l => match PositiveMap.find x seen with
                | Some _ => false
                | None => nodup_b (PositiveMap.add x tt seen) l
                end
    end.

  Definition is_from (r : vreg) (n : snode opc) : bool :=
    match n_op n with SCopyFromReg r' => Pos.eqb r r' | _ => false end.

  Definition copies_ok_b (B : vreg) (d : sdag opc) : bool :=
    let ns := PositiveMap.elements (d_nodes d) in
    forallb (fun '(_, n) =>
      match n_op n with
      | SCopyFromReg r => Pos.ltb r B
      | SCopyToReg r => Pos.ltb r B && negb (existsb (fun '(_, n') => is_from r n') ns)
      | _ => true
      end) ns.

  Definition phis_ok_b (B : vreg) (phis : list (vreg * list (bid * vreg))) : bool :=
    forallb (fun '(_, args) => forallb (fun '(_, r) => Pos.ltb r B) args) phis.

  Definition wf_sched_b (f : sfun opc) : bool :=
    forallb (fun '(_, b) => nodup_b (PositiveMap.empty _) (d_order (sb_dag b)) &&
                            copies_ok_b (sf_vmax f) (sb_dag b) && phis_ok_b (sf_vmax f) (sb_phis b))
            (PositiveMap.elements (sf_blocks f)).

  Definition schedule (f : sfun opc) : res (mfun opc vreg) :=
    if negb (wf_sched_b f) then Error "schedule: ill-formed DAG" else
    do '(bs, _) <- fold_left (fun acc '(k, b) =>
         do '(bs, next) <- acc;
         do '(mb, next) <- sched_block next b;
         OK (PositiveMap.add k mb bs, next)) (PositiveMap.elements (sf_blocks f))
         (OK (PositiveMap.empty _, sf_vmax f));
    OK (mkMFun (sf_params f) (sf_objs f) 0 (sf_entry f) bs).
End Schedule.
