(** * SelectionDAG: per-block DAGs of nodes with stable ids, in evaluation order. *)

From Stdlib Require Import ZArith List String Bool PArith.
From Stdlib Require Import FSets.FMapPositive MSets.MSetPositive.
From Vellvm.Codegen Require Import Sem.FunSem.
Import ListNotations.
Open Scope bool_scope.
Open Scope Z_scope.

Definition nid := positive.

Inductive mvt := I1 | I8 | I16 | I32 | I64.
Definition bits (t : mvt) : Z :=
  match t with I1 => 1 | I8 => 8 | I16 => 16 | I32 => 32 | I64 => 64 end.
Definition mvt_bytes (t : mvt) : nat :=
  match t with I1 | I8 => 1 | I16 => 2 | I32 => 4 | I64 => 8 end.
Definition mvt_eqb (a b : mvt) : bool :=
  match a, b with
  | I1, I1 | I8, I8 | I16, I16 | I32, I32 | I64, I64 => true | _, _ => false end.

Inductive sbinop := SAdd | SSub | SMul | SAnd | SOr | SXor | SShl | SSrl | SSra.
Inductive scond  := CEq | CNe | CSlt | CSle | CSgt | CSge | CUlt | CUle | CUgt | CUge.
Inductive scast  := CZext | CSext | CTrunc.

Inductive sdop (opc : Type) :=
| SConst (c : Z) | SFrameIndex (i : nat) | SCopyFromReg (r : vreg)
| SBin (o : sbinop) | SSetcc (c : scond) | SCast (k : scast)
| SLoad | SStore | SCopyToReg (r : vreg) | SCall (f : fname)
| SMach (o : opc).
Arguments SConst {opc}. Arguments SFrameIndex {opc}. Arguments SCopyFromReg {opc}.
Arguments SBin {opc}. Arguments SSetcc {opc}. Arguments SCast {opc}.
Arguments SLoad {opc}. Arguments SStore {opc}. Arguments SCopyToReg {opc}.
Arguments SCall {opc}. Arguments SMach {opc}.

Record snode opc := mkNode { n_op : sdop opc; n_args : list nid; n_ty : mvt }.
Arguments mkNode {opc}. Arguments n_op {opc}. Arguments n_args {opc}. Arguments n_ty {opc}.

Inductive sterm opc :=
| STRet (v : nid) | STBr (b : bid) | STBrCond (c : nid) (bt bf : bid)
| STBrCC (c : scond) (a b : nid) (bt bf : bid)
| STMach (o : opc) (args : list nid) (bt bf : bid).
Arguments STRet {opc}. Arguments STBr {opc}. Arguments STBrCond {opc}.
Arguments STBrCC {opc}. Arguments STMach {opc}.

Record sdag opc := mkDag {
  d_nodes : PositiveMap.tree (snode opc); d_order : list nid; d_term : sterm opc; d_next : nid }.
Arguments mkDag {opc}. Arguments d_nodes {opc}. Arguments d_order {opc}.
Arguments d_term {opc}. Arguments d_next {opc}.

Record sblock opc := mkSBlock { sb_phis : list (vreg * list (bid * vreg)); sb_dag : sdag opc }.
Arguments mkSBlock {opc}. Arguments sb_phis {opc}. Arguments sb_dag {opc}.

Record sfun opc := mkSFun {
  sf_params : list vreg; sf_vty : PositiveMap.tree mvt; sf_objs : list fobj;
  sf_entry : bid; sf_blocks : PositiveMap.tree (sblock opc) }.
Arguments mkSFun {opc}. Arguments sf_params {opc}. Arguments sf_vty {opc}.
Arguments sf_objs {opc}. Arguments sf_entry {opc}. Arguments sf_blocks {opc}.

Definition sprog opc := PositiveMap.tree (sfun opc).

Definition term_args {opc} (t : sterm opc) : list nid :=
  match t with
  | STRet v => [v] | STBr _ => [] | STBrCond c _ _ => [c]
  | STBrCC _ a b _ _ => [a; b] | STMach _ args _ _ => args
  end.

Definition term_succs {opc} (t : sterm opc) : list bid :=
  match t with
  | STRet _ => [] | STBr b => [b] | STBrCond _ bt bf | STBrCC _ _ _ bt bf
  | STMach _ _ bt bf => [bt; bf]
  end.

(** Well-formedness: nodes listed once, operands before users, ids below [d_next]. *)
Fixpoint wf_order {opc} (ns : PositiveMap.tree (snode opc)) (seen : PositiveSet.t) (l : list nid)
  : option PositiveSet.t :=
  match l with
  | [] => Some seen
  | i :: l =>
      match PositiveMap.find i ns with
      | Some n =>
          if negb (PositiveSet.mem i seen)
             && forallb (fun a => PositiveSet.mem a seen) (n_args n)
          then wf_order ns (PositiveSet.add i seen) l else None
      | None => None
      end
  end.

Definition wf_dag {opc} (d : sdag opc) : bool :=
  match wf_order (d_nodes d) PositiveSet.empty (d_order d) with
  | Some seen =>
      forallb (fun a => PositiveSet.mem a seen) (term_args (d_term d))
      && forallb (fun i => Pos.ltb i (d_next d)) (d_order d)
  | None => false
  end.
