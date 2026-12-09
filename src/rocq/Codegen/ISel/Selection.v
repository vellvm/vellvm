(** * Instruction selection: target rules, then every node must be a machine node. *)

From Stdlib Require Import ZArith Bool String List PArith.
From Stdlib Require Import FSets.FMapPositive.
From Vellvm.Codegen Require Import Lib.Res Sem.FunSem IR.SDag ISel.Rewrite ISel.Combine
  ISel.LegalizeTypes ISel.LegalizeOps Target.Desc.
Import ListNotations.

Definition machine_node {opc} (n : snode opc) : bool :=
  match n_op n with
  | SMach _ | SFrameIndex _ | SCopyFromReg _ | SCopyToReg _ | SCall _ => true
  | _ => false
  end.

Definition machine_term {opc} (t : sterm opc) : bool :=
  match t with STRet _ | STBr _ | STMach _ _ _ _ => true | _ => false end.

Definition all_machine {opc} (d : sdag opc) : bool :=
  List.forallb (fun i => match PositiveMap.find i (d_nodes d) with
                         | Some n => machine_node n | None => false end) (d_order d)
  && machine_term (d_term d).

Definition select (T : TargetData) (d : sdag (opc T)) : res (sdag (opc T)) :=
  let d' := sweep (pure_mach T) (rewrite_dag 8 (select_rules T) (select_term T) d) in
  if all_machine d' then OK d' else Error "cannot select".

(** Preconditions of the rewrite proofs ([Iselproof.v]), per DAG: [wf_dag], node arities,
    normalised constants, 64-bit vreg reads, no vreg both read and written, no machine node,
    and the invariants [P] (nodes) and [PT] (terminator). *)
Section Check.
  Context (T : TargetData).
  Local Open Scope Z_scope.

  Definition sel_node_ok (n : snode (opc T)) : bool :=
    match n_op n with
    | SConst c => match n_args n with [] => (0 <=? c) && (c <? 2 ^ bits (n_ty n)) | _ => false end
    | SFrameIndex _ => match n_args n with [] => mvt_eqb (n_ty n) I64 | _ => false end
    | SBin _ | SSetcc _ => Nat.eqb (List.length (n_args n)) 2
    | SCast _ => Nat.eqb (List.length (n_args n)) 1
    | SLoad m => 8 * Z.of_nat (mvt_bytes m) <=? bits (n_ty n)
    | SCall _ | SCopyFromReg _ => mvt_eqb (n_ty n) I64
    | SMach _ => false
    | SCopyToReg _ | SStore _ => true
    end.

  Definition dag_regs (d : sdag (opc T)) (sel : sdop (opc T) -> option vreg) : list vreg :=
    flat_map (fun j => match PositiveMap.find j (d_nodes d) with
                       | Some n => match sel (n_op n) with Some r => [r] | None => [] end
                       | None => [] end) (d_order d).

  Definition reg_read (o : sdop (opc T)) : option vreg :=
    match o with SCopyFromReg r => Some r | _ => None end.
  Definition reg_write (o : sdop (opc T)) : option vreg :=
    match o with SCopyToReg r => Some r | _ => None end.

  Definition sel_dag_ok (P : snode (opc T) -> bool) (PT : sterm (opc T) -> bool) (d : sdag (opc T)) : bool :=
    wf_dag d && PT (d_term d) &&
    forallb (fun r => negb (existsb (Pos.eqb r) (dag_regs d reg_write))) (dag_regs d reg_read) &&
    forallb (fun j => match PositiveMap.find j (d_nodes d) with
                      | Some n => sel_node_ok n && P n | None => true end) (d_order d).

  Definition sel_ok P PT (f : sfun (opc T)) : bool :=
    forallb (fun bb => sel_dag_ok P PT (sb_dag (snd bb))) (PositiveMap.elements (sf_blocks f)).

  Definition legal_node (n : snode (opc T)) : bool := legal_ty T (n_ty n).
  Definition legal_term (t : sterm (opc T)) : bool :=
    match t with
    | STBrCC _ _ _ _ _ => ops_legal T (mkDag (PositiveMap.empty _) [] t 1%positive)
    | _ => true
    end.
End Check.

(** The whole per-block instruction selector. *)
Definition isel_dag (T : TargetData) (d : sdag (opc T)) : res (sdag (opc T)) :=
  let pm := pure_mach T in
  do d <- legalize_ops T (combine pm d);
  select T (combine pm d).

Definition isel (T : TargetData) (f : sfun (opc T)) : res (sfun (opc T)) :=
  let f0 := mkSFun (sf_params f) (sf_vty f) (sf_objs f) (sf_entry f)
             (PositiveMap.map (fun b => mkSBlock (sb_phis b) (combine (pure_mach T) (sb_dag b)))
                (sf_blocks f)) in
  if negb (lt_ok T f0) then Error "cannot legalize types" else
  if negb (sel_ok T (fun _ => true) (fun _ => true) f) then Error "isel: ill-formed DAG" else
  let f := legalize_types T f0 in
  if negb (sel_ok T (legal_node T) (legal_term T) f) then Error "isel: ill-formed legal DAG" else
  do bs <- res_map (fun '(k, b) => do d <- isel_dag T (sb_dag b); OK (k, mkSBlock (sb_phis b) d))
             (PositiveMap.elements (sf_blocks f));
  OK (mkSFun (sf_params f) (sf_vty f) (sf_objs f) (sf_entry f)
        (List.fold_left (fun m '(k, b) => PositiveMap.add k b m) bs (PositiveMap.empty _))).
