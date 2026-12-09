(** * RV64 LegalizeOps and Select rules, and the [TargetData] instance. *)

From Stdlib Require Import ZArith NArith List String Bool PArith.
From Stdlib Require Import FSets.FMapPositive.
From Vellvm.Codegen Require Import Sem.Word IR.SDag ISel.Rewrite Target.Desc RISCV.Target.
Import ListNotations.
Open Scope bool_scope.
Open Scope Z_scope.

Abbreviation rnode := (snode ropc).

Definition msz_of (t : mvt) : Instr.msz :=
  match t with I1 | I8 => Instr.B1 | I16 => Instr.B2 | I32 => Instr.B4 | I64 => Instr.B8 end.
Lemma msz_of_bytes t : Instr.msz_bytes (msz_of t) = mvt_bytes t.
Proof. now destruct t. Qed.

(** ** LegalizeOps: only [slt]/[sltu] compare into a register; branches use six conditions. *)

Definition r_setcc : rule ropc := mkRule "setcc" (fun look next n =>
  match n_op n, n_args n with
  | SSetcc c, [a; b] =>
      let t := n_ty n in
      let cmp c x y := mkNode (SSetcc c) [x; y] t in
      let not_of c x y :=
        Some ([cmp c x y; mkNode (SConst 1) [] t], mkNode (SBin SXor) [next; Pos.succ next] t) in
      match c with
      | CSgt => Some ([], cmp CSlt b a) | CUgt => Some ([], cmp CUlt b a)
      | CSge => not_of CSlt a b | CUge => not_of CUlt a b
      | CSle => not_of CSlt b a | CUle => not_of CUlt b a
      | CEq => Some ([mkNode (SBin SXor) [a; b] t; mkNode (SConst 1) [] t],
                     cmp CUlt next (Pos.succ next))
      | CNe => Some ([mkNode (SConst 0) [] t; mkNode (SBin SXor) [a; b] t],
                     cmp CUlt next (Pos.succ next))
      | CSlt | CUlt => None
      end
  | _, _ => None
  end).

(** Branch conditions RV64 has, swapping operands for the others. *)
Definition br_cond (c : scond) (a b : nid) : scond * nid * nid :=
  match c with
  | CSgt => (CSlt, b, a) | CSle => (CSge, b, a)
  | CUgt => (CUlt, b, a) | CUle => (CUge, b, a)
  | c => (c, a, b)
  end.

Definition t_brcond : trule ropc := mkTRule (fun look next t =>
  match t with
  | STBrCond c bt bf =>
      match look c with
      | Some {| n_op := SSetcc cc; n_args := [a; b] |} =>
          let '(cc', a', b') := br_cond cc a b in Some ([], STBrCC cc' a' b' bt bf)
      | _ => Some ([mkNode (SConst 0) [] I64], STBrCC CNe c next bt bf)
      end
  | _ => None
  end).

Definition legal_node (n : rnode) : bool :=
  mvt_eqb (n_ty n) I64 &&
  match n_op n with
  | SSetcc (CSlt | CUlt) | SBin _ | SConst _ | SFrameIndex _ | SCopyFromReg _ | SCopyToReg _
  | SLoad _ | SStore _ | SCall _ => true
  | _ => false
  end.

Definition legal_term (t : sterm ropc) : bool :=
  match t with
  | STRet _ | STBr _ | STBrCC (CEq | CNe | CSlt | CSge | CUlt | CUge) _ _ _ _ => true
  | _ => false
  end.

Definition rv_ops_legal (d : sdag ropc) : bool :=
  forallb (fun i => match PositiveMap.find i (d_nodes d) with
                    | Some n => legal_node n | None => false end) (d_order d)
  && legal_term (d_term d).

(** ** Select *)

(** Constants, before or after their own selection, in signed 64-bit form. *)
Definition sconst (look : nid -> option rnode) (i : nid) : option Z :=
  match look i with
  | Some {| n_op := SConst c |} | Some {| n_op := SMach (RLI c) |} => Some (sgn 64 (norm 64 c))
  | _ => None
  end.

Definition sel_binop (o : sbinop) : ropc :=
  match o with
  | SAdd => RADD | SSub => RSUB | SMul => RMUL | SAnd => RAND | SOr => ROR | SXor => RXOR
  | SShl => RSLL | SSrl => RSRL | SSra => RSRA
  | SUDiv => RDIVU | SSDiv => RDIV | SURem => RREMU | SSRem => RREM
  end.

Definition sel_binop_imm (o : sbinop) (c : Z) : option ropc :=
  match o with
  | SAdd => opt_imm RADDI c | SSub => opt_imm RADDI (sgn 64 (norm 64 (- c)))
  | SAnd => opt_imm RANDI c | SOr => opt_imm RORI c | SXor => opt_imm RXORI c
  | SShl => Some (RSLLI (c mod 64)) | SSrl => Some (RSRLI (c mod 64))
  | SSra => Some (RSRAI (c mod 64))
  | SMul | SUDiv | SSDiv | SURem | SSRem => None
  end.

(** [a] as base plus a 12-bit offset. *)
Definition addr_mode (look : nid -> option rnode) (a : nid) : nid * Z :=
  match look a with
  | Some {| n_op := SMach (RADDI k); n_args := [b] |} => (b, k)
  | _ => (a, 0)
  end.

Definition r_select : rule ropc := mkRule "select" (fun look _ n =>
  let mk o args := Some ([], mkNode (SMach o) args (n_ty n)) in
  match n_op n, n_args n with
  | SBin o, [a; b] =>
      match option_map (sel_binop_imm o) (sconst look b) with
      | Some (Some o') => mk o' [a]
      | _ => mk (sel_binop o) [a; b]
      end
  | SSetcc c, [a; b] =>
      match c, sconst look b with
      | CSlt, Some k => if simm12 k then mk (RSLTI k) [a] else mk RSLT [a; b]
      | CUlt, Some k => if simm12 k then mk (RSLTIU k) [a] else mk RSLTU [a; b]
      | CSlt, None => mk RSLT [a; b]
      | CUlt, None => mk RSLTU [a; b]
      | _, _ => None
      end
  | SConst c, [] => mk (RLI c) []
  | SLoad m, [a] => let '(b, k) := addr_mode look a in mk (RLD (msz_of m) k) [b]
  | SStore m, [v; a] => let '(b, k) := addr_mode look a in mk (RSD (msz_of m) k) [v; b]
  | _, _ => None
  end).

Definition t_select : trule ropc := mkTRule (fun _ _ t =>
  match t with
  | STBrCC c a b bt bf => Some ([], STMach (RBcc c) [a; b] bt bf)
  | _ => None
  end).

Definition rv_mk_addi := opt_imm RADDI.
Definition rv_mk_ld := opt_imm (RLD Instr.B8).
Definition rv_mk_sd := opt_imm (RSD Instr.B8).

Definition T_rv : TargetData := {|
  preg := rreg; preg_eq := rreg_eq;
  opc := ropc; op_sem := rv_op_sem; ld_spec := rv_ld_spec; st_spec := rv_st_spec;
  br_sem := rv_br_sem;
  legal_ty := fun t => mvt_eqb t I64;
  lops_rules := [r_setcc]; select_rules := [r_select];
  lops_term := t_brcond; select_term := t_select;
  ops_legal := rv_ops_legal;
  alloc_regs := rv_alloc; arg_regs := rv_args; callee_saved := rv_callee_saved;
  ret_reg := r_a0; sp := r_sp; ra := r_ra; zero := r_zero;
  tmp0 := r_t0; tmp1 := r_t1; tmp2 := r_t2;
  mk_li := RLI; li_imm := fun o => match o with RLI c => Some c | _ => None end;
  mk_slli := RSLLI;
  mk_addi := rv_mk_addi; mk_ld := rv_mk_ld; mk_sd := rv_mk_sd;
  mk_bltu := RBcc CUlt |}.
