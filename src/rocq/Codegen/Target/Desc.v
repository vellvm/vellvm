(** * Target description: what the generic passes need to know about an ISA. *)

From Stdlib Require Import ZArith List String.
From Vellvm Require Import Numeric.Integers.
From Vellvm.Codegen Require Import Sem.Word IR.SDag ISel.Rewrite.

Record TargetData := {
  preg : Type; preg_eq : forall a b : preg, {a = b} + {a <> b};
  opc  : Type;                                            (* opcode with its immediates *)
  op_sem  : opc -> list i64 -> option i64;                (* pure instructions *)
  ld_spec : opc -> option (nat * bool * Z);               (* bytes, sign-extend, offset *)
  st_spec : opc -> option (nat * Z);
  br_sem  : opc -> list i64 -> option bool;               (* conditional branches *)
  legal_ty : mvt -> bool;
  lops_rules : list (rule opc); select_rules : list (rule opc);
  lops_term : trule opc; select_term : trule opc;
  ops_legal : sdag opc -> bool;                           (* the output of LegalizeOps *)
  alloc_regs : list preg; arg_regs : list preg; callee_saved : list preg;
  ret_reg : preg; sp : preg; ra : preg; zero : preg; tmp0 : preg; tmp1 : preg; tmp2 : preg;
  mk_li : Z -> opc; li_imm : opc -> option Z;   (* [li_imm (mk_li c) = Some c] *)
  mk_slli : Z -> opc;
  mk_addi : Z -> option opc; mk_ld : Z -> option opc; mk_sd : Z -> option opc;
  mk_bltu : opc }.

Definition preg_eqb (T : TargetData) (a b : preg T) : bool :=
  if preg_eq T a b then true else false.

Lemma preg_eqb_spec T (a b : preg T) : preg_eqb T a b = true <-> a = b.
Proof. unfold preg_eqb; destruct (preg_eq T a b); split; congruence. Qed.

Definition pure_mach (T : TargetData) (o : opc T) : bool :=
  match ld_spec T o, st_spec T o with None, None => true | _, _ => false end.
