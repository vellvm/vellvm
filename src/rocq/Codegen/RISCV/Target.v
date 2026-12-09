(** * RV64 opcodes, their semantics and the register file. *)

From Stdlib Require Import ZArith NArith List String Bool.
From Vellvm Require Import Numeric.Integers.
From Vellvm.Codegen Require Import Sem.Word IR.SDag.
From Vellvm.Codegen Require RISCV.Instr.
Import ListNotations.
Open Scope Z_scope.

Inductive ropc :=
| RADD | RSUB | RMUL | RAND | ROR | RXOR | RSLL | RSRL | RSRA | RSLT | RSLTU | RDIV | RDIVU | RREM | RREMU
| RADDI (imm : Z) | RSLTI (imm : Z) | RSLTIU (imm : Z) | RXORI (imm : Z) | RORI (imm : Z) | RANDI (imm : Z)
| RSLLI (sh : Z) | RSRLI (sh : Z) | RSRAI (sh : Z)
| RLD (m : Instr.msz) (off : Z) | RSD (m : Instr.msz) (off : Z)
| RBcc (c : scond)
| RLI (imm : Z).

Definition b64 (b : bool) : i64 := if b then one else zero.

(** Division and remainder with RISC-V's results for a zero divisor; signed overflow wraps. *)
Definition rv_div  (x y : i64) : i64 := if eq y zero then repr (-1) else divs x y.
Definition rv_divu (x y : i64) : i64 := if eq y zero then repr (-1) else divu x y.
Definition rv_rem  (x y : i64) : i64 := if eq y zero then x else mods x y.
Definition rv_remu (x y : i64) : i64 := if eq y zero then x else modu x y.

Definition rv_op_sem (o : ropc) (args : list i64) : option i64 :=
  match o, args with
  | RADD, [x; y] => Some (add x y) | RSUB, [x; y] => Some (sub x y)
  | RMUL, [x; y] => Some (mul x y) | RAND, [x; y] => Some (and x y)
  | ROR, [x; y] => Some (or x y) | RXOR, [x; y] => Some (xor x y)
  | RSLL, [x; y] => Some (shl x (and y (repr 63)))
  | RSRL, [x; y] => Some (shru x (and y (repr 63)))
  | RSRA, [x; y] => Some (shr x (and y (repr 63)))
  | RSLT, [x; y] => Some (b64 (lt x y)) | RSLTU, [x; y] => Some (b64 (ltu x y))
  | RDIV, [x; y] => Some (rv_div x y) | RDIVU, [x; y] => Some (rv_divu x y)
  | RREM, [x; y] => Some (rv_rem x y) | RREMU, [x; y] => Some (rv_remu x y)
  | RADDI i, [x] => Some (add x (repr i)) | RSLTI i, [x] => Some (b64 (lt x (repr i)))
  | RSLTIU i, [x] => Some (b64 (ltu x (repr i)))
  | RXORI i, [x] => Some (xor x (repr i)) | RORI i, [x] => Some (or x (repr i))
  | RANDI i, [x] => Some (and x (repr i))
  | RSLLI s, [x] => Some (shl x (repr s)) | RSRLI s, [x] => Some (shru x (repr s))
  | RSRAI s, [x] => Some (shr x (repr s))
  | RLI i, [] => Some (repr i)
  | _, _ => None
  end.

Definition rv_ld_spec (o : ropc) : option (nat * bool * Z) :=
  match o with RLD m off => Some (Instr.msz_bytes m, false, off) | _ => None end.
Definition rv_st_spec (o : ropc) : option (nat * Z) :=
  match o with RSD m off => Some (Instr.msz_bytes m, off) | _ => None end.

Definition rv_br_sem (o : ropc) (args : list i64) : option bool :=
  match o, args with
  | RBcc CEq, [x; y] => Some (eq x y) | RBcc CNe, [x; y] => Some (negb (eq x y))
  | RBcc CSlt, [x; y] => Some (lt x y) | RBcc CSge, [x; y] => Some (negb (lt x y))
  | RBcc CUlt, [x; y] => Some (ltu x y) | RBcc CUge, [x; y] => Some (negb (ltu x y))
  | _, _ => None
  end.

Definition simm12 (c : Z) : bool := (-2048 <=? c) && (c <=? 2047).

(** Registers [x0..x31]. *)
Definition rreg := {n : N | (n < 32)%N}.
Definition rreg_eq (a b : rreg) : {a = b} + {a <> b}.
Proof.
  destruct a as [a Ha], b as [b Hb]. destruct (N.eq_dec a b) as [<-|NE].
  - left. f_equal. apply Eqdep_dec.UIP_dec. decide equality.
  - right. intros H; inversion H; auto.
Defined.

Definition xr (n : N) : rreg :=
  match N.ltb n 32 as b return N.ltb n 32 = b -> rreg with
  | true => fun H => exist _ n (proj1 (N.ltb_lt n 32) H)
  | false => fun _ => exist _ 0%N eq_refl
  end eq_refl.
Definition rnum (r : rreg) : N := proj1_sig r.

Definition r_zero := xr 0. Definition r_ra := xr 1. Definition r_sp := xr 2.
Definition r_t0 := xr 5. Definition r_t1 := xr 6. Definition r_t2 := xr 7.
Definition r_a0 := xr 10.
(** Allocatable: callee-saved [s0..s11]. *)
Definition rv_alloc : list rreg := map xr [8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%N.
Definition rv_args : list rreg := map xr [10; 11; 12; 13; 14; 15; 16; 17]%N.
Definition rv_callee_saved : list rreg := rv_alloc.

Definition opt_imm (mk : Z -> ropc) (c : Z) : option ropc := if simm12 c then Some (mk c) else None.
