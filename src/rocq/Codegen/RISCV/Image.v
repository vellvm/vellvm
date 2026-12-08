(** * A loadable RV64 image: stub, then the functions in ascending [fname]. *)

From Stdlib Require Import ZArith List String PArith.
From Vellvm Require Import Numeric.Integers.
From Vellvm.Codegen Require Import Sem.Word Sem.FunSem RISCV.Instr.
Import ListNotations.
Open Scope Z_scope.

(** What the printer needs to label an address. *)
Variant label := LFun (f : fname) | LBlock (f : fname) (b : bid) | LOom.

Record image := {
  img_base : Z;
  img_code : list rv_instr;          (* [jal ra, main] [halt: jal x0, 0] [oom: jal x0, 0] functions *)
  img_halt : Z; img_oom : Z; img_stk_top : Z; img_stk_limit : Z;
  img_fsz_l : list (fname * Z);
  img_ra_l : list ((fname * positive) * Z);
  img_labels : list (Z * label) }.

Definition img_fsz (img : image) (f : fname) : Z :=
  match find (fun '(g, _) => Pos.eqb f g) (img_fsz_l img) with Some (_, z) => z | None => 0 end.

Definition img_ra (img : image) (f : fname) (site : positive) : i64 :=
  match find (fun '((g, s), _) => Pos.eqb f g && Pos.eqb site s)%bool (img_ra_l img) with
  | Some (_, a) => repr a | None => zero
  end.

Definition word_bytes (i : rv_instr) : list i8 :=
  match rv_encode i with Some w => encode_le 4 w | None => [] end.

Definition img_bytes (img : image) : list i8 := flat_map word_bytes (img_code img).
