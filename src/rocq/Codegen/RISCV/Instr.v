(** * RV64IM instructions with numeric fields: 32-bit encoding and GNU syntax. *)

From Stdlib Require Import ZArith NArith List String Ascii Bool.
From Vellvm Require Import Utils.StringUtil.
Import ListNotations.
Open Scope Z_scope.

Inductive rfun := FADD | FSUB | FSLL | FSLT | FSLTU | FXOR | FSRL | FSRA | FOR | FAND | FMUL
               | FDIV | FDIVU | FREM | FREMU.
Inductive ifun := FADDI | FSLTI | FSLTIU | FXORI | FORI | FANDI | FSLLI | FSRLI | FSRAI.
Inductive bfun := FBEQ | FBNE | FBLT | FBGE | FBLTU | FBGEU.

(** Access widths: [lbu]/[sb], [lhu]/[sh], [lwu]/[sw], [ld]/[sd]; narrow loads zero-extend. *)
Inductive msz := B1 | B2 | B4 | B8.
Definition msz_bytes (m : msz) : nat := match m with B1 => 1 | B2 => 2 | B4 => 4 | B8 => 8 end.
Definition load_f3 (m : msz) : Z := match m with B1 => 4 | B2 => 5 | B4 => 6 | B8 => 3 end.
Definition store_f3 (m : msz) : Z := match m with B1 => 0 | B2 => 1 | B4 => 2 | B8 => 3 end.

Inductive rv_instr :=
| RR (f : rfun) (rd rs1 rs2 : N)
| RI (f : ifun) (rd rs1 : N) (imm : Z)
| LOAD (m : msz) (rd rs1 : N) (off : Z)
| STORE (m : msz) (rs2 rs1 : N) (off : Z)
| BR (f : bfun) (rs1 rs2 : N) (off : Z)          (* byte offset from this instruction *)
| JAL (rd : N) (off : Z)
| JALR (rd rs1 : N) (off : Z).

Definition rfun_code (f : rfun) : Z * Z :=          (* funct3, funct7 *)
  match f with
  | FADD => (0, 0) | FSUB => (0, 32) | FSLL => (1, 0) | FSLT => (2, 0) | FSLTU => (3, 0)
  | FXOR => (4, 0) | FSRL => (5, 0) | FSRA => (5, 32) | FOR => (6, 0) | FAND => (7, 0)
  | FMUL => (0, 1) | FDIV => (4, 1) | FDIVU => (5, 1) | FREM => (6, 1) | FREMU => (7, 1)
  end.

Definition ifun_f3 (f : ifun) : Z :=
  match f with
  | FADDI => 0 | FSLTI => 2 | FSLTIU => 3 | FXORI => 4 | FORI => 6 | FANDI => 7
  | FSLLI => 1 | FSRLI => 5 | FSRAI => 5
  end.

Definition bfun_f3 (f : bfun) : Z :=
  match f with FBEQ => 0 | FBNE => 1 | FBLT => 4 | FBGE => 5 | FBLTU => 6 | FBGEU => 7 end.

Definition in_range (lo hi x : Z) : bool := (lo <=? x) && (x <=? hi).
Definition reg_ok (r : N) : bool := (r <? 32)%N.
Definition bits (x lo n : Z) : Z := Z.land (Z.shiftr x lo) (Z.ones n).
Definition sh (x n : Z) : Z := Z.shiftl x n.
Definition rz (r : N) : Z := Z.of_N r.

(** Shift amounts are 6-bit fields; [srai] carries 0x400 in its immediate. *)
Definition imm12 (f : ifun) (imm : Z) : option Z :=
  match f with
  | FSLLI | FSRLI => if in_range 0 63 imm then Some imm else None
  | FSRAI => if in_range 0 63 imm then Some (1024 + imm) else None
  | _ => if in_range (-2048) 2047 imm then Some (imm mod 4096) else None
  end.

Definition enc_i (opcode f3 : Z) (rd rs1 : N) (imm : Z) : Z :=
  sh imm 20 + sh (rz rs1) 15 + sh f3 12 + sh (rz rd) 7 + opcode.

Definition rv_encode (i : rv_instr) : option Z :=
  match i with
  | RR f rd rs1 rs2 =>
      if reg_ok rd && reg_ok rs1 && reg_ok rs2 then
        let '(f3, f7) := rfun_code f in
        Some (sh f7 25 + sh (rz rs2) 20 + sh (rz rs1) 15 + sh f3 12 + sh (rz rd) 7 + 51)
      else None
  | RI f rd rs1 imm =>
      if reg_ok rd && reg_ok rs1 then option_map (enc_i 19 (ifun_f3 f) rd rs1) (imm12 f imm) else None
  | LOAD m rd rs1 off =>
      if reg_ok rd && reg_ok rs1 && in_range (-2048) 2047 off then Some (enc_i 3 (load_f3 m) rd rs1 (off mod 4096))
      else None
  | STORE m rs2 rs1 off =>
      if reg_ok rs2 && reg_ok rs1 && in_range (-2048) 2047 off then
        let u := off mod 4096 in
        Some (sh (bits u 5 7) 25 + sh (rz rs2) 20 + sh (rz rs1) 15 + sh (store_f3 m) 12 + sh (bits u 0 5) 7 + 35)
      else None
  | BR f rs1 rs2 off =>
      if reg_ok rs1 && reg_ok rs2 && in_range (-4096) 4094 off && Z.even off then
        let u := off mod 8192 in
        Some (sh (bits u 12 1) 31 + sh (bits u 5 6) 25 + sh (rz rs2) 20 + sh (rz rs1) 15
              + sh (bfun_f3 f) 12 + sh (bits u 1 4) 8 + sh (bits u 11 1) 7 + 99)
      else None
  | JAL rd off =>
      if reg_ok rd && in_range (-1048576) 1048574 off && Z.even off then
        let u := off mod 2097152 in
        Some (sh (bits u 20 1) 31 + sh (bits u 1 10) 21 + sh (bits u 11 1) 20 + sh (bits u 12 8) 12
              + sh (rz rd) 7 + 111)
      else None
  | JALR rd rs1 off =>
      if reg_ok rd && reg_ok rs1 && in_range (-2048) 2047 off then Some (enc_i 103 0 rd rs1 (off mod 4096))
      else None
  end.

(** ** GNU syntax; branch and jump targets are supplied as text by the caller. *)
Definition rfun_mn (f : rfun) : string :=
  match f with
  | FADD => "add" | FSUB => "sub" | FSLL => "sll" | FSLT => "slt" | FSLTU => "sltu" | FXOR => "xor"
  | FSRL => "srl" | FSRA => "sra" | FOR => "or" | FAND => "and" | FMUL => "mul"
  | FDIV => "div" | FDIVU => "divu" | FREM => "rem" | FREMU => "remu"
  end.
Definition ifun_mn (f : ifun) : string :=
  match f with
  | FADDI => "addi" | FSLTI => "slti" | FSLTIU => "sltiu" | FXORI => "xori" | FORI => "ori"
  | FANDI => "andi" | FSLLI => "slli" | FSRLI => "srli" | FSRAI => "srai"
  end.
Definition bfun_mn (f : bfun) : string :=
  match f with
  | FBEQ => "beq" | FBNE => "bne" | FBLT => "blt" | FBGE => "bge" | FBLTU => "bltu" | FBGEU => "bgeu"
  end.

Definition xreg (r : N) : string := "x" ++ show_Z (Z.of_N r).
Definition cs (l : list string) : string :=
  match l with [] => "" | x :: l => fold_left (fun acc s => acc ++ ", " ++ s) l x end.

Definition rv_print (target : string) (i : rv_instr) : string :=
  match i with
  | RR f rd rs1 rs2 => rfun_mn f ++ " " ++ cs [xreg rd; xreg rs1; xreg rs2]
  | RI f rd rs1 imm => ifun_mn f ++ " " ++ cs [xreg rd; xreg rs1; show_Z imm]
  | LOAD m rd rs1 off =>
      match m with B1 => "lbu " | B2 => "lhu " | B4 => "lwu " | B8 => "ld " end
        ++ xreg rd ++ ", " ++ show_Z off ++ "(" ++ xreg rs1 ++ ")"
  | STORE m rs2 rs1 off =>
      match m with B1 => "sb " | B2 => "sh " | B4 => "sw " | B8 => "sd " end
        ++ xreg rs2 ++ ", " ++ show_Z off ++ "(" ++ xreg rs1 ++ ")"
  | BR f rs1 rs2 _ => bfun_mn f ++ " " ++ cs [xreg rs1; xreg rs2; target]
  | JAL rd _ => "jal " ++ xreg rd ++ ", " ++ target
  | JALR rd rs1 off => "jalr " ++ xreg rd ++ ", " ++ show_Z off ++ "(" ++ xreg rs1 ++ ")"
  end%string.
