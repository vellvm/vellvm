(** * RV64IM instructions with numeric fields: 32-bit encoding and GNU syntax. *)

From Stdlib Require Import ZArith NArith List String Ascii Bool.
From Vellvm Require Import Utils.StringUtil.
Import ListNotations.
Open Scope Z_scope.

Inductive rfun := FADD | FSUB | FSLL | FSLT | FSLTU | FXOR | FSRL | FSRA | FOR | FAND | FMUL.
Inductive ifun := FADDI | FSLTI | FSLTIU | FXORI | FORI | FANDI | FSLLI | FSRLI | FSRAI.
Inductive bfun := FBEQ | FBNE | FBLT | FBGE | FBLTU | FBGEU.

Inductive rv_instr :=
| RR (f : rfun) (rd rs1 rs2 : N)
| RI (f : ifun) (rd rs1 : N) (imm : Z)
| LD (rd rs1 : N) (off : Z)
| SD (rs2 rs1 : N) (off : Z)
| BR (f : bfun) (rs1 rs2 : N) (off : Z)          (* byte offset from this instruction *)
| JAL (rd : N) (off : Z)
| JALR (rd rs1 : N) (off : Z).

Definition rfun_code (f : rfun) : Z * Z :=          (* funct3, funct7 *)
  match f with
  | FADD => (0, 0) | FSUB => (0, 32) | FSLL => (1, 0) | FSLT => (2, 0) | FSLTU => (3, 0)
  | FXOR => (4, 0) | FSRL => (5, 0) | FSRA => (5, 32) | FOR => (6, 0) | FAND => (7, 0)
  | FMUL => (0, 1)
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
  | LD rd rs1 off =>
      if reg_ok rd && reg_ok rs1 && in_range (-2048) 2047 off then Some (enc_i 3 3 rd rs1 (off mod 4096))
      else None
  | SD rs2 rs1 off =>
      if reg_ok rs2 && reg_ok rs1 && in_range (-2048) 2047 off then
        let u := off mod 4096 in
        Some (sh (bits u 5 7) 25 + sh (rz rs2) 20 + sh (rz rs1) 15 + sh 3 12 + sh (bits u 0 5) 7 + 35)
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
  | LD rd rs1 off => "ld " ++ xreg rd ++ ", " ++ show_Z off ++ "(" ++ xreg rs1 ++ ")"
  | SD rs2 rs1 off => "sd " ++ xreg rs2 ++ ", " ++ show_Z off ++ "(" ++ xreg rs1 ++ ")"
  | BR f rs1 rs2 _ => bfun_mn f ++ " " ++ cs [xreg rs1; xreg rs2; target]
  | JAL rd _ => "jal " ++ xreg rd ++ ", " ++ target
  | JALR rd rs1 off => "jalr " ++ xreg rd ++ ", " ++ show_Z off ++ "(" ++ xreg rs1 ++ ")"
  end%string.

(** Words produced by [riscv64-linux-gnu-as -march=rv64im] for the same instructions. *)
Example enc_add  : rv_encode (RR FADD 10 11 12) = Some 0x00c58533. Proof. reflexivity. Qed.
Example enc_sub  : rv_encode (RR FSUB 10 11 12) = Some 0x40c58533. Proof. reflexivity. Qed.
Example enc_mul  : rv_encode (RR FMUL 8 8 9) = Some 0x02940433. Proof. reflexivity. Qed.
Example enc_addi : rv_encode (RI FADDI 2 2 (-32)) = Some 0xfe010113. Proof. reflexivity. Qed.
Example enc_srai : rv_encode (RI FSRAI 10 10 3) = Some 0x40355513. Proof. reflexivity. Qed.
Example enc_ld   : rv_encode (LD 1 2 16) = Some 0x01013083. Proof. reflexivity. Qed.
Example enc_sd   : rv_encode (SD 1 2 16) = Some 0x00113823. Proof. reflexivity. Qed.
Example enc_sdn  : rv_encode (SD 5 2 (-24)) = Some 0xfe513423. Proof. reflexivity. Qed.
Example enc_blt  : rv_encode (BR FBLT 18 8 (-8)) = Some 0xfe894ce3. Proof. reflexivity. Qed.
Example enc_bgeu : rv_encode (BR FBGEU 5 6 4090) = Some 0x7e62fde3. Proof. reflexivity. Qed.
Example enc_jal  : rv_encode (JAL 1 2048) = Some 0x001000ef. Proof. reflexivity. Qed.
Example enc_jmax : rv_encode (JAL 0 1048574) = Some 0x7ffff06f. Proof. reflexivity. Qed.
Example enc_jalr : rv_encode (JALR 0 1 0) = Some 0x00008067. Proof. reflexivity. Qed.
Example enc_far  : rv_encode (BR FBEQ 1 2 4096) = None. Proof. reflexivity. Qed.
