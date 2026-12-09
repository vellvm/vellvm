(** * The code generator for RV64: [compile_asm] at [T_rv], then the laid-out [image]. *)

From Stdlib Require Import ZArith List String.
From Vellvm Require Import Syntax.LLVMAst Syntax.CFG Syntax.DynamicTypes.
From Vellvm.Codegen Require Import Lib.Res IR.Asm ISel.Build Compiler RISCV.Lowering RISCV.Image
  RISCV.Layout.

(** RAM base of sail-riscv, a 1 MiB stack below [rv_stk_top]. *)
Definition rv_base : Z := 0x80000000.
Definition rv_stk_limit : Z := 0x80F00000.
Definition rv_stk_top : Z := 0x81000000.

Definition compile (p : CFG.mcfg dtyp) (entry : raw_id) : res image :=
  do main <- match fname_of p entry with Some f => OK f | None => Error "no entry function" end;
  do ap <- compile_asm T_rv rv_stk_limit p;
  do _ <- (if wf_aprog_b ap then OK tt else Error "ill-formed assembly");
  do img <- layout ap main rv_base rv_stk_limit rv_stk_top;
  (* the code must end below the stack: [rv_base + 4 * length code <= rv_stk_limit] *)
  if (rv_base + 4 * Z.of_nat (List.length (img_code img)) <=? rv_stk_limit)%Z then OK img
  else Error "image too large".
