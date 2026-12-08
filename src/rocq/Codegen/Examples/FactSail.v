(** * The compiled factorial runs to 120 on the Sail RV64 model. *)

From Stdlib Require Import ZArith List String.
From stdpp Require bitvector.definitions.
From Vellvm Require Import Syntax.LLVMAst Syntax.CFG.
From Vellvm.Codegen Require Import Emit.Image Source.Conv Compiler Examples.Programs Sail.Run
  RISCV.SailInst.
Import ListNotations.

Definition sail_main (ast : toplevel_entities typ (block typ * list (block typ))) : option Z :=
  match compile (cv_mcfg (mcfg_of_tle ast)) (Name "main") with
  | inr img => rv_run 10000 img [Z_to_bv 64 0; Z_to_bv 64 0]
  | inl _ => None
  end.

Example fact_sail : sail_main factorial_ast = Some 120%Z.
Proof. vm_compute. reflexivity. Qed.
Example factorial_ssa_sail : sail_main factorial_ssa_ast = Some 120%Z.
Proof. vm_compute. reflexivity. Qed.
Example factrect_sail : sail_main factrect_ast = Some 120%Z.
Proof. vm_compute. reflexivity. Qed.
Example factorial2_sail : sail_main factorial2_ast = Some 120%Z.
Proof. vm_compute. reflexivity. Qed.
