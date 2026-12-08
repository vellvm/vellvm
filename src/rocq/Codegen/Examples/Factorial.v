(** * The factorial programs: they compile, and the RVM runs each to 120. *)

From Stdlib Require Import ZArith List String PArith.
From Stdlib Require Import FSets.FMapPositive MSets.MSetPositive.
From Vellvm Require Import Numeric.Integers Syntax.LLVMAst Syntax.CFG.
From Vellvm.Codegen Require Import Lib.Res IR.MIR ISel.Build ISel.Selection ISel.Schedule
  Analysis.Live RegAlloc.HackGoos Target.Desc Source.Conv RISCV.Target RISCV.Lowering RISCV.Machine Emit.Image Compiler
  Examples.Programs.
Import ListNotations.

Definition run_main (ast : toplevel_entities typ (block typ * list (block typ))) : option Z :=
  match compile (cv_mcfg (mcfg_of_tle ast)) (Name "main") with
  | inr img => rvm_run 100000 img [Integers.zero; Integers.zero]
  | inl _ => None
  end.

Example factorial_ssa_120 : run_main factorial_ssa_ast = Some 120%Z. Proof. vm_compute. reflexivity. Qed.
Example factrect_120 : run_main factrect_ast = Some 120%Z. Proof. vm_compute. reflexivity. Qed.
Example factorial2_120 : run_main factorial2_ast = Some 120%Z. Proof. vm_compute. reflexivity. Qed.
Example factorial_120 : run_main factorial_ast = Some 120%Z. Proof. vm_compute. reflexivity. Qed.

(** Hack--Goos on the scheduled [factorial_ssa]: per function, the colouring's range has exactly
    [maxpressure] registers. *)
Definition hg_tight : res (list bool) :=
  do '(sp, _) <- @build ropc (cv_mcfg (mcfg_of_tle factorial_ssa_ast));
  res_map (fun '(_, f) =>
    do f <- isel T_rv f; do m <- schedule T_rv f; do L <- liveness m; do σ <- hg_color_map T_rv m;
    let used := fold_left (fun acc '(_, r) => if existsb (preg_eqb T_rv r) acc then acc else r :: acc)
                          (PositiveMap.elements σ) [] in
    OK (Nat.eqb (List.length used) (maxpressure m L))) (PositiveMap.elements sp).

Example hg_factorial_ssa_tight : hg_tight = OK [true; true]. Proof. vm_compute. reflexivity. Qed.
