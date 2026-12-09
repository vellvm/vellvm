(** * The code generator, for any target: VeLLVM [mcfg] to linear assembly. [RISCV/Compile.v]
    continues to an RV64 [image]. *)

From Stdlib Require Import ZArith List String PArith.
From Stdlib Require Import FSets.FMapPositive.
From Vellvm Require Import Syntax.LLVMAst Syntax.CFG Syntax.DynamicTypes.
From Vellvm.Codegen Require Import Lib.Res Sem.FunSem IR.MIR IR.Asm Target.Desc IR.SDag ISel.Build
  ISel.Selection ISel.Schedule Analysis.SSA Machine.DCE RegAlloc.HackGoos RegAlloc.Spill
  RegAlloc.Generic Machine.PhiElim Machine.CallConv Machine.Frame Machine.Expand Machine.Linearize.
Import ListNotations.

Section Compiler.
  Context (T : TargetData) (stack_limit : Z).

  Definition stage_pe (f : sfun (opc T)) : res (mfun (opc T) (preg T)) :=
    do f <- isel T f;
    do m <- schedule T f;
    do _ <- check_mssa m;
    do a <- regalloc_with (hg_spill T) (hg_color T) (dce m);
    phi_elim T a.
  Definition stage_cc f := do pe <- stage_pe f; callconv T pe.
  Definition stage_fr f := do c <- stage_cc f; frame T stack_limit c.

  Definition compile_fun (f : sfun (opc T)) : res (afun (opc T) (preg T)) :=
    do '(fr, F) <- stage_fr f;
    do x <- expand T fr;
    linearize x F.

  Definition compile_asm (p : CFG.mcfg dtyp) : res (aprog (opc T) (preg T)) :=
    do '(sp, nm) <- @build (opc T) p;
    do fs <- res_map (fun '(k, f) => do a <- compile_fun f; OK (k, a)) (PositiveMap.elements sp);
    OK (mkAProg fs (nm_funs nm)).
End Compiler.

Definition fun_names (p : CFG.mcfg dtyp) : list (fname * string) :=
  map (fun '(r, n) => (n, raw_name r)) (number 1 (map (fun d => dc_name (df_prototype d)) (m_definitions p))).
