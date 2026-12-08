(** * The code generator: VeLLVM [mcfg] to linear assembly, and for RV64 to an [image]. *)

From Stdlib Require Import ZArith List String PArith.
From Stdlib Require Import FSets.FMapPositive.
From Vellvm Require Import Syntax.LLVMAst Syntax.CFG Syntax.DynamicTypes.
From Vellvm.Codegen Require Import Lib.Res Sem.FunSem IR.MIR IR.Asm Target.Desc
  IR.SDag ISel.Build ISel.Selection ISel.Schedule Analysis.SSA Machine.DCE
  RegAlloc.HackGoos RegAlloc.Spill RegAlloc.Generic Machine.PhiElim Machine.CallConv Machine.Frame
  Machine.Expand Machine.Linearize RISCV.Target RISCV.Lowering Emit.Image Emit.Layout.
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

(** RV64 constants: RAM base of sail-riscv, a 1 MiB stack below [stk_top]. *)
Definition rv_base : Z := 0x80000000.
Definition rv_stk_limit : Z := 0x80F00000.
Definition rv_stk_top : Z := 0x81000000.

Definition fun_names (p : CFG.mcfg dtyp) : list (fname * string) :=
  map (fun '(r, n) => (n, raw_name r)) (number 1 (map (fun d => dc_name (df_prototype d)) (m_definitions p))).

Definition compile (p : CFG.mcfg dtyp) (entry : raw_id) : res image :=
  do main <- match fname_of p entry with Some f => OK f | None => Error "no entry function" end;
  do ap <- compile_asm T_rv rv_stk_limit p;
  do _ <- (if wf_aprog_b ap then OK tt else Error "ill-formed assembly");
  do img <- layout ap main rv_base rv_stk_limit rv_stk_top;
  (* the code must end below the stack: [rv_base + 4 * length code <= rv_stk_limit] *)
  if (rv_base + 4 * Z.of_nat (List.length (img_code img)) <=? rv_stk_limit)%Z then OK img
  else Error "image too large".
