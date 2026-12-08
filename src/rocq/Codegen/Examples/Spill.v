(** * Examples: [factorial_ssa] through the rest of [Compiler.compile] with a spiller. *)
From Stdlib Require Import ZArith List String PArith.
From Stdlib Require Import FSets.FMapPositive MSets.MSetPositive.
From Vellvm Require Import Numeric.Integers Syntax.LLVMAst Syntax.CFG Syntax.DynamicTypes.
From Vellvm.Codegen Require Import Lib.Res Sem.FunSem IR.MIR IR.Asm IR.SDag RISCV.Machine
  ISel.Build ISel.Selection ISel.Schedule Analysis.SSA Machine.DCE
  RegAlloc.HackGoos RegAlloc.Generic RegAlloc.Spill Machine.PhiElim Machine.CallConv Machine.Frame
  Machine.Expand Machine.Linearize RISCV.Target RISCV.Lowering Emit.Image Emit.Layout
  Source.Conv Compiler Examples.Programs Target.Desc.
Import ListNotations.

Section C.
  Context (T : TargetData) (spill : mfun (opc T) vreg -> res (mfun (opc T) vreg)).
  Definition sp_compile_fun (f : sfun (opc T)) : res (afun (opc T) (preg T)) :=
    do f <- isel T f; do m <- schedule T f; do _ <- check_mssa m;
    do a <- regalloc_with spill (hg_color T) (dce m);
    do pe <- phi_elim T a;
    do c <- callconv T pe;
    do '(fr, F) <- frame T rv_stk_limit c;
    do x <- expand T fr;
    linearize x F.
  Definition sp_compile_asm (p : CFG.mcfg dtyp) : res (aprog (opc T) (preg T)) :=
    do '(sp, nm) <- @build (opc T) p;
    do fs <- res_map (fun '(k, f) => do a <- sp_compile_fun f; OK (k, a)) (PositiveMap.elements sp);
    OK (mkAProg fs (nm_funs nm)).
End C.

(** Spill the first phi definition of each function (the loop variable [i] of [factorial_ssa]). *)
Definition first_phi {opc} (f : mfun opc vreg) : PositiveSet.t :=
  match flat_map (fun '(_, blk) => map fst (mb_phis blk)) (fun_blocks f) with
  | v :: _ => PositiveSet.singleton v | [] => PositiveSet.empty end.
Definition spill_one {opc} (f : mfun opc vreg) : res (mfun opc vreg) := OK (spill_set (first_phi f) f).

Definition T2 : TargetData := {|
  preg := rreg; preg_eq := rreg_eq;
  opc := ropc; op_sem := rv_op_sem; ld_spec := rv_ld_spec; st_spec := rv_st_spec;
  br_sem := rv_br_sem;
  legal_ty := fun t => mvt_eqb t I64;
  lops_rules := [r_setcc]; select_rules := [r_select];
  lops_term := t_brcond; select_term := t_select;
  ops_legal := rv_ops_legal;
  alloc_regs := firstn 2 rv_alloc; arg_regs := rv_args; callee_saved := firstn 2 rv_alloc;
  ret_reg := r_a0; sp := r_sp; ra := r_ra; zero := r_zero;
  tmp0 := r_t0; tmp1 := r_t1; tmp2 := r_t2;
  mk_li := RLI; li_imm := fun o => match o with RLI c => Some c | _ => None end;
  mk_slli := RSLLI;
  mk_addi := rv_mk_addi; mk_ld := rv_mk_ld; mk_sd := rv_mk_sd;
  mk_bltu := RBcc CUlt |}.

Definition run_with (ap : res (aprog ropc rreg)) (p : CFG.mcfg dtyp) : option Z :=
  match (do main <- match fname_of p (Name "main") with Some f => OK f | None => Error "no entry" end;
         do ap <- ap; layout ap main rv_base rv_stk_limit rv_stk_top) with
  | inr img => rvm_run 100000 img [Integers.zero; Integers.zero]
  | inl _ => None
  end.

Definition fssa := cv_mcfg (mcfg_of_tle factorial_ssa_ast).

(** The spilled functions still pass the SSA check. *)
Definition spill_one_ssa : res (list unit) :=
  do '(sp, _) <- @build ropc fssa;
  res_map (fun '(_, f) => do f <- isel T_rv f; do m <- schedule T_rv f;
                          check_mssa (spill_set (first_phi m) (dce m))) (PositiveMap.elements sp).
Example spill_one_ssa_ok : spill_one_ssa = OK [tt; tt]. Proof. vm_compute. reflexivity. Qed.
Example spill_one_120 : run_with (sp_compile_asm T_rv spill_one fssa) fssa = Some 120%Z.
Proof. vm_compute. reflexivity. Qed.
Example hg_spill_12_120 : run_with (sp_compile_asm T_rv (hg_spill T_rv) fssa) fssa = Some 120%Z.
Proof. vm_compute. reflexivity. Qed.
Example two_regs_120 : run_with (sp_compile_asm T2 (hg_spill T2) fssa) fssa = Some 120%Z.
Proof. vm_compute. reflexivity. Qed.
