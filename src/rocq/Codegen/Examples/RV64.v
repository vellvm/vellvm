(** * RV64 examples: compiled programs run on the RVM and on the Sail model, the instruction
    encoder against GNU as, compilation with a forced spiller, and [factorial_correct], an
    instance of [RISCV.Correct.codegen_correct_riscv_boot]. *)

From Stdlib Require Import ZArith List String PArith.
From Stdlib Require Import FSets.FMapPositive MSets.MSetPositive.
From stdpp Require bitvector.definitions.
From ITree Require Import ITree.
From Vellvm Require Import Utils.rutt_cutoff Numeric.Integers.
From Vellvm Require Import Syntax Semantics.LLVMEvents Semantics.DynamicValues Semantics.TopLevel
  Semantics.InterpretationStack Interfaces.Memory Implementations.Memory Theory.I2F.Refinement.
From Vellvm.Codegen Require Import Lib.Res Lib.Refine Sem.FunSem IR.MIR IR.Asm IR.SDag Target.Desc
  ISel.Build ISel.Selection ISel.Schedule Analysis.Live Analysis.SSA Machine.DCE RegAlloc.HackGoos
  RegAlloc.Generic RegAlloc.Spill Machine.PhiElim Machine.CallConv Machine.Frame Machine.Expand
  Machine.Linearize RISCV.Instr RISCV.Target RISCV.Lowering RISCV.Machine RISCV.Layout Source.Conv
  RISCV.Compile Examples.Programs RISCV.SailInst RISCV.SailBridge Correctness.TopDefs RISCV.Correct.
From Vellvm.Codegen Require Source.AdequacyDefs.
Import ListNotations.

(** ** Encoding: words produced by [riscv64-linux-gnu-as -march=rv64im] for the same instructions *)

Example enc_add  : rv_encode (RR FADD 10 11 12) = Some 0x00c58533. Proof. reflexivity. Qed.
Example enc_sub  : rv_encode (RR FSUB 10 11 12) = Some 0x40c58533. Proof. reflexivity. Qed.
Example enc_mul  : rv_encode (RR FMUL 8 8 9) = Some 0x02940433. Proof. reflexivity. Qed.
Example enc_div  : rv_encode (RR FDIV 10 11 12) = Some 0x02c5c533. Proof. reflexivity. Qed.
Example enc_divu : rv_encode (RR FDIVU 10 11 12) = Some 0x02c5d533. Proof. reflexivity. Qed.
Example enc_rem  : rv_encode (RR FREM 10 11 12) = Some 0x02c5e533. Proof. reflexivity. Qed.
Example enc_remu : rv_encode (RR FREMU 10 11 12) = Some 0x02c5f533. Proof. reflexivity. Qed.
Example enc_addi : rv_encode (RI FADDI 2 2 (-32)) = Some 0xfe010113. Proof. reflexivity. Qed.
Example enc_srai : rv_encode (RI FSRAI 10 10 3) = Some 0x40355513. Proof. reflexivity. Qed.
Example enc_ld   : rv_encode (LOAD B8 1 2 16) = Some 0x01013083. Proof. reflexivity. Qed.
Example enc_lbu  : rv_encode (LOAD B1 1 2 16) = Some 0x01014083. Proof. reflexivity. Qed.
Example enc_sd   : rv_encode (STORE B8 1 2 16) = Some 0x00113823. Proof. reflexivity. Qed.
Example enc_sb   : rv_encode (STORE B1 1 2 16) = Some 0x00110823. Proof. reflexivity. Qed.
Example enc_sdn  : rv_encode (STORE B8 5 2 (-24)) = Some 0xfe513423. Proof. reflexivity. Qed.
Example enc_blt  : rv_encode (BR FBLT 18 8 (-8)) = Some 0xfe894ce3. Proof. reflexivity. Qed.
Example enc_bgeu : rv_encode (BR FBGEU 5 6 4090) = Some 0x7e62fde3. Proof. reflexivity. Qed.
Example enc_jal  : rv_encode (JAL 1 2048) = Some 0x001000ef. Proof. reflexivity. Qed.
Example enc_jmax : rv_encode (JAL 0 1048574) = Some 0x7ffff06f. Proof. reflexivity. Qed.
Example enc_jalr : rv_encode (JALR 0 1 0) = Some 0x00008067. Proof. reflexivity. Qed.
Example enc_far  : rv_encode (BR FBEQ 1 2 4096) = None. Proof. reflexivity. Qed.

(** ** The factorial programs on the RVM *)

Definition run_main (ast : toplevel_entities typ (LLVMAst.block typ * list (LLVMAst.block typ))) : option Z :=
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

(** ** On the Sail model *)

Example rv_smoke : rv_run 2 smoke_img [] = Some 5.
Proof. vm_compute. reflexivity. Qed.

Definition sail_main (ast : toplevel_entities typ (LLVMAst.block typ * list (LLVMAst.block typ))) : option Z :=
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

(** ** [factorial_ssa] through the pipeline with a spiller *)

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
  Desc.br_sem := rv_br_sem;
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

(** ** The end-to-end theorem at [factorial] *)

Section Fact.
  Existing Instance MemoryModelPrimitivesV.

  Definition fact_args : list (dtyp * @dvalue PFin) :=
    [(DTYPE_Base (DTYPE_I 64), DVALUE_Base (DVALUE_I 64 Integers.zero));
     (DTYPE_Base DTYPE_Pointer, DVALUE_Base (DVALUE_Pointer Vellvm.Semantics.Interfaces.Pointer.null))].

  (** Run from Sail's own boot state. *)
  Corollary factorial_correct : exists img,
    compile (convert_types (mcfg_of_tle (TopLevel.link PREDEFINED_FUNCTIONS factorial_ast))) (Name "main") = OK img /\
    ruttc (@AdequacyDefs.cutV PFin) (sum_pred1 FF1 cut_oom) FF4 FF6
      (fun (x : Res dvalue) w => vrel_ret (snd x) (stdpp.bitvector.definitions.bv_unsigned w))
      (@interpreter_gen PFin (DTYPE_I 64) (Name "main") (Ret fact_args) factorial_ast)
      (RV.sail_machine rv_step (halt_of img) (oom_of img) (rv_init img (map to_bv (map arg_word fact_args)))).
  Proof.
    eexists. split.
    { rewrite Conv.convert_types_cv by (vm_compute; reflexivity). vm_compute. reflexivity. }
    eapply codegen_correct_riscv_boot; [reflexivity| |split; [|split; [|split]]].
    - rewrite Conv.convert_types_cv by (vm_compute; reflexivity). vm_compute. reflexivity.
    - constructor; [|constructor; [|constructor]]; vm_compute; auto 10.
    - vm_compute. reflexivity.
    - rewrite Conv.convert_types_cv by (vm_compute; reflexivity). vm_compute. reflexivity.
    - rewrite Conv.convert_types_cv by (vm_compute; reflexivity). vm_compute. reflexivity.
  Qed.
End Fact.
