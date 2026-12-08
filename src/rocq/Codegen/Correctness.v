(** * The code generator is correct, for any target: VeLLVM's [interpreter_gen] against the
    entry call of the assembly [compile_asm] returns.

    The chain, each link a [ruttc] composed by [ruttc_trans]:
    VeLLVM ≲ LMach ([Adequacy.lmach_adequate]) ≲ SDag entry call ([Buildproof8.build_correct])
    ≲ assembly entry call ([Middle.middle_entry]). Cuts: the first link cuts VeLLVM's aborts
    on the left and nothing on the right; the second cuts every LMach event on the left and
    target OOM on the right; the third cuts SDag failures on the left and target OOM on the
    right. OOM is never a right cut of one link and a left cut of the next, which is what
    [ruttc_trans] needs. [RISCV/Correct.v] continues the chain down to the Sail model. *)

From Stdlib Require Import ZArith List String PArith Lia.
From ITree Require Import ITree Eq HeterogeneousRelations.
From Vellvm Require Import Utils.rutt_cutoff Numeric.Integers.
From Vellvm Require Import Syntax Semantics.LLVMEvents Semantics.DynamicValues Semantics.TopLevel
  Semantics.InterpretationStack Interfaces.Memory Implementations.Memory Theory.I2F.Refinement.
From Vellvm.Codegen Require Import Lib.Res Lib.Refine Lib.RuttcFacts Sem.Events Sem.Word Sem.CMem
  Sem.FunSem Target.Desc Target.Proofs IR.SDagSem IR.MAbi IR.Asm ISel.Build Compiler
  Correctness.TopDefs Correctness.Glue.
From Vellvm.Codegen Require Source.AdequacyDefs Source.Adequacy ISel.Buildproof4 ISel.Buildproof8
  Correctness.Middle.
Import ListNotations.

Section Top.
  Existing Instance MemoryModelPrimitivesV.

  Local Ltac ff := match goal with
    | H : FF1 _ _ |- _ => destruct H
    | H : FF4 _ _ _ _ |- _ => destruct H
    | H : comp_prerel _ _ _ _ _ _ |- _ => destruct H as (? & ? & [] & _)
    end.

  (** [rs] holds the arguments in the argument registers and the stack top in [sp]; [e] gives
      each function the frame [compile_asm] chose for it. *)
  Theorem codegen_correct (T : TargetData) (TP : TargetProofs T) (e : env) prog p entry args ap main rs :
    p = convert_types (mcfg_of_tle (TopLevel.link PREDEFINED_FUNCTIONS prog)) ->
    compile_asm T (stk_limit e) p = OK ap -> fname_of p entry = Some main ->
    env_ok e -> (forall g a, In (g, a) (ap_funs ap) -> fsz e g = af_frame a) ->
    entry_ok p entry args -> (List.length args <= List.length (arg_regs T))%nat ->
    map rs (firstn (List.length args) (arg_regs T)) = map arg_word args -> unsigned (rs (sp T)) = stk_top e ->
    ruttc (@AdequacyDefs.cutV PFin) cut_oom FF4 FF6
      (fun (x : Res dvalue) (y : (preg T -> i64) * cmem) => vrel_ret (snd x) (unsigned (fst y (ret_reg T))))
      (@interpreter_gen PFin (DTYPE_I 64) entry (Ret args) prog)
      (asm_prog T e ap _ (AbiCall T main rs cmem_empty)).
  Proof.
    intros Hp Hc Hm He Hfsz (Hargs & Har & Hty) Hlen Hregs Hsp.
    destruct (build_of_asm _ _ _ _ Hc) as (sdp & nm & Hb).
    destruct Buildproof4.PFin_sizes as (Hb8 & Hi64 & Hptr & He0).
    pose proof (Adequacy.lmach_adequate (Pa := PFin) prog entry args (p := p) Hp (supported_of_build _ _ Hb)) as H1.
    assert (H2 := Buildproof8.build_correct (Pa := PFin) Hb8 Hi64 Hptr He0 T e p entry
      Hb Hm Hargs Har Hty ltac:(pose proof (eo_lo e He); pose proof (eo_le e He); lia) (eo_hi e He)
      (fun fn f Hf => asm_objs _ _ _ _ _ _ _ _ _ Hc Hb Hfsz Hf)).
    assert (H3 := Middle.middle_entry T TP e He p ap sdp nm main (map arg_word args) rs Hc Hb Hfsz
      ltac:(now rewrite length_map) ltac:(now rewrite length_map) Hsp).
    pose proof (fun h3 h4 => ruttc_trans _ _ _ _ _ _ _ _ _ _ (@TT1 CgE) cut_oom
      (fun _ _ H => H) (fun _ _ H => H) h3 h4 cut_oom_src_disj _ _ _ H2 H3) as H23.
    specialize (H23 ltac:(intros; ff) ltac:(intros; ff)).
    pose proof (fun h3 h4 h5 => ruttc_trans _ _ _ _ _ _ _ _ _ _ (@AdequacyDefs.cutV PFin) cut_oom
      (fun _ _ H => H) (fun _ _ H => H) h3 h4 h5 _ _ _ H1 H23) as H13.
    specialize (H13 ltac:(intros; ff) ltac:(intros; ff) ltac:(intros; ff)).
    revert H13. apply ruttc_weaken; auto.
    - intros ? ? ? ? ?. ff.
    - intros ? ? ? ? ? ? [].
    - intros x z (y & [Hv _] & d & Hr & Hd). rewrite Hv, <- Hd. exact Hr.
  Qed.
End Top.
