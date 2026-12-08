(** * The code generator is correct: VeLLVM's [interpreter_gen] against the Sail RV64 model
    running the compiled image.

    The chain, each link a [ruttc] composed by [ruttc_trans]:
    VeLLVM ≲ LMach (P1) ≲ SDag entry call (P2) ≲ assembly entry call ([Glue.middle_correct_img])
    ≲ RVM ([Flatten.flatten_correct]) ≲ Sail (P18). Cuts: P1 cuts VeLLVM's aborts on the left and
    nothing on the right; P2 cuts every LMach event on the left; the middle and Flatten cut target
    OOM; P18 cuts RVM UB/failure, and Sail OOM. OOM is never a right cut of one link and a left
    cut of the next, which is what [ruttc_trans] needs.

    [codegen_correct_riscv] holds from any [installed] Sail state. [codegen_correct_riscv_boot]
    is its instance at Sail's own boot state [rv_init], which is installed for every image
    [compile] returns ([compile_img_ok], [SailTop.rv_init_installed]). *)

From Stdlib Require Import ZArith List String PArith Bool Lia.
From Stdlib Require Import FSets.FMapPositive.
From ITree Require Import ITree Eq HeterogeneousRelations.
From Vellvm Require Import Utils.rutt_cutoff Numeric.Integers.
From Vellvm Require Import Syntax Semantics.LLVMEvents Semantics.DynamicValues Semantics.TopLevel
  Semantics.InterpretationStack Interfaces.Memory Implementations.Memory Theory.I2F.Refinement.
From Vellvm.Codegen Require Import Lib.Res Lib.Refine Lib.RuttcFacts Sem.Events Sem.Word Sem.CMem
  Sem.FunSem Target.Desc IR.SDag IR.SDagSem IR.MIR IR.MAbi IR.Asm RISCV.Target RISCV.Lowering
  Emit.Image Emit.Layout Machine.Frame Correctness.TopDefs.
From Vellvm.Codegen Require Source.Supported Source.LMach Source.AdequacyDefs Source.AdequacyFun Source.Conv ISel.Build ISel.Buildproof5 ISel.Buildproof8
  ISel.Selection ISel.Scheduleproof Machine.DCE Machine.PhiElim Machine.CallConv
  RegAlloc.Generic RegAlloc.Spill Machine.Frameproof Machine.Expandproof Machine.Linearizeproof Correctness.Middle Correctness.Glue Correctness.FrameGlue Compiler
  Emit.Flatten Examples.Programs.
From Vellvm.Codegen Require Import RISCV.Machine RISCV.SailBridge RISCV.SailInst RISCV.SailRegs RISCV.SailTop.
Import ListNotations.

(** ** Frame objects survive the per-function pipeline *)

Lemma isel_objs T f f' : Selection.isel T f = OK f' -> sf_objs f' = sf_objs f.
Proof.
  unfold Selection.isel. cbv zeta. intros H.
  repeat match type of H with context [if ?b then _ else _] => destruct b end; try discriminate.
  apply res_bind_ok in H as (bs & _ & H). injection H as <-. reflexivity.
Qed.

Lemma dce_objs T (m : mfun (opc T) vreg) : mf_objs (DCE.dce m) = mf_objs m.
Proof.
  unfold DCE.dce. generalize (S (DCE.ninstrs m)). intros n. revert m.
  induction n as [|n IH]; intros m; cbn [DCE.dce_iter]; [reflexivity|]. now rewrite IH.
Qed.

Lemma regalloc_objs T (m : mfun (opc T) vreg) a :
  Generic.regalloc_with (Spill.hg_spill T) (HackGoos.hg_color T) m = OK a -> mf_objs a = mf_objs m.
Proof.
  unfold Generic.regalloc_with. intros H.
  apply res_bind_ok in H as (f1 & Hsp & H). apply res_bind_ok in H as (s & _ & H). injection H as <-.
  destruct (Spill.hg_spill_spec T _ _ Hsp) as (S & ->). reflexivity.
Qed.

Lemma phi_elim_objs T (a pe : mfun (opc T) (preg T)) : PhiElim.phi_elim T a = OK pe -> mf_objs pe = mf_objs a.
Proof.
  unfold PhiElim.phi_elim. destruct (PhiElim.phi_elim_ok T a); [|discriminate]. intros [= <-].
  unfold PhiElim.phi_elim_core. now destruct (fold_left _ _ _).
Qed.

Lemma callconv_objs T (pe c : mfun (opc T) (preg T)) : CallConv.callconv T pe = OK c -> mf_objs c = mf_objs pe.
Proof.
  unfold CallConv.callconv. intros H. apply res_bind_ok in H as (pm & _ & H).
  apply res_bind_ok in H as ([bs site] & _ & H). now injection H as <-.
Qed.

Lemma stage_cc_objs T f c : Middle.stage_cc T f = OK c -> mf_objs c = sf_objs f.
Proof.
  unfold Middle.stage_cc. intros H. apply res_bind_ok in H as (pe & Hpe & Hc).
  destruct (Middle.stage_pe_inv T f pe Hpe) as (f1 & m & a & Hi & Hs & _ & Hra & Hp).
  rewrite (callconv_objs _ _ _ Hc), (phi_elim_objs _ _ _ Hp), (regalloc_objs _ _ _ Hra).
  rewrite dce_objs. transitivity (sf_objs f1); [exact (proj1 (Scheduleproof.schedule_blocks _ _ _ Hs))|].
  exact (isel_objs _ _ _ Hi).
Qed.

Lemma frame_objs T lim (c fr : mfun (opc T) (preg T)) F :
  frame T lim c = OK (fr, F) -> (0 <= objs_size (mf_objs c) <= F)%Z.
Proof.
  unfold frame. destruct (2032 <? frame_size T c)%Z; [discriminate|].
  destruct (objs_ok T c) eqn:Ho; cbn [negb]; [|discriminate]. intros H.
  do 7 (apply res_bind_ok in H as (? & _ & H)). inversion H; subst F; clear H.
  unfold frame_size, frame_need.
  assert (Hpos : Forall (fun o => 0 <= fo_size o)%Z (mf_objs c)).
  { apply Forall_forall. intros o Hin. unfold objs_ok in Ho. rewrite forallb_forall in Ho.
    specialize (Ho o Hin). apply andb_true_iff in Ho as [Ho _]. apply Z.ltb_lt in Ho. lia. }
  assert (0 <= objs_size (mf_objs c))%Z.
  { unfold objs_size. apply (Glue.Forall_last (fun z => 0 <= z)%Z); [|lia]. exact (Glue.fo_offs_ge _ Hpos 0). }
  pose proof (Glue.align_up_ge (objs_size (mf_objs c) + 8 * Z.of_nat (mf_nslots c + List.length (saved_regs T c))) 16).
  lia.
Qed.

(** ** Facts about [compile] *)

Lemma build_of_asm T lim p ap : Compiler.compile_asm T lim p = OK ap ->
  exists sdp nm, @Build.build (opc T) p = OK (sdp, nm).
Proof.
  unfold Compiler.compile_asm. intros H. apply res_bind_ok in H as ([sdp nm] & Hb & _). eauto.
Qed.

Lemma supported_of_build {opc} p x : @Build.build opc p = OK x -> Supported.supported p = true.
Proof. unfold Build.build. destruct (Supported.supported p); [reflexivity|discriminate]. Qed.

Lemma layout_top ap main base limit top img : layout ap main base limit top = OK img ->
  img_stk_top img = top /\ img_stk_limit img = limit.
Proof.
  unfold layout. intros H. apply res_bind_ok in H as (tm & _ & H). apply res_bind_ok in H as (stub & _ & H).
  apply res_bind_ok in H as ([[code ras] pc] & _ & H). inversion H; subst img. auto.
Qed.

(** Every SDag function's objects fit in its frame of the image. *)
Lemma img_objs p ap main img sdp nm fn f :
  Compiler.compile_asm T_rv Compiler.rv_stk_limit p = OK ap -> wf_aprog_b ap = true ->
  layout ap main Compiler.rv_base Compiler.rv_stk_limit Compiler.rv_stk_top = OK img ->
  @Build.build (opc T_rv) p = OK (sdp, nm) -> PositiveMap.find fn sdp = Some f ->
  (0 <= objs_size (sf_objs f) <= fsz (Flatten.env_of img) fn)%Z.
Proof.
  intros Ha W L Hb Hf.
  destruct (Middle.fun_ok T_rv Compiler.rv_stk_limit p ap sdp nm fn f Ha Hb Hf)
    as (a & pe & c & fr & F & x & _ & Hcc & Hfr & _ & Hl & Hfind).
  apply find_some in Hfind as [Hin _].
  change (fsz (Flatten.env_of img) fn) with (img_fsz img fn).
  pose proof (Glue.img_fsz_frame _ _ _ _ _ _ _ _ L W Hin) as E1.
  pose proof (Middle.linearize_frame T_rv _ _ _ Hl) as E2.
  unfold Middle.stage_fr in Hfr. rewrite Hcc in Hfr. cbn [res_bind] in Hfr.
  pose proof (frame_objs _ _ _ _ _ Hfr) as E3. rewrite (stage_cc_objs _ _ _ Hcc) in E3.
  cbn in E1, E2. lia.
Qed.

(** No instruction of a compiled function writes an ALU result to [zero]. *)
Lemma compile_fun_dst lim f a : Compiler.compile_fun T_rv lim f = OK a ->
  forall o d ss, In (AOp o d ss) (af_code a) -> d <> r_zero.
Proof.
  intros H o d ss Hin.
  destruct (Middle.compile_fun_stages _ _ _ _ H) as (pe & c & fr & F & x & _ & _ & _ & Hx & Hl).
  unfold Linearize.linearize in Hl. apply res_bind_ok in Hl as (code & Hc & Hl). injection Hl as <-.
  cbn [af_code] in Hin.
  destruct (Linearizeproof.lin_blocks_ops T_rv x _ _ Hc o d ss Hin) as (b & blk & Hb & Hi).
  exact (Expandproof.expand_dst_nz T_rv fr x Hx b blk o d ss Hb Hi).
Qed.

Lemma compile_asm_dst lim p ap : Compiler.compile_asm T_rv lim p = OK ap ->
  forall f a o d ss, In (f, a) (ap_funs ap) -> In (AOp o d ss) (af_code a) -> d <> r_zero.
Proof.
  unfold Compiler.compile_asm. intros H f a o d ss Hin Hop.
  apply res_bind_ok in H as ([sp nm] & _ & H). apply res_bind_ok in H as (fs & Hfs & H).
  injection H as <-. cbn [ap_funs] in Hin. apply res_map_ok in Hfs.
  assert (Hx : exists sf, Compiler.compile_fun T_rv lim sf = OK a).
  { clear -Hfs Hin. induction Hfs as [|[k sf] y l l' Hy _ IH]; [contradiction|].
    destruct Hin as [->|Hin]; [|auto].
    apply res_bind_ok in Hy as (a' & Ha & Hy). inversion Hy; subst. eauto. }
  destruct Hx as (sf & Hsf). exact (compile_fun_dst _ _ _ Hsf o d ss Hop).
Qed.

(** Every compiled image is well formed, so [installed] is satisfiable for it. *)
Lemma compile_img_ok p entry img : Compiler.compile p entry = OK img -> img_ok img = true.
Proof.
  intros H. destruct (Flatten.compile_inv _ _ _ H) as (main & ap & _ & Ha & _ & L & Sz).
  destruct (Flatten.layout_inv _ _ _ _ _ _ L) as (tm & ras & pcE & _ & _ & _ & _ & Hb & Hh & Ho & Ht & Hl).
  pose proof (Flatten.layout_code_ok _ _ _ _ _ _ L (compile_asm_dst _ _ _ Ha)) as Hc.
  unfold img_ok. cbv zeta. rewrite Hb, Hh, Ho, Ht, Hl.
  repeat (apply andb_true_intro; split); try reflexivity.
  - apply Z.leb_le. exact Sz.
  - apply forallb_forall. intros i Hi. rewrite Forall_forall in Hc. destruct (Hc i Hi) as [He Hh'].
    destruct (Instr.rv_encode i); [|contradiction]. unfold hint_free.
    destruct i; auto; apply negb_true_iff, N.eqb_neq; exact Hh'.
Qed.

(** [main]'s registers hold the arguments in [a0..] and the stack top in [sp]. *)
Lemma regs0_args img args : (List.length args <= 8)%nat ->
  map (Flatten.asm_regs0 img args) (firstn (List.length args) (arg_regs T_rv)) = args /\
  Flatten.asm_regs0 img args (sp T_rv) = Integers.repr (img_stk_top img).
Proof.
  intros H. do 8 (destruct args as [|? args]; [split; reflexivity|]).
  destruct args; [split; reflexivity | cbn in H; lia].
Qed.

Section Top.
  Existing Instance MemoryModelPrimitivesV.

  (** P2: SelectionDAG construction ([ISel/Buildproof*.v]). *)
  Let P2_build := Buildproof8.build_correct_prog Buildproof8.fun_sim2_rv.

  Local Ltac ff := match goal with
    | H : FF1 _ _ |- _ => destruct H
    | H : FF4 _ _ _ _ |- _ => destruct H
    | H : comp_prerel _ _ _ _ _ _ |- _ => destruct H as (? & ? & [] & _)
    end.

  Theorem codegen_correct_riscv prog entry args img s :
    Compiler.compile (convert_types (mcfg_of_tle (TopLevel.link PREDEFINED_FUNCTIONS prog))) entry = OK img ->
    Forall int_or_null args ->
    Supported.entry_arity_ok (convert_types (mcfg_of_tle (TopLevel.link PREDEFINED_FUNCTIONS prog))) entry args = true ->
    Supported.entry_tys_ok (convert_types (mcfg_of_tle (TopLevel.link PREDEFINED_FUNCTIONS prog))) entry args = true ->
    installed img (map arg_word args) s ->
    ruttc (@AdequacyDefs.cutV PFin) (sum_pred1 FF1 cut_oom) FF4 FF6
      (fun (x : Res dvalue) w => vrel_ret (snd x) (bv_unsigned w))
      (@interpreter_gen PFin (DTYPE_I 64) entry (Ret args) prog)
      (RV.sail_machine rv_step (halt_of img) (oom_of img) s).
  Proof.
    intros Hc Hargs Har Hty Hins.
    set (p := convert_types _) in Hc.
    destruct (Flatten.compile_inv _ _ _ Hc) as (main & ap & Hm & Ha & W & L & Sz).
    destruct (build_of_asm _ _ _ _ Ha) as (sdp & nm & Hb).
    assert (Hlen : (List.length args <= 8)%nat).
    { eapply Buildproof8.entry_len8; [exact (supported_of_build _ _ Hb)|exact Hm|exact Har]. }
    destruct (layout_top _ _ _ _ _ _ L) as [Htop Hlim].
    set (e := Flatten.env_of img).
    set (argsw := map arg_word args).
    set (rs := Flatten.asm_regs0 img argsw).
    assert (Hlenw : (List.length argsw <= 8)%nat) by (unfold argsw; now rewrite length_map).
    destruct (regs0_args img argsw Hlenw) as [Hregs Hsp].
    assert (Hspu : unsigned (rs (sp T_rv)) = stk_top e).
    { unfold rs. rewrite Hsp. cbn [stk_top e Flatten.env_of]. rewrite Htop.
      apply Integers.unsigned_repr. unfold Compiler.rv_stk_top. cbv. split; discriminate. }
    (* P1 and P2 *)
    pose proof (AdequacyFun.lmach_adequate' prog entry args (p := p) eq_refl (supported_of_build _ _ Hb)) as H1.
    pose proof (P2_build e p entry args sdp nm main Hb Hm Hargs Har Hty) as H2.
    specialize (H2 ltac:(cbn [stk_limit stk_top e Flatten.env_of]; rewrite Htop, Hlim; cbv; split; discriminate)
                   ltac:(cbn [stk_top e Flatten.env_of]; rewrite Htop; cbv; discriminate)
                   (fun fn f Hf => img_objs _ _ _ _ _ _ _ _ Ha W L Hb Hf)).
    (* the middle, then [main]'s result register *)
    assert (Hcc : Middle.cc_call T_rv _ _ (CCall main argsw cmem_empty (stk_top e)) (AbiCall T_rv main rs cmem_empty)).
    { cbn. repeat split; auto; symmetry; exact Hregs. }
    assert (HFS : Frameproof.fr_st T_rv e main rs cmem_empty rs cmem_empty).
    { unfold Frameproof.fr_st. rewrite Hspu.
      cbn [stk_limit stk_top e Flatten.env_of]. rewrite Htop, Hlim.
      split; [|split; [|split]].
      - reflexivity.
      - intros a Ha'. unfold accessible in Ha'. cbn in Ha'. destruct (zkey a); discriminate Ha'.
      - cbv. split; discriminate.
      - intros a Ha'. unfold accessible in Ha'. cbn in Ha'. destruct (zkey a); discriminate Ha'. }
    pose proof (FrameGlue.middle_correct_rv p ap main img sdp nm main argsw cmem_empty (stk_top e) rs rs cmem_empty
      Ha W L Hb Hcc HFS) as H3.
    assert (H3' : refines (fun x z => fst x = z) (sd_prog T_rv e sdp _ (CCall main argsw cmem_empty (stk_top e)))
                    (Flatten.asm_main ap main img argsw)).
    { eapply refines_eutt_l; [symmetry; apply eq_sub_eutt, bind_ret_r|]. unfold Flatten.asm_main.
      eapply refines_bind; [exact H3|]. intros [v m1] [rs2 m2] ([rs1 m1'] & Hw & Hf).
      apply refines_ret. cbn in Hw, Hf. destruct Hw as [Hw _]. destruct Hf as (_ & Ha0 & _).
      cbn. rewrite Ha0; [symmetry; exact Hw | reflexivity |].
      intros [H|[H|[H|[H|[]]]]]; apply (f_equal (@proj1_sig _ _)) in H; discriminate H. }
    assert (Sz' : (Compiler.rv_base + 4 * Z.of_nat (List.length (img_code img)) <= @max_unsigned 64%positive)%Z)
      by (eapply Z.le_trans; [exact Sz | apply Z.leb_le; reflexivity]).
    pose proof (Flatten.flatten_correct ap main _ _ _ img argsw L (Flatten.wf_aprog_b_sound _ W)
      ltac:(unfold Compiler.rv_base; lia) eq_refl Sz') as H4.
    pose proof (SailTop.rvm_refines_sail img argsw s Hins) as H5.
    (* composition *)
    pose proof (refines_trans _ _ _ _ _ H3' H4) as H34.
    pose proof (fun h3 h4 => ruttc_trans _ _ _ _ _ _ _ _ _ _ (@TT1 CgE) cut_oom
      (fun _ _ H => H) (fun _ _ H => H) h3 h4 cut_oom_src_disj _ _ _ H2 H34) as H24.
    specialize (H24 ltac:(intros; ff) ltac:(intros; ff)).
    pose proof (fun h3 h4 => ruttc_trans _ _ _ _ _ _ _ _ _ _ (@TT1 CgE) (sum_pred1 FF1 cut_oom)
      (fun _ _ H => H) (fun _ _ H => H) h3 h4 cut_oom_src_disj _ _ _ H24 H5) as H25.
    specialize (H25 ltac:(intros; ff) ltac:(intros; ff)).
    pose proof (fun h3 h4 h5 => ruttc_trans _ _ _ _ _ _ _ _ _ _ (@AdequacyDefs.cutV PFin) (sum_pred1 FF1 cut_oom)
      (fun _ _ H => H) (fun _ _ H => H) h3 h4 h5 _ _ _ H1 H25) as H15.
    specialize (H15 ltac:(intros; ff) ltac:(intros; ff) ltac:(intros; ff)).
    revert H15. apply ruttc_weaken; auto.
    - intros ? ? ? ? ?. ff.
    - intros ? ? ? ? ? ? [].
    - intros x w (y & [Hv _] & z & (d & Hr & c & Hc1 & <-) & Hbv).
      rewrite Hv. rewrite <- Hbv, to_bv_unsigned, <- Hc1. exact Hr.
  Qed.

  (** The same from Sail's boot state: no premise about the Sail state is left. *)
  Theorem codegen_correct_riscv_boot prog entry args img :
    Compiler.compile (convert_types (mcfg_of_tle (TopLevel.link PREDEFINED_FUNCTIONS prog))) entry = OK img ->
    Forall int_or_null args ->
    Supported.entry_arity_ok (convert_types (mcfg_of_tle (TopLevel.link PREDEFINED_FUNCTIONS prog))) entry args = true ->
    Supported.entry_tys_ok (convert_types (mcfg_of_tle (TopLevel.link PREDEFINED_FUNCTIONS prog))) entry args = true ->
    ruttc (@AdequacyDefs.cutV PFin) (sum_pred1 FF1 cut_oom) FF4 FF6
      (fun (x : Res dvalue) w => vrel_ret (snd x) (bv_unsigned w))
      (@interpreter_gen PFin (DTYPE_I 64) entry (Ret args) prog)
      (RV.sail_machine rv_step (halt_of img) (oom_of img) (rv_init img (map to_bv (map arg_word args)))).
  Proof.
    intros Hc Hargs Har Hty. apply codegen_correct_riscv; auto.
    apply rv_init_installed. exact (compile_img_ok _ _ _ Hc).
  Qed.

  (** ** [tests/ll/factorial.ll], from [main] with [argc = 0] and [argv = null] *)
  Definition fact_args : list (dtyp * @dvalue PFin) :=
    [(DTYPE_Base (DTYPE_I 64), DVALUE_Base (DVALUE_I 64 Integers.zero)); (DTYPE_Base DTYPE_Pointer, DVALUE_Base (DVALUE_Pointer Vellvm.Semantics.Interfaces.Pointer.null))].

  (** Run from Sail's own boot state: an instance of [codegen_correct_riscv_boot]. *)
  Corollary factorial_correct : exists img,
    Compiler.compile (convert_types (mcfg_of_tle (TopLevel.link PREDEFINED_FUNCTIONS Programs.factorial_ast)))
      (Name "main") = OK img /\
    ruttc (@AdequacyDefs.cutV PFin) (sum_pred1 FF1 cut_oom) FF4 FF6
      (fun (x : Res dvalue) w => vrel_ret (snd x) (bv_unsigned w))
      (@interpreter_gen PFin (DTYPE_I 64) (Name "main") (Ret fact_args) Programs.factorial_ast)
      (RV.sail_machine rv_step (halt_of img) (oom_of img) (rv_init img (map to_bv (map arg_word fact_args)))).
  Proof.
    eexists. split.
    { rewrite Conv.convert_types_cv by (vm_compute; reflexivity). vm_compute. reflexivity. }
    apply codegen_correct_riscv_boot; [| | vm_compute; reflexivity |].
    - rewrite Conv.convert_types_cv by (vm_compute; reflexivity). vm_compute. reflexivity.
    - constructor; [|constructor; [|constructor]]; vm_compute; reflexivity.
    - rewrite Conv.convert_types_cv by (vm_compute; reflexivity). vm_compute. reflexivity.
  Qed.
End Top.
