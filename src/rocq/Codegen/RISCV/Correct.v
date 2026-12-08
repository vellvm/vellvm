(** * The code generator is correct for RV64: VeLLVM's [interpreter_gen] against the Sail RV64
    model running the image [compile] returns.

    [Correctness.codegen_correct] at [T_rv] and the image's environment, then [main]'s result
    register ([Flatten.asm_main]), then RVM ([Flatten.flatten_correct]), then Sail
    ([SailTop.rvm_refines_sail]); RVM UB/failure and Sail OOM are cut there.
    [codegen_correct_riscv] holds from any [installed] Sail state; [codegen_correct_riscv_boot]
    is its instance at Sail's own boot state [rv_init], which is installed for every image
    [compile] returns ([compile_img_ok], [SailTop.rv_init_installed]). *)

From Stdlib Require Import ZArith NArith List String PArith Bool Lia.
From Stdlib Require Import FSets.FMapPositive.
From ITree Require Import ITree Eq HeterogeneousRelations.
From Vellvm Require Import Utils.rutt_cutoff Numeric.Integers.
From Vellvm Require Import Syntax Semantics.LLVMEvents Semantics.DynamicValues Semantics.TopLevel
  Semantics.InterpretationStack Interfaces.Memory Implementations.Memory Theory.I2F.Refinement.
From Vellvm.Codegen Require Import Lib.Res Lib.Lists Lib.Refine Lib.RuttcFacts Sem.Events Sem.Word Sem.CMem
  Sem.FunSem Target.Desc IR.MIR IR.Asm ISel.Build RISCV.Target RISCV.Lowering RISCV.Targetproof
  Emit.Image Emit.Layout Compiler Correctness.TopDefs Correctness.Glue.
From Vellvm.Codegen Require Source.AdequacyDefs ISel.Buildproof8 Machine.Expandproof Machine.Linearizeproof
  Emit.Flatten Correctness.
From Vellvm.Codegen Require Import RISCV.Machine RISCV.SailBridge RISCV.SailInst RISCV.SailRegs RISCV.SailTop.
Import ListNotations.

(** ** The laid-out image *)

Lemma layout_env ap main base limit top img : layout ap main base limit top = OK img ->
  img_fsz_l img = map (fun '(f, a) => (f, af_frame a)) (ap_funs ap) /\
  img_stk_top img = top /\ img_stk_limit img = limit.
Proof.
  unfold layout. intros H. apply res_bind_ok in H as (tm & _ & H). apply res_bind_ok in H as (stub & _ & H).
  apply res_bind_ok in H as ([[code ras] pc] & _ & H). inversion H; subst img. auto.
Qed.

Lemma find_fsz (l : list (fname * afun ropc rreg)) g a : nodup_pos (map fst l) = true -> In (g, a) l ->
  find (fun '(h, _) => Pos.eqb g h) (map (fun '(f, a) => (f, af_frame a)) l) = Some (g, af_frame a).
Proof.
  induction l as [|[h b] l IH]; cbn; [tauto|]. intros Hnd Hin.
  apply andb_true_iff in Hnd as [Hn Hnd]. destruct Hin as [E|Hin].
  - inversion E; subst. now rewrite Pos.eqb_refl.
  - destruct (Pos.eqb g h) eqn:E; [|auto].
    apply Pos.eqb_eq in E; subst h. exfalso. apply negb_true_iff in Hn.
    apply (in_map fst) in Hin. cbn in Hin.
    assert (existsb (Pos.eqb g) (map fst l) = true) by (apply existsb_exists; exists g; auto using Pos.eqb_refl).
    congruence.
Qed.

Lemma img_fsz_frame ap main base limit top img g a :
  layout ap main base limit top = OK img -> wf_aprog_b ap = true -> In (g, a) (ap_funs ap) ->
  img_fsz img g = af_frame a.
Proof.
  intros L W Hin. unfold img_fsz. rewrite (proj1 (layout_env _ _ _ _ _ _ L)).
  apply andb_true_iff in W as [W _]. now rewrite (find_fsz _ _ _ W Hin).
Qed.

Lemma img_env_ok lp ap main img :
  compile_asm T_rv rv_stk_limit lp = OK ap -> layout ap main rv_base rv_stk_limit rv_stk_top = OK img ->
  env_ok (Flatten.env_of img).
Proof.
  intros Hc L. destruct (layout_env _ _ _ _ _ _ L) as (Hf & Ht & Hl).
  assert (Hl' : stk_limit (Flatten.env_of img) = rv_stk_limit) by exact Hl.
  assert (Ht' : stk_top (Flatten.env_of img) = rv_stk_top) by exact Ht.
  constructor; rewrite ?Hl', ?Ht'; try (apply Z.leb_le; vm_compute; reflexivity).
  intros g. cbn. unfold img_fsz. rewrite Hf.
  destruct (find _ _) as [[h z]|] eqn:E; [|lia].
  apply find_some in E as [Hin _]. apply in_map_iff in Hin as ([k a] & Heq & Hin).
  inversion Heq; subst. exact (compile_asm_frame _ _ _ _ _ _ Hc Hin).
Qed.

(** [main]'s registers hold the arguments in [a0..] and the stack top in [sp]. *)
Lemma regs0_args img args : (List.length args <= 8)%nat ->
  map (Flatten.asm_regs0 img args) (firstn (List.length args) (arg_regs T_rv)) = args /\
  Flatten.asm_regs0 img args (sp T_rv) = (Integers.repr (img_stk_top img) : i64).
Proof.
  intros H. do 8 (destruct args as [|? args]; [split; reflexivity|]).
  destruct args; [split; reflexivity | cbn in H; lia].
Qed.

(** ** Every compiled image is well formed, so [installed] is satisfiable for it *)

(** No instruction of a compiled function writes an ALU result to [zero]. *)
Lemma compile_fun_dst lim f a : compile_fun T_rv lim f = OK a ->
  forall o d ss, In (AOp o d ss) (af_code a) -> d <> r_zero.
Proof.
  intros H o d ss Hin.
  destruct (compile_fun_stages _ _ _ _ H) as (pe & c & fr & F & x & _ & _ & _ & Hx & Hl).
  unfold Linearize.linearize in Hl. apply res_bind_ok in Hl as (code & Hc & Hl). injection Hl as <-.
  cbn [af_code] in Hin.
  destruct (Linearizeproof.lin_blocks_ops T_rv x _ _ Hc o d ss Hin) as (b & blk & Hb & Hi).
  exact (Expandproof.expand_dst_nz T_rv fr x Hx b blk o d ss Hb Hi).
Qed.

Lemma compile_asm_dst lim p ap : compile_asm T_rv lim p = OK ap ->
  forall f a o d ss, In (f, a) (ap_funs ap) -> In (AOp o d ss) (af_code a) -> d <> r_zero.
Proof.
  unfold compile_asm. intros H f a o d ss Hin Hop.
  apply res_bind_ok in H as ([sp nm] & _ & H). apply res_bind_ok in H as (fs & Hfs & H).
  injection H as <-. cbn [ap_funs] in Hin. apply res_map_ok in Hfs.
  assert (Hx : exists sf, compile_fun T_rv lim sf = OK a).
  { clear -Hfs Hin. induction Hfs as [|[k sf] y l l' Hy _ IH]; [contradiction|].
    destruct Hin as [->|Hin]; [|auto].
    apply res_bind_ok in Hy as (a' & Ha & Hy). inversion Hy; subst. eauto. }
  destruct Hx as (sf & Hsf). exact (compile_fun_dst _ _ _ Hsf o d ss Hop).
Qed.

Lemma compile_img_ok p entry img : compile p entry = OK img -> img_ok img = true.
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

(** ** The theorems *)

Section Top.
  Existing Instance MemoryModelPrimitivesV.

  Local Ltac ff := match goal with
    | H : FF1 _ _ |- _ => destruct H
    | H : FF4 _ _ _ _ |- _ => destruct H
    | H : comp_prerel _ _ _ _ _ _ |- _ => destruct H as (? & ? & ? & _); ff
    end.

  Theorem codegen_correct_riscv prog p entry args img s :
    p = convert_types (mcfg_of_tle (TopLevel.link PREDEFINED_FUNCTIONS prog)) ->
    compile p entry = OK img -> entry_ok p entry args -> installed img (map arg_word args) s ->
    ruttc (@AdequacyDefs.cutV PFin) (sum_pred1 FF1 cut_oom) FF4 FF6
      (fun (x : Res dvalue) w => vrel_ret (snd x) (bv_unsigned w))
      (@interpreter_gen PFin (DTYPE_I 64) entry (Ret args) prog)
      (RV.sail_machine rv_step (halt_of img) (oom_of img) s).
  Proof.
    intros Hp Hc Hok Hins.
    destruct (Flatten.compile_inv _ _ _ Hc) as (main & ap & Hm & Ha & W & L & Sz).
    destruct (layout_env _ _ _ _ _ _ L) as (_ & Htop & Hlim).
    destruct (build_of_asm _ _ _ _ Ha) as (sdp & nm & Hb).
    assert (Hlen : (List.length args <= 8)%nat).
    { eapply Buildproof8.entry_len8; [exact (supported_of_build _ _ Hb)|exact Hm|exact (proj1 (proj2 Hok))]. }
    set (e := Flatten.env_of img).
    set (argsw := map arg_word args).
    set (rs := Flatten.asm_regs0 img argsw).
    assert (Hlenw : (List.length argsw <= 8)%nat) by (unfold argsw; now rewrite length_map).
    destruct (regs0_args img argsw Hlenw) as [Hregs Hsp].
    unfold argsw in Hregs at 2. rewrite length_map in Hregs.
    assert (Hspu : unsigned (rs (sp T_rv)) = stk_top e).
    { unfold rs. rewrite Hsp. cbn [stk_top e Flatten.env_of]. rewrite Htop.
      apply unsigned_repr. unfold rv_stk_top. cbv. split; discriminate. }
    pose proof (img_env_ok _ _ _ _ Ha L) as He.
    assert (Ha' : compile_asm T_rv (stk_limit e) p = OK ap) by exact (eq_trans (f_equal (fun l => compile_asm T_rv l p) Hlim) Ha).
    (* down to the assembly, then [main]'s result register *)
    pose proof (Correctness.codegen_correct T_rv rv_target_proofs e prog p entry args ap main rs Hp Ha' Hm He
      (fun g a Hin => img_fsz_frame _ _ _ _ _ _ _ _ L W Hin) Hok
      ltac:(etransitivity; [exact Hlen | vm_compute; constructor]) Hregs Hspu) as H3.
    assert (H3' : ruttc (@AdequacyDefs.cutV PFin) cut_oom FF4 FF6
                    (fun (x : Res dvalue) w => vrel_ret (snd x) (unsigned w))
                    (@interpreter_gen PFin (DTYPE_I 64) entry (Ret args) prog) (Flatten.asm_main ap main img argsw)).
    { eapply ruttc_eutt_l; [symmetry; apply eq_sub_eutt, Eqit.bind_ret_r|]. unfold Flatten.asm_main.
      eapply ruttc_bind; [exact H3|]. intros x [rs2 m2] Hx. apply ruttc_ret. exact Hx. }
    (* RVM, then Sail *)
    assert (Sz' : (rv_base + 4 * Z.of_nat (List.length (img_code img)) <= @max_unsigned 64%positive)%Z)
      by (eapply Z.le_trans; [exact Sz | apply Z.leb_le; reflexivity]).
    pose proof (Flatten.flatten_correct ap main _ _ _ img argsw L (Flatten.wf_aprog_b_sound _ W)
      ltac:(unfold rv_base; lia) eq_refl Sz') as H4.
    pose proof (SailTop.rvm_refines_sail img argsw s Hins) as H5.
    pose proof (fun h3 h4 => ruttc_trans _ _ _ _ _ _ _ _ _ _ (@AdequacyDefs.cutV PFin) cut_oom
      (fun _ _ H => H) (fun _ _ H => H) h3 h4 cut_oom_src_disj _ _ _ H3' H4) as H34.
    specialize (H34 ltac:(intros; ff) ltac:(intros; ff)).
    pose proof (fun h3 h4 => ruttc_trans _ _ _ _ _ _ _ _ _ _ (@AdequacyDefs.cutV PFin) (sum_pred1 FF1 cut_oom)
      (fun _ _ H => H) (fun _ _ H => H) h3 h4 cut_oom_src_disj _ _ _ H34 H5) as H35.
    specialize (H35 ltac:(intros; ff) ltac:(intros; ff)).
    revert H35. apply ruttc_weaken; auto.
    - intros ? ? ? ? ?. ff.
    - intros ? ? ? ? ? ? [].
    - intros x w (z & (d & Hr & <-) & Hbv). rewrite <- Hbv, to_bv_unsigned. exact Hr.
  Qed.

  (** The same from Sail's boot state: no premise about the Sail state is left. *)
  Theorem codegen_correct_riscv_boot prog p entry args img :
    p = convert_types (mcfg_of_tle (TopLevel.link PREDEFINED_FUNCTIONS prog)) ->
    compile p entry = OK img -> entry_ok p entry args ->
    ruttc (@AdequacyDefs.cutV PFin) (sum_pred1 FF1 cut_oom) FF4 FF6
      (fun (x : Res dvalue) w => vrel_ret (snd x) (bv_unsigned w))
      (@interpreter_gen PFin (DTYPE_I 64) entry (Ret args) prog)
      (RV.sail_machine rv_step (halt_of img) (oom_of img) (rv_init img (map to_bv (map arg_word args)))).
  Proof.
    intros Hp Hc Hok. eapply codegen_correct_riscv; [exact Hp|exact Hc|exact Hok|].
    apply rv_init_installed. exact (compile_img_ok _ _ _ Hc).
  Qed.

  (** A source run that returns makes the machine halt with that value in [a0], or run out of
      stack. *)
  Corollary codegen_correct_riscv_ret prog p entry args img (x : Res dvalue) :
    p = convert_types (mcfg_of_tle (TopLevel.link PREDEFINED_FUNCTIONS prog)) ->
    compile p entry = OK img -> entry_ok p entry args ->
    @interpreter_gen PFin (DTYPE_I 64) entry (Ret args) prog ≈ Ret x ->
    let m := RV.sail_machine rv_step (halt_of img) (oom_of img) (rv_init img (map to_bv (map arg_word args))) in
    (exists w, m ≈ Ret w /\ vrel_ret (snd x) (bv_unsigned w)) \/ (exists s k, m ≈ Vis (inr1 (CgOOM s)) k).
  Proof.
    intros Hp Hc Hok Hx m.
    destruct (ruttc_eutt_ret_l _ _ _ _ _ _ _ _ (codegen_correct_riscv_boot prog p entry args img Hp Hc Hok) Hx)
      as [(w & Hm & Hv)|(B & e & k & Hcut & Hm)].
    - left. exists w. split; assumption.
    - right. destruct Hcut as [? ? []|? e' Hcut]. destruct Hcut as [s]. exists s, k. exact Hm.
  Qed.
End Top.
