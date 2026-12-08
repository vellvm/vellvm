(** * The middle of the compiler, for any target: the SelectionDAG program [build] produces,
    against the linear assembly [compile_asm] returns. Composes instruction selection, Schedule,
    DCE, register allocation, PhiElim, CallConv, Frame, Expand and Linearize. *)

From Stdlib Require Import ZArith List String PArith Program Lia.
From Stdlib Require Import FSets.FMapPositive.
From ITree Require Import ITree Eq HeterogeneousRelations.
From Vellvm Require Import Utils.rutt_cutoff Numeric.Integers.
From Vellvm Require Import Syntax.CFG Syntax.DynamicTypes.
From Vellvm.Codegen Require Import Lib.Res Lib.Lists Lib.Refine Lib.RuttcFacts Sem.Events Sem.Word Sem.CMem
  Sem.FunSem Target.Desc Target.Proofs IR.SDag IR.SDagSem IR.MIR IR.MAbi IR.Asm
  ISel.Build Machine.DCE Machine.Expand Machine.Linearize Compiler Correctness.Glue Correctness.Lift.
From Vellvm.Codegen Require ISel.Iselproof ISel.Scheduleproof Machine.DCEproof
  RegAlloc.Genericproof RegAlloc.HackGoosproof Machine.PhiElimproof Machine.CallConvproof
  Machine.Frameproof Machine.Expandproof Machine.Linearizeproof.
Import ListNotations ITreeNotations.
Local Open Scope itree_scope.

Section Middle.
  Context (T : TargetData) (TP : TargetProofs T) (e : env) (He : env_ok e).
  Abbreviation mf := (mfun (opc T) (preg T)).
  Abbreviation lim := (stk_limit e).

  (** ** Intermediate programs *)

  Definition prog_pe (sdp : sprog (opc T)) : PositiveMap.tree mf := tmap (fun f => res_opt (stage_pe T f)) sdp.
  Definition prog_cc (sdp : sprog (opc T)) : PositiveMap.tree mf := tmap (fun f => res_opt (stage_cc T f)) sdp.
  Definition prog_fr (sdp : sprog (opc T)) : PositiveMap.tree mf :=
    tmap (fun f => option_map fst (res_opt (stage_fr T lim f))) sdp.

  Lemma res_opt_some {A} (r : res A) x : res_opt r = Some x -> r = OK x.
  Proof. unfold OK. destruct r; cbn; congruence. Qed.

  Lemma find_tmap_some {A B} (g : A -> option B) p fn y :
    PositiveMap.find fn (tmap g p) = Some y -> exists x, PositiveMap.find fn p = Some x /\ g x = Some y.
  Proof. rewrite find_tmap. destruct (PositiveMap.find fn p); eauto. discriminate. Qed.

  (** ** The four segments *)

  Section Segments.
    Context (lp : mcfg dtyp) (ap : aprog (opc T) (preg T)) (sdp : sprog (opc T)) (nm : names)
      (Hc : compile_asm T lim lp = OK ap) (Hb : @build (opc T) lp = OK (sdp, nm)).

    (** CallC: SDag to MIR after SSA destruction. *)
    Lemma seg_sd_mir fn args m s :
      refines (@Logic.eq _) (sd_prog T e sdp _ (CCall fn args m s)) (mir_prog T e (preg_eqb T) (prog_pe sdp) _ (CCall fn args m s)).
    Proof.
      apply link_refines. clear fn args m s. intros fn args m s. cbv beta.
      destruct (PositiveMap.find fn sdp) as [f|] eqn:Hf.
      2: { unfold sd_fun. rewrite Hf. apply lf_fail_bind_l. }
      destruct (fun_ok T lim _ _ _ _ _ _ Hc Hb Hf) as (a & pe & c & fr & F & x & Hpe & _).
      destruct (stage_pe_inv T _ _ Hpe) as (f1 & m0 & a1 & Hi & Hs & Hw & Hra & Hph).
      assert (Ht : frefines_id (mir_fun T e (preg_eqb T) fn pe args m s)
                     (f <- of_opt "unknown function" (PositiveMap.find fn (prog_pe sdp));;
                      mir_fun T e (preg_eqb T) fn f args m s)).
      { unfold prog_pe. rewrite find_tmap, Hf, Hpe. cbn [res_opt of_opt OK].
        unfold frefines_id, frefines. rewrite bind_ret_l. apply Refine.frefines_id_refl. }
      eapply frefines_id_trans; [|exact Ht].
      rewrite (sd_fun_one T e _ _ _ _ _ _ Hf).
      eapply frefines_id_trans; [exact (Iselproof.isel_correct T TP e fn f f1 args m s Hi)|].
      eapply frefines_id_trans.
      { exact (Scheduleproof.schedule_correct T TP e (PositiveMap.add fn f1 (PositiveMap.empty _))
                 fn f1 m0 args m s (PositiveMap.gss _ _ _) Hs). }
      eapply frefines_id_trans; [exact (DCEproof.dce_correct T e m0 fn args m s)|].
      eapply frefines_id_trans.
      { exact (Genericproof.regalloc_correct T (H := HackGoosproof.HG T) e (dce m0) a1 fn args m s
                 (DCEproof.dce_wf T m0 Hw) Hra). }
      exact (PhiElimproof.phi_elim_correct T e fn a1 pe args m s Hph).
    Qed.

    (** CallC to CallA: calling convention. *)
    Lemma seg_mir_abi A B (c : CallC A) (d : CallA T B) :
      CallConvproof.cc_pre T A B c d ->
      refines (fun x y => CallConvproof.cc_post T A B c x d y)
        (mir_prog T e (preg_eqb T) (prog_pe sdp) A c) (abi_prog T e (prog_cc sdp) B d).
    Proof.
      apply mir_abi_prog_refines. intros fn args m s fn' rs m' pe Hcc Hf.
      pose proof Hcc as (<- & <- & _).
      destruct (find_tmap_some _ _ _ _ Hf) as (f & Hf0 & Hpe). apply res_opt_some in Hpe.
      destruct (fun_ok T lim _ _ _ _ _ _ Hc Hb Hf0) as (a & pe' & cc & fr & F & x & Hpe' & Hcc' & _).
      rewrite Hpe in Hpe'. inversion Hpe'; subst pe'; clear Hpe'.
      exists cc. split.
      - unfold prog_cc. now rewrite find_tmap, Hf0, Hcc'.
      - unfold stage_cc in Hcc'. rewrite Hpe in Hcc'.
        exact (CallConvproof.callconv_correct T e (alloc_regs T) fn pe cc args m s rs TP He
                 (cc_fun_ok_stage T TP f pe Hpe) Hcc' Hcc).
    Qed.

    Hypothesis Hfsz : forall g a, In (g, a) (ap_funs ap) -> fsz e g = af_frame a.

    (** CallA: frame lowering. *)
    Lemma seg_abi_frm A B (c : CallA T A) (d : CallA T B) :
      Frameproof.fr_pre T e A B c d ->
      refines (fun x y => Frameproof.fr_post T A B c x d y)
        (abi_prog T e (prog_cc sdp) A c) (frm_prog T e (prog_fr sdp) B d).
    Proof.
      apply abi_frm_prog_refines. intros fn rs m fn' rs' m' cc Hfr Hf.
      destruct Hfr as [<- HFS].
      destruct (find_tmap_some _ _ _ _ Hf) as (f & Hf0 & Hcc). apply res_opt_some in Hcc.
      destruct (fun_ok T lim _ _ _ _ _ _ Hc Hb Hf0) as (a & pe & cc' & fr & F & x & _ & Hcc' & Hfr & _ & Hl & Hfind).
      rewrite Hcc in Hcc'. inversion Hcc'; subst cc'; clear Hcc'.
      exists fr. split.
      - unfold prog_fr. now rewrite find_tmap, Hf0, Hfr.
      - assert (Hz : fsz e fn = F).
        { apply find_some in Hfind as [Hin _]. rewrite (Hfsz _ _ Hin). exact (linearize_frame T _ _ _ Hl). }
        unfold stage_fr in Hfr. rewrite Hcc in Hfr.
        unfold stage_cc in Hcc. apply res_bind_ok in Hcc as (pe1 & Hpe & Hcc).
        refine (Frameproof.frame_correct T e fn cc fr F rs m rs' m' TP He _ Hfr Hz HFS).
        exact (callconv_blocks T TP pe1 cc (cc_fun_ok_stage T TP f pe1 Hpe) (stage_pe_slots T f pe1 Hpe) Hcc).
    Qed.

    (** CallA: pseudo expansion and linearization. *)
    Lemma seg_frm_asm fn rs m :
      refines (@Logic.eq _) (frm_prog T e (prog_fr sdp) _ (AbiCall T fn rs m)) (asm_prog T e ap _ (AbiCall T fn rs m)).
    Proof.
      apply frm_asm_prog_refines. intros fn' fr0 Hf.
      destruct (find_tmap_some _ _ _ _ Hf) as (f & Hf0 & Hfr0).
      destruct (fun_ok T lim _ _ _ _ _ _ Hc Hb Hf0) as (a & pe & cc & fr & F & x & _ & _ & Hfr & Hx & Hl & Hfind).
      rewrite Hfr in Hfr0. cbn in Hfr0. inversion Hfr0; subst fr0; clear Hfr0.
      exists a. split; [now rewrite Hfind|]. intros rs' m'.
      eapply frefines_id_trans; [exact (Expandproof.expand_correct T TP e fn' fr x rs' m' Hx)|].
      exact (Linearizeproof.linearize_correct T e fn' x F a rs' m' Hl).
    Qed.
  End Segments.

  (** ** The middle theorem: the call [CCall fn args m s] of the SDag program, against the call
      [AbiCall fn rs' m'] of the assembly, where [rs] holds the arguments as the calling
      convention places them and [fr_st] relates the [MAbi] and [MFrame] states. *)
  Theorem middle_correct lp ap sdp nm fn args m s rs rs' m' :
    compile_asm T lim lp = OK ap -> @build (opc T) lp = OK (sdp, nm) ->
    (forall g a, In (g, a) (ap_funs ap) -> fsz e g = af_frame a) ->
    CallConvproof.cc_pre T _ _ (CCall fn args m s) (AbiCall T fn rs m) -> Frameproof.fr_st T e fn rs m rs' m' ->
    refines (fun x y => exists w, CallConvproof.cc_post T _ _ (CCall fn args m s) x (AbiCall T fn rs m) w /\
                                  Frameproof.fr_ar T fn rs m rs' m' w y)
      (sd_prog T e sdp _ (CCall fn args m s)) (asm_prog T e ap _ (AbiCall T fn rs' m')).
  Proof.
    intros Hc Hb Hfsz Hcc HFS.
    pose proof (refines_trans _ _ _ _ _
      (seg_abi_frm lp ap sdp nm Hc Hb Hfsz _ _ (AbiCall T fn rs m) (AbiCall T fn rs' m') (conj eq_refl HFS))
      (seg_frm_asm lp ap sdp nm Hc Hb fn rs' m')) as H34.
    pose proof (refines_trans _ _ _ _ _ (seg_mir_abi lp ap sdp nm Hc Hb _ _ _ _ Hcc) H34) as H24.
    pose proof (refines_trans _ _ _ _ _ (seg_sd_mir lp ap sdp nm Hc Hb fn args m s) H24) as H14.
    revert H14. apply refines_mono.
    intros x y (? & <- & w & Hw & ? & Hf & <-). exists w. split; [exact Hw | exact Hf].
  Qed.

  (** The entry call: arguments in the argument registers, [sp] at the stack top, empty memory;
      the result is in [ret_reg]. *)
  Corollary middle_entry lp ap sdp nm fn args rs :
    compile_asm T lim lp = OK ap -> @build (opc T) lp = OK (sdp, nm) ->
    (forall g a, In (g, a) (ap_funs ap) -> fsz e g = af_frame a) ->
    (List.length args <= List.length (arg_regs T))%nat ->
    map rs (firstn (List.length args) (arg_regs T)) = args -> unsigned (rs (sp T)) = stk_top e ->
    refines (fun x y => fst x = fst y (ret_reg T))
      (sd_prog T e sdp _ (CCall fn args cmem_empty (stk_top e))) (asm_prog T e ap _ (AbiCall T fn rs cmem_empty)).
  Proof.
    intros Hc Hb Hfsz Hlen Hargs Hsp.
    assert (HFS : Frameproof.fr_st T e fn rs cmem_empty rs cmem_empty).
    { split; [reflexivity|]. split; [intros a _; reflexivity|]. split.
      - rewrite Hsp. pose proof (eo_le e He). lia.
      - intros a H. unfold accessible, cmem_empty in H. cbn [cm_acc] in H.
        rewrite PositiveMap.mem_find, PositiveMap.gempty in H. discriminate. }
    assert (Hcc : CallConvproof.cc_pre T _ _ (CCall fn args cmem_empty (stk_top e)) (AbiCall T fn rs cmem_empty)).
    { cbn. repeat split; auto; symmetry; exact Hargs. }
    pose proof (middle_correct lp ap sdp nm fn args cmem_empty (stk_top e) rs rs cmem_empty Hc Hb Hfsz Hcc HFS) as H.
    revert H. apply refines_mono. intros [v m1] [rs2 m2] ([rs1 m1'] & Hw & Hf).
    cbn in Hw, Hf. destruct Hw as [Hw _]. destruct Hf as (_ & Ha0 & _). cbn.
    rewrite (Ha0 (ret_reg T) (CallConvproof.cc_ret_cs T TP) (cc_G_ret T TP)). symmetry. exact Hw.
  Qed.
End Middle.
