(** * The middle of the compiler: the SelectionDAG program [build] produces, against the linear
    assembly [compile_asm] returns. Composes the proved passes (LegalizeTypes, Schedule, DCE,
    register allocation with [HG], PhiElim, Expand, Linearize) with the open ones, which appear
    as the [Hypothesis]es below (P3: Combine/LegalizeOps/Select; P13: CallConv; P14: Frame). *)

From Stdlib Require Import ZArith List String PArith Program.
From Stdlib Require Import FSets.FMapPositive.
From ITree Require Import ITree Eq HeterogeneousRelations.
From Vellvm Require Import Utils.rutt_cutoff Numeric.Integers.
From Vellvm Require Import Syntax.CFG Syntax.DynamicTypes.
From Vellvm.Codegen Require Import Lib.Res Lib.Lists Lib.Refine Lib.RuttcFacts Sem.Events Sem.Word Sem.CMem
  Sem.FunSem Target.Desc Target.Proofs IR.SDag IR.SDagSem IR.MIR IR.MAbi IR.Asm
  ISel.Build ISel.LegalizeTypes ISel.Selection ISel.Schedule Analysis.SSA Machine.DCE
  RegAlloc.Interface RegAlloc.Generic RegAlloc.HackGoos RegAlloc.Spill Machine.PhiElim Machine.CallConv
  Machine.Frame Machine.Expand Machine.Linearize Compiler.
From Vellvm.Codegen Require ISel.LegalizeTypesproof ISel.Scheduleproof Machine.DCEproof
  RegAlloc.Genericproof RegAlloc.HackGoosproof Machine.PhiElimproof Machine.Expandproof
  Machine.Linearizeproof.
From Vellvm.Codegen Require Import Correctness.Lift.
Import ListNotations ITreeNotations.
Local Open Scope itree_scope.

Section Middle.
  (** Target obligations used by the proved passes (for RV64: [rv_Hld], [rv_li_imm]). *)
  Context (T : TargetData) (TP : TargetProofs T)
    (Hld : forall o n sx off, ld_spec T o = Some (n, sx, off) -> sx = false /\ (n <= 8)%nat)
    (Hli : forall o c, li_imm T o = Some c -> op_sem T o [] = Some (repr c))
    (e : env) (lim : Z).
  Abbreviation mf := (mfun (opc T) (preg T)).
  Abbreviation regfile := (preg T -> i64).

  (** ** The per-function pipeline of [compile_fun], cut at the IR boundaries *)

  Definition stage_pe (f : sfun (opc T)) : res mf :=
    do f1 <- isel T f;
    do m <- schedule T f1;
    do _ <- check_mssa m;
    do a <- regalloc_with (Spill.hg_spill T) (hg_color T) (dce m);
    phi_elim T a.
  Definition stage_cc (f : sfun (opc T)) : res mf := do pe <- stage_pe f; callconv T pe.
  Definition stage_fr (f : sfun (opc T)) : res (mf * Z) := do c <- stage_cc f; frame T lim c.

  Lemma stage_pe_inv f pe : stage_pe f = OK pe -> exists f1 m a,
    isel T f = OK f1 /\ schedule T f1 = OK m /\ check_mssa m = OK tt /\
    regalloc_with (Spill.hg_spill T) (hg_color T) (dce m) = OK a /\ phi_elim T a = OK pe.
  Proof.
    unfold stage_pe. intros H.
    apply res_bind_ok in H as (f1 & H1 & H). apply res_bind_ok in H as (m & H2 & H).
    apply res_bind_ok in H as ([] & H3 & H). apply res_bind_ok in H as (a & H4 & H5).
    exists f1, m, a. auto.
  Qed.

  Lemma compile_fun_stages f a : compile_fun T lim f = OK a -> exists pe c fr F x,
    stage_pe f = OK pe /\ stage_cc f = OK c /\ stage_fr f = OK (fr, F) /\
    expand T fr = OK x /\ linearize x F = OK a.
  Proof.
    unfold compile_fun. intros H.
    apply res_bind_ok in H as (f1 & H1 & H). apply res_bind_ok in H as (m & H2 & H).
    apply res_bind_ok in H as (u & H3 & H). apply res_bind_ok in H as (a1 & H4 & H).
    apply res_bind_ok in H as (pe & H5 & H). apply res_bind_ok in H as (c & H6 & H).
    apply res_bind_ok in H as ([fr F] & H7 & H). apply res_bind_ok in H as (x & H8 & H9).
    assert (Hpe : stage_pe f = OK pe) by (unfold stage_pe; rewrite H1; cbn [res_bind OK]; rewrite H2; cbn [res_bind OK];
      rewrite H3; cbn [res_bind OK]; rewrite H4; exact H5).
    assert (Hcc : stage_cc f = OK c) by (unfold stage_cc; rewrite Hpe; exact H6).
    exists pe, c, fr, F, x. repeat split; auto. unfold stage_fr. rewrite Hcc. exact H7.
  Qed.

  Lemma linearize_frame (x : mf) F a : linearize x F = OK a -> af_frame a = F.
  Proof. unfold linearize. destruct (lin_blocks x _); cbn; intros H; inversion H; reflexivity. Qed.

  (** Every function of the [build] output went through the whole pipeline. *)
  Lemma fun_ok lp ap sdp nm fn f :
    compile_asm T lim lp = OK ap -> @build (opc T) lp = OK (sdp, nm) -> PositiveMap.find fn sdp = Some f ->
    exists a pe c fr F x,
      stage_pe f = OK pe /\ stage_cc f = OK c /\ stage_fr f = OK (fr, F) /\
      expand T fr = OK x /\ linearize x F = OK a /\
      find (fun '(g, _) => Pos.eqb fn g) (ap_funs ap) = Some (fn, a).
  Proof.
    unfold compile_asm. intros H Hb Hf. rewrite Hb in H. cbn in H.
    apply res_bind_ok in H as (fs & Hfs & H). inversion H; subst ap; clear H. cbn [ap_funs].
    pose proof (res_map_find (compile_fun T lim) sdp fs fn Hfs) as Hm. rewrite Hf in Hm.
    destruct Hm as (a & Ha & Hfind).
    destruct (compile_fun_stages _ _ Ha) as (pe & c & fr & F & x & H1 & H2 & H3 & H4 & H5).
    exists a, pe, c, fr, F, x. auto 7.
  Qed.

  (** ** Intermediate programs *)

  Definition prog_pe (sdp : sprog (opc T)) : PositiveMap.tree mf := tmap (fun f => res_opt (stage_pe f)) sdp.
  Definition prog_cc (sdp : sprog (opc T)) : PositiveMap.tree mf := tmap (fun f => res_opt (stage_cc f)) sdp.
  Definition prog_fr (sdp : sprog (opc T)) : PositiveMap.tree mf :=
    tmap (fun f => option_map fst (res_opt (stage_fr f))) sdp.

  Lemma res_opt_some {A} (r : res A) x : res_opt r = Some x -> r = OK x.
  Proof. unfold OK. destruct r; cbn; congruence. Qed.

  Lemma find_tmap_some {A B} (g : A -> option B) p fn y :
    PositiveMap.find fn (tmap g p) = Some y -> exists x, PositiveMap.find fn p = Some x /\ g x = Some y.
  Proof. rewrite find_tmap. destruct (PositiveMap.find fn p); eauto. discriminate. Qed.

  (** One function on its own: [sd_fun] only looks its own name up. *)
  Definition sd_one (fn : fname) (f : sfun (opc T)) : list i64 -> cmem -> Z -> itree (CallC +' CgE) (i64 * cmem) :=
    sd_fun T e (PositiveMap.add fn f (PositiveMap.empty _)) fn.

  Lemma sd_fun_one p fn f args m s :
    PositiveMap.find fn p = Some f -> sd_fun T e p fn args m s = sd_one fn f args m s.
  Proof. intros H. unfold sd_one, sd_fun. now rewrite H, PositiveMap.gss. Qed.

  (** ** Open pass results *)

  (** P3, Combine before LegalizeTypes ([LegalizeTypesproof.isel_pre] is that part of [isel]). *)
  Hypothesis P3_combine : forall lp sdp nm fn f f' args m s,
    @build (opc T) lp = OK (sdp, nm) -> PositiveMap.find fn sdp = Some f -> isel T f = OK f' ->
    frefines_id (sd_one fn f args m s) (sd_one fn (LegalizeTypesproof.isel_pre T f) args m s).

  (** P3, the per-block [isel_dag] (Combine, LegalizeOps, Combine, Select) after LegalizeTypes. *)
  Hypothesis P3_isel_dag : forall lp sdp nm fn f f' args m s,
    @build (opc T) lp = OK (sdp, nm) -> PositiveMap.find fn sdp = Some f -> isel T f = OK f' ->
    frefines_id (sd_one fn (legalize_types T (LegalizeTypesproof.isel_pre T f)) args m s) (sd_one fn f' args m s).

  (** P13: calls go from [CallC] (argument list, explicit [sp]) to [CallA] (register file):
      arguments in the first argument registers, [sp] in the [sp] register, same memory;
      answers: the result in [ret_reg], same memory. As in [Machine/CallConvproof.v]. *)
  Definition cc_call : prerel CallC (CallA T) :=
    fun A B c d => match c, d with
      | CCall g vs m s, AbiCall g' rs m' =>
          g = g' /\ m = m' /\ unsigned (rs (sp T)) = s /\
          (List.length vs <= List.length (arg_regs T))%nat /\ vs = map rs (firstn (List.length vs) (arg_regs T))
      end.

  Definition cc_ans : postrel CallC (CallA T) :=
    fun A B c a d b =>
      match c in CallC A', d in CallA _ B' return A' -> B' -> Prop with
      | CCall _ _ _ _, AbiCall _ _ _ => fun '(v, m1) '(rs', m1') => rs' (ret_reg T) = v /\ m1 = m1'
      end a b.

  Hypothesis P13_callconv : forall lp sdp nm fn f pe c args m s rs,
    @build (opc T) lp = OK (sdp, nm) -> PositiveMap.find fn sdp = Some f ->
    stage_pe f = OK pe -> callconv T pe = OK c ->
    cc_call _ _ (CCall fn args m s) (AbiCall T fn rs m) ->
    frefines cc_call cc_ans (fun x y => cc_ans _ _ (CCall fn args m s) x (AbiCall T fn rs m) y)
      (mir_fun T e (preg_eqb T) fn pe args m s) (abi_fun T e fn c rs m).

  (** P14: the call/answer relations of frame lowering are left to its proof: a state relation
      [FS] on calls (same callee) and an answer relation [FA] given the two call states. *)
  Context (FS : fname -> regfile -> cmem -> regfile -> cmem -> Prop)
    (FA : fname -> regfile -> cmem -> regfile -> cmem -> regfile * cmem -> regfile * cmem -> Prop).

  Definition fr_call : prerel (CallA T) (CallA T) :=
    fun A B c d => match c, d with AbiCall g rs m, AbiCall g' rs' m' => g = g' /\ FS g rs m rs' m' end.

  Definition fr_ans : postrel (CallA T) (CallA T) :=
    fun A B c a d b =>
      match c in CallA _ A', d in CallA _ B' return A' -> B' -> Prop with
      | AbiCall g rs m, AbiCall _ rs' m' => fun x y => FA g rs m rs' m' x y
      end a b.

  Hypothesis P14_frame : forall lp sdp nm fn f c fr F rs m rs' m',
    @build (opc T) lp = OK (sdp, nm) -> PositiveMap.find fn sdp = Some f ->
    stage_cc f = OK c -> frame T lim c = OK (fr, F) -> fsz e fn = F -> FS fn rs m rs' m' ->
    frefines fr_call fr_ans (FA fn rs m rs' m') (abi_fun T e fn c rs m) (frm_fun T e fn fr rs' m').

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
      destruct (fun_ok _ _ _ _ _ _ Hc Hb Hf) as (a & pe & c & fr & F & x & Hpe & _).
      destruct (stage_pe_inv _ _ Hpe) as (f1 & m0 & a1 & Hi & Hs & Hw & Hra & Hph).
      assert (Ht : frefines_id (mir_fun T e (preg_eqb T) fn pe args m s)
                     (f <- of_opt "unknown function" (PositiveMap.find fn (prog_pe sdp));;
                      mir_fun T e (preg_eqb T) fn f args m s)).
      { unfold prog_pe. rewrite find_tmap, Hf, Hpe. cbn [res_opt of_opt OK].
        unfold frefines_id, frefines. rewrite bind_ret_l. apply Refine.frefines_id_refl. }
      eapply frefines_id_trans; [|exact Ht].
      rewrite (sd_fun_one _ _ _ _ _ _ Hf).
      eapply frefines_id_trans; [exact (P3_combine _ _ _ _ _ _ args m s Hb Hf Hi)|].
      eapply frefines_id_trans.
      { set (p1 := PositiveMap.add fn (LegalizeTypesproof.isel_pre T f) (PositiveMap.empty _)).
        pose proof (LegalizeTypesproof.legalize_types_correct T e p1 fn args m s) as H.
        rewrite (sd_fun_one (PositiveMap.map (legalize_types T) p1) fn
                   (legalize_types T (LegalizeTypesproof.isel_pre T f))) in H.
        - apply H. intros g Hg. unfold p1 in Hg. rewrite PositiveMap.gss in Hg. inversion Hg; subst g.
          exact (LegalizeTypesproof.isel_lt_ok _ _ _ Hi).
        - unfold p1. now rewrite find_map, PositiveMap.gss. }
      eapply frefines_id_trans; [exact (P3_isel_dag _ _ _ _ _ _ args m s Hb Hf Hi)|].
      eapply frefines_id_trans.
      { exact (Scheduleproof.schedule_correct T e Hld (PositiveMap.add fn f1 (PositiveMap.empty _))
                 fn f1 m0 args m s (PositiveMap.gss _ _ _) Hs). }
      eapply frefines_id_trans; [exact (DCEproof.dce_correct T e m0 fn args m s Hw)|].
      eapply frefines_id_trans.
      { exact (Genericproof.regalloc_correct T (H := HackGoosproof.HG T) e (dce m0) a1 fn args m s
                 (DCEproof.dce_wf T m0 Hw) Hra). }
      exact (PhiElimproof.phi_elim_correct T e fn a1 pe args m s Hph).
    Qed.

    (** CallC to CallA: calling convention. *)
    Lemma seg_mir_abi A B (c : CallC A) (d : CallA T B) :
      cc_call A B c d ->
      refines (fun x y => cc_ans A B c x d y)
        (mir_prog T e (preg_eqb T) (prog_pe sdp) A c) (abi_prog T e (prog_cc sdp) B d).
    Proof.
      apply mir_abi_prog_refines. intros fn args m s fn' rs m' pe Hcc Hf.
      pose proof Hcc as (<- & <- & _).
      destruct (find_tmap_some _ _ _ _ Hf) as (f & Hf0 & Hpe). apply res_opt_some in Hpe.
      destruct (fun_ok _ _ _ _ _ _ Hc Hb Hf0) as (a & pe' & cc & fr & F & x & Hpe' & Hcc' & _).
      rewrite Hpe in Hpe'. inversion Hpe'; subst pe'; clear Hpe'.
      exists cc. split.
      - unfold prog_cc. now rewrite find_tmap, Hf0, Hcc'.
      - unfold stage_cc in Hcc'. rewrite Hpe in Hcc'.
        exact (P13_callconv _ _ _ _ _ _ _ args m s rs Hb Hf0 Hpe Hcc' Hcc).
    Qed.

    Hypothesis Hfsz : forall g a, In (g, a) (ap_funs ap) -> fsz e g = af_frame a.

    (** CallA: frame lowering. *)
    Lemma seg_abi_frm A B (c : CallA T A) (d : CallA T B) :
      fr_call A B c d ->
      refines (fun x y => fr_ans A B c x d y) (abi_prog T e (prog_cc sdp) A c) (frm_prog T e (prog_fr sdp) B d).
    Proof.
      apply abi_frm_prog_refines. intros fn rs m fn' rs' m' cc Hfr Hf.
      destruct Hfr as [<- HFS].
      destruct (find_tmap_some _ _ _ _ Hf) as (f & Hf0 & Hcc). apply res_opt_some in Hcc.
      destruct (fun_ok _ _ _ _ _ _ Hc Hb Hf0) as (a & pe & cc' & fr & F & x & _ & Hcc' & Hfr & _ & Hl & Hfind).
      rewrite Hcc in Hcc'. inversion Hcc'; subst cc'; clear Hcc'.
      exists fr. split.
      - unfold prog_fr. now rewrite find_tmap, Hf0, Hfr.
      - assert (Hz : fsz e fn = F).
        { apply find_some in Hfind as [Hin _]. rewrite (Hfsz _ _ Hin). exact (linearize_frame _ _ _ Hl). }
        unfold stage_fr in Hfr. rewrite Hcc in Hfr.
        exact (P14_frame _ _ _ _ _ _ _ _ _ _ _ _ Hb Hf0 Hcc Hfr Hz HFS).
    Qed.

    (** CallA: pseudo expansion and linearization. *)
    Lemma seg_frm_asm fn rs m :
      refines (@Logic.eq _) (frm_prog T e (prog_fr sdp) _ (AbiCall T fn rs m)) (asm_prog T e ap _ (AbiCall T fn rs m)).
    Proof.
      apply frm_asm_prog_refines. intros fn' fr0 Hf.
      destruct (find_tmap_some _ _ _ _ Hf) as (f & Hf0 & Hfr0).
      destruct (fun_ok _ _ _ _ _ _ Hc Hb Hf0) as (a & pe & cc & fr & F & x & _ & _ & Hfr & Hx & Hl & Hfind).
      rewrite Hfr in Hfr0. cbn in Hfr0. inversion Hfr0; subst fr0; clear Hfr0.
      exists a. split; [now rewrite Hfind|]. intros rs' m'.
      eapply frefines_id_trans; [exact (Expandproof.expand_correct T TP e fn' Hli fr x rs' m' Hx)|].
      exact (Linearizeproof.linearize_correct T e fn' x F a rs' m' Hl).
    Qed.
  End Segments.

  (** ** The middle theorem: the entry call [CCall fn args m s] of the SDag program, against the
      entry call [AbiCall fn rs' m'] of the assembly, where [rs] holds the arguments as the calling
      convention places them and [FS] relates the [MAbi] and [MFrame] entry states. *)
  Theorem middle_correct lp ap sdp nm fn args m s rs rs' m' :
    compile_asm T lim lp = OK ap -> @build (opc T) lp = OK (sdp, nm) ->
    (forall g a, In (g, a) (ap_funs ap) -> fsz e g = af_frame a) ->
    cc_call _ _ (CCall fn args m s) (AbiCall T fn rs m) -> FS fn rs m rs' m' ->
    refines (fun x y => exists w, cc_ans _ _ (CCall fn args m s) x (AbiCall T fn rs m) w /\ FA fn rs m rs' m' w y)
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
End Middle.
