(** * Glue between passes, for any target: what a successful [compile_asm] says about each
    function (its stages, its frame objects); the register discipline [callconv_correct] needs,
    established by colouring and phi elimination; the register and slot discipline
    [frame_correct] needs, established by [callconv]. *)

From Stdlib Require Import ZArith List String Bool PArith Lia SetoidList.
From Stdlib Require Import FSets.FMapPositive MSets.MSetPositive.
From Vellvm.Codegen Require Import Lib.Res Lib.Refine Lib.Lists Sem.FunSem IR.MIR IR.MAbi Target.Desc Target.Proofs
  Analysis.Dom Analysis.Domproof Analysis.Live Analysis.SSA Analysis.SSAproof
  RegAlloc.Interface RegAlloc.Generic RegAlloc.HackGoos RegAlloc.Spill Machine.Parmove Machine.Parmoveproof
  Machine.PhiElim Machine.PhiElimproof Machine.CallConv Machine.CallConvproof Machine.Frame
  Machine.Expand Machine.Linearize Machine.DCE Sem.Word Sem.CMem IR.SDag IR.SDagSem IR.Asm
  ISel.Selection ISel.Schedule ISel.Build Compiler Correctness.Lift.
From Vellvm.Codegen Require RegAlloc.HackGoosproof RegAlloc.SpillWF Machine.DCEproof Machine.Frameproof
  ISel.Scheduleproof.
Import ListNotations.

(** ** Frame sizes are non-negative *)

Lemma fo_offs_ge objs : Forall (fun o => 0 <= fo_size o)%Z objs ->
  forall acc, Forall (fun z => acc <= z)%Z (fo_offs acc objs).
Proof.
  induction 1 as [|o os Ho _ IH]; intros acc; cbn; constructor.
  - pose proof (align_up_ge (acc + fo_size o) (fo_align o)); lia.
  - eapply Forall_impl; [|apply IH]. cbn. intros z Hz.
    pose proof (align_up_ge (acc + fo_size o) (fo_align o)); lia.
Qed.

Lemma Forall_last {X} (P : X -> Prop) l d : Forall P l -> P d -> P (last l d).
Proof.
  induction 1 as [|x l Hx _ IH]; cbn; auto. destruct l; auto.
Qed.

(** ** The per-function pipeline of [compile_fun], cut at the IR boundaries *)

Section Pipeline.
  Context (T : TargetData) (lim : Z).
  Abbreviation mf := (mfun (opc T) (preg T)).

  Lemma stage_pe_inv f pe : stage_pe T f = OK pe -> exists f1 m a,
    isel T f = OK f1 /\ schedule T f1 = OK m /\ check_mssa m = OK tt /\
    regalloc_with (hg_spill T) (hg_color T) (dce m) = OK a /\ phi_elim T a = OK pe.
  Proof.
    unfold stage_pe. intros H.
    apply res_bind_ok in H as (f1 & H1 & H). apply res_bind_ok in H as (m & H2 & H).
    apply res_bind_ok in H as ([] & H3 & H). apply res_bind_ok in H as (a & H4 & H5).
    exists f1, m, a. auto.
  Qed.

  Lemma compile_fun_stages f a : compile_fun T lim f = OK a -> exists pe c fr F x,
    stage_pe T f = OK pe /\ stage_cc T f = OK c /\ stage_fr T lim f = OK (fr, F) /\
    expand T fr = OK x /\ linearize x F = OK a.
  Proof.
    unfold compile_fun. intros H.
    apply res_bind_ok in H as ([fr F] & Hfr & H). apply res_bind_ok in H as (x & Hx & Hl).
    pose proof Hfr as Hc. unfold stage_fr in Hc. apply res_bind_ok in Hc as (c & Hc & _).
    pose proof Hc as Hpe. unfold stage_cc in Hpe. apply res_bind_ok in Hpe as (pe & Hpe & _).
    exists pe, c, fr, F, x. auto.
  Qed.

  Lemma linearize_frame (x : mf) F a : linearize x F = OK a -> af_frame a = F.
  Proof. unfold linearize. destruct (lin_blocks x _); cbn; intros H; inversion H; reflexivity. Qed.

  (** Every function of the [build] output went through the whole pipeline. *)
  Lemma fun_ok lp ap sdp nm fn f :
    compile_asm T lim lp = OK ap -> @build (opc T) lp = OK (sdp, nm) -> PositiveMap.find fn sdp = Some f ->
    exists a pe c fr F x,
      stage_pe T f = OK pe /\ stage_cc T f = OK c /\ stage_fr T lim f = OK (fr, F) /\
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

  Lemma build_of_asm p ap : compile_asm T lim p = OK ap -> exists sdp nm, @build (opc T) p = OK (sdp, nm).
  Proof. unfold compile_asm. intros H. apply res_bind_ok in H as ([sdp nm] & Hb & _). eauto. Qed.

  (** *** Frame objects survive the pipeline *)

  Lemma isel_objs f f' : isel T f = OK f' -> sf_objs f' = sf_objs f.
  Proof.
    unfold isel. cbv zeta. intros H.
    repeat match type of H with context [if ?b then _ else _] => destruct b end; try discriminate.
    apply res_bind_ok in H as (bs & _ & H). injection H as <-. reflexivity.
  Qed.

  Lemma dce_objs (m : mfun (opc T) vreg) : mf_objs (dce m) = mf_objs m.
  Proof.
    unfold dce. generalize (S (DCE.ninstrs m)). intros n. revert m.
    induction n as [|n IH]; intros m; cbn [DCE.dce_iter]; [reflexivity|]. now rewrite IH.
  Qed.

  Lemma regalloc_objs (m : mfun (opc T) vreg) a :
    regalloc_with (hg_spill T) (hg_color T) m = OK a -> mf_objs a = mf_objs m.
  Proof.
    unfold regalloc_with. intros H.
    apply res_bind_ok in H as (f1 & Hsp & H). apply res_bind_ok in H as (s & _ & H). injection H as <-.
    destruct (hg_spill_spec T _ _ Hsp) as (S & ->). reflexivity.
  Qed.

  Lemma phi_elim_objs (a pe : mf) : phi_elim T a = OK pe -> mf_objs pe = mf_objs a.
  Proof.
    unfold phi_elim. destruct (phi_elim_ok T a); [|discriminate]. intros [= <-].
    unfold phi_elim_core. now destruct (fold_left _ _ _).
  Qed.

  Lemma callconv_objs (pe c : mf) : callconv T pe = OK c -> mf_objs c = mf_objs pe.
  Proof.
    unfold callconv. intros H. apply res_bind_ok in H as (pm & _ & H).
    apply res_bind_ok in H as ([bs site] & _ & H). now injection H as <-.
  Qed.

  Lemma stage_cc_objs f c : stage_cc T f = OK c -> mf_objs c = sf_objs f.
  Proof.
    unfold stage_cc. intros H. apply res_bind_ok in H as (pe & Hpe & Hc).
    destruct (stage_pe_inv f pe Hpe) as (f1 & m & a & Hi & Hs & _ & Hra & Hp).
    rewrite (callconv_objs _ _ Hc), (phi_elim_objs _ _ Hp), (regalloc_objs _ _ Hra).
    rewrite dce_objs. transitivity (sf_objs f1); [exact (proj1 (Scheduleproof.schedule_blocks _ _ _ Hs))|].
    exact (isel_objs _ _ Hi).
  Qed.

  Lemma frame_objs (c fr : mf) F : frame T lim c = OK (fr, F) -> (0 <= objs_size (mf_objs c) <= F)%Z.
  Proof.
    unfold frame. destruct (2032 <? frame_size T c)%Z; [discriminate|].
    destruct (objs_ok T c) eqn:Ho; cbn [negb]; [|discriminate]. intros H.
    do 7 (apply res_bind_ok in H as (? & _ & H)). inversion H; subst F; clear H.
    unfold frame_size, frame_need.
    assert (Hpos : Forall (fun o => 0 <= fo_size o)%Z (mf_objs c)).
    { apply Forall_forall. intros o Hin. unfold objs_ok in Ho. rewrite forallb_forall in Ho.
      specialize (Ho o Hin). apply andb_true_iff in Ho as [Ho _]. apply Z.ltb_lt in Ho. lia. }
    assert (0 <= objs_size (mf_objs c))%Z.
    { unfold objs_size. apply (Forall_last (fun z => 0 <= z)%Z); [|lia]. exact (fo_offs_ge _ Hpos 0). }
    pose proof (align_up_ge (objs_size (mf_objs c) + 8 * Z.of_nat (mf_nslots c + List.length (saved_regs T c))) 16).
    lia.
  Qed.

  Lemma compile_asm_frame lp ap g a : compile_asm T lim lp = OK ap -> In (g, a) (ap_funs ap) ->
    (0 <= af_frame a)%Z.
  Proof.
    unfold compile_asm. intros H Hin.
    apply res_bind_ok in H as ([sdp nm] & _ & H). apply res_bind_ok in H as (fs & Hfs & H).
    inversion H; subst ap; clear H. cbn [ap_funs] in Hin.
    apply res_map_ok in Hfs. destruct (Forall2_in_r _ _ _ _ Hfs Hin) as ([k f] & _ & Hf).
    apply res_bind_ok in Hf as (a' & Ha & E). inversion E; subst a'; clear E.
    destruct (compile_fun_stages f a Ha) as (pe & c & fr & F & x & _ & _ & Hfr & _ & Hl).
    rewrite (linearize_frame _ _ _ Hl).
    unfold stage_fr in Hfr. apply res_bind_ok in Hfr as (c' & _ & Hfr).
    pose proof (frame_objs _ _ _ Hfr). lia.
  Qed.

  (** Every SDag function's objects fit in its frame, when [fsz] gives the assembly's frames. *)
  Lemma asm_objs e p ap sdp nm fn f :
    compile_asm T lim p = OK ap -> @build (opc T) p = OK (sdp, nm) ->
    (forall g a, In (g, a) (ap_funs ap) -> fsz e g = af_frame a) ->
    PositiveMap.find fn sdp = Some f -> (0 <= objs_size (sf_objs f) <= fsz e fn)%Z.
  Proof.
    intros Ha Hb Hfsz Hf.
    destruct (fun_ok _ _ _ _ _ _ Ha Hb Hf) as (a & pe & c & fr & F & x & _ & Hcc & Hfr & _ & Hl & Hfind).
    apply find_some in Hfind as [Hin _].
    rewrite (Hfsz _ _ Hin), (linearize_frame _ _ _ Hl).
    unfold stage_fr in Hfr. rewrite Hcc in Hfr. cbn [res_bind] in Hfr.
    pose proof (frame_objs _ _ _ Hfr) as E. rewrite (stage_cc_objs _ _ Hcc) in E. exact E.
  Qed.
End Pipeline.

Lemma supported_of_build {opc} p x : @build opc p = OK x -> Supported.supported p = true.
Proof. unfold build. destruct (Supported.supported p); [reflexivity|discriminate]. Qed.

Section CCOk.
  Context (T : TargetData) (TP : TargetProofs T).
  Abbreviation A := (alloc_regs T).
  Abbreviation mf := (mfun (opc T) (preg T)).
  Abbreviation mb := (mblock (opc T) (preg T)).
  Abbreviation mi := (minstr (opc T) (preg T)).

  Lemma alloc_ok r : In r A -> is_callee_saved T r = true /\ r <> tmp0 T /\ ~ In r (arg_regs T) /\ r <> zero T.
  Proof.
    intros H. pose proof (tp_alloc_special T TP r H) as Hs. unfold special_regs in Hs.
    split; [|split; [|split]].
    - unfold is_callee_saved. apply orb_true_iff. right. apply existsb_exists.
      exists r. split; [exact (tp_alloc_saved T TP r H) | now apply (preg_eqb_spec T)].
    - intros ->. apply Hs. cbn. tauto.
    - exact (tp_alloc_args T TP r H).
    - intros ->. apply Hs. cbn. tauto.
  Qed.

  (** ** The discipline of [cc_fun_ok], block by block *)

  Definition regs_in (i : mi) : Prop :=
    (forall r, In r (instr_uses i) -> In r A) /\ (forall r, In r (instr_defs i) -> In r A).

  Lemma iok_in v i : regs_in i -> iok T A v i.
  Proof.
    intros [Hu Hd]. unfold iok, rok, dok.
    destruct i; cbn in Hu, Hd; repeat split; auto;
      try (apply Forall_forall; intros; auto); try (left; auto).
  Qed.

  Lemma bok_in l : (forall i, In i l -> regs_in i) -> forall v, bok T A v l.
  Proof.
    induction l as [|i l IH]; intros H v; cbn; [exact I|].
    split; [apply iok_in, H; now left | apply IH; intros; apply H; now right].
  Qed.

  Lemma bok_app l1 l2 : forall v, bok T A v l1 -> (forall w, bok T A w l2) -> bok T A v (l1 ++ l2).
  Proof. induction l1 as [|i l1 IH]; cbn; intros v; [auto|]. intros [H1 H2] H. split; auto. Qed.

  Lemma reads_ok_ext (P : bool -> Prop) l : forall rs rs',
    (forall r, rs r = rs' r) -> reads_ok (preg_eqb T) P l rs -> reads_ok (preg_eqb T) P l rs'.
  Proof.
    induction l as [|[d s] l IH]; cbn; intros rs rs' He; [auto|]. intros [Hp Hr].
    rewrite <- He. split; [exact Hp|]. eapply IH; [|exact Hr].
    intros r. unfold updv. now rewrite !He.
  Qed.

  (** [tmp0] holds [v] (valid or not), every other register is valid. *)
  Definition vtmp (v : bool) : preg T -> bool := fun r => if preg_eqb T r (tmp0 T) then v else true.

  Lemma copies_bok l : forall v,
    (forall d s, In (d, s) l -> (In d A \/ d = tmp0 T) /\ (In s A \/ s = tmp0 T)) ->
    reads_ok (preg_eqb T) (fun b => b = true) l (vtmp v) ->
    bok T A v (map (fun '(d, s) => MCopy d s) l).
  Proof.
    induction l as [|[d s] l IH]; intros v Hl Hr; cbn; [exact I|].
    destruct Hr as [Hs Hr]. destruct (Hl d s (or_introl eq_refl)) as [Hd Hs2].
    split.
    - unfold rok, dok. split; [|exact Hd].
      destruct Hs2 as [Hs2| ->]; [now left|right]. split; [|reflexivity].
      unfold vtmp in Hs. now rewrite (proj2 (preg_eqb_spec T _ _) eq_refl) in Hs.
    - apply IH; [intros; apply Hl; now right|].
      eapply reads_ok_ext; [|exact Hr]. intros r. unfold updv. rewrite Hs. unfold vtmp, nflag.
      destruct (preg_eqb T r d) eqn:E1.
      + apply (preg_eqb_spec T) in E1; subst r. now destruct (preg_eqb T d (tmp0 T)).
      + destruct (preg_eqb T r (tmp0 T)) eqn:E2; [|reflexivity]. apply (preg_eqb_spec T) in E2; subst r.
        destruct (preg_eqb T d (tmp0 T)) eqn:E3; [|reflexivity]. apply (preg_eqb_spec T) in E3; subst d.
        now rewrite (proj2 (preg_eqb_spec T _ _) eq_refl) in E1.
  Qed.

  Lemma phi_pairs_cons p d args phis :
    phi_pairs T p ((d, args) :: phis) =
    match sel T p args with Some (_, s) => [(d, s)] | None => [] end ++ phi_pairs T p phis.
  Proof. reflexivity. Qed.

  Lemma phi_pairs_incl p phis x : In x (map fst (phi_pairs T p phis)) -> In x (map fst phis).
  Proof.
    intros H. apply in_map_iff in H as ([d s] & <- & H). apply phi_pairs_in in H as (args & q & H & _).
    apply in_map_iff. exists (d, args). auto.
  Qed.

  Lemma phi_pairs_nodup p phis : NoDup (map fst phis) -> NoDup (map fst (phi_pairs T p phis)).
  Proof.
    induction phis as [|[d args] phis IH]; intros H; [constructor|]. inversion H; subst.
    rewrite phi_pairs_cons. destruct (sel T p args) as [[q s]|]; cbn; [|auto].
    constructor; [|auto]. intros Hin. apply phi_pairs_incl in Hin. contradiction.
  Qed.

  (** The copies phi elimination puts on an edge. *)
  Lemma edge_moves_bok (sb : mb) p v :
    NoDup (map fst (mb_phis sb)) -> ~ In (tmp0 T) (map fst (mb_phis sb)) ->
    (forall d args q s, In (d, args) (mb_phis sb) -> In (q, s) args -> s <> tmp0 T) ->
    (forall d args q s, In (d, args) (mb_phis sb) -> In (q, s) args -> In d A /\ In s A) ->
    bok T A v (edge_moves T sb p).
  Proof.
    intros Hnd Ht Hst HA. rewrite edge_moves_eq. unfold copies.
    set (ms := phi_pairs T p (mb_phis sb)).
    assert (Hnd' : NoDup (map fst ms)) by now apply phi_pairs_nodup.
    assert (Ht' : ~ In (tmp0 T) (map fst ms)) by (intros H; now apply phi_pairs_incl in H).
    assert (Hf : forall x, In x (map fst ms) -> In x A).
    { intros x Hx. apply in_map_iff in Hx as ([d' s'] & Heq & Hx). cbn in Heq; subst d'.
      apply phi_pairs_in in Hx as (args & q & H1 & H2). exact (proj1 (HA _ _ _ _ H1 H2)). }
    assert (Hsn : forall x, In x (map snd ms) -> In x A /\ x <> tmp0 T).
    { intros x Hx. apply in_map_iff in Hx as ([d' s'] & Heq & Hx). cbn in Heq; subst s'.
      apply phi_pairs_in in Hx as (args & q & H1 & H2).
      exact (conj (proj2 (HA _ _ _ _ H1 H2)) (Hst _ _ _ _ H1 H2)). }
    apply copies_bok.
    - intros d s Hin. destruct (parmove_regs (preg_eqb T) (preg_eqb_spec T) (tmp0 T) ms Hnd' Ht' d s Hin)
        as [[Hd|Hd] [Hs|Hs]]; split; auto; left; first [now apply Hf | now apply Hsn].
    - apply (parmove_reads_ok _ (preg_eqb_spec T)); auto. intros x Hx. destruct (Hsn x Hx) as [_ Hne]. unfold vtmp.
      destruct (preg_eqb T x (tmp0 T)) eqn:E; [|reflexivity].
      apply (preg_eqb_spec T) in E. contradiction.
  Qed.

  (** ** Phi elimination preserves the discipline *)

  Section PE.
    Context (f : mf).
    Abbreviation fb := (mf_blocks f).
    Abbreviation mx := (max_bid f).

    Hypothesis HF1 : forall c b, PositiveMap.find c fb = Some b ->
      (forall i, In i (mb_body b) -> regs_in i) /\ (forall r, In r (term_uses (mb_term b)) -> In r A) /\
      ~ In (mf_entry f) (mterm_succs (mb_term b)).
    Hypothesis HF2 : phi_elim_pre T f.
    Hypothesis HF3 : forall c b d args q s, PositiveMap.find c fb = Some b ->
      In (d, args) (mb_phis b) -> In (q, s) args -> In d A /\ In s A.
    Hypothesis HF4 : (mf_entry f <= mx)%positive.

    Definition Q (b : mb) : Prop :=
      mb_phis b = [] /\ (forall v, bok T A v (mb_body b)) /\
      (forall r, In r (term_uses (mb_term b)) -> In r A) /\ ~ In (mf_entry f) (mterm_succs (mb_term b)).
    Definition Inv (st : PositiveMap.tree mb * bid) : Prop :=
      (forall k b, PositiveMap.find k (fst st) = Some b -> Q b) /\ (mx < snd st)%positive.

    Lemma seq_ok s sb p v : PositiveMap.find s fb = Some sb -> bok T A v (edge_moves T sb p).
    Proof.
      intros Hs. destruct (proj2 HF2 _ _ Hs) as (H1 & H2 & H3 & _).
      apply edge_moves_bok; auto. intros; eapply HF3; eauto.
    Qed.

    Lemma lower_ok bl nx p s j bl' nx' s' : Inv (bl, nx) -> lower_edge T f bl nx p s j = (bl', nx', s') ->
      Inv (bl', nx') /\ (s' = s \/ (mx < s')%positive).
    Proof.
      intros [HQ Hn] E. cbn in HQ, Hn. unfold lower_edge in E.
      destruct (PositiveMap.find s fb) as [sb|] eqn:Hsb; [|inversion E; subst; split; [split|]; auto].
      destruct (mb_phis sb) as [|ph phs] eqn:Hph; [inversion E; subst; split; [split|]; auto|].
      destruct j.
      - destruct (PositiveMap.find p bl) as [pb|] eqn:Hp; inversion E; subst; clear E;
          (split; [split|left; reflexivity]); cbn; auto.
        intros k b Hk. destruct (Pos.eq_dec k p) as [->|Hne].
        + rewrite PositiveMap.gss in Hk. inversion Hk; subst b. destruct (HQ _ _ Hp) as (_ & Hb & Ht & Hs').
          repeat split; cbn; auto. intros v. apply bok_app; auto. intros w. eapply seq_ok; eauto.
        + rewrite PositiveMap.gso in Hk by auto. eauto.
      - injection E as <- <- <-. split; [split|right; exact Hn]; cbn; [|lia].
        intros k b Hk. destruct (Pos.eq_dec k nx) as [->|Hne].
        + rewrite PositiveMap.gss in Hk. inversion Hk; subst b. repeat split; cbn.
          * intros v. eapply seq_ok; eauto.
          * intros r [].
          * intros [Heq|[]]. rewrite Heq in Hsb. rewrite (proj1 HF2 _ Hsb) in Hph. discriminate.
        + rewrite PositiveMap.gso in Hk by auto. eauto.
    Qed.

    Lemma stp_ok l : forall st, Inv st -> (forall p pb, In (p, pb) l -> PositiveMap.find p fb = Some pb) ->
      Inv (fold_left (stp T f) l st).
    Proof.
      induction l as [|[p pb] l IH]; intros [bl nx] H Hl; cbn [fold_left]; auto.
      apply IH; [|intros; apply Hl; now right].
      pose proof (Hl p pb (or_introl eq_refl)) as Hpb. destruct (HF1 _ _ Hpb) as (_ & Htu & Hsu).
      cbn [stp]. destruct (mb_term pb) as [r|s|o ss bt bf| |] eqn:Ht; try exact H.
      - destruct (lower_edge T f bl nx p s true) as [[bl2 nx2] s2] eqn:E.
        exact (proj1 (lower_ok _ _ _ _ _ _ _ _ H E)).
      - destruct (lower_edge T f bl nx p bt false) as [[bl2 nx2] bt'] eqn:E1.
        destruct (lower_ok _ _ _ _ _ _ _ _ H E1) as [H2 Hbt].
        destruct (lower_edge T f bl2 nx2 p bf false) as [[bl3 nx3] bf'] eqn:E2.
        destruct (lower_ok _ _ _ _ _ _ _ _ H2 E2) as [[H3 Hn3] Hbf]. cbn in H3, Hn3.
        destruct (PositiveMap.find p bl3) as [b|] eqn:Hb; [|split; auto].
        split; cbn; [|exact Hn3]. intros k b' Hk. destruct (Pos.eq_dec k p) as [->|Hne].
        + rewrite PositiveMap.gss in Hk. inversion Hk; subst b'. destruct (H3 _ _ Hb) as (_ & Hbb & _ & _).
          repeat split; cbn; auto.
          intros [Heq|[Heq|[]]].
          * destruct Hbt as [->|Hlt]; [apply Hsu; cbn; auto | lia].
          * destruct Hbf as [->|Hlt]; [apply Hsu; cbn; auto | lia].
        + rewrite PositiveMap.gso in Hk by auto. eauto.
    Qed.

    Lemma pec_params : mf_params (phi_elim_core T f) = mf_params f.
    Proof. unfold phi_elim_core. now destruct (fold_left _ _ _). Qed.
    Lemma pec_entry : mf_entry (phi_elim_core T f) = mf_entry f.
    Proof. unfold phi_elim_core. now destruct (fold_left _ _ _). Qed.

    Theorem phi_elim_cc_ok :
      NoDup (mf_params f) -> (forall r, In r (mf_params f) -> In r A) ->
      cc_fun_ok T A (phi_elim_core T f).
    Proof.
      intros Hnd Hpa. constructor.
      - exact alloc_ok.
      - now rewrite pec_params.
      - rewrite pec_params. exact Hpa.
      - intros b blk Hb. rewrite phi_elim_blocks_eq in Hb.
        assert (HI : Inv (PositiveMap.map (clear T) fb, Pos.succ mx)).
        { split; cbn; [|lia]. intros k b' Hk. rewrite find_map in Hk.
          destruct (PositiveMap.find k fb) as [b0|] eqn:Hk0; cbn in Hk; [|discriminate].
          inversion Hk; subst b'. destruct (HF1 _ _ Hk0) as (H1 & H2 & H3).
          repeat split; cbn; auto. apply bok_in, H1. }
        destruct (stp_ok (fun_blocks f) _ HI) as [HQ _].
        { intros p pb Hin. now apply PositiveMap.elements_complete. }
        destruct (HQ _ _ Hb) as (Hp & Hbok & Htu & Hsu).
        rewrite pec_entry. split; [exact Hp|split; [apply Hbok|split; [|exact Hsu]]].
        destruct (mb_term blk); cbn in Htu |- *; auto.
        + unfold rok. left. auto.
        + apply Forall_forall. intros x Hx. unfold rok. left. auto.
    Qed.
  End PE.

  (** ** Colouring establishes the discipline *)

  Section Col.
    Context (f1 : mfun (opc T) vreg) (s : vreg -> preg T) (W : wf_mssa T f1) (VC : valid_coloring T f1 s).
    Let P := check_mssa_sound f1 W.

    Lemma def_in v : defined T f1 v -> In (s v) A.
    Proof. destruct VC as (L & _ & C1 & _). apply C1. Qed.

    Lemma site_def u st : site_of f1 u = Some st -> defined T f1 u.
    Proof.
      intros H. pose proof (HackGoosproof.site_inv f1 (ssa_unique _ P) u st H) as Hs.
      destruct st; cbn in Hs.
      - now left.
      - destruct Hs as (blk & B & Hin). right; right. exists b. unfold phidefs. rewrite B.
        now apply set_of_In.
      - right; left. exists b, i. exact Hs.
    Qed.

    Lemma uses_map (i : minstr (opc T) vreg) : instr_uses (map_instr s i) = map s (instr_uses i).
    Proof. now destruct i. Qed.
    Lemma defs_map (i : minstr (opc T) vreg) : instr_defs (map_instr s i) = map s (instr_defs i).
    Proof. now destruct i. Qed.
    Lemma tuses_map (t : mterm (opc T) vreg) : term_uses (map_term s t) = map s (term_uses t).
    Proof. now destruct t. Qed.
    Lemma succs_map (t : mterm (opc T) vreg) : mterm_succs (map_term s t) = mterm_succs t.
    Proof. now destruct t. Qed.

    Abbreviation f := (map_fun s f1).

    Lemma col_HF1 c b : PositiveMap.find c (mf_blocks f) = Some b ->
      (forall i, In i (mb_body b) -> regs_in i) /\ (forall r, In r (term_uses (mb_term b)) -> In r A) /\
      ~ In (mf_entry f) (mterm_succs (mb_term b)).
    Proof.
      change (mf_blocks f) with (PositiveMap.map (map_block s) (mf_blocks f1)). rewrite find_map.
      destruct (PositiveMap.find c (mf_blocks f1)) as [b1|] eqn:Hb1; cbn; [|discriminate].
      intros [= <-]. cbn [map_block mb_body mb_term]. split; [|split].
      - intros i Hi. apply in_map_iff in Hi as (i1 & <- & Hi). apply In_nth_error in Hi as (k & Hk).
        split.
        + intros r Hr. rewrite uses_map in Hr. apply in_map_iff in Hr as (u & <- & Hu).
          destruct (ssa_instr_dom _ P _ _ _ _ _ Hb1 Hk Hu) as (st & Hst & _).
          exact (def_in _ (site_def _ _ Hst)).
        + intros r Hr. rewrite defs_map in Hr. apply in_map_iff in Hr as (v & <- & Hv).
          apply def_in. right; left. exists c, k, b1, i1. auto.
      - intros r Hr. rewrite tuses_map in Hr. apply in_map_iff in Hr as (u & <- & Hu).
        destruct (ssa_term_dom _ P _ _ _ Hb1 Hu) as (st & Hst & _).
        exact (def_in _ (site_def _ _ Hst)).
      - rewrite succs_map. cbn [mf_entry map_fun]. intros Hin.
        apply (ssa_entry_preds _ P c). exists b1. auto.
    Qed.

    Lemma col_HF3 c b d args q r : PositiveMap.find c (mf_blocks f) = Some b ->
      In (d, args) (mb_phis b) -> In (q, r) args -> In d A /\ In r A.
    Proof.
      change (mf_blocks f) with (PositiveMap.map (map_block s) (mf_blocks f1)). rewrite find_map.
      destruct (PositiveMap.find c (mf_blocks f1)) as [b1|] eqn:Hb1; cbn; [|discriminate].
      intros [= <-] Hin Hq. cbn [map_block mb_phis] in Hin.
      apply in_map_iff in Hin as ([d1 args1] & Heq & Hin). inversion Heq; subst d args; clear Heq.
      apply in_map_iff in Hq as ([q1 r1] & Heq & Hq). inversion Heq; subst q r; clear Heq.
      split.
      - apply def_in. right; right. exists c. unfold phidefs, block_of. rewrite Hb1.
        apply set_of_In, in_map_iff. exists (d1, args1). auto.
      - destruct (ssa_phi_dom _ P _ _ _ _ _ _ Hb1 Hin Hq) as (st & _ & Hst & _).
        exact (def_in _ (site_def _ _ Hst)).
    Qed.

    Lemma col_HF4 : (mf_entry f <= max_bid f)%positive.
    Proof.
      cbn [mf_entry map_fun]. pose proof (ssa_entry _ P) as He. unfold block_ids in He.
      apply in_map_iff in He as ([k blk] & Hk & He). cbn in Hk; subst k.
      apply PositiveMap.elements_complete in He.
      apply (key_le_max T f _ (map_block s blk)).
      change (mf_blocks f) with (PositiveMap.map (map_block s) (mf_blocks f1)). rewrite find_map, He. reflexivity.
    Qed.

    Lemma col_params_nodup : NoDup (mf_params f).
    Proof.
      cbn [mf_params map_fun]. pose proof (ssa_unique _ P) as H. unfold def_sites in H.
      rewrite map_app, map_map in H. cbn in H. rewrite map_id in H. apply NoDup_app_remove_r in H.
      apply NoDup_map_inj; auto. intros x y Hx Hy E.
      destruct VC as (L & _ & _ & _ & _ & C4). apply C4; auto; apply PositiveSet.union_spec; left;
        now apply set_of_In.
    Qed.

    Lemma col_params_A r : In r (mf_params f) -> In r A.
    Proof. cbn. intros H. apply in_map_iff in H as (v & <- & H). apply def_in. now left. Qed.

    Theorem cc_fun_ok_color pe : phi_elim T (apply_coloring s f1) = OK pe -> cc_fun_ok T A pe.
    Proof.
      unfold phi_elim, apply_coloring. destruct (phi_elim_ok T f) eqn:Hok; [|discriminate].
      intros [= <-]. apply phi_elim_cc_ok.
      - exact col_HF1.
      - now apply phi_elim_ok_sound.
      - exact col_HF3.
      - exact col_HF4.
      - exact col_params_nodup.
      - exact col_params_A.
    Qed.
  End Col.

  (** The pipeline of [compile_fun] up to phi elimination. *)
  Theorem cc_fun_ok_stage f pe : stage_pe T f = OK pe -> cc_fun_ok T (alloc_regs T) pe.
  Proof.
    intros H. destruct (stage_pe_inv T f pe H) as (f1 & m & a & _ & _ & Hw & Hra & Hpe).
    unfold regalloc_with in Hra. apply res_bind_ok in Hra as (f2 & Hsp & Hra).
    apply res_bind_ok in Hra as (s & Hcol & Hra). injection Hra as <-.
    assert (W0 : wf_mssa T (DCE.dce m)) by (apply DCEproof.dce_wf; exact Hw).
    pose proof (SpillWF.hg_spill_wf T _ _ W0 Hsp) as W.
    exact (cc_fun_ok_color _ s W (HackGoosproof.hg_color_sound T _ s W Hcol) pe Hpe).
  Qed.
End CCOk.

(** ** Slots below [mf_nslots] *)

Definition sl_ok {opc R} (n : nat) (i : minstr opc R) : Prop :=
  match i with MSlotLoad _ k | MSlotStore _ k => (k < n)%nat | _ => True end.
Definition slots_ok {opc R} (f : mfun opc R) : Prop :=
  forall b blk, PositiveMap.find b (mf_blocks f) = Some blk -> Forall (sl_ok (mf_nslots f)) (mb_body blk).

Lemma Forall_mapi {A B} (P : B -> Prop) (g : nat -> A -> B) l :
  (forall k x, In x l -> P (g k x)) -> forall k0, Forall P (mapi g k0 l).
Proof.
  induction l as [|x l IH]; intros H k0; cbn; constructor; [apply H; now left|].
  apply IH. intros; apply H; now right.
Qed.

Lemma Forall_concat' {A} (P : A -> Prop) (ls : list (list A)) : Forall (Forall P) ls -> Forall P (List.concat ls).
Proof. induction 1; cbn; [constructor|]. apply Forall_app; auto. Qed.

Lemma index_of_lt v l : In v l -> (index_of v l < List.length l)%nat.
Proof.
  induction l as [|x l IH]; cbn; [tauto|]. intros H.
  destruct (Pos.eqb x v) eqn:E; [lia|]. destruct H as [->|H]; [now rewrite Pos.eqb_refl in E|].
  specialize (IH H); lia.
Qed.

Section SpillSlots.
  Context {opc : Type} (S : PositiveSet.t) (f : mfun opc vreg).
  Abbreviation n := (sbase f + PositiveSet.cardinal S)%nat.
  Abbreviation mi := (minstr opc vreg).
  Abbreviation slk := (@sl_ok opc vreg n).
  Definition PK (rk : vreg * nat) : Prop := (snd rk < n)%nat.

  Lemma slot_lt v : spilled S v = true -> (slot S f v < n)%nat.
  Proof.
    unfold spilled, slot. intros H. apply PositiveSet.mem_spec, PositiveSet.elements_spec1 in H.
    apply InA_alt in H as (y & <- & H). apply index_of_lt in H.
    rewrite PositiveSet.cardinal_spec. lia.
  Qed.

  Lemma ld_ok rks : Forall PK rks -> Forall (slk) (map (@ld opc) rks).
  Proof. intros H. apply Forall_map. eapply Forall_impl; [|exact H]. intros [x k]; auto. Qed.
  Lemma st_ok rks : Forall PK rks -> Forall (slk) (map (@st opc) rks).
  Proof. intros H. apply Forall_map. eapply Forall_impl; [|exact H]. intros [x k]; auto. Qed.

  Lemma pk_filter (g : vreg -> vreg) l : Forall PK (map (fun v => (g v, slot S f v)) (filter (spilled S) l)).
  Proof.
    apply Forall_map, Forall_forall. intros v Hv. apply filter_In in Hv as [_ Hv]. apply slot_lt, Hv.
  Qed.

  Lemma stores_ok ds : Forall (slk) (stores S f ds).
  Proof. apply st_ok, (pk_filter (fun d => d)). Qed.

  Lemma reloads_ok b site us : Forall (slk) (reloads S f b site us).
  Proof.
    apply ld_ok. unfold rl. apply Forall_concat', Forall_mapi. intros j u _.
    destruct (spilled S u) eqn:E; constructor; auto. apply slot_lt, E.
  Qed.

  Lemma orig_ok b blk i : PositiveMap.find b (mf_blocks f) = Some blk -> In i (mb_body blk) ->
    @sl_ok opc vreg (sbase f) i.
  Proof.
    intros Hb Hi.
    assert (H : forall k, In k (instr_slots i) -> (k < sbase f)%nat).
    { intros k Hk. unfold sbase. apply fold_nmax_in, in_map_iff. exists k. split; [reflexivity|].
      apply in_flat_map. exists (b, blk). split; [apply PositiveMap.elements_correct, Hb|].
      apply in_flat_map. exists i. auto. }
    destruct i; cbn in *; auto.
  Qed.

  Lemma spill_instr_ok b blk site i : PositiveMap.find b (mf_blocks f) = Some blk -> In i (mb_body blk) ->
    Forall (slk) (spill_instr S f b site i).
  Proof.
    intros Hb Hi. unfold spill_instr. apply Forall_app. split; [apply reloads_ok|].
    constructor; [|apply stores_ok]. pose proof (orig_ok _ _ _ Hb Hi) as H.
    destruct i; cbn in *; auto; lia.
  Qed.

  Lemma edge_loads_ok p s : Forall (slk) (edge_loads S f p s).
  Proof.
    unfold edge_loads. destruct (is_entry f s); [constructor|].
    destruct (PositiveMap.find s (mf_blocks f)) as [blk|]; [|constructor].
    apply ld_ok, Forall_concat', Forall_mapi. intros i [d args] _.
    apply Forall_concat', Forall_mapi. intros j [q v] _.
    destruct (Pos.eqb q p && spilled S v) eqn:E; constructor; auto.
    apply andb_true_iff in E as [_ E]. apply slot_lt, E.
  Qed.

  Lemma entry_prefix_ok : Forall (slk) (entry_prefix S f).
  Proof.
    unfold entry_prefix. apply Forall_app. split; [|apply stores_ok].
    assert (Hj : Forall (fun v => spilled S v = true) (junk_set S f)).
    { apply Forall_forall. intros v Hv. unfold junk_set in Hv. now apply filter_In in Hv as [_ Hv]. }
    destruct (junk_set S f) as [|v J]; [constructor|].
    constructor; [exact I|]. apply st_ok, Forall_map. eapply Forall_impl; [|exact Hj].
    intros x Hx. unfold PK; cbn. apply slot_lt, Hx.
  Qed.

  Theorem spill_set_slots : slots_ok (spill_set S f).
  Proof.
    intros b blk Hb. cbn [spill_set mf_blocks mf_nslots] in *. rewrite PositiveMap.gmapi in Hb.
    destruct (PositiveMap.find b (mf_blocks f)) as [blk0|] eqn:Hb0; cbn in Hb; [|discriminate].
    injection Hb as <-. unfold spill_block. cbn [mb_body].
    apply Forall_app; split; [destruct (is_entry f b); [apply entry_prefix_ok|constructor]|].
    apply Forall_app; split; [apply stores_ok|].
    apply Forall_app; split.
    { apply Forall_concat', Forall_mapi. intros k i Hi. eapply spill_instr_ok; eauto. }
    apply Forall_app; split; [|apply reloads_ok].
    apply Forall_concat', Forall_map, Forall_forall. intros s _. apply edge_loads_ok.
  Qed.
End SpillSlots.

Lemma map_fun_slots {opc R R'} (s : R -> R') (f : mfun opc R) : slots_ok f -> slots_ok (map_fun s f).
Proof.
  intros H b blk Hb. cbn in Hb |- *. rewrite find_map in Hb.
  destruct (PositiveMap.find b (mf_blocks f)) as [b0|] eqn:E; cbn in Hb; [|discriminate].
  injection Hb as <-. cbn. apply Forall_map. eapply Forall_impl; [|exact (H _ _ E)].
  intros i Hi. destruct i; exact Hi.
Qed.

Section PESlots.
  Context (T : TargetData) (f : mfun (opc T) (preg T)).
  Abbreviation n := (mf_nslots f).
  Definition Inv2 (bl : PositiveMap.tree (mblock (opc T) (preg T))) : Prop :=
    forall k b, PositiveMap.find k bl = Some b -> Forall (@sl_ok (opc T) (preg T) n) (mb_body b).

  Lemma moves_slots (sb : mblock (opc T) (preg T)) p : Forall (@sl_ok (opc T) (preg T) n) (edge_moves T sb p).
  Proof. unfold edge_moves. apply Forall_map, Forall_forall. intros [d s] _. exact I. Qed.

  Lemma Inv2_add bl k b : Inv2 bl -> Forall (@sl_ok (opc T) (preg T) n) (mb_body b) -> Inv2 (PositiveMap.add k b bl).
  Proof.
    intros H Hb k' b' E. destruct (Pos.eq_dec k' k) as [->|Hne].
    - rewrite PositiveMap.gss in E. now injection E as <-.
    - rewrite PositiveMap.gso in E by auto. eauto.
  Qed.

  Lemma lower_slots bl nx p s j : Inv2 bl -> Inv2 (fst (fst (lower_edge T f bl nx p s j))).
  Proof.
    intros H. unfold lower_edge.
    destruct (PositiveMap.find s (mf_blocks f)) as [sb|]; [|exact H].
    destruct (mb_phis sb); [exact H|]. destruct j.
    - destruct (PositiveMap.find p bl) as [pb|] eqn:Hp; [|exact H]. cbn.
      apply Inv2_add; auto. cbn. apply Forall_app. split; [exact (H _ _ Hp)|apply moves_slots].
    - cbn. apply Inv2_add; auto. apply moves_slots.
  Qed.

  Lemma stp_slots l : forall st, Inv2 (fst st) -> Inv2 (fst (fold_left (PhiElimproof.stp T f) l st)).
  Proof.
    induction l as [|[p pb] l IH]; intros [bl nx] H; cbn [fold_left]; auto.
    apply IH. cbn [PhiElimproof.stp]. destruct (mb_term pb) as [r|s|o ss bt bf| |]; try exact H.
    - destruct (lower_edge T f bl nx p s true) as [[bl2 nx2] s2] eqn:E.
      pose proof (lower_slots bl nx p s true H) as H2. rewrite E in H2. exact H2.
    - destruct (lower_edge T f bl nx p bt false) as [[bl2 nx2] bt'] eqn:E1.
      pose proof (lower_slots bl nx p bt false H) as H2. rewrite E1 in H2. cbn in H2.
      destruct (lower_edge T f bl2 nx2 p bf false) as [[bl3 nx3] bf'] eqn:E2.
      pose proof (lower_slots bl2 nx2 p bf false H2) as H3. rewrite E2 in H3. cbn in H3.
      destruct (PositiveMap.find p bl3) as [b|] eqn:Hb; [|exact H3].
      apply Inv2_add; auto. exact (H3 _ _ Hb).
  Qed.

  Theorem phi_elim_slots pe : slots_ok f -> phi_elim T f = OK pe -> slots_ok pe.
  Proof.
    intros Hs. unfold phi_elim. destruct (phi_elim_ok T f); [|discriminate]. intros [= <-].
    intros b blk Hb. rewrite PhiElimproof.phi_elim_blocks_eq in Hb.
    assert (Hn : mf_nslots (phi_elim_core T f) = n) by (unfold phi_elim_core; now destruct (fold_left _ _ _)).
    rewrite Hn. refine (stp_slots (fun_blocks f) _ _ _ _ Hb).
    intros k b' E. cbn in E. rewrite find_map in E.
    destruct (PositiveMap.find k (mf_blocks f)) as [b0|] eqn:E0; cbn in E; [|discriminate].
    injection E as <-. exact (Hs _ _ E0).
  Qed.
End PESlots.

Lemma stage_pe_slots T f pe : stage_pe T f = OK pe -> slots_ok pe.
Proof.
  intros H. destruct (stage_pe_inv T f pe H) as (f1 & m & a & _ & _ & _ & Hra & Hpe).
  unfold regalloc_with in Hra. apply res_bind_ok in Hra as (f2 & Hsp & Hra).
  apply res_bind_ok in Hra as (s & _ & Hra). injection Hra as <-.
  apply hg_spill_spec in Hsp as (S & ->).
  eapply phi_elim_slots; [|exact Hpe]. apply map_fun_slots, spill_set_slots.
Qed.

(** ** [callconv]'s output avoids the frame registers *)

Lemma fold_res_inv {X St} (g : res St -> X -> res St) (P : St -> Prop) l : forall acc y,
  (forall a x s, In x l -> g a x = OK s -> exists s0, a = OK s0 /\ (P s0 -> P s)) ->
  fold_left g l acc = OK y -> (forall s0, acc = OK s0 -> P s0) -> P y.
Proof.
  induction l as [|x l IH]; cbn; intros acc y Hg Hf Hacc; [eauto|].
  eapply IH; [intros; eapply Hg; eauto| exact Hf|].
  intros s0 E. destruct (Hg _ _ _ (or_introl eq_refl) E) as (s1 & E1 & H). eauto.
Qed.

Section CCFrame.
  Context (T : TargetData).
  Abbreviation MI := (minstr (opc T) (preg T)).
  Definition G (r : preg T) : Prop := ~ In r (Frameproof.XR T).
  Definition Pi (n : nat) (i : MI) : Prop :=
    Frameproof.regs_ok T (instr_defs i ++ instr_uses i) /\ Frameproof.slot_ok T n i.

  Context (TP : TargetProofs T).
  Abbreviation A := (alloc_regs T).

  Lemma G_special r : ~ In r (special_regs T) -> G r.
  Proof. intros H Hin. apply H. unfold Frameproof.XR in Hin. unfold special_regs. cbn in *. tauto. Qed.
  Lemma cc_G_alloc r : In r A -> G r.
  Proof. intros H. apply G_special, (tp_alloc_special T TP), H. Qed.
  Lemma cc_G_args r : In r (arg_regs T) -> G r.
  Proof. intros H. apply G_special, (tp_args_special T TP), H. Qed.
  Lemma cc_G_ret : G (ret_reg T).
  Proof. apply G_special, (tp_ret_special T TP). Qed.
  Lemma cc_G_tmp0 : G (tmp0 T).
  Proof.
    pose proof (tp_special_nodup T TP) as N. unfold special_regs in N. unfold G, Frameproof.XR.
    repeat match goal with H : NoDup (_ :: _) |- _ => inversion H; subst; clear H end.
    cbn in *. intuition congruence.
  Qed.
  Local Hint Resolve cc_G_alloc cc_G_args cc_G_ret cc_G_tmp0 : core.

  Lemma bok_regs v l : CallConvproof.bok T A v l ->
    forall i, In i l -> forall r, In r (instr_defs i ++ instr_uses i) -> G r.
  Proof.
    revert v; induction l as [|i l IH]; intros v Hb j Hj r Hr; [destruct Hj|]. destruct Hb as [Hi Hl].
    destruct Hj as [<-|Hj]; [|eauto].
    assert (Rk : forall v x, CallConvproof.rok T A v x -> G x).
    { intros w x [Hx|[_ ->]]; auto. }
    assert (Dk : forall x, CallConvproof.dok T A x -> G x).
    { intros x [Hx| ->]; auto. }
    destruct i; cbn in Hi, Hr; try contradiction;
      repeat match goal with H : _ /\ _ |- _ => destruct H end;
      repeat (destruct Hr as [<-|Hr]; [solve [eauto]|]); try contradiction;
      rewrite Forall_forall in *; eauto.
  Qed.

  Lemma tok_regs v t : CallConvproof.tok T A v t -> forall r, In r (term_uses t) -> G r.
  Proof.
    assert (Rk : forall v x, CallConvproof.rok T A v x -> G x) by (intros w x [Hx|[_ ->]]; auto).
    destruct t as [x|b|o ss bt bf| |]; cbn; intros H r Hr; try contradiction.
    - destruct Hr as [<-|[]]; eauto.
    - rewrite Forall_forall in H. eauto.
  Qed.

  Lemma pm_loop_regs (Pr : preg T -> Prop) fuel : Pr (tmp0 T) -> forall ms out,
    (forall d s, In (d, s) ms -> Pr d /\ Pr s) -> (forall d s, In (d, s) out -> Pr d /\ Pr s) ->
    forall d s, In (d, s) (pm_loop (preg_eqb T) fuel (tmp0 T) ms out) -> Pr d /\ Pr s.
  Proof.
    intros Ht. induction fuel as [|fuel IH]; intros ms out Hms Hout d s Hin; cbn in Hin.
    - apply in_rev in Hin. eauto.
    - set (ms' := filter _ ms) in Hin.
      assert (Hms' : forall d s, In (d, s) ms' -> Pr d /\ Pr s).
      { intros d' s' H. apply filter_In in H as [H _]. eauto. }
      destruct ms' as [|[d0 s0] rest] eqn:Em; [apply in_rev in Hin; eauto|].
      destruct (find _ _) as [[d1 s1]|] eqn:Ef.
      + apply find_some in Ef as [Ef _]. eapply IH; [| |exact Hin].
        * intros d' s' H. apply Hms'.
          assert (Hrm : forall l, In (d', s') (remove_dst (preg_eqb T) d1 l) -> In (d', s') l).
          { induction l as [|[x y] l IHl]; cbn; [tauto|].
            destruct (preg_eqb T d1 x); [tauto|]. intros [E|E]; [now left|right; auto]. }
          exact (Hrm _ H).
        * intros d' s' [E|E]; [inversion E; subst; eauto|eauto].
      + eapply IH; [| |exact Hin].
        * intros d' s' H. apply in_map_iff in H as ([x y] & E & H). inversion E; subst.
          destruct (Hms' _ _ H). split; auto. destruct (preg_eqb T y d0); auto.
        * intros d' s' [E|E]; [inversion E; subst|eauto]. split; auto.
          exact (proj1 (Hms' _ _ (or_introl eq_refl))).
  Qed.

  Lemma arg_moves_ok n dsts srcs l : arg_moves T dsts srcs = OK l ->
    (forall r, In r dsts -> G r) -> (forall r, In r srcs -> G r) -> Forall (Pi n) l.
  Proof.
    unfold arg_moves. destruct (_ <=? _)%nat; [|discriminate]. intros [= <-] Hd Hs.
    apply Forall_map, Forall_forall. intros [d s] Hin.
    destruct (pm_loop_regs G _ cc_G_tmp0 (combine dsts srcs) [] ltac:(intros d' s' H; split;
      [apply Hd; eapply in_combine_l, H | apply Hs; eapply in_combine_r, H]) ltac:(intros ? ? []) d s Hin) as [G1 G2].
    split; [|exact I]. intros r [<-|[<-|[]]]; auto.
  Qed.

  Lemma cc_body_ok n l : forall site l' s', cc_body T site l = OK (l', s') ->
    Forall (Pi n) l -> Forall (Pi n) l'.
  Proof.
    induction l as [|i l IH]; intros site l' s' H Hl; cbn in H.
    - injection H as <- _. constructor.
    - inversion Hl as [|? ? Hi Hl']; subst.
      destruct i; try (apply res_bind_ok in H as ([l2 s2] & H1 & H); injection H as <- _;
                       constructor; [exact Hi | eapply IH; eauto]).
      apply res_bind_ok in H as (mv & Hmv & H). apply res_bind_ok in H as ([l2 s2] & H1 & H).
      injection H as <- _. destruct Hi as [Hr _].
      apply Forall_app. split; [eapply arg_moves_ok; [exact Hmv|auto|]|].
      { intros r Hin. apply Hr. right. exact Hin. }
      constructor; [split; [intros r []|exact I]|]. constructor; [|eapply IH; eauto].
      split; [|exact I]. intros r [<-|[<-|[]]]; [apply Hr; now left|exact cc_G_ret].
  Qed.

  Theorem callconv_blocks pe c : CallConvproof.cc_fun_ok T A pe -> slots_ok pe -> callconv T pe = OK c ->
    forall b blk, PositiveMap.find b (mf_blocks c) = Some blk ->
      Forall (fun i => Frameproof.regs_ok T (instr_defs i ++ instr_uses i) /\ Frameproof.slot_ok T (mf_nslots c) i)
        (mb_body blk) /\ Frameproof.regs_ok T (term_uses (mb_term blk)).
  Proof.
    intros Hok Hsl H. unfold callconv in H.
    apply res_bind_ok in H as (pm & Hpm & H). apply res_bind_ok in H as ([bs x] & Hf & H).
    injection H as <-. cbn [mf_blocks mf_nslots].
    assert (Hpm' : Forall (Pi (mf_nslots pe)) pm).
    { eapply arg_moves_ok; [exact Hpm| |].
      - intros r Hr. apply cc_G_alloc, (CallConvproof.cf_params_A T A pe Hok), Hr.
      - intros r Hr. apply cc_G_args. rewrite <- (firstn_skipn (List.length (mf_params pe)) (arg_regs T)).
        apply in_or_app; now left. }
    set (InvC := fun (bs : PositiveMap.tree (mblock (opc T) (preg T))) => forall k blk, PositiveMap.find k bs = Some blk ->
      Forall (Pi (mf_nslots pe)) (mb_body blk) /\ Frameproof.regs_ok T (term_uses (mb_term blk))).
    enough (Hinv : InvC bs) by exact Hinv.
    refine (fold_res_inv _ (fun '(bs, _) => InvC bs) _ _ (bs, x) _ Hf _); cycle 1.
    { intros [bs0 s0] [= <-] k blk E. rewrite PositiveMap.gempty in E. discriminate. }
    intros a [b pb] st Hin E. destruct a as [err|[bs1 s1]]; cbn in E; [discriminate|].
    exists (bs1, s1). split; [reflexivity|]. intros Hinv.
    apply PositiveMap.elements_complete in Hin.
    destruct (CallConvproof.cf_blocks T A pe Hok _ _ Hin) as (_ & Hbok & Htok & _).
    assert (Hbody : Forall (Pi (mf_nslots pe)) (mb_body pb)).
    { apply Forall_forall. intros i Hi. split; [intros r Hr; exact (bok_regs _ _ Hbok _ Hi _ Hr)|].
      pose proof (proj1 (Forall_forall _ _) (Hsl _ _ Hin) _ Hi) as Hs. destruct i; exact Hs. }
    destruct (cc_body T s1 (mb_body pb)) as [err|[body s2]] eqn:Ecb; cbn in E; [discriminate|].
    pose proof (cc_body_ok _ _ _ _ _ Ecb Hbody) as Hb'.
    assert (Hb2 : Forall (Pi (mf_nslots pe)) (if Pos.eqb b (mf_entry pe) then pm ++ body else body)).
    { destruct (Pos.eqb b (mf_entry pe)); auto. apply Forall_app; auto. }
    pose proof (tok_regs _ _ Htok) as Ht.
    assert (Hadd : forall blk, Forall (Pi (mf_nslots pe)) (mb_body blk) -> Frameproof.regs_ok T (term_uses (mb_term blk)) ->
              InvC (PositiveMap.add b blk bs1)).
    { intros blk H1 H2 k blk' E'. destruct (Pos.eq_dec k b) as [->|Hne].
      - rewrite PositiveMap.gss in E'. injection E' as <-. auto.
      - rewrite PositiveMap.gso in E' by auto. exact (Hinv _ _ E'). }
    destruct (mb_term pb) as [r|bj|o ss bt bf| |] eqn:Et; cbn in E; injection E as <-; apply Hadd; cbn; auto; try (intros ? []).
    apply Forall_app. split; [exact Hb2|]. constructor; [|constructor].
    split; [|exact I]. intros q [<-|[<-|[]]]; [exact cc_G_ret | apply Ht; now left].
  Qed.
End CCFrame.
