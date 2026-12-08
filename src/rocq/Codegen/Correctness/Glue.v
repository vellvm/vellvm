(** * Glue between passes: the register discipline [callconv_correct] needs, established by
    colouring and phi elimination; frame sizes in a laid-out image. *)

From Stdlib Require Import ZArith List String Bool PArith Lia.
From Stdlib Require Import FSets.FMapPositive MSets.MSetPositive.
From Vellvm.Codegen Require Import Lib.Res Lib.Refine Sem.FunSem IR.MIR IR.MAbi Target.Desc Target.Proofs
  Analysis.Dom Analysis.Domproof Analysis.Live Analysis.SSA Analysis.SSAproof
  RegAlloc.Interface RegAlloc.Generic RegAlloc.HackGoos Machine.Parmove Machine.Parmoveproof
  Machine.PhiElim Machine.PhiElimproof Machine.CallConv Machine.CallConvproof Machine.Frame
  Sem.Word Sem.CMem IR.SDag IR.SDagSem IR.Asm ISel.Selection ISel.LegalizeTypes
  RISCV.Target RISCV.Lowering Emit.Image Emit.Layout.
From Vellvm.Codegen Require RegAlloc.HackGoosproof RegAlloc.SpillWF Machine.DCEproof Correctness.Middle Compiler ISel.Build
  ISel.LegalizeTypesproof ISel.Scheduleproof Machine.Expandproof Emit.Flatten.
Import ListNotations.

Lemma NoDup_map_inj {X Y} (g : X -> Y) l :
  NoDup l -> (forall x y, In x l -> In y l -> g x = g y -> x = y) -> NoDup (map g l).
Proof.
  induction 1 as [|x l Hx Hl IH]; intros Hi; cbn; constructor.
  - intros Hin. apply in_map_iff in Hin as (y & Hy & Hin).
    assert (y = x) as -> by (apply Hi; cbn; auto). contradiction.
  - apply IH. intros a b Ha Hb. apply Hi; cbn; auto.
Qed.

Section CCOk.
  Context (T : TargetData) (TP : TargetProofs T).
  Abbreviation A := (alloc_regs T).
  Abbreviation mf := (mfun (opc T) (preg T)).
  Abbreviation mb := (mblock (opc T) (preg T)).
  Abbreviation mi := (minstr (opc T) (preg T)).

  Lemma peqb_iff a b : preg_eqb T a b = true <-> a = b.
  Proof. apply PhiElimproof.preg_eqb_spec. Qed.

  Lemma alloc_ok r : In r A -> is_callee_saved T r = true /\ r <> tmp0 T /\ ~ In r (arg_regs T) /\ r <> zero T.
  Proof.
    intros H. pose proof (tp_alloc_special T TP r H) as Hs. unfold special_regs in Hs.
    split; [|split; [|split]].
    - unfold is_callee_saved. apply orb_true_iff. right. apply existsb_exists.
      exists r. split; [exact (tp_alloc_saved T TP r H) | now apply peqb_iff].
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
      unfold vtmp in Hs. now rewrite (proj2 (peqb_iff _ _) eq_refl) in Hs.
    - apply IH; [intros; apply Hl; now right|].
      eapply reads_ok_ext; [|exact Hr]. intros r. unfold updv. rewrite Hs. unfold vtmp, nflag.
      destruct (preg_eqb T r d) eqn:E1.
      + apply peqb_iff in E1; subst r. now destruct (preg_eqb T d (tmp0 T)).
      + destruct (preg_eqb T r (tmp0 T)) eqn:E2; [|reflexivity]. apply peqb_iff in E2; subst r.
        destruct (preg_eqb T d (tmp0 T)) eqn:E3; [|reflexivity]. apply peqb_iff in E3; subst d.
        now rewrite (proj2 (peqb_iff _ _) eq_refl) in E1.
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
    - intros d s Hin. destruct (parmove_regs (preg_eqb T) peqb_iff (tmp0 T) ms Hnd' Ht' d s Hin)
        as [[Hd|Hd] [Hs|Hs]]; split; auto; left; first [now apply Hf | now apply Hsn].
    - apply (parmove_reads_ok _ peqb_iff); auto. intros x Hx. destruct (Hsn x Hx) as [_ Hne]. unfold vtmp.
      destruct (preg_eqb T x (tmp0 T)) eqn:E; [|reflexivity].
      apply peqb_iff in E. contradiction.
  Qed.

  (** ** Phi elimination preserves the discipline *)

  Section PE.
    Context (f : mf).
    Abbreviation fb := (mf_blocks f).
    Abbreviation mx := (max_bid T f).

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

    Lemma find_col c : PositiveMap.find c (mf_blocks f) = option_map (map_block s) (PositiveMap.find c (mf_blocks f1)).
    Proof. apply find_map. Qed.

    Lemma col_HF1 c b : PositiveMap.find c (mf_blocks f) = Some b ->
      (forall i, In i (mb_body b) -> regs_in i) /\ (forall r, In r (term_uses (mb_term b)) -> In r A) /\
      ~ In (mf_entry f) (mterm_succs (mb_term b)).
    Proof.
      rewrite find_col. destruct (PositiveMap.find c (mf_blocks f1)) as [b1|] eqn:Hb1; cbn; [|discriminate].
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
      rewrite find_col. destruct (PositiveMap.find c (mf_blocks f1)) as [b1|] eqn:Hb1; cbn; [|discriminate].
      intros [= <-] Hin Hq. cbn [map_block mb_phis] in Hin.
      apply in_map_iff in Hin as ([d1 args1] & Heq & Hin). inversion Heq; subst d args; clear Heq.
      apply in_map_iff in Hq as ([q1 r1] & Heq & Hq). inversion Heq; subst q r; clear Heq.
      split.
      - apply def_in. right; right. exists c. unfold phidefs, block_of. rewrite Hb1.
        apply set_of_In, in_map_iff. exists (d1, args1). auto.
      - destruct (ssa_phi_dom _ P _ _ _ _ _ _ Hb1 Hin Hq) as (st & _ & Hst & _).
        exact (def_in _ (site_def _ _ Hst)).
    Qed.

    Lemma col_HF4 : (mf_entry f <= max_bid T f)%positive.
    Proof.
      cbn [mf_entry map_fun]. pose proof (ssa_entry _ P) as He. unfold block_ids in He.
      apply in_map_iff in He as ([k blk] & Hk & He). cbn in Hk; subst k.
      apply PositiveMap.elements_complete in He.
      apply (key_le_max T f _ (map_block s blk)). rewrite find_col, He. reflexivity.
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
  Theorem cc_fun_ok_stage f pe : Middle.stage_pe T f = OK pe -> cc_fun_ok T (alloc_regs T) pe.
  Proof.
    intros H. destruct (Middle.stage_pe_inv T f pe H) as (f1 & m & a & _ & _ & Hw & Hra & Hpe).
    unfold regalloc_with in Hra. apply res_bind_ok in Hra as (f2 & Hsp & Hra).
    apply res_bind_ok in Hra as (s & Hcol & Hra). injection Hra as <-.
    assert (W0 : wf_mssa T (DCE.dce m)) by (apply DCEproof.dce_wf; exact Hw).
    pose proof (SpillWF.hg_spill_wf T _ _ W0 Hsp) as W.
    exact (cc_fun_ok_color _ s W (HackGoosproof.hg_color_sound T _ s W Hcol) pe Hpe).
  Qed.
End CCOk.

(** ** P13 from [callconv_correct] *)

Lemma P13_of_callconv T (TP : TargetProofs T) e (Ht : cc_target T) (He : cc_env e) :
  forall lp sdp nm fn f pe c args m s rs,
    @Build.build (opc T) lp = OK (sdp, nm) -> PositiveMap.find fn sdp = Some f ->
    Middle.stage_pe T f = OK pe -> callconv T pe = OK c ->
    Middle.cc_call T _ _ (CCall fn args m s) (AbiCall T fn rs m) ->
    frefines (Middle.cc_call T) (Middle.cc_ans T)
      (fun x y => Middle.cc_ans T _ _ (CCall fn args m s) x (AbiCall T fn rs m) y)
      (mir_fun T e (preg_eqb T) fn pe args m s) (abi_fun T e fn c rs m).
Proof.
  intros lp sdp nm fn f pe c args m s rs _ _ Hpe Hc Hcc.
  exact (callconv_correct T e (alloc_regs T) fn pe c args m s rs Ht He (cc_fun_ok_stage T TP f pe Hpe) Hc Hcc).
Qed.

(** ** Frame sizes are non-negative *)

Lemma align_up_ge x a : (x <= align_up x a)%Z.
Proof.
  unfold align_up. destruct (a <=? 0)%Z eqn:E; [lia|]. apply Z.leb_gt in E.
  pose proof (Z.div_mod (x + a - 1) a ltac:(lia)). pose proof (Z.mod_pos_bound (x + a - 1) a E). nia.
Qed.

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

Lemma frame_size_nonneg T lim (c fr : mfun (opc T) (preg T)) F : frame T lim c = OK (fr, F) -> (0 <= F)%Z.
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

Lemma compile_asm_frame T lim lp ap g a : Compiler.compile_asm T lim lp = OK ap -> In (g, a) (ap_funs ap) ->
  (0 <= af_frame a)%Z.
Proof.
  unfold Compiler.compile_asm. intros H Hin.
  apply res_bind_ok in H as ([sdp nm] & _ & H). apply res_bind_ok in H as (fs & Hfs & H).
  inversion H; subst ap; clear H. cbn [ap_funs] in Hin.
  apply res_map_ok in Hfs. destruct (Forall2_in_r _ _ _ _ Hfs Hin) as ([k f] & _ & Hf).
  apply res_bind_ok in Hf as (a' & Ha & E). inversion E; subst a'; clear E.
  destruct (Middle.compile_fun_stages T lim f a Ha) as (pe & c & fr & F & x & _ & _ & Hfr & _ & Hl).
  rewrite (Middle.linearize_frame T _ _ _ Hl).
  unfold Middle.stage_fr in Hfr. apply res_bind_ok in Hfr as (c' & _ & Hfr).
  exact (frame_size_nonneg _ _ _ _ _ Hfr).
Qed.

(** ** Frame sizes in a laid-out image *)

Lemma layout_inv ap main base limit top img : layout ap main base limit top = OK img ->
  img_fsz_l img = map (fun '(f, a) => (f, af_frame a)) (ap_funs ap) /\ img_stk_limit img = limit.
Proof.
  unfold layout. intros H. apply res_bind_ok in H as (tm & _ & H). apply res_bind_ok in H as (stub & _ & H).
  apply res_bind_ok in H as ([[code ras] pc] & _ & H). inversion H; subst img. auto.
Qed.

Lemma find_fsz (l : list (fname * afun ropc rreg)) g a : Asm.nodup_pos (map fst l) = true -> In (g, a) l ->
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
  intros L W Hin. unfold img_fsz. rewrite (proj1 (layout_inv _ _ _ _ _ _ L)).
  apply andb_true_iff in W as [W _]. now rewrite (find_fsz _ _ _ W Hin).
Qed.

Lemma img_cc_env lp ap main img :
  Compiler.compile_asm T_rv Compiler.rv_stk_limit lp = OK ap ->
  layout ap main Compiler.rv_base Compiler.rv_stk_limit Compiler.rv_stk_top = OK img ->
  cc_env (Flatten.env_of img).
Proof.
  intros Hc L. destruct (layout_inv _ _ _ _ _ _ L) as [Hf Hl]. constructor; cbn.
  - rewrite Hl. unfold Compiler.rv_stk_limit. lia.
  - intros g. unfold img_fsz. rewrite Hf.
    destruct (find _ _) as [[h z]|] eqn:E; [|lia].
    apply find_some in E as [Hin _]. apply in_map_iff in Hin as ([k a] & Heq & Hin).
    inversion Heq; subst. exact (compile_asm_frame _ _ _ _ _ _ Hc Hin).
Qed.

(** ** The RV64 calling-convention target facts *)

Lemma rv_notin (r : rreg) (l : list rreg) : ~ In (rnum r) (map rnum l) -> ~ In r l.
Proof. intros H Hin. apply H, in_map, Hin. Qed.

Lemma rv_neq (r q : rreg) : rnum r <> rnum q -> r <> q.
Proof. intros H ->. auto. Qed.

Lemma rv_cc_target : cc_target T_rv.
Proof.
  constructor.
  1: intros ms rs r H1 H2 H3; exact (parmove_correct (preg_eqb T_rv) (peqb_iff T_rv) (tmp0 T_rv) ms rs H1 H2 r H3).
  1: exact (parmove_regs (preg_eqb T_rv) (peqb_iff T_rv) (tmp0 T_rv)).
  1: apply (NoDup_map_inv rnum); vm_compute; repeat constructor; cbn; intuition discriminate.
  all: try (apply rv_notin; vm_compute; intuition discriminate).
  all: try (apply rv_neq; vm_compute; discriminate).
  all: reflexivity.
Qed.

(** ** The middle theorem at the image's environment *)

Section Img.
  Context (TP : TargetProofs T_rv).
  Abbreviation regfile := (preg T_rv -> i64).

  (** P3, for every environment. *)
  Hypothesis P3_combine : forall e lp sdp nm fn f f' args m s,
    @Build.build (opc T_rv) lp = OK (sdp, nm) -> PositiveMap.find fn sdp = Some f -> isel T_rv f = OK f' ->
    frefines_id (Middle.sd_one T_rv e fn f args m s) (Middle.sd_one T_rv e fn (LegalizeTypesproof.isel_pre T_rv f) args m s).
  Hypothesis P3_isel_dag : forall e lp sdp nm fn f f' args m s,
    @Build.build (opc T_rv) lp = OK (sdp, nm) -> PositiveMap.find fn sdp = Some f -> isel T_rv f = OK f' ->
    frefines_id (Middle.sd_one T_rv e fn (legalize_types T_rv (LegalizeTypesproof.isel_pre T_rv f)) args m s)
      (Middle.sd_one T_rv e fn f' args m s).

  (** P14, for every environment whose stack limit is the one [frame] tests against. *)
  Context (FS : env -> fname -> regfile -> cmem -> regfile -> cmem -> Prop)
    (FA : env -> fname -> regfile -> cmem -> regfile -> cmem -> regfile * cmem -> regfile * cmem -> Prop).
  Hypothesis P14_frame : forall e lim, stk_limit e = lim -> forall lp sdp nm fn f c fr F rs m rs' m',
    @Build.build (opc T_rv) lp = OK (sdp, nm) -> PositiveMap.find fn sdp = Some f ->
    Middle.stage_cc T_rv f = OK c -> frame T_rv lim c = OK (fr, F) -> fsz e fn = F -> FS e fn rs m rs' m' ->
    frefines (Middle.fr_call T_rv (FS e)) (Middle.fr_ans T_rv (FA e)) (FA e fn rs m rs' m')
      (abi_fun T_rv e fn c rs m) (frm_fun T_rv e fn fr rs' m').

  Theorem middle_correct_img lp ap main img sdp nm fn args m s rs rs' m' :
    Compiler.compile_asm T_rv Compiler.rv_stk_limit lp = OK ap -> wf_aprog_b ap = true ->
    layout ap main Compiler.rv_base Compiler.rv_stk_limit Compiler.rv_stk_top = OK img ->
    @Build.build (opc T_rv) lp = OK (sdp, nm) ->
    Middle.cc_call T_rv _ _ (CCall fn args m s) (AbiCall T_rv fn rs m) -> FS (Flatten.env_of img) fn rs m rs' m' ->
    refines (fun x y => exists w, Middle.cc_ans T_rv _ _ (CCall fn args m s) x (AbiCall T_rv fn rs m) w /\
                                  FA (Flatten.env_of img) fn rs m rs' m' w y)
      (sd_prog T_rv (Flatten.env_of img) sdp _ (CCall fn args m s)) (asm_prog T_rv (Flatten.env_of img) ap _ (AbiCall T_rv fn rs' m')).
  Proof.
    intros Hc W L Hb Hcc HFS.
    pose proof (proj2 (layout_inv _ _ _ _ _ _ L)) as Hlim.
    exact (Middle.middle_correct T_rv TP Scheduleproof.rv_Hld Expandproof.rv_li_imm (Flatten.env_of img) Compiler.rv_stk_limit
      (P3_combine (Flatten.env_of img)) (P3_isel_dag (Flatten.env_of img))
      (P13_of_callconv T_rv TP (Flatten.env_of img) rv_cc_target (img_cc_env _ _ _ _ Hc L))
      (FS (Flatten.env_of img)) (FA (Flatten.env_of img)) (P14_frame (Flatten.env_of img) Compiler.rv_stk_limit Hlim)
      lp ap sdp nm fn args m s rs rs' m' Hc Hb (fun g a Hin => img_fsz_frame _ _ _ _ _ _ g a L W Hin) Hcc HFS).
  Qed.
End Img.
