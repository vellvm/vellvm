(** * Facts about [ruttc]: transitivity, and iteration where one source step is matched by
    one or more target steps. *)

From Stdlib Require Import Program String.
From Coinduction Require Import all.
From ITree Require Import ITree Eq HeterogeneousRelations KTreeFacts.
From Vellvm Require Import Utils.rutt_cutoff.
From Vellvm.Codegen Require Import Sem.Events Lib.Refine.

(** ** Composition of event relations *)

Definition comp_prerel {F1 F2 F3 : Type -> Type} (E1 : prerel F1 F2) (E2 : prerel F2 F3)
  : prerel F1 F3 :=
  fun A C e g => exists B (f : F2 B), E1 A B e f /\ E2 B C f g.

(** Answers [a], [c] are related when, for every middle event [f] relating [e] and [g],
    some middle answer [b] relates to both. *)
Definition comp_postrel {F1 F2 F3 : Type -> Type} (E1 : prerel F1 F2) (E2 : prerel F2 F3)
  (A1 : postrel F1 F2) (A2 : postrel F2 F3) : postrel F1 F3 :=
  fun A C e a g c => forall B (f : F2 B), E1 A B e f -> E2 B C f g ->
    exists b, A1 A B e a f b /\ A2 B C f b g c.

(** ** Inversion of a [Tau] under one unfolding of [ruttc] *)

Lemma ruttcF_inv_TauL {E1 E2 R1 R2} cl cr RE RA (RR : R1 -> R2 -> Prop)
  (t : itree E1 R1) (ot2 : itree' E2 R2) :
  ruttcF cl cr RE RA RR (ruttc cl cr RE RA RR) (TauF t) ot2 ->
  ruttcF cl cr RE RA RR (ruttc cl cr RE RA RR) (observe t) ot2.
Proof.
  intros H.
  assert (H' : ruttc cl cr RE RA RR (Tau t) (go ot2)) by (rcstep; exact H).
  apply ruttc_inv_Tau_l in H'. rcstep in H'. exact H'.
Qed.

Lemma ruttcF_inv_TauR {E1 E2 R1 R2} cl cr RE RA (RR : R1 -> R2 -> Prop)
  (ot1 : itree' E1 R1) (t : itree E2 R2) :
  ruttcF cl cr RE RA RR (ruttc cl cr RE RA RR) ot1 (TauF t) ->
  ruttcF cl cr RE RA RR (ruttc cl cr RE RA RR) ot1 (observe t).
Proof.
  intros H.
  assert (H' : ruttc cl cr RE RA RR (go ot1) (Tau t)) by (rcstep; exact H).
  apply ruttc_inv_Tau_r in H'. rcstep in H'. exact H'.
Qed.

(** Inversion of [Vis] against [Vis], by matching on the trees (no [Eqdep] axiom). *)
Lemma ruttcF_inv_Vis {E1 E2 R1 R2} (cl : pred1 E1) (cr : pred1 E2) (RE : prerel E1 E2)
  (RA : postrel E1 E2) (RR : R1 -> R2 -> Prop) sim (ot1 : itree' E1 R1) (ot2 : itree' E2 R2) :
  ruttcF cl cr RE RA RR sim ot1 ot2 ->
  match ot1, ot2 with
  | VisF e1 k1, VisF e2 k2 =>
      (RE _ _ e1 e2 /\ forall a b, RA _ _ e1 a e2 b -> sim (k1 a) (k2 b)) \/ cl _ e1 \/ cr _ e2
  | _, _ => True
  end.
Proof. destruct 1; auto; [destruct ot1 | destruct t | destruct t]; auto. Qed.

(** ** Transitivity

    The conclusion's cuts [cl], [cr] contain the outer cuts [cl1], [cr2]. A middle event that
    the second relation treats as a source cut ([cl2]) must only be related by [E1] to [cl]
    events; a middle event that the first relation treats as a target cut ([cr1]) must only
    be related by [E2] to [cr] events; and no middle event may be both [cr1] and [cl2].
    The last condition cannot be dropped: with [cr1 = cl2 = {OOM}],
    [Ret 1 ≲ OOM ≲ Ret 2] would give [Ret 1 ≲ Ret 2] (see [refines_trans_needs_disjoint]). *)

Section Trans.
  Context {F1 F2 F3 : Type -> Type} {T1 T2 T3 : Type}.
  Context (cl1 : pred1 F1) (cr1 : pred1 F2) (E1 : prerel F1 F2) (A1 : postrel F1 F2)
    (R1 : T1 -> T2 -> Prop).
  Context (cl2 : pred1 F2) (cr2 : pred1 F3) (E2 : prerel F2 F3) (A2 : postrel F2 F3)
    (R2 : T2 -> T3 -> Prop).
  Context (cl : pred1 F1) (cr : pred1 F3).
  Hypothesis Hcl : forall A (e : F1 A), cl1 A e -> cl A e.
  Hypothesis Hcr : forall C (g : F3 C), cr2 C g -> cr C g.
  Hypothesis Hcl2 : forall A B (e : F1 A) (f : F2 B), E1 A B e f -> cl2 B f -> cl A e.
  Hypothesis Hcr1 : forall B C (f : F2 B) (g : F3 C), E2 B C f g -> cr1 B f -> cr C g.
  Hypothesis Hdisj : forall B (f : F2 B), cr1 B f -> cl2 B f -> False.

  Local Abbreviation G1 := (ruttc cl1 cr1 E1 A1 R1).
  Local Abbreviation G2 := (ruttc cl2 cr2 E2 A2 R2).
  Local Abbreviation RR := (fun (a : T1) (c : T3) => exists b, R1 a b /\ R2 b c).
  Local Abbreviation RE := (comp_prerel E1 E2).
  Local Abbreviation RA := (comp_postrel E1 E2 A1 A2).
  Local Abbreviation M := (ruttc_mon cl cr RE RA RR).

  Section Step.
    Variable c : Chain M.
    Hypothesis CIH : forall t u v, G1 t u -> G2 u v -> elem c t v.
    Local Abbreviation FC := (ruttcF cl cr RE RA RR (elem c)).

    (** Inversions of the second relation on a middle [Vis], stated by matching on the
        middle tree so that [induction] needs no index equalities. *)
    Lemma trans_vis {X} (x1 : F1 X) kx ou ov :
      ruttcF cl2 cr2 E2 A2 R2 G2 ou ov ->
      match ou with
      | VisF e2 k2 => E1 _ _ x1 e2 -> (forall a b, A1 _ _ x1 a e2 b -> G1 (kx a) (k2 b)) ->
                      FC (VisF x1 kx) ov
      | _ => True
      end.
    Proof.
      induction 1; auto.
      - intros HE HK. apply EqVis; [exists _, e1; auto |].
        intros a c' HA. destruct (HA _ e1 HE H) as (b & Ha & Hc).
        eapply CIH; [apply HK, Ha | apply H0, Hc].
      - destruct ot1; auto. intros HE HK. apply EqTauR. auto.
      - intros HE _. apply EqCutL. eapply Hcl2; eauto.
      - destruct t; auto. intros _ _. apply EqCutR. auto.
    Qed.

    Lemma trans_cut ot ou ov :
      ruttcF cl2 cr2 E2 A2 R2 G2 ou ov ->
      match ou with VisF e _ => cr1 _ e -> FC ot ov | _ => True end.
    Proof.
      induction 1; auto.
      - intros Hc. apply EqCutR. eapply Hcr1; eauto.
      - destruct ot1; auto. intros Hc. apply EqTauR. auto.
      - intros Hc. exfalso; eapply Hdisj; eauto.
      - destruct t; auto. intros _. apply EqCutR. auto.
    Qed.

    (** The middle tree is not a [Tau]. *)
    Lemma trans_mid ot ou ov :
      (forall u', ou <> TauF u') ->
      ruttcF cl1 cr1 E1 A1 R1 G1 ot ou -> ruttcF cl2 cr2 E2 A2 R2 G2 ou ov -> FC ot ov.
    Proof.
      intros Hu H1. revert ov. induction H1; intros ov H2.
      - remember (RetF r2) as ou eqn:Hou. induction H2; inversion Hou; subst.
        + apply EqRet. eauto.
        + apply EqTauR. auto.
        + apply EqCutR. auto.
      - exfalso; eapply Hu; reflexivity.
      - exact (trans_vis e1 k1 _ _ H2 H H0).
      - apply EqTauL. auto.
      - exfalso; eapply Hu; reflexivity.
      - apply EqCutL. auto.
      - exact (trans_cut t _ _ H2 H).
    Qed.

    (** The source tree is not a [Tau]. *)
    Lemma trans_nl ot ou ov :
      (forall t', ot <> TauF t') ->
      ruttcF cl1 cr1 E1 A1 R1 G1 ot ou -> ruttcF cl2 cr2 E2 A2 R2 G2 ou ov -> FC ot ov.
    Proof.
      intros Ht H1. revert ov. induction H1; intros ov H2.
      - eapply trans_mid; [| apply EqRet |]; eauto; discriminate.
      - exfalso; eapply Ht; reflexivity.
      - eapply trans_mid; [| apply EqVis |]; eauto; discriminate.
      - exfalso; eapply Ht; reflexivity.
      - apply IHruttcF; auto. apply ruttcF_inv_TauL; auto.
      - apply EqCutL. auto.
      - eapply trans_mid; [| apply EqCutR |]; eauto; discriminate.
    Qed.

    (** The target tree is not a [Tau]. *)
    Lemma trans_nr ot ou ov :
      (forall v', ov <> TauF v') ->
      ruttcF cl1 cr1 E1 A1 R1 G1 ot ou -> ruttcF cl2 cr2 E2 A2 R2 G2 ou ov -> FC ot ov.
    Proof.
      intros Hv H1 H2. revert ot H1. induction H2; intros ot H1.
      - eapply trans_mid; [| | apply EqRet]; eauto; discriminate.
      - exfalso; eapply Hv; reflexivity.
      - eapply trans_mid; [| | apply EqVis]; eauto; discriminate.
      - apply IHruttcF; auto. apply ruttcF_inv_TauR; auto.
      - exfalso; eapply Hv; reflexivity.
      - eapply trans_mid; [| | apply EqCutL]; eauto; discriminate.
      - apply EqCutR. auto.
    Qed.

    Lemma trans_step t u v : G1 t u -> G2 u v -> M (elem c) t v.
    Proof.
      intros H1 H2. rcstep in H1. rcstep in H2. rccbn.
      destruct (observe t) as [r | t' | X e k] eqn:Ht;
        try (eapply trans_nl; [discriminate | exact H1 | exact H2]).
      destruct (observe v) as [r | v' | X e k] eqn:Hv;
        try (eapply trans_nr; [discriminate | exact H1 | exact H2]).
      apply EqTau. apply CIH with u.
      - apply ruttc_inv_Tau_l. rcstep. exact H1.
      - apply ruttc_inv_Tau_r. rcstep. exact H2.
    Qed.
  End Step.

  Theorem ruttc_trans : forall t u v, G1 t u -> G2 u v -> ruttc cl cr RE RA RR t v.
  Proof.
    unfold ruttc at 3. coinduction c CIH. intros t u v H1 H2.
    eapply trans_step; eauto.
  Qed.
End Trans.

(** ** Transitivity of [refines], [frefines] and [frefines_id] *)

(** Inverts the [sum_*] hypotheses after splitting every sum event. *)
Local Ltac inv_ev := inv_sums;
  repeat match goal with x : (_ +' _) _ |- _ => destruct x end;
  simpl in *; inv_sums; try contradiction.

Lemma cut_oom_src_disj B (f : CgE B) : cut_oom B f -> cut_src B f -> False.
Proof. intros H1 H2; destruct H1; inversion H2. Qed.

Lemma refines_trans {T1 T2 T3} (R1 : T1 -> T2 -> Prop) (R2 : T2 -> T3 -> Prop) t u v :
  refines R1 t u -> refines R2 u v -> refines (fun a c => exists b, R1 a b /\ R2 b c) t v.
Proof.
  intros H1 H2.
  apply ruttc_weaken with (Rcutl := cut_src) (Rcutr := cut_oom)
    (REv := comp_prerel (F2 := CgE) FF4 FF4) (RAns := comp_postrel (F2 := CgE) FF4 FF4 FF6 FF6)
    (RR := fun a c => exists b, R1 a b /\ R2 b c); auto.
  - intros ? ? ? ? (? & ? & [] & _).
  - intros ? ? ? ? ? ? [].
  - eapply ruttc_trans; [.. | exact H1 | exact H2]; auto.
    + intros ? ? ? ? [].
    + intros ? ? ? ? [].
    + apply cut_oom_src_disj.
Qed.

Lemma frefines_trans {D1 D2 D3 T1 T2 T3}
  (RC1 : prerel D1 D2) (RC1' : postrel D1 D2) (RC2 : prerel D2 D3) (RC2' : postrel D2 D3)
  (R1 : T1 -> T2 -> Prop) (R2 : T2 -> T3 -> Prop) t u v :
  frefines RC1 RC1' R1 t u -> frefines RC2 RC2' R2 u v ->
  frefines (comp_prerel RC1 RC2) (comp_postrel RC1 RC2 RC1' RC2')
    (fun a c => exists b, R1 a b /\ R2 b c) t v.
Proof.
  intros H1 H2.
  apply ruttc_weaken with (Rcutl := sum_pred1 FF1 cut_src) (Rcutr := sum_pred1 FF1 cut_oom)
    (REv := comp_prerel (sum_prerel RC1 (@FF4 CgE CgE)) (sum_prerel RC2 (@FF4 CgE CgE)))
    (RAns := comp_postrel (sum_prerel RC1 (@FF4 CgE CgE)) (sum_prerel RC2 (@FF4 CgE CgE))
               (sum_postrel RC1' (@FF6 CgE CgE)) (sum_postrel RC2' (@FF6 CgE CgE)))
    (RR := fun a c => exists b, R1 a b /\ R2 b c); auto.
  - intros A C e g (B & f & HE1 & HE2). inv_ev.
    constructor. do 2 eexists. split; eassumption.
  - intros A C e a g c HA B f HE1 HE2. inv_ev.
    edestruct HA as (b' & Hb1 & Hb2); [eassumption | eassumption |].
    exists b'. split; constructor; auto.
  - eapply ruttc_trans; [.. | exact H1 | exact H2]; auto.
    + intros A B e f HE Hc. inv_ev.
    + intros B C f g HE Hc. inv_ev.
    + intros B f Hc1 Hc2. inv_ev.
      eapply cut_oom_src_disj; eauto.
Qed.

Lemma frefines_id_trans {D R} (t u v : itree (D +' CgE) R) :
  frefines_id t u -> frefines_id u v -> frefines_id t v.
Proof.
  intros H1 H2. pose proof (frefines_trans _ _ _ _ _ _ _ _ _ H1 H2) as H.
  revert H. apply ruttc_weaken; auto.
  - intros A B e g HE. inv_ev.
    destruct HE as (C & f & Hc1 & Hc2).
    destruct Hc1. destruct Hc2. repeat constructor.
  - intros A B e a g c HA. inv_ev.
    destruct HA. constructor.
    intros B' f Hc1 Hc2. destruct Hc1.
    exists a. split; constructor.
  - intros a c (b & <- & <-). reflexivity.
Qed.

(** Why a source OOM cannot be a cut: [Ret 1 ≲ OOM ≲ Ret 2] but not [Ret 1 ≲ Ret 2]. *)
Lemma refines_trans_needs_disjoint :
  ruttc TT1 cut_oom FF4 FF6 eq (Ret 1 : itree CgE nat) (oom ""%string : itree CgE nat) /\
  ruttc TT1 cut_oom FF4 FF6 eq (oom ""%string : itree CgE nat) (Ret 2) /\
  ~ ruttc TT1 cut_oom FF4 FF6 (fun a c => exists b, a = b /\ b = c)
      (Ret 1 : itree CgE nat) (Ret 2 : itree CgE nat).
Proof.
  split; [| split].
  - apply ruttc_trigger_cutr. constructor.
  - apply ruttc_trigger_cutl. exact I.
  - intros H. rcstep in H. inversion H as [? ? (b & Hb1 & Hb2) | | | | | |]; congruence.
Qed.

(** ** One source iteration against one or more target iterations

    [iter_until P f i] runs [f] from [i] at least once, and keeps running it until it returns
    or reaches a state [i'] with [P i' = true] (a synchronisation point). A pass whose target
    loop takes several steps per source step (a split critical edge, one block becoming several
    instructions) proves that one source step refines [iter_until P f2]; the whole loops are then
    related. *)

Definition iter_until {E I R} (P : I -> bool) (f : I -> itree E (I + R)) : I -> itree E (I + R) :=
  ITree.iter (fun i => ITree.bind (f i) (fun x =>
    match x with
    | inl i' => if P i' then Ret (inr (inl i')) else Ret (inl i')
    | inr r => Ret (inr (inr r))
    end)).

Lemma iter_until_unfold {E I R} (P : I -> bool) (f : I -> itree E (I + R)) i :
  iter_until P f i ≈ ITree.bind (f i) (fun x => match x with
    | inl i' => if P i' then Ret (inl i') else iter_until P f i'
    | inr r => Ret (inr r) end).
Proof.
  unfold iter_until at 1. rewrite unfold_iter. rewrite bind_bind. apply eutt_eq_bind.
  intros [i'|r]; [destruct (P i')|]; rewrite bind_ret_l; try reflexivity. now rewrite tau_eutt.
Qed.

Lemma iter_iter_until {E I R} (P : I -> bool) (f : I -> itree E (I + R)) i :
  ITree.iter (iter_until P f) i ≈ ITree.iter f i.
Proof.
  unfold iter_until.
  match goal with |- ITree.iter (ITree.iter ?g) _ ≈ _ =>
    pose proof (iter_codiagonal_ktree g i) as Hc end.
  etransitivity; [apply eq_sub_eutt; exact Hc |].
  apply eutt_iter. intros j.
  rewrite bind_bind. transitivity (ITree.bind (f j) (fun x => Ret x)); [| rewrite bind_ret_r; reflexivity].
  apply eutt_eq_bind. intros [i' | r]; [destruct (P i') |]; rewrite bind_ret_l; reflexivity.
Qed.

Lemma ruttc_iter_n1 {E1 E2 I1 I2 R1 R2} cl cr RE RA (RR : R1 -> R2 -> Prop)
  (II : I1 -> I2 -> Prop) (P : I2 -> bool)
  (f1 : I1 -> itree E1 (I1 + R1)) (f2 : I2 -> itree E2 (I2 + R2)) :
  (forall i1 i2, II i1 i2 -> ruttc cl cr RE RA (sum_rel II RR) (f1 i1) (iter_until P f2 i2)) ->
  forall i1 i2, II i1 i2 -> ruttc cl cr RE RA RR (ITree.iter f1 i1) (ITree.iter f2 i2).
Proof.
  intros H i1 i2 HI.
  eapply ruttc_eutt_r; [apply iter_iter_until |].
  eapply ruttc_iter; eauto.
Qed.

Lemma frefines_iter_n1 {D1 D2 I1 I2 R1 R2} (RCall : prerel D1 D2) (RCall' : postrel D1 D2)
  (II : I1 -> I2 -> Prop) (RR : R1 -> R2 -> Prop) (P : I2 -> bool)
  (f1 : I1 -> itree (D1 +' CgE) (I1 + R1)) (f2 : I2 -> itree (D2 +' CgE) (I2 + R2)) :
  (forall i1 i2, II i1 i2 ->
     frefines RCall RCall' (sum_rel II RR) (f1 i1) (iter_until P f2 i2)) ->
  forall i1 i2, II i1 i2 -> frefines RCall RCall' RR (ITree.iter f1 i1) (ITree.iter f2 i2).
Proof. apply ruttc_iter_n1. Qed.

(** ** Intersection of a family of [ruttc] relations on the same pair of trees

    If [t1] and [t2] are related for every member [RR i] of a non-empty family of result
    relations, they are related by the intersection, provided both cut predicates are
    decidable.  Used when a call's post-relation quantifies over the caller's view. *)
Section Inter.
  Context {E1 E2 : Type -> Type} {R1 R2 : Type}.
  Context (cl : pred1 E1) (cr : pred1 E2) (RE : prerel E1 E2) (RA : postrel E1 E2).
  Context {I : Type} (RR : I -> R1 -> R2 -> Prop).
  Hypothesis cl_dec : forall A (e : E1 A), cl A e \/ ~ cl A e.
  Hypothesis cr_dec : forall B (e : E2 B), cr B e \/ ~ cr B e.

  Local Abbreviation G i := (ruttc cl cr RE RA (RR i)).
  Local Abbreviation RI := (fun a b => forall i, RR i a b).
  Local Abbreviation M := (ruttc_mon cl cr RE RA RI).

  Section Step.
    Variable c : Chain M.
    Hypothesis CIH : forall t1 t2, (forall i, G i t1 t2) -> elem c t1 t2.

    Lemma inter_F (i0 : I) ot1 ot2 :
      ruttcF cl cr RE RA (RR i0) (G i0) ot1 ot2 ->
      (forall i, ruttcF cl cr RE RA (RR i) (G i) ot1 ot2) ->
      ruttcF cl cr RE RA RI (elem c) ot1 ot2.
    Proof.
      intros H0. induction H0; intros Hall.
      - apply EqRet. intros i. specialize (Hall i). inversion Hall. auto.
      - apply EqTau, CIH. intros i. apply ruttc_inv_Tau. rcstep. apply Hall.
      - destruct (cl_dec _ e1) as [Hc|Hc]; [now apply EqCutL|].
        destruct (cr_dec _ e2) as [Hd|Hd]; [now apply EqCutR|].
        apply EqVis; auto. intros a b HA. apply CIH. intros i. specialize (Hall i).
        apply ruttcF_inv_Vis in Hall. destruct Hall as [[_ Hk] | [Hk | Hk]]; [now apply Hk | contradiction | contradiction].
      - apply EqTauL, IHruttcF. intros i. now apply ruttcF_inv_TauL.
      - apply EqTauR, IHruttcF. intros i. now apply ruttcF_inv_TauR.
      - now apply EqCutL.
      - now apply EqCutR.
    Qed.
  End Step.

  Theorem ruttc_inter (i0 : I) t1 t2 :
    (forall i, G i t1 t2) -> ruttc cl cr RE RA RI t1 t2.
  Proof.
    revert t1 t2. unfold ruttc at 2. coinduction c CIH. intros t1 t2 H.
    rccbn. apply (inter_F c CIH i0).
    - specialize (H i0). rcstep in H. exact H.
    - intros i. specialize (H i). rcstep in H. exact H.
  Qed.
End Inter.

(** ** A returning source *)

Lemma ruttc_ret_l {E1 E2 R1 R2} cl cr RE RA (RR : R1 -> R2 -> Prop) r1 (t2 : itree E2 R2) :
  @ruttc E1 E2 R1 R2 cl cr RE RA RR (Ret r1) t2 ->
  (exists r2, t2 ≈ Ret r2 /\ RR r1 r2) \/ (exists B (e : E2 B) k, cr B e /\ t2 ≈ Vis e k).
Proof.
  intros H. rcstep in H. cbn in H.
  remember (RetF r1) as o1 eqn:Heqo1. remember (observe t2) as o2 eqn:Heqo2. revert t2 Heqo2.
  induction H; intros t2' Heq; try discriminate.
  - inversion Heqo1; subst. left. exists r2. split; [|assumption].
    rewrite (itree_eta t2'), <- Heq. reflexivity.
  - destruct (IHruttcF Heqo1 t2 eq_refl) as [(r2 & Ht & HR)|(B & e & k & Hc & Ht)].
    + left. exists r2. split; auto. rewrite (itree_eta t2'), <- Heq, tau_eutt. exact Ht.
    + right. exists B, e, k. split; auto. rewrite (itree_eta t2'), <- Heq, tau_eutt. exact Ht.
  - right. exists B, e, k. split; auto. rewrite (itree_eta t2'), <- Heq. reflexivity.
Qed.

Lemma ruttc_eutt_ret_l {E1 E2 R1 R2} cl cr RE RA (RR : R1 -> R2 -> Prop) (t1 : itree E1 R1) r1 (t2 : itree E2 R2) :
  ruttc cl cr RE RA RR t1 t2 -> t1 ≈ Ret r1 ->
  (exists r2, t2 ≈ Ret r2 /\ RR r1 r2) \/ (exists B (e : E2 B) k, cr B e /\ t2 ≈ Vis e k).
Proof.
  intros H E. apply ruttc_ret_l with (cl := cl) (RE := RE) (RA := RA).
  eapply ruttc_eutt_l; [symmetry; exact E | exact H].
Qed.

(** Closes a goal with a hypothesis relating events by [FF1] or [FF4], possibly composed by
    [comp_prerel]: such events do not exist. *)
Ltac ff := match goal with
  | H : FF1 _ _ |- _ => destruct H
  | H : FF4 _ _ _ _ |- _ => destruct H
  | H : comp_prerel _ _ _ _ _ _ |- _ => destruct H as (? & ? & ? & _); ff
  end.
