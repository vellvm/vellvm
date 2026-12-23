(** The simulation indexed by a world is transitive.

    [wsim_trans] of the ctrees library (Eq/WSim.v), for [wsimK], and for
    three trees over three signatures.  The two simulations have their
    own worlds and their own relations on labels.  The composite is at
    the pair of worlds, with the relations composed: two labels are
    related when a label of the middle tree is related to both.

    The middle label of an answer is not free: it must answer the
    question the middle tree is waiting on.  So the composite world has
    a third component, the question the middle tree waits on, if any;
    the proof sets it when the middle tree asks.  (The library has one
    relation, asked to be transitive and to relate an answer to at most
    one answer, which gives the same.) *)

From Stdlib Require Import Program.Equality.
From Coinduction Require Import all.
From CTree Require Import CTree Eq Eq.WBisim Eq.WSim.
From Vellvm Require Import Theory.WSimK.WSimK.

Import CoindNotations.
Import CTree.

Section TransK.
  (* the target, the middle and the source *)
  Context {E1 E2 E3 C1 C2 C3 : Type -> Type} {X1 X2 X3 : Type} {W1 W2 : Type}.
  Variable ext1 : W1 -> W1 -> Prop.
  Variable ext2 : W2 -> W2 -> Prop.
  Hypothesis ext1_refl : forall w, ext1 w w.
  Hypothesis ext1_trans : forall a b c, ext1 a b -> ext1 b c -> ext1 a c.
  Hypothesis ext2_refl : forall w, ext2 w w.
  Hypothesis ext2_trans : forall a b c, ext2 a b -> ext2 b c -> ext2 a c.

  Variable L1 : @klrel E1 E2 X1 X2 W1.
  Variable L2 : @klrel E2 E3 X2 X3 W2.
  (* the cuts: out of memory on the left of each simulation, undefined
     behaviour on the right *)
  Variable oom1 : forall Z, E1 Z -> Prop.
  Variable oom2 : forall Z, E2 Z -> Prop.
  Variable ub2 : forall Z, E2 Z -> Prop.
  Variable ub3 : forall Z, E3 Z -> Prop.
  (* the angelic events of each tree; those of the middle are the same
     in the two simulations *)
  Variable ang1 : forall Z, E1 Z -> Prop.
  Variable ang2 : forall Z, E2 Z -> Prop.
  Variable ang3 : forall Z, E3 Z -> Prop.

  Abbreviation S1 := (S E1 C1 X1).
  Abbreviation S2 := (S E2 C2 X2).
  Abbreviation S3 := (S E3 C3 X3).

  Abbreviation sim1 := (wsimK (C := C1) (D := C2) ext1 L1 oom1 ub2 ang1 ang2).
  Abbreviation sim2 := (wsimK (C := C2) (D := C3) ext2 L2 oom2 ub3 ang2 ang3).
  Abbreviation F1 := (wsFK (C := C1) (D := C2) ext1 L1 oom1 ub2 ang1 ang2).
  Abbreviation F2 := (wsFK (C := C2) (D := C3) ext2 L2 oom2 ub3 ang2 ang3).

  (** ** The composite *)

  (* the question the middle tree waits on *)
  Definition midq : Type := option {Z : Type & E2 Z}.

  Definition mid (s : S2) : midq :=
    match s with
    | Active _ => None
    | Passive e _ => Some (existT _ _ e)
    end.

  Definition W12 : Type := W1 * W2 * midq.

  Definition ext12 (a b : W12) : Prop :=
    ext1 (fst (fst a)) (fst (fst b)) /\ ext2 (snd (fst a)) (snd (fst b)).

  Definition L12 : @klrel E1 E3 X1 X3 W12 :=
    {| KRR := fun w x z => exists y, KRR L1 (fst (fst w)) x y /\ KRR L2 (snd (fst w)) y z;
       KRask := fun w A B e g =>
         exists Z (f : E2 Z), snd w = Some (existT _ Z f) /\
           KRask L1 (fst (fst w)) e f /\ KRask L2 (snd (fst w)) f g;
       KRrcv := fun w A B e g x z w' =>
         exists Z (f : E2 Z) y, snd w = Some (existT _ Z f) /\
           KRrcv L1 (fst (fst w)) e f x y (fst (fst w')) /\
           KRrcv L2 (snd (fst w)) f g y z (snd (fst w')) /\
           snd w' = None |}.

  Abbreviation sim12 := (wsimK (C := C1) (D := C3) ext12 L12 oom1 ub3 ang1 ang3).
  Abbreviation F12 := (wsFK (C := C1) (D := C3) ext12 L12 oom1 ub3 ang1 ang3).

  (** ** What is asked of the cuts

      As in the library: the relation on questions reflects [oom] and
      preserves [ub], and no event of the middle is both; an event of
      [ub] is not angelic. *)
  Hypothesis L_oom : forall w A B (e : E1 A) (f : E2 B), KRask L1 w e f -> oom2 _ f -> oom1 _ e.
  Hypothesis L_ub : forall w A B (f : E2 A) (g : E3 B), KRask L2 w f g -> ub2 _ f -> ub3 _ g.
  Hypothesis ub_not_oom : forall Z (f : E2 Z), ub2 _ f -> ~ oom2 _ f.
  Hypothesis ub_not_ang : forall Z (f : E2 Z), ub2 _ f -> ~ ang2 _ f.

  (** ** Labels *)

  Lemma mid_ask Z (f : E2 Z) (s s' : S2) :
    trans (ask f) s s' -> mid s' = Some (existT _ Z f).
  Proof.
    intros TR. apply trans_ask_inv in TR as (g & EQ).
    dependent destruction EQ. reflexivity.
  Qed.

  Lemma mid_rcv Z (f : E2 Z) y (s s' : S2) :
    trans (rcv f y) s s' -> mid s = Some (existT _ Z f).
  Proof.
    intros TR. apply trans_rcv_inv in TR as (g & EQ & _).
    dependent destruction EQ. reflexivity.
  Qed.

  (* labels that are not answers, composed *)
  Lemma at_comp w1 w2 l l' l'' (s s' : S2) :
    build_rel (at_world L1 w1) l l' -> build_rel (at_world L2 w2) l' l'' ->
    trans l' s s' ->
    build_rel (at_world L12 (w1, w2, mid s')) l l''.
  Proof.
    intros H1 H2 TR. destruct H1 as [| A B e f HA | A B e f x y [] | x y HR].
    - inversion H2; subst. constructor.
    - dependent destruction H2. constructor. cbn.
      exists B, f. split; [eapply mid_ask; eauto | auto].
    - dependent destruction H2. constructor. cbn. eauto.
  Qed.

  Lemma at_not_tau {E F X Y W} (L : @klrel E F X Y W) w (l : @label E X) (l' : @label F Y) :
    build_rel (at_world L w) l l' -> l <> τ -> l' <> τ.
  Proof. intros H NT. destruct H; try discriminate. now elim NT. Qed.

  Lemma at_not_rcv {E F X Y W} (L : @klrel E F X Y W) w (l : @label E X) (l' : @label F Y) :
    build_rel (at_world L w) l l' -> ~ is_rcv l'.
  Proof. intros H. destruct H; cbn; auto. Qed.

  Lemma at_oom w1 l l' :
    build_rel (at_world L1 w1) l l' -> oom_label oom2 l' -> oom_label oom1 l.
  Proof. intros H O. destruct H; cbn in *; try contradiction. eapply L_oom; eauto. Qed.

  (* a state that waits for an answer does not reach undefined behaviour *)
  Lemma rcv_no_ub Z (g : E3 Z) z (r r' : S3) :
    trans (rcv g z) r r' -> reaches_ub ub3 ang3 r -> False.
  Proof.
    intros TR UB. apply trans_rcv_inv in TR as (k & EQ & _).
    dependent destruction EQ.
    unfold reaches_ub in UB.
    inversion UB as [b s (l & s2 & T & U) | b s s' T _ | b s Z' e k' _ T _]; subst.
    - apply trans_passive_inv' in T as (x & _ & ->). exact U.
    - apply trans_passive_inv' in T as (x & _ & abs). discriminate abs.
    - apply trans_passive_inv' in T as (x & _ & abs). discriminate abs.
  Qed.

  (** ** A run of the middle state, followed by the source *)
  Lemma push_gen (P : bool -> S2 -> Prop) :
    forall bs s, srun ang2 P bs s ->
    forall b w2 (r : S3), sim2 w2 s r ->
    srun ang3 (fun _ r' => ub_now ub3 r' \/
                        exists bs' s' w2', ext2 w2 w2' /\ P bs' s' /\ sim2 w2' s' r') b r.
  Proof.
    induction 1 as [bs s p | bs s s1 TR _ IH | bs s Z e k AN TR _ IH];
      intros b w2 r SIM.
    - apply sr_done. right. exists bs, s, w2. auto.
    - apply wsimK_unfold in SIM. destruct SIM as [(Hτ & _)].
      eapply srun_bind;
        [eapply srun_any; [| exact (Hτ s1 TR)]; intros ?; apply kf_tau_up |].
      intros b' r' [u | (w2' & EX & H)].
      + apply sr_done. now left.
      + assert (SIM' : sim2 w2' s1 r')
          by (destruct H as [[_ w] | w]; [exact w | now apply wsimK_fold]).
        eapply srun_mono; [| exact (IH b' w2' r' SIM')].
        intros b0 r0 [u | (bs' & s' & w2'' & EX' & p & w)]; [now left | right].
        exists bs', s', w2''. split; [eapply ext2_trans; eauto | auto].
    - apply wsimK_unfold in SIM. destruct SIM as [(_ & _ & Ha & _)].
      eapply srun_bind;
        [eapply srun_any; [| exact (Ha Z e k AN TR)]; intros ?; apply kf_ang_up |].
      intros b' r' [u | (w2' & x & EX & H)].
      + apply sr_done. now left.
      + assert (SIM' : sim2 w2' (Active (k x)) r')
          by (destruct H as [[_ w] | w]; [exact w | now apply wsimK_fold]).
        eapply srun_mono; [| exact (IH x b' w2' r' SIM')].
        intros b0 r0 [u | (bs' & s' & w2'' & EX' & p & w)]; [now left | right].
        exists bs', s', w2''. split; [eapply ext2_trans; eauto | auto].
  Qed.

  (* [ub] goes up the simulation *)
  Lemma ub_now_sim w2 (s : S2) (r : S3) :
    sim2 w2 s r -> ub_now ub2 s -> reaches_ub ub3 ang3 r.
  Proof.
    intros SIM (l & s2 & TR & UB).
    destruct l as [| Z e | |]; try contradiction.
    apply wsimK_unfold in SIM. destruct SIM as [(_ & Hv & _)].
    eapply srun_mono;
      [| exact (Hv (ask e) s2 ltac:(discriminate) (fun F : False => F)
                  (ub_not_ang _ e UB) TR)].
    intros b r' [u | [o | (w' & l' & r2 & _ & T & HL & _ & _)]].
    - exact u.
    - now apply (ub_not_oom _ e UB) in o.
    - exists l', r2. split; [exact T |]. dependent destruction HL. cbn.
      eapply L_ub; eauto.
  Qed.

  Lemma reaches_ub_sim w2 (s : S2) (r : S3) :
    sim2 w2 s r -> reaches_ub ub2 ang2 s -> reaches_ub ub3 ang3 r.
  Proof.
    intros SIM UB. eapply srun_bind; [eapply push_gen; [exact UB | exact SIM] |].
    intros b' r' [u | (bs' & s' & w2' & _ & u & SIM')]; [apply sr_done; exact u |].
    eapply srun_any; [auto | exact (ub_now_sim _ _ _ SIM' u)].
  Qed.

  (** ** The composition *)

  Definition Rc (w : W12) (t : S1) (r : S3) : Prop :=
    exists s : S2, snd w = mid s /\ sim1 (fst (fst w)) t s /\ sim2 (snd (fst w)) s r.

  (* what is proved by induction on the simulation of [s] by [r]: the
     composition, and that [r] follows the runs of [s] *)
  Definition outp (w2 : W2) (s : S2) (r : S3) : Prop :=
    forall w1 (t : S1), F1 sim1 w1 t s -> F12 Rc (w1, w2, mid s) t r.

  (* where [r] is when a run of [s] ends in [s']: [r] has moved, or
     neither has, or only [s] has and the induction applies to [s'] *)
  Definition pleaf (P : bool -> S2 -> Prop) (bs : bool) (s : S2) (w2 : W2)
    (r : S3) : bool -> S3 -> Prop :=
    fun br r' =>
      ub_now ub3 r' \/
      exists bs' s' w2', ext2 w2 w2' /\ P bs' s' /\ sim2 w2' s' r' /\
                (br = true \/ (bs' = bs /\ s' = s /\ r' = r /\ w2' = w2) \/
                 (bs' = true /\ outp w2' s' r')).

  Definition pushp (w2 : W2) (s : S2) (r : S3) : Prop :=
    forall (P : bool -> S2 -> Prop) bs,
      srun ang2 P bs s -> srun ang3 (pleaf P bs s w2 r) false r.

  Lemma pleaf_up P bs s w2 r r' : pleaf P bs s w2 r false r' -> pleaf P bs s w2 r true r'.
  Proof.
    intros [u | (bs' & s' & w2' & EX & p & w & _)]; [now left | right].
    exists bs', s', w2'. auto.
  Qed.

  Lemma push_step w2 s r :
    wsBK ext2 L2 oom2 ub3 ang2 ang3 sim2
      (fun w s r => F2 sim2 w s r /\ (outp w s r /\ pushp w s r)) w2 s r ->
    sim2 w2 s r -> pushp w2 s r.
  Proof.
    intros (Gτ & _ & Ga & _) SIM P bs A.
    assert (CONT : forall s1, srun ang2 P true s1 ->
              forall br r' w2', ext2 w2 w2' ->
                (br = true /\ sim2 w2' s1 r') \/
                (F2 sim2 w2' s1 r' /\ (outp w2' s1 r' /\ pushp w2' s1 r')) ->
                srun ang3 (pleaf P bs s w2 r) br r').
    { intros s1 A1 br r' w2' EX [[-> w] | (w & o & pp)].
      - eapply srun_mono; [| apply srun_true; eapply push_gen; [exact A1 | exact w]].
        intros b0 r0 [-> [u | (bs' & s' & w2'' & EX' & p & w')]]; [now left | right].
        exists bs', s', w2''. split; [eapply ext2_trans; eauto | auto].
      - eapply srun_mono;
          [| eapply srun_any; [| exact (pp P true A1)]; intros ?; apply pleaf_up].
        intros b0 r0 [u | (bs' & s' & w2'' & EX' & p & w' &
                           [e | [(e1 & e2 & e3 & e4) | (e1 & o')]])];
          [now left | right; exists bs', s', w2'' ..].
        + split; [eapply ext2_trans; eauto | auto].
        + subst. split; [exact EX | split; [exact p | split; [exact w' |]]].
          right. right. auto.
        + split; [eapply ext2_trans; eauto | split; [exact p | split; [exact w' |]]].
          right. right. auto. }
    destruct A as [bs s p | bs s s1 TR A1 | bs s Z e k AN TR Hk].
    - apply sr_done. right. exists bs, s, w2.
      split; [apply ext2_refl | split; [exact p | split; [exact SIM |]]]. right. left. auto.
    - eapply srun_bind; [exact (Gτ s1 TR) |].
      intros br r' [u | (w2' & EX & [[e w] | w])].
      + apply sr_done. now left.
      + apply (CONT _ A1 br r' w2' EX); auto.
      + apply (CONT _ A1 br r' w2' EX); auto.
    - eapply srun_bind; [exact (Ga Z e k AN TR) |].
      intros br r' [u | (w2' & x & EX & [[e' w] | w])].
      + apply sr_done. now left.
      + apply (CONT _ (Hk x) br r' w2' EX); auto.
      + apply (CONT _ (Hk x) br r' w2' EX); auto.
  Qed.

  Lemma trans_core :
    forall w2 (s : S2) (r : S3), F2 sim2 w2 s r -> outp w2 s r /\ pushp w2 s r.
  Proof.
    apply wsFK_ind' with (Q := fun w2 s r => outp w2 s r /\ pushp w2 s r).
    intros w2 s r B.
    assert (SIM : sim2 w2 s r).
    { apply wsimK_fold, wsFK_step. eapply wsBK_mono; [| | exact B]; [auto |].
      now intros ? ? ? [? _]. }
    assert (PP : pushp w2 s r) by (eapply push_step; eauto).
    split; [| exact PP].
    destruct B as (_ & _ & _ & Gr).
    enough (H : forall w1 (t : S1) a, F1 sim1 w1 t a -> a = s -> F12 Rc (w1, w2, mid s) t r)
      by (intros w1 t D12; exact (H w1 t s D12 eq_refl)).
    apply (wsFK_ind' ext1 L1 oom1 ub2 ang1 ang2 sim1
             (fun w1 (t : S1) a => a = s -> F12 Rc (w1, w2, mid s) t r)).
    intros w1 t a (Hτ & Hv & Ha & Hr) ->.
    apply wsFK_step. split; [| split; [| split]].
    - intros t' TR. eapply srun_bind; [exact (PP _ _ (Hτ t' TR)) |].
      intros br r' [u | (bs' & s' & w2' & EX2 & p & w & opt)]; [apply sr_done; now left |].
      destruct p as [u | (w1' & EX1 & [[e1 w1s] | [w1s q]])].
      + eapply srun_any; [apply kf_tau_up |].
        eapply srun_mono; [| exact (ub_now_sim _ _ _ w u)]. intros ? ? u'. now left.
      + apply sr_done. right. exists (w1', w2', mid s'). split; [split; assumption |].
        destruct opt as [-> | [(e2 & _) | (_ & o)]].
        * left. split; [reflexivity | exists s'; auto].
        * subst. discriminate.
        * right. apply o. now apply wsimK_unfold.
      + apply sr_done. right.
        destruct opt as [-> | [(_ & -> & -> & ->) | (_ & o)]].
        * exists (w1', w2', mid s'). split; [split; assumption |].
          left. split; [reflexivity |]. exists s'.
          split; [reflexivity | split; [now apply wsimK_fold | exact w]].
        * exists (w1', w2, mid s). split; [split; assumption |].
          right. exact (q eq_refl).
        * exists (w1', w2', mid s'). split; [split; assumption |].
          right. exact (o _ _ w1s).
    - intros l t' NT NR NA TR.
      eapply srun_bind; [exact (PP _ _ (Hv l t' NT NR NA TR)) |].
      intros br r' [u | (bs' & s' & w2' & EX2 & p & w & _)]; [apply sr_done; now left |].
      destruct p as [u | [o | (w1' & l' & s2 & EX1 & T & HL & NA' & w1s)]].
      + eapply srun_any; [auto |].
        eapply srun_mono; [| exact (ub_now_sim _ _ _ w u)]. intros ? ? u'. now left.
      + apply sr_done. right. now left.
      + apply wsimK_unfold in w. destruct w as [(_ & Gv & _)].
        eapply srun_any; [auto |].
        eapply srun_mono;
          [| exact (Gv l' s2 (at_not_tau _ _ _ _ HL NT) (at_not_rcv _ _ _ _ HL) NA' T)].
        intros b0 r0 [u | [o | (w2'' & l'' & r2 & EX2' & T' & HL' & NA'' & w2s)]].
        * now left.
        * right. left. eapply at_oom; eauto.
        * right. right. exists (w1', w2'', mid s2), l'', r2.
          split; [split; [exact EX1 | eapply ext2_trans; eauto] |].
          split; [exact T' | split; [eapply at_comp; eauto | split; [exact NA'' |]]].
          exists s2. auto.
    - intros Z e k AN TR. eapply srun_bind; [exact (PP _ _ (Ha Z e k AN TR)) |].
      intros br r' [u | (bs' & s' & w2' & EX2 & p & w & opt)]; [apply sr_done; now left |].
      destruct p as [u | (w1' & x & EX1 & [[e1 w1s] | [w1s q]])].
      + eapply srun_any; [apply kf_ang_up |].
        eapply srun_mono; [| exact (ub_now_sim _ _ _ w u)]. intros ? ? u'. now left.
      + apply sr_done. right. exists (w1', w2', mid s'), x. split; [split; assumption |].
        destruct opt as [-> | [(e2 & _) | (_ & o)]].
        * left. split; [reflexivity | exists s'; auto].
        * subst. discriminate.
        * right. apply o. now apply wsimK_unfold.
      + apply sr_done. right.
        destruct opt as [-> | [(_ & -> & -> & ->) | (_ & o)]].
        * exists (w1', w2', mid s'), x. split; [split; assumption |].
          left. split; [reflexivity |]. exists s'.
          split; [reflexivity | split; [now apply wsimK_fold | exact w]].
        * exists (w1', w2, mid s), x. split; [split; assumption |].
          right. exact (q eq_refl).
        * exists (w1', w2', mid s'), x. split; [split; assumption |].
          right. exact (o _ _ w1s).
    - intros l t' RCV TR.
      destruct (Hr l t' RCV TR) as [UB | [(l' & s2 & w1' & TR' & HL) ALL]].
      + left. eapply reaches_ub_sim; eauto.
      + assert (RCV' : is_rcv l') by (eapply krcv_rcv; eauto).
        destruct (Gr l' s2 RCV' TR') as [UB | [(l'' & r2 & w2' & TR'' & HL') ALL']];
          [now left |].
        right. split.
        * exists l'', r2, (w1', w2', None). split; [exact TR'' |].
          destruct HL as [A B e f x y w1'' K1]. dependent destruction HL'.
          constructor. cbn. exists B, f, y.
          split; [eapply mid_rcv; eauto | auto].
        * intros l3 r3 w3 TR3 HL3.
          destruct HL3 as [A3 B3 e3 g3 x3 z3 w3 K]. cbn in K.
          destruct K as (Zm & fm & ym & M & K1 & K2 & EN).
          destruct w3 as [[w1'' w2''] m'']. cbn in K1, K2, EN. subst m''.
          destruct s as [u | Z0 f0 k0]; cbn in M; [discriminate M |].
          dependent destruction M.
          assert (TRm : trans (rcv fm ym) (Passive fm k0) (Active (k0 ym)))
            by apply trans_rcv.
          (* the source follows this answer of the middle tree too *)
          destruct (Gr (rcv fm ym) _ I TRm) as [UB | [_ ALLm]];
            [exfalso; eapply rcv_no_ub; eauto |].
          exists (Active (k0 ym)). cbn. split; [reflexivity |]. split.
          -- apply (ALL _ _ _ TRm). now constructor.
          -- apply (ALLm _ _ _ TR3). now constructor.
  Qed.

  (** The composite of two simulations, at the pair of their worlds. *)
  Theorem wsimK_trans w1 w2 (t : S1) (s : S2) (r : S3) :
    sim1 w1 t s -> sim2 w2 s r -> sim12 (w1, w2, mid s) t r.
  Proof.
    intros H12 H23.
    assert (HR : Rc (w1, w2, mid s) t r) by (exists s; cbn; auto).
    clear H12 H23. revert HR. generalize (w1, w2, mid s). clear w1 w2 s.
    revert t r. unfold wsimK at 1. coinduction R CIH.
    intros t r [[w1 w2] m] (s & M & H12 & H23). cbn in M, H12, H23. subst m. cbn.
    apply wsimK_unfold in H12, H23.
    eapply wsFK_mono; [| eapply (proj1 (trans_core _ _ _ H23)); exact H12].
    intros ? ? ?. now apply CIH.
  Qed.

End TransK.
