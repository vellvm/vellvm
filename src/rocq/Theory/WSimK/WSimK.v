(** A simulation indexed by a world.

    [wsim] of the ctrees library with one more index.  The label
    relation reads the world; the proof may move to a later world at
    the end of each run of the source; an answer of the environment
    moves the world as the label relation says.  At the world [unit]
    this is [wsim] (WSimKForget.v). *)

From Stdlib Require Import Program.Equality.
From Coinduction Require Import all.
From CTree Require Import CTree Eq Eq.WBisim Eq.WSim.

Import CoindNotations.
Import CTree.
Import CTreeNotations.

Section Kripke.
  (* target: [E], [C], [X]; source: [F], [D], [Y] *)
  Context {E F C D : Type -> Type} {X Y : Type}.
  Context {W : Type}.
  Variable ext : W -> W -> Prop.

  (* questions and results are related at a world; an answer is related
     from the world of its question to the world the run goes on in *)
  Record klrel :=
    { KRR : W -> rel X Y;
      KRask : W -> forall [A B], E A -> F B -> Prop;
      KRrcv : W -> forall [A B] (e : E A) (f : F B), A -> B -> W -> Prop }.

  Variable L : klrel.
  Variable oom : forall Z, E Z -> Prop.
  Variable ub : forall Z, F Z -> Prop.
  Variable angt : forall Z, E Z -> Prop.
  Variable angs : forall Z, F Z -> Prop.

  (* the labels that are not answers, at [w] *)
  Definition at_world (w : W) : @lrel E F X Y :=
    {| RR := KRR L w; Rask := KRask L w;
       Rrcv := fun A B (_ : E A) (_ : F B) (_ : A) (_ : B) => False |}.

  Variant krcv (w : W) : @label E X -> @label F Y -> W -> Prop :=
  | krcv_intro A B (e : E A) (f : F B) x y w' :
      KRrcv L w e f x y w' -> krcv w (rcv e x) (rcv f y) w'.

  Definition kf_tau (R Wi : W -> S E C X -> S F D Y -> Prop) (w : W) (t' : S E C X) :
    bool -> S F D Y -> Prop :=
    fun b s' => ub_now ub s' \/
             exists w', ext w w' /\ ((b = true /\ R w' t' s') \/ Wi w' t' s').

  Definition kf_vis (R : W -> S E C X -> S F D Y -> Prop) (w : W) (l : @label E X)
    (t' : S E C X) : bool -> S F D Y -> Prop :=
    fun _ s1 => ub_now ub s1 \/ oom_label oom l \/
             exists w' l' s2, ext w w' /\ trans l' s1 s2 /\ build_rel (at_world w') l l' /\
                         ~ angs_label angs l' /\ R w' t' s2.

  Definition kf_ang (R Wi : W -> S E C X -> S F D Y -> Prop) (w : W) {Z}
    (k : Z -> ctree E C X) : bool -> S F D Y -> Prop :=
    fun b s' => ub_now ub s' \/
             exists w' x, ext w w' /\
                     ((b = true /\ R w' (Active (k x)) s') \/ Wi w' (Active (k x)) s').

  Definition wsBK (R Wi : W -> S E C X -> S F D Y -> Prop)
    (w : W) (t : S E C X) (s : S F D Y) : Prop :=
    (forall t', trans τ t t' -> srun angs (kf_tau R Wi w t') false s) /\
    (forall l t', l <> τ -> ~ is_rcv l -> ~ angt_label angt l -> trans l t t' ->
             srun angs (kf_vis R w l t') false s) /\
    (forall Z (e : E Z) k, angt _ e -> trans (ask e) t (Passive e k) ->
                      srun angs (kf_ang R Wi w k) false s) /\
    (forall l t', is_rcv l -> trans l t t' ->
             reaches_ub ub angs s \/
             ((exists l' s2 w', trans l' s s2 /\ krcv w l l' w') /\
              (forall l' s2 w', trans l' s s2 -> krcv w l l' w' -> R w' t' s2))).

  #[warnings="-register-all"]
  Inductive wsFK (R : W -> S E C X -> S F D Y -> Prop)
    (w : W) (t : S E C X) (s : S F D Y) : Prop :=
  | wsFK_step : wsBK R (wsFK R) w t s -> wsFK R w t s.

  Lemma wsBK_mono (R R' Wi Wi' : W -> S E C X -> S F D Y -> Prop) :
    (forall w t s, R w t s -> R' w t s) -> (forall w t s, Wi w t s -> Wi' w t s) ->
    forall w t s, wsBK R Wi w t s -> wsBK R' Wi' w t s.
  Proof.
    intros HR HW w t s (Hτ & Hv & Ha & Hr). split; [| split; [| split]].
    - intros t' TR. eapply srun_mono; [| exact (Hτ t' TR)].
      intros b s' [u | (w' & EX & [[e r] | wi])];
        [now left | right; exists w'; split; [exact EX | left; auto]
         | right; exists w'; split; [exact EX | right; auto]].
    - intros l t' NT NR NA TR. eapply srun_mono; [| exact (Hv l t' NT NR NA TR)].
      intros b s1 [u | [o | (w' & l' & s2 & EX & T & HL & NAs & r)]];
        [now left | right; now left | right; right; eauto 10].
    - intros Z e k AN TR. eapply srun_mono; [| exact (Ha Z e k AN TR)].
      intros b s' [u | (w' & x & EX & [[e' r] | wi])];
        [now left | right; exists w', x; split; [exact EX | left; auto]
         | right; exists w', x; split; [exact EX | right; auto]].
    - intros l t' RCV TR. destruct (Hr l t' RCV TR) as [u | [EX ALL]];
        [now left | right; split; [exact EX | intros; eauto]].
  Qed.

  (* induction on the inductive case, through the runs *)
  Lemma wsFK_ind' R (Q : W -> S E C X -> S F D Y -> Prop) :
    (forall w t s, wsBK R (fun w t s => wsFK R w t s /\ Q w t s) w t s -> Q w t s) ->
    forall w t s, wsFK R w t s -> Q w t s.
  Proof.
    intros H. fix IH 4. intros w t s [(Hτ & Hv & Ha & Hr)].
    apply H. split; [| split; [| split]].
    - intros t' TR. generalize (Hτ t' TR). generalize false. generalize s.
      fix G 3. intros s0 b A.
      destruct A as [b s0 p | b s0 s1 TR1 A' | b s0 Z e k AN TRa Hk].
      + apply sr_done. destruct p as [u | (w' & EX & [r | wi])].
        * now left.
        * right. exists w'. split; [exact EX | now left].
        * right. exists w'. split; [exact EX |]. right. split; [exact wi | exact (IH _ _ _ wi)].
      + eapply sr_tau; [exact TR1 | exact (G _ _ A')].
      + eapply sr_ang; [exact AN | exact TRa |]. intros x. exact (G _ _ (Hk x)).
    - exact Hv.
    - intros Z e k AN TR. generalize (Ha Z e k AN TR). generalize false.
      generalize s.
      fix G 3. intros s0 b A.
      destruct A as [b s0 p | b s0 s1 TR1 A' | b s0 Z' e' k' AN' TRa Hk].
      + apply sr_done. destruct p as [u | (w' & x & EX & [r | wi])].
        * now left.
        * right. exists w', x. split; [exact EX | now left].
        * right. exists w', x. split; [exact EX |]. right. split; [exact wi | exact (IH _ _ _ wi)].
      + eapply sr_tau; [exact TR1 | exact (G _ _ A')].
      + eapply sr_ang; [exact AN' | exact TRa |]. intros x. exact (G _ _ (Hk x)).
    - exact Hr.
  Qed.

  Lemma wsFK_mono (R R' : W -> S E C X -> S F D Y -> Prop) :
    (forall w t s, R w t s -> R' w t s) ->
    forall w t s, wsFK R w t s -> wsFK R' w t s.
  Proof.
    intros HR. apply wsFK_ind'. intros w t s B. apply wsFK_step.
    eapply wsBK_mono; [exact HR | | exact B]. now intros ? ? ? [_ ?].
  Qed.

  Program Definition wsK : mon (W -> S E C X -> S F D Y -> Prop) :=
    {| body R w t s := wsFK R w t s |}.
  Next Obligation. eapply wsFK_mono; eauto. Qed.

  (* the simulation, at a world *)
  Definition wsimK := gfp wsK.

  Hypothesis ext_refl : forall w, ext w w.
  Hypothesis ext_trans : forall w1 w2 w3, ext w1 w2 -> ext w2 w3 -> ext w1 w3.

  Lemma wsimK_unfold w t s : wsimK w t s -> wsFK wsimK w t s.
  Proof. intros H. apply (gfp_pfp wsK) in H. exact H. Qed.

  Lemma wsimK_fold w t s : wsFK wsimK w t s -> wsimK w t s.
  Proof. intros H. apply (gfp_fp wsK). exact H. Qed.

  Lemma wsFK_ub R w t s : reaches_ub ub angs s -> wsFK R w t s.
  Proof.
    intros UB. apply wsFK_step. split; [| split; [| split]].
    - intros. eapply srun_mono; [| exact UB]. intros b s' u. now left.
    - intros. eapply srun_mono; [| exact UB]. intros b s' u. now left.
    - intros. eapply srun_mono; [| exact UB]. intros b s' u. now left.
    - intros. now left.
  Qed.

  Lemma kf_tau_up R Wi w t' s : kf_tau R Wi w t' false s -> kf_tau R Wi w t' true s.
  Proof.
    intros [u | (w' & EX & [[abs _] | wi])];
      [now left | discriminate | right; exists w'; split; [exact EX | now right]].
  Qed.

  Lemma kf_ang_up R Wi w Z (k : Z -> ctree E C X) s :
    kf_ang R Wi w k false s -> kf_ang R Wi w k true s.
  Proof.
    intros [u | (w' & x & EX & [[abs _] | wi])];
      [now left | discriminate | right; exists w', x; split; [exact EX | now right]].
  Qed.

  Lemma krcv_rcv w l l' w' : krcv w l l' w' -> is_rcv l'.
  Proof. intros []. exact I. Qed.

  Lemma rcv_active_absurdK (t : ctree F D Y) l u :
    is_rcv l -> trans l (Active t) u -> False.
  Proof.
    intros RCV TR. destruct l; try contradiction.
    now apply trans_rcv_active_inv in TR.
  Qed.

  Lemma wsFK_src_tau R w t s s1 : trans τ s s1 -> wsFK R w t s1 -> wsFK R w t s.
  Proof.
    intros TR [(Hτ & Hv & Ha & Hr)]. apply wsFK_step. split; [| split; [| split]].
    - intros t' T. eapply sr_tau; [exact TR |].
      eapply srun_up; [apply kf_tau_up | exact (Hτ t' T)].
    - intros l t' NT NR NA T. eapply sr_tau; [exact TR |].
      eapply srun_up; [| exact (Hv l t' NT NR NA T)]. auto.
    - intros Z e k AN T. eapply sr_tau; [exact TR |].
      eapply srun_up; [apply kf_ang_up | exact (Ha Z e k AN T)].
    - intros l t' RCV T. destruct (Hr l t' RCV T) as [U | [(l' & s2 & w' & T' & HL) _]].
      + left. eapply sr_tau; [exact TR |]. eapply srun_up; [| exact U]. auto.
      + exfalso. destruct (trans_τ_inv TR) as (u & EQ). rewrite EQ in T'.
        eapply rcv_active_absurdK; [eapply krcv_rcv; eauto | exact T'].
  Qed.

  Lemma wsFK_src_ang R w t s Z (e : F Z) k :
    angs _ e -> trans (ask e) s (Passive e k) ->
    (forall x, wsFK R w t (Active (k x))) -> wsFK R w t s.
  Proof.
    intros AN TR H. apply wsFK_step. split; [| split; [| split]].
    - intros t' T. eapply sr_ang; [exact AN | exact TR |]. intros x.
      destruct (H x) as [(Hτ & _)].
      eapply srun_up; [apply kf_tau_up | exact (Hτ t' T)].
    - intros l t' NT NR NA T. eapply sr_ang; [exact AN | exact TR |]. intros x.
      destruct (H x) as [(_ & Hv & _)].
      eapply srun_up; [| exact (Hv l t' NT NR NA T)]. auto.
    - intros Z' e' k' AN' T. eapply sr_ang; [exact AN | exact TR |]. intros x.
      destruct (H x) as [(_ & _ & Ha & _)].
      eapply srun_up; [apply kf_ang_up | exact (Ha Z' e' k' AN' T)].
    - intros l t' RCV T. left. eapply sr_ang; [exact AN | exact TR |]. intros x.
      destruct (H x) as [(_ & _ & _ & Hr)].
      destruct (Hr l t' RCV T) as [U | [(l' & s2 & w' & T' & HL) _]].
      + eapply srun_up; [| exact U]. auto.
      + exfalso. eapply rcv_active_absurdK; [eapply krcv_rcv; eauto | exact T'].
  Qed.

  (* the source runs first *)
  Lemma wsFK_srun_r R w t b s :
    srun angs (fun _ s' => ub_now ub s' \/ wsFK R w t s') b s -> wsFK R w t s.
  Proof.
    induction 1 as [b s [u | wi] | b s s1 TR _ IH | b s Z e k AN TR _ IH].
    - apply wsFK_ub. apply sr_done. exact u.
    - exact wi.
    - eapply wsFK_src_tau; eauto.
    - eapply wsFK_src_ang; eauto.
  Qed.

  (* a source with more transitions, and no other answer to receive *)
  Lemma wsFK_sub_r_gen R :
    forall w t a, wsFK R w t a ->
    forall s, sub a s ->
         ((exists l u, is_rcv l /\ trans l a u) ->
          forall l u, is_rcv l -> trans l s u -> trans l a u) ->
         wsFK R w t s.
  Proof.
    apply (@wsFK_ind' R (fun w t a =>
      forall s, sub a s ->
           ((exists l u, is_rcv l /\ trans l a u) ->
            forall l u, is_rcv l -> trans l s u -> trans l a u) ->
           wsFK R w t s)).
    intros w t a (Hτ & Hv & Ha & Hr) s SUB HR.
    apply wsFK_step. split; [| split; [| split]].
    - intros t' T. eapply srun_start; [exact SUB | | | exact (Hτ t' T)].
      + intros [u | (w' & EX & [[abs _] | [wi q]])].
        * left. eapply ub_now_sub; eauto.
        * discriminate.
        * right. exists w'. split; [exact EX |]. right. exact (q s SUB HR).
      + intros b s0 [u | (w' & EX & [r | [wi _]])];
          [now left | right; exists w'; split; [exact EX | now left]
           | right; exists w'; split; [exact EX | now right]].
    - intros l t' NT NR NA T.
      eapply srun_start; [exact SUB | | | exact (Hv l t' NT NR NA T)].
      + intros [u | [o | (w' & l' & s2 & EX & T' & HL & NA' & r)]].
        * left. eapply ub_now_sub; eauto.
        * right. now left.
        * right. right. exists w', l', s2. auto.
      + auto.
    - intros Z e k AN T. eapply srun_start; [exact SUB | | | exact (Ha Z e k AN T)].
      + intros [u | (w' & x & EX & [[abs _] | [wi q]])].
        * left. eapply ub_now_sub; eauto.
        * discriminate.
        * right. exists w', x. split; [exact EX |]. right. exact (q s SUB HR).
      + intros b s0 [u | (w' & x & EX & [r | [wi _]])];
          [now left | right; exists w', x; split; [exact EX | now left]
           | right; exists w', x; split; [exact EX | now right]].
    - intros l t' RCV T.
      destruct (Hr l t' RCV T) as [U | [(l' & s2 & w' & T' & HL) ALL]].
      + left. eapply reaches_ub_sub; eauto.
      + right. assert (RCV' : is_rcv l') by (eapply krcv_rcv; eauto). split.
        * exists l', s2, w'. auto.
        * intros l'' s3 w'' T'' HL'. apply (ALL l'' s3 w''); [| exact HL'].
          apply HR; [eauto | eapply krcv_rcv; eauto | exact T''].
  Qed.

  Lemma wsFK_Seq_r R w t s s0 : wsFK R w t s -> Seq s s0 -> wsFK R w t s0.
  Proof.
    intros H EQ. eapply wsFK_sub_r_gen; [exact H | now apply sub_Seq |].
    intros _ l u _ TR. now rewrite EQ.
  Qed.

  Lemma wsFK_sub_r R w (s' : ctree F D Y) t s :
    wsFK R w t (Active s') -> sub (Active s') s -> wsFK R w t s.
  Proof.
    intros H SUB. eapply wsFK_sub_r_gen; [exact H | exact SUB |].
    intros (l & u & RCV & TR). exfalso. eapply rcv_active_absurdK; eauto.
  Qed.

  Lemma wsFK_sub_l R w t t' r : sub t' t -> wsFK R w t r -> wsFK R w t' r.
  Proof.
    intros SUB [(Hτ & Hv & Ha & Hr)]. apply wsFK_step. split; [| split; [| split]].
    - intros u T. exact (Hτ u (SUB _ _ T)).
    - intros l u NT NR NA T. exact (Hv l u NT NR NA (SUB _ _ T)).
    - intros Z e k AN T. exact (Ha Z e k AN (SUB _ _ T)).
    - intros l u RCV T. exact (Hr l u RCV (SUB _ _ T)).
  Qed.

  Lemma wsFK_Seq_l R w t t' r : Seq t t' -> wsFK R w t r -> wsFK R w t' r.
  Proof. intros EQ. apply wsFK_sub_l, sub_Seq. now symmetry. Qed.

  Lemma wsimK_Seq_r w t s s0 : Seq s s0 -> wsimK w t s -> wsimK w t s0.
  Proof.
    intros EQ SIM. apply wsimK_fold. eapply wsFK_Seq_r; [| exact EQ].
    now apply wsimK_unfold.
  Qed.

  Lemma wsFK_ooms R w t s : ooms oom angt t -> wsFK R w t s.
  Proof.
    intros H. revert w. induction H as [t Hτ IH Hv]. intros w.
    apply wsFK_step. split; [| split; [| split]].
    - intros t' TR. apply sr_done. right. exists w. split; [apply ext_refl |].
      right. now apply IH.
    - intros l t' NT NR NA TR. apply sr_done. right. left. now apply (Hv l t').
    - intros Z e k AN TR.
      destruct (Hv (ask e) _ ltac:(discriminate) TR) as [_ NA]. now elim NA.
    - intros l t' RCV TR. exfalso.
      assert (NT : l <> τ) by (intros ->; exact RCV).
      destruct (Hv _ _ NT TR) as [O _]. destruct l; contradiction.
  Qed.

  Lemma wsimK_is_stuck w t s : is_stuck t -> wsimK w t s.
  Proof.
    intros ST. apply wsimK_fold, wsFK_step.
    split; [| split; [| split]]; intros; exfalso; eapply ST; eauto.
  Qed.

  (* a tree that does not wait for an answer is related at every earlier
     world: none of its steps reads the world it starts in *)
  Lemma wsFK_earlier R w w' (t : ctree E C X) s :
    ext w w' -> wsFK R w' (Active t) s -> wsFK R w (Active t) s.
  Proof.
    intros EX [(Hτ & Hv & Ha & Hr)]. apply wsFK_step. split; [| split; [| split]].
    - intros t' T. eapply srun_mono; [| exact (Hτ t' T)].
      intros b s' [u | (w'' & EX' & H)]; [now left | right; exists w''].
      split; [eapply ext_trans; eauto | exact H].
    - intros l t' NT NR NA T. eapply srun_mono; [| exact (Hv l t' NT NR NA T)].
      intros b s' [u | [o | (w'' & l' & s2 & EX' & H)]];
        [now left | right; now left | right; right; exists w'', l', s2].
      split; [eapply ext_trans; eauto | exact H].
    - intros Z e k AN T. eapply srun_mono; [| exact (Ha Z e k AN T)].
      intros b s' [u | (w'' & x & EX' & H)]; [now left | right; exists w'', x].
      split; [eapply ext_trans; eauto | exact H].
    - intros l t' RCV T. exfalso. destruct l; try contradiction.
      now apply trans_rcv_active_inv in T.
  Qed.

End Kripke.

(** ** Bind

    The prefix returns in the world it has reached, and the continuation
    starts there. *)
Definition upd_klrel {E F X Y X' Y' W} (L : @klrel E F X Y W) (SS : W -> rel X' Y') :
  @klrel E F X' Y' W :=
  {| KRR := SS; KRask := KRask L; KRrcv := KRrcv L |}.

Section BindK.
  Context {E F C D : Type -> Type} {X Y X' Y' W : Type}.
  Variable ext : W -> W -> Prop.
  Hypothesis ext_refl : forall w, ext w w.
  Hypothesis ext_trans : forall w1 w2 w3, ext w1 w2 -> ext w2 w3 -> ext w1 w3.
  Variable L : @klrel E F X' Y' W.
  Variable SS : W -> rel X Y.
  Variable oom : forall Z, E Z -> Prop.
  Variable ub : forall Z, F Z -> Prop.
  Variable angt : forall Z, E Z -> Prop.
  Variable angs : forall Z, F Z -> Prop.
  Variable k : X -> ctree E C X'.
  Variable k' : Y -> ctree F D Y'.

  Let Lp : @klrel E F X Y W := upd_klrel L SS.

  Lemma same_label_at w (l0 : @label E X) (l : @label E X') (l' : @label F Y) :
    same_label l0 l -> build_rel (at_world Lp w) l0 l' ->
    exists l'' : @label F Y', same_label l' l'' /\ build_rel (at_world L w) l l''.
  Proof.
    intros SL HL. destruct SL; dependent destruction HL.
    - exists τ. split; constructor.
    - exists (ask f). split; constructor. exact HR.
    - destruct HR.
  Qed.

  Lemma same_label_krcv w w' (l0 : @label E X) (l : @label E X') (l' : @label F Y) :
    same_label l0 l -> krcv Lp w l0 l' w' ->
    exists l'' : @label F Y', same_label l' l'' /\ krcv L w l l'' w'.
  Proof.
    intros SL HL. destruct SL; dependent destruction HL.
    exists (rcv f y). split; constructor. exact H.
  Qed.

  Lemma same_label_krcv_inv w w' (l0 : @label E X) (l : @label E X')
    (l0' : @label F Y) (l' : @label F Y') :
    same_label l0 l -> same_label l0' l' -> krcv L w l l' w' -> krcv Lp w l0 l0' w'.
  Proof.
    intros SL SL' HL. destruct SL; destruct SL'; dependent destruction HL.
    constructor. exact H.
  Qed.

  Section Gen.
  Variable R0 : W -> S E C X' -> S F D Y' -> Prop.

  Definition bind_cloK (w : W) (t : S E C X') (r : S F D Y') : Prop :=
    (exists st ss, wsimK ext Lp oom ub angt angs w st ss /\
              Seq t (bindS st k) /\ Seq r (bindS ss k'))
    \/ R0 w t r.
  Let Rb := bind_cloK.

  Hypothesis Hk : forall w x y, SS w x y ->
      wsFK ext L oom ub angt angs Rb w (Active (k x)) (Active (k' y)).

  Lemma wsFK_bind_ret (R1 : W -> S E C X -> S F D Y -> Prop) w st ss x :
    (forall l t', l <> τ -> ~ is_rcv l -> ~ angt_label angt l -> trans l st t' ->
             srun angs (kf_vis ext Lp oom ub angs R1 w l t') false ss) ->
    trans (val x) st (Active Stuck) ->
    wsFK ext L oom ub angt angs Rb w (Active (k x)) (bindS ss k').
  Proof.
    intros Hv TRx. eapply wsFK_srun_r.
    eapply srun_mono;
      [| apply srun_bindS;
         exact (Hv (val x) _ ltac:(discriminate) (fun F : False => F)
                  (fun F : False => F) TRx)].
    intros b r (s1 & p & ->).
    destruct p as [u | [[] | (w' & l' & s2 & EX & T & HL & _ & _)]].
    - left. now apply ub_now_bindS.
    - right. dependent destruction HL.
      destruct s1 as [t1 | Z e g];
        [| exfalso; apply trans_passive_inv' in T as (? & _ & abs); inv abs].
      rewrite (trans_val_inv' T) in T.
      eapply wsFK_earlier; [exact ext_trans | exact EX |].
      eapply wsFK_sub_r; [apply Hk; eassumption |].
      intros l u TRu. cbn. eapply trans_bind_r; eauto.
  Qed.

  Lemma wsFK_bind :
    forall w st ss,
      wsFK ext Lp oom ub angt angs (wsimK ext Lp oom ub angt angs) w st ss ->
      wsFK ext L oom ub angt angs Rb w (bindS st k) (bindS ss k').
  Proof.
    apply wsFK_ind'. intros w st ss (Hτ & Hv & Ha & Hr).
    assert (RETURN : forall x, trans (val x) st (Active Stuck) ->
                          wsFK ext L oom ub angt angs Rb w (Active (k x)) (bindS ss k'))
      by (intros; eapply wsFK_bind_ret; eauto).
    apply wsFK_step. split; [| split; [| split]].
    - intros u TR. apply trans_bindS_inv in TR
        as [(l0 & st2 & SL & TR & EQ) | (x & TRx & TR)].
      + inversion SL; subst.
        eapply srun_mono; [| apply srun_bindS; exact (Hτ st2 TR)].
        intros b r (s' & p & ->). destruct p as [u0 | (w' & EX & [[e wi] | [wi q]])].
        * left. now apply ub_now_bindS.
        * right. exists w'. split; [exact EX |]. left. split; [exact e |].
          left. exists st2, s'.
          split; [exact wi | split; [exact EQ | reflexivity]].
        * right. exists w'. split; [exact EX |]. right.
          eapply wsFK_Seq_l; [symmetry; exact EQ | exact q].
      + destruct (RETURN x TRx) as [(Kτ & _)]. exact (Kτ u TR).
    - intros l u NT NR NA TR. apply trans_bindS_inv in TR
        as [(l0 & st2 & SL & TR & EQ) | (x & TRx & TR)].
      + assert (NT0 : l0 <> τ) by (intros ->; inversion SL; subst; now apply NT).
        assert (NR0 : ~ is_rcv l0) by (destruct SL; auto).
        assert (NA0 : ~ angt_label angt l0) by (destruct SL; auto).
        eapply srun_mono; [| apply srun_bindS; exact (Hv l0 st2 NT0 NR0 NA0 TR)].
        intros b r (s' & p & ->).
        destruct p as [u0 | [o | (w' & l' & s2 & EX & T & HL & NA' & wi)]].
        * left. now apply ub_now_bindS.
        * right. left. destruct SL; exact o.
        * right. right. destruct (@same_label_at _ _ _ _ SL HL) as (l'' & SL' & HL').
          exists w', l'', (bindS s2 k').
          split; [exact EX |].
          split; [eapply trans_bindS_l; eassumption | split; [exact HL' | split]].
          -- destruct SL'; exact NA'.
          -- left. exists st2, s2.
             split; [exact wi | split; [exact EQ | reflexivity]].
      + destruct (RETURN x TRx) as [(_ & Kv & _)]. exact (Kv l u NT NR NA TR).
    - intros Z e kk AN TR. apply trans_bindS_inv in TR
        as [(l0 & st2 & SL & TR & EQ) | (x & TRx & TR)].
      + dependent destruction SL.
        destruct (trans_ask_inv TR) as (g & EQ2). rewrite EQ2 in TR, EQ.
        cbn in EQ. dependent destruction EQ.
        eapply srun_mono; [| apply srun_bindS; exact (Ha Z e g AN TR)].
        intros b r (s' & p & ->).
        destruct p as [u0 | (w' & x & EX & [[e1 wi] | [wi q]])].
        * left. now apply ub_now_bindS.
        * right. exists w', x. split; [exact EX |]. left. split; [exact e1 |]. left.
          exists (Active (g x)), s'.
          split; [exact wi | split; [constructor; apply EQ | reflexivity]].
        * right. exists w', x. split; [exact EX |]. right.
          eapply wsFK_Seq_l; [| exact q].
          symmetry. constructor. apply EQ.
      + destruct (RETURN x TRx) as [(_ & _ & Ka & _)]. exact (Ka Z e kk AN TR).
    - intros l u RCV TR. apply trans_bindS_inv in TR
        as [(l0 & st2 & SL & TR & EQ) | (x & TRx & TR)].
      + assert (RCV0 : is_rcv l0) by (destruct SL; auto).
        destruct (Hr l0 st2 RCV0 TR) as [UB | [(l' & ss2 & w' & TR' & HL) ALL]].
        * left. now apply reaches_ub_bindS.
        * right. destruct (@same_label_krcv _ _ _ _ _ SL HL) as (l'' & SL' & HL'). split.
          -- exists l'', (bindS ss2 k'), w'.
             split; [eapply trans_bindS_l; eassumption | exact HL'].
          -- intros l3 r3 w3 TR3 HL3.
             apply trans_bindS_inv in TR3
                 as [(l03 & ss3 & SL3 & TR3 & EQ3) | (y & TRy & TR3)].
             ++ left. exists st2, ss3. split; [| split; [exact EQ | exact EQ3]].
                apply (ALL l03 ss3 w3);
                  [exact TR3 | exact (@same_label_krcv_inv _ _ _ _ _ _ SL SL3 HL3)].
             ++ exfalso. destruct l; try contradiction.
                dependent destruction HL3.
                now apply trans_rcv_active_inv in TR3.
      + destruct (RETURN x TRx) as [(_ & _ & _ & Kr)]. exact (Kr l u RCV TR).
  Qed.

  End Gen.

  Let Rb := bind_cloK (wsimK ext L oom ub angt angs).

  Theorem wsimK_bindS_gen w (st : S E C X) (ss : S F D Y) :
    (forall w x y, SS w x y ->
            wsFK ext L oom ub angt angs Rb w (Active (k x)) (Active (k' y))) ->
    wsimK ext Lp oom ub angt angs w st ss ->
    wsimK ext L oom ub angt angs w (bindS st k) (bindS ss k').
  Proof.
    intros Hk SIM.
    assert (HR : Rb w (bindS st k) (bindS ss k')).
    { left. exists st, ss. split; [exact SIM | split; reflexivity]. }
    revert HR. generalize (bindS st k) as t, (bindS ss k') as r.
    clear st ss SIM. revert w. unfold wsimK at 1. coinduction R CIH.
    intros w t r [(st & ss & SIM & EQ & EQ') | SIM]; cbn.
    - eapply wsFK_Seq_l; [symmetry; exact EQ |].
      eapply wsFK_Seq_r; [| symmetry; exact EQ'].
      eapply wsFK_mono; [| eapply wsFK_bind; [exact Hk | apply wsimK_unfold, SIM]].
      intros ? ? ? ?. now apply CIH.
    - eapply wsFK_mono; [| apply wsimK_unfold, SIM].
      intros ? ? ? ?. apply CIH. now right.
  Qed.

  (* the continuations are related in every world the prefix returns in *)
  Theorem wsimK_bind w (t : ctree E C X) (s : ctree F D Y) :
    (forall w x y, SS w x y ->
              wsimK ext L oom ub angt angs w (Active (k x)) (Active (k' y))) ->
    wsimK ext Lp oom ub angt angs w (Active t) (Active s) ->
    wsimK ext L oom ub angt angs w (Active (t >>= k)) (Active (s >>= k')).
  Proof.
    intros Hk. apply (@wsimK_bindS_gen w (Active t) (Active s)). intros w0 x y HS.
    eapply wsFK_mono; [| apply wsimK_unfold, Hk, HS]. intros ? ? ? ?. now right.
  Qed.

End BindK.

(** ** Results are in a later world

    When every answer leads to a later world, and the proof moves to
    later worlds only, a tree related at [w] returns in a world later
    than [w].  "Later" is [later]: it holds what the proof may do
    ([ext], which is equality before interpretation) and where an
    answer may lead. *)
Section Later.
  Context {E F C D : Type -> Type} {X Y W : Type}.
  Variable ext later : W -> W -> Prop.
  Hypothesis later_refl : forall w, later w w.
  Hypothesis later_trans : forall w1 w2 w3, later w1 w2 -> later w2 w3 -> later w1 w3.
  Hypothesis ext_later : forall w w', ext w w' -> later w w'.
  Variable L : @klrel E F X Y W.
  Hypothesis rcv_later : forall w A B (e : E A) (f : F B) x y w',
      KRrcv L w e f x y w' -> later w w'.
  Variable oom : forall Z, E Z -> Prop.
  Variable ub : forall Z, F Z -> Prop.
  Variable angt : forall Z, E Z -> Prop.
  Variable angs : forall Z, F Z -> Prop.

  (* the results, in a world later than [w0] *)
  Definition from_world (w0 : W) : @klrel E F X Y W :=
    upd_klrel L (fun w x y => later w0 w /\ KRR L w x y).

  Lemma krcv_from w0 w l l' w' : krcv L w l l' w' -> krcv (from_world w0) w l l' w'.
  Proof. intros [A B e f x y w1 H]. constructor. exact H. Qed.

  Lemma krcv_from_inv w0 w l l' w' : krcv (from_world w0) w l l' w' -> krcv L w l l' w'.
  Proof. intros [A B e f x y w1 H]. constructor. exact H. Qed.

  Lemma at_world_from w0 w l l' :
    later w0 w -> build_rel (at_world L w) l l' -> build_rel (at_world (from_world w0) w) l l'.
  Proof.
    intros LT HL. destruct HL; constructor; try assumption. split; assumption.
  Qed.

  Lemma wsFK_later w0 (R : W -> S E C X -> S F D Y -> Prop) :
    (forall w t s, later w0 w -> wsimK ext L oom ub angt angs w t s -> R w t s) ->
    forall w t s,
      wsFK ext L oom ub angt angs (wsimK ext L oom ub angt angs) w t s ->
      later w0 w ->
      wsFK ext (from_world w0) oom ub angt angs R w t s.
  Proof.
    intros HR.
    apply (@wsFK_ind' _ _ _ _ _ _ _ ext L oom ub angt angs (wsimK ext L oom ub angt angs)
             (fun w t s => later w0 w ->
                        wsFK ext (from_world w0) oom ub angt angs R w t s)).
    intros w t s (Hτ & Hv & Ha & Hr) LT.
    apply wsFK_step. split; [| split; [| split]].
    - intros t' TR. eapply srun_mono; [| exact (Hτ t' TR)].
      intros b s' [u | (w' & EX & H)]; [now left | right; exists w'].
      assert (LT' : later w0 w') by (eapply later_trans; eauto).
      split; [exact EX |]. destruct H as [[e r] | [_ q]];
        [left; split; [exact e | now apply HR] | right; now apply q].
    - intros l t' NT NR NA TR. eapply srun_mono; [| exact (Hv l t' NT NR NA TR)].
      intros b s1 [u | [o | (w' & l' & s2 & EX & T & HL & NAs & r)]];
        [now left | right; now left | right; right].
      assert (LT' : later w0 w') by (eapply later_trans; eauto).
      exists w', l', s2. split; [exact EX |]. split; [exact T |].
      split; [now apply at_world_from |]. split; [exact NAs | now apply HR].
    - intros Z e k AN TR. eapply srun_mono; [| exact (Ha Z e k AN TR)].
      intros b s' [u | (w' & x & EX & H)]; [now left | right; exists w', x].
      assert (LT' : later w0 w') by (eapply later_trans; eauto).
      split; [exact EX |]. destruct H as [[e' r] | [_ q]];
        [left; split; [exact e' | now apply HR] | right; now apply q].
    - intros l t' RCV TR. destruct (Hr l t' RCV TR) as [u | [(l' & s2 & w' & T & HL) ALL]];
        [now left | right; split].
      + exists l', s2, w'. split; [exact T | now apply krcv_from].
      + intros l'' s3 w'' T' HL'. apply krcv_from_inv in HL'. apply HR.
        * destruct HL' as [A B e f x y w1 H]. eapply later_trans; [exact LT |].
          eapply rcv_later; exact H.
        * now apply (ALL l'' s3 w'').
  Qed.

  Lemma wsimK_later_gen w0 : forall w (t : S E C X) (s : S F D Y),
    later w0 w ->
    wsimK ext L oom ub angt angs w t s ->
    wsimK ext (from_world w0) oom ub angt angs w t s.
  Proof.
    unfold wsimK at 2. coinduction R CIH. intros w t s LT SIM. cbn.
    eapply wsFK_later; [| apply wsimK_unfold, SIM | exact LT].
    intros w2 t2 s2 LT2 SIM2. now apply CIH.
  Qed.

  Theorem wsimK_later w (t : S E C X) (s : S F D Y) :
    wsimK ext L oom ub angt angs w t s ->
    wsimK ext (from_world w) oom ub angt angs w t s.
  Proof. apply wsimK_later_gen, later_refl. Qed.

End Later.

(** ** Proof rules *)
Section RulesK.
  Context {E F C D : Type -> Type} {X Y W : Type}.
  Variable ext : W -> W -> Prop.
  Hypothesis ext_refl : forall w, ext w w.
  Variable L : @klrel E F X Y W.
  Variable oom : forall Z, E Z -> Prop.
  Variable ub : forall Z, F Z -> Prop.
  Variable angt : forall Z, E Z -> Prop.
  Variable angs : forall Z, F Z -> Prop.

  Abbreviation wsimR := (wsimK ext L oom ub angt angs).
  Abbreviation wsFR := (wsFK ext L oom ub angt angs).

  Lemma wsimK_ub w (t : S E C X) (s : S F D Y) : reaches_ub ub angs s -> wsimR w t s.
  Proof. intros. now apply wsimK_fold, wsFK_ub. Qed.

  Lemma wsimK_Seq_l w (t t' : S E C X) (s : S F D Y) :
    Seq t t' -> wsimR w t s -> wsimR w t' s.
  Proof.
    intros EQ SIM. apply wsimK_fold. eapply wsFK_Seq_l; [exact EQ |].
    now apply wsimK_unfold.
  Qed.

  Lemma wsimK_sub_l w (t t' : S E C X) (s : S F D Y) :
    sub t' t -> wsimR w t s -> wsimR w t' s.
  Proof.
    intros SUB SIM. apply wsimK_fold. eapply wsFK_sub_l; [exact SUB |].
    now apply wsimK_unfold.
  Qed.

  Lemma wsimK_sub_r w (s' : ctree F D Y) (t : S E C X) (s : S F D Y) :
    wsimR w t (Active s') -> sub (Active s') s -> wsimR w t s.
  Proof.
    intros SIM SUB. apply wsimK_fold. eapply wsFK_sub_r; [| exact SUB].
    now apply wsimK_unfold.
  Qed.

  Lemma wsimK_stuck_Seq w (t' : S E C X) (s : S F D Y) :
    Seq t' (Active Stuck) -> wsimR w t' s.
  Proof.
    intros EQ. apply wsimK_is_stuck. intros l u T. rewrite EQ in T.
    now apply trans_stuck_inv in T.
  Qed.

  (* values, at the current world *)
  Lemma wsimK_ret w (x : X) (y : Y) :
    KRR L w x y -> wsimR w (Active (Ret x : ctree E C X)) (Active (Ret y : ctree F D Y)).
  Proof.
    intros HR. apply wsimK_fold, wsFK_step. split; [| split; [| split]].
    - intros t' TR. apply trans_ret_inv' in TR as [_ abs]. discriminate abs.
    - intros l t' NT NR NA TR. apply trans_ret_inv' in TR as [EQ ->].
      apply sr_done. right. right. exists w, (val y), (Active Stuck).
      split; [apply ext_refl |].
      split; [apply trans_ret | split; [now constructor | split]].
      + exact (fun F : False => F).
      + now apply wsimK_stuck_Seq.
    - intros Z e k AN TR. apply trans_ret_inv' in TR as [_ abs]. discriminate abs.
    - intros l t' RCV TR. apply trans_ret_inv' in TR as [_ ->]. destruct RCV.
  Qed.

  Lemma wsimK_guard_l w (t : ctree E C X) (s : S F D Y) :
    wsimR w (Active t) s -> wsimR w (Active (Guard t)) s.
  Proof. apply wsimK_sub_l, sub_guard_l. Qed.

  Lemma wsimK_guard_r w (t : S E C X) (s : ctree F D Y) :
    wsimR w t (Active s) -> wsimR w t (Active (Guard s)).
  Proof. intros SIM. eapply wsimK_sub_r; [exact SIM | apply sub_guard_r]. Qed.

  (* choices: all those of the target, one of the source *)
  Lemma wsimK_br_l w {Z} (c : C Z) (k : Z -> ctree E C X) (s : S F D Y) :
    (forall x, wsimR w (Active (k x)) s) -> wsimR w (Active (Br c k)) s.
  Proof.
    intros H. apply wsimK_fold, wsFK_step. split; [| split; [| split]].
    - intros t' TR. apply trans_br_inv in TR as (n & TR).
      pose proof (H n) as Hn. apply wsimK_unfold in Hn. destruct Hn as [(Hτ & _)]. exact (Hτ t' TR).
    - intros l t' NT NR NA TR. apply trans_br_inv in TR as (n & TR).
      pose proof (H n) as Hn. apply wsimK_unfold in Hn. destruct Hn as [(_ & Hv & _)]. exact (Hv l t' NT NR NA TR).
    - intros Z0 e k0 AN TR. apply trans_br_inv in TR as (n & TR).
      pose proof (H n) as Hn. apply wsimK_unfold in Hn. destruct Hn as [(_ & _ & Ha & _)]. exact (Ha Z0 e k0 AN TR).
    - intros l t' RCV TR. apply trans_br_inv in TR as (n & TR).
      pose proof (H n) as Hn. apply wsimK_unfold in Hn. destruct Hn as [(_ & _ & _ & Hr)]. exact (Hr l t' RCV TR).
  Qed.

  Lemma wsimK_br_r w {Z} (c : D Z) (k : Z -> ctree F D Y) (t : S E C X) x :
    wsimR w t (Active (k x)) -> wsimR w t (Active (Br c k)).
  Proof.
    intros SIM. eapply wsimK_sub_r; [exact SIM |].
    intros l u TR. eapply trans_br; exact TR.
  Qed.

  (* events: every answer of the target has a related one, in some
     world; the continuations are related for every pair of related
     answers, in the world the answer leads to *)
  Lemma wsimK_passive w {Z Z'} (e : E Z) (f : F Z')
    (k : Z -> ctree E C X) (k' : Z' -> ctree F D Y) :
    (forall x, exists y w', KRrcv L w e f x y w') ->
    (forall x y w', KRrcv L w e f x y w' -> wsimR w' (Active (k x)) (Active (k' y))) ->
    wsimR w (Passive e k) (Passive f k').
  Proof.
    intros EX ALL. apply wsimK_fold, wsFK_step. split; [| split; [| split]].
    - intros t' TR. apply trans_passive_inv' in TR as (x & _ & abs).
      discriminate abs.
    - intros l t' NT NR NA TR. apply trans_passive_inv' in TR as (x & _ & ->).
      now elim NR.
    - intros Z0 e0 k0 AN TR. apply trans_passive_inv' in TR as (x & _ & abs).
      discriminate abs.
    - intros l t' RCV TR. apply trans_passive_inv' in TR as (x & EQ & ->).
      right. split.
      + destruct (EX x) as (y & w' & HY). exists (rcv f y), (Active (k' y)), w'.
        split; [apply trans_rcv | now constructor].
      + intros l' s2 w' T HL. apply trans_passive_inv' in T as (y & EQ' & ->).
        dependent destruction HL.
        eapply wsimK_Seq_l; [symmetry; exact EQ |].
        eapply wsimK_Seq_r; [symmetry; exact EQ' |]. now apply ALL.
  Qed.

  Lemma wsimK_event w {Z Z'} (e : E Z) (f : F Z')
    (k : Z -> ctree E C X) (k' : Z' -> ctree F D Y) :
    KRask L w e f -> ~ angt _ e -> ~ angs _ f ->
    (forall x, exists y w', KRrcv L w e f x y w') ->
    (forall x y w', KRrcv L w e f x y w' -> wsimR w' (Active (k x)) (Active (k' y))) ->
    wsimR w (Active (Vis e k)) (Active (Vis f k')).
  Proof.
    intros HA NAt NAs EX ALL. apply wsimK_fold, wsFK_step.
    split; [| split; [| split]].
    - intros t' TR. apply trans_vis_inv' in TR as [_ abs]. discriminate abs.
    - intros l t' NT NR NA TR. apply trans_vis_inv' in TR as [EQ ->].
      apply sr_done. right. right. exists w, (ask f), (Passive f k').
      split; [apply ext_refl |].
      split; [apply trans_ask | split; [now constructor | split; [exact NAs |]]].
      eapply wsimK_Seq_l; [symmetry; exact EQ | now apply wsimK_passive].
    - intros Z0 e0 k0 AN TR. apply trans_vis_inv' in TR as [_ abs].
      dependent destruction abs. now apply NAt in AN.
    - intros l t' RCV TR. apply trans_vis_inv' in TR as [_ ->]. destruct RCV.
  Qed.

  (* the cuts *)
  Lemma wsimK_oom w {Z} (e : E Z) (k : Z -> ctree E C X) (s : S F D Y) :
    oom _ e -> ~ angt _ e -> wsimR w (Active (Vis e k)) s.
  Proof.
    intros OOM NAt. apply wsimK_fold, wsFK_step. split; [| split; [| split]].
    - intros t' TR. apply trans_vis_inv' in TR as [_ abs]. discriminate abs.
    - intros l t' NT NR NA TR. apply trans_vis_inv' in TR as [_ ->].
      apply sr_done. right. now left.
    - intros Z0 e0 k0 AN TR. apply trans_vis_inv' in TR as [_ abs].
      dependent destruction abs. now apply NAt in AN.
    - intros l t' RCV TR. apply trans_vis_inv' in TR as [_ ->]. destruct RCV.
  Qed.

  Lemma wsimK_ub_vis w {Z} (f : F Z) (k' : Z -> ctree F D Y) (t : S E C X) :
    ub _ f -> wsimR w t (Active (Vis f k')).
  Proof.
    intros UB. apply wsimK_ub, sr_done. exists (ask f), (Passive f k').
    split; [apply trans_ask | exact UB].
  Qed.

End RulesK.

(** ** More rules: steps, angelic events, an earlier world *)
Section MoreRulesK.
  Context {E F C D : Type -> Type} {X Y W : Type}.
  Variable ext : W -> W -> Prop.
  Hypothesis ext_refl : forall w, ext w w.
  Hypothesis ext_trans : forall w1 w2 w3, ext w1 w2 -> ext w2 w3 -> ext w1 w3.
  Variable L : @klrel E F X Y W.
  Variable oom : forall Z, E Z -> Prop.
  Variable ub : forall Z, F Z -> Prop.
  Variable angt : forall Z, E Z -> Prop.
  Variable angs : forall Z, F Z -> Prop.

  Abbreviation wsimR := (wsimK (C := C) (D := D) ext L oom ub angt angs).

  (* a tree that is not waiting for an answer, at an earlier world *)
  Lemma wsimK_earlier w w' (t : ctree E C X) s :
    ext w w' -> wsimR w' (Active t) s -> wsimR w (Active t) s.
  Proof.
    intros EX SIM. apply wsimK_fold. eapply wsFK_earlier; [exact ext_trans | exact EX |].
    now apply wsimK_unfold.
  Qed.

  (* a step on both sides *)
  Lemma wsimK_step w (t : ctree E C X) (s : ctree F D Y) :
    wsimR w (Active t) (Active s) -> wsimR w (Active (Step t)) (Active (Step s)).
  Proof.
    intros SIM. apply wsimK_fold, wsFK_step. split; [| split; [| split]].
    - intros u TR. apply trans_step_inv' in TR as [EQ _].
      eapply sr_tau; [apply trans_step |]. apply sr_done. right.
      exists w. split; [apply ext_refl |]. left. split; [reflexivity |].
      eapply wsimK_Seq_l; [symmetry; exact EQ | exact SIM].
    - intros l u NT NR NA TR. apply trans_step_inv' in TR as [_ ->]. now elim NT.
    - intros Z e k AN TR. apply trans_step_inv' in TR as [_ abs]. discriminate abs.
    - intros l u RCV TR. apply trans_step_inv' in TR as [_ ->]. destruct RCV.
  Qed.

  (* a step of the target alone: the source stays *)
  Lemma wsimK_step_l w (t : ctree E C X) (s : S F D Y) :
    wsimR w (Active t) s -> wsimR w (Active (Step t)) s.
  Proof.
    intros SIM. apply wsimK_fold, wsFK_step. split; [| split; [| split]].
    - intros u TR. apply trans_step_inv' in TR as [EQ _].
      apply sr_done. right. exists w. split; [apply ext_refl |]. right.
      eapply wsFK_Seq_l; [symmetry; exact EQ | now apply wsimK_unfold].
    - intros l u NT NR NA TR. apply trans_step_inv' in TR as [_ ->]. now elim NT.
    - intros Z e k AN TR. apply trans_step_inv' in TR as [_ abs]. discriminate abs.
    - intros l u RCV TR. apply trans_step_inv' in TR as [_ ->]. destruct RCV.
  Qed.

  (* a step of the source alone *)
  Lemma wsimK_step_r w (t : S E C X) (s : ctree F D Y) :
    wsimR w t (Active s) -> wsimR w t (Active (Step s)).
  Proof.
    intros SIM. apply wsimK_fold. eapply wsFK_src_tau; [apply trans_step |].
    now apply wsimK_unfold.
  Qed.

  (* an angelic event of the source: every answer *)
  Lemma wsimK_ang_r w {Z} (f : F Z) (k' : Z -> ctree F D Y) (t : S E C X) :
    angs _ f -> (forall y, wsimR w t (Active (k' y))) -> wsimR w t (Active (Vis f k')).
  Proof.
    intros AN H. apply wsimK_fold.
    eapply wsFK_src_ang; [exact AN | apply trans_ask |].
    intros y. now apply wsimK_unfold.
  Qed.

  (* an angelic event of the target: one answer *)
  Lemma wsimK_ang_l w {Z} (e : E Z) (k : Z -> ctree E C X) (s : S F D Y) x :
    angt _ e -> wsimR w (Active (k x)) s -> wsimR w (Active (Vis e k)) s.
  Proof.
    intros AN SIM. apply wsimK_fold, wsFK_step. split; [| split; [| split]].
    - intros t' TR. apply trans_vis_inv' in TR as [_ abs]. discriminate abs.
    - intros l t' NT NR NA TR. apply trans_vis_inv' in TR as [_ ->].
      now elim NA.
    - intros Z0 e0 k0 AN0 TR. apply trans_vis_inv' in TR as [EQ abs].
      dependent destruction abs. dependent destruction EQ.
      apply sr_done. right. exists w, x. split; [apply ext_refl |]. right.
      eapply wsFK_Seq_l; [| apply wsimK_unfold, SIM].
      constructor. symmetry. apply EQ.
    - intros l t' RCV TR. apply trans_vis_inv' in TR as [_ ->]. destruct RCV.
  Qed.
End MoreRulesK.

(** ** The label relation may grow

    on results and on questions.  On answers the two relations have to
    agree: the source must be able to receive a related answer, and
    the simulation goes on from every related answer. *)
Section LabelsK.
  Context {E F C D : Type -> Type} {X Y W : Type}.
  Variable ext : W -> W -> Prop.
  Variables L1 L2 : @klrel E F X Y W.
  Variable oom : forall Z, E Z -> Prop.
  Variable ub : forall Z, F Z -> Prop.
  Variable angt : forall Z, E Z -> Prop.
  Variable angs : forall Z, F Z -> Prop.

  Hypothesis sub_RR : forall w x y, KRR L1 w x y -> KRR L2 w x y.
  Hypothesis sub_ask : forall w A B (e : E A) (f : F B), KRask L1 w e f -> KRask L2 w e f.
  Hypothesis same_rcv : forall w A B (e : E A) (f : F B) x y w',
      KRrcv L1 w e f x y w' <-> KRrcv L2 w e f x y w'.

  Lemma at_world_sub w (l : @label E X) (l' : @label F Y) :
    build_rel (at_world L1 w) l l' -> build_rel (at_world L2 w) l l'.
  Proof.
    intros H. destruct H as [| A B e f HR | A B e f x y HR | x y HR].
    - constructor.
    - constructor. eapply sub_ask. exact HR.
    - destruct HR.
    - constructor. eapply sub_RR. exact HR.
  Qed.

  Lemma wsFK_labels w (t : S E C X) (s : S F D Y) :
    wsFK ext L1 oom ub angt angs (wsimK ext L1 oom ub angt angs) w t s ->
    wsFK ext L2 oom ub angt angs (wsimK ext L1 oom ub angt angs) w t s.
  Proof.
    revert w t s.
    apply (@wsFK_ind' _ _ _ _ _ _ _ ext L1 oom ub angt angs (wsimK ext L1 oom ub angt angs)
             (fun w t s => wsFK ext L2 oom ub angt angs (wsimK ext L1 oom ub angt angs) w t s)).
    intros w t s (Hτ & Hv & Ha & Hr).
    apply wsFK_step. split; [| split; [| split]].
    - intros t' TR. eapply srun_mono; [| exact (Hτ t' TR)].
      intros b s' [U | (w' & EX & [[e r] | [wi q]])].
      + now left.
      + right. exists w'. split; [exact EX |]. left. split; [exact e | exact r].
      + right. exists w'. split; [exact EX |]. right. exact q.
    - intros l t' NT NR NA TR. eapply srun_mono; [| exact (Hv l t' NT NR NA TR)].
      intros b s1 [U | [o | (w' & l' & s2 & EX & T & HL & NAs & r)]];
        [now left | right; now left | right; right].
      exists w', l', s2. split; [exact EX |]. split; [exact T |].
      split; [apply at_world_sub; exact HL | split; [exact NAs | exact r]].
    - intros Z e k AN TR. eapply srun_mono; [| exact (Ha Z e k AN TR)].
      intros b s' [U | (w' & x & EX & [[e' r] | [wi q]])].
      + now left.
      + right. exists w', x. split; [exact EX |]. left. split; [exact e' | exact r].
      + right. exists w', x. split; [exact EX |]. right. exact q.
    - intros l t' RCV TR.
      destruct (Hr l t' RCV TR) as [U | [(l' & s2 & w' & T & HL) ALL]]; [now left | right].
      split.
      + exists l', s2, w'. split; [exact T |].
        destruct HL as [A B e f x y w' HR]. constructor. apply same_rcv. exact HR.
      + intros l'' s3 w'' T' HL'. apply (ALL _ _ w'' T').
        destruct HL' as [A B e f x y w'' HR]. constructor. apply same_rcv. exact HR.
  Qed.

  Theorem wsimK_labels w (t : S E C X) (s : S F D Y) :
    wsimK ext L1 oom ub angt angs w t s -> wsimK ext L2 oom ub angt angs w t s.
  Proof.
    revert w t s. unfold wsimK at 2. coinduction R CIH.
    intros w t s H. cbn.
    eapply wsFK_mono; [| apply wsFK_labels, wsimK_unfold; exact H].
    intros ? ? ? ?. now apply CIH.
  Qed.
End LabelsK.

(** At the world [unit], with answers related as [L] says, this is [wsim]. *)
Section Unit.
  Context {E F C D : Type -> Type} {X Y : Type}.
  Variable L : @lrel E F X Y.
  Variable oom : forall Z, E Z -> Prop.
  Variable ub : forall Z, F Z -> Prop.
  Variable angt : forall Z, E Z -> Prop.
  Variable angs : forall Z, F Z -> Prop.

  Definition unit_klrel : klrel (W := unit) (E := E) (F := F) (X := X) (Y := Y) :=
    {| KRR := fun _ => RR L; KRask := fun _ => Rask L;
       KRrcv := fun _ A B e f x y _ => Rrcv L e f x y |}.

  Definition wsim_unit : S E C X -> S F D Y -> Prop :=
    wsimK (@Logic.eq unit) unit_klrel oom ub angt angs tt.
End Unit.

(* the goals on the order of worlds that a rule leaves at the world
   [unit], where the order is equality *)
Ltac unit_ord :=
  try match goal with
      | |- forall w : unit, w = w => reflexivity
      | |- forall w1 w2 w3 : unit, w1 = w2 -> w2 = w3 -> w1 = w3 =>
          intros [] [] [] _ _; reflexivity
      end.

(* [wsimK_bind] at the world [unit]: left are the continuations, then
   the prefix *)
Tactic Notation "unit_bind" uconstr(R) :=
  eapply wsimK_bind with (SS := fun _ : unit => R); unit_ord.
