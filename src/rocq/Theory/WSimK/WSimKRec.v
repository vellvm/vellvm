(** The knot of the calls is monotone for the
    simulation indexed by a world.

    [wsim_interp_mrecS] of the ctrees library (Interp/WSimRec.v) with a
    world.  The body of a call is related from the world of the call,
    and returns in the world that the relation on answers allows for
    the call: the continuation goes on there. *)

From Stdlib Require Import Program.Equality.
From Coinduction Require Import all.
From ExtLib Require Import Structures.Monad.
From ITree Require Import Basics.Basics Core.Subevent Indexed.Sum.
From CTree Require Import
  CTree Eq Eq.Main.Epsilon Eq.WBisim Eq.WSim Interp.WSimRec.
From Vellvm Require Import Theory.WSimK.WSimK.

Import CoindNotations.
Import CTree.
Import CTreeNotations.

Section MonoK.
  Context {D1 D2 E1 E2 B1 B2 : Type -> Type} {X Y W : Type}.
  Variable ext : W -> W -> Prop.
  Hypothesis ext_refl : forall w, ext w w.
  Hypothesis ext_trans : forall w1 w2 w3, ext w1 w2 -> ext w2 w3 -> ext w1 w3.
  Variable L1 : @klrel (D1 +' E1) (D2 +' E2) X Y W.
  Variable L2 : @klrel E1 E2 X Y W.
  Variable oom1 : forall Z, (D1 +' E1) Z -> Prop.
  Variable ub1 : forall Z, (D2 +' E2) Z -> Prop.
  Variable oom2 : forall Z, E1 Z -> Prop.
  Variable ub2 : forall Z, E2 Z -> Prop.
  Variable ctx1 : D1 ~> ctree (D1 +' E1) B1.
  Variable ctx2 : D2 ~> ctree (D2 +' E2) B2.

  Abbreviation wsimL1 L :=
    (wsimK ext L oom1 ub1 (@no_ang (D1 +' E1)) (@no_ang (D2 +' E2))).
  Abbreviation wsim1 := (wsimL1 L1).
  Abbreviation wsF2 := (wsFK ext L2 oom2 ub2 (@no_ang E1) (@no_ang E2)).

  (* what the body of a call asked at [w] returns: an answer that [L1]
     allows from [w], in the world it leads to *)
  Definition call_ans (w : W) {Z Z'} (d : D1 Z) (d' : D2 Z') : W -> rel Z Z' :=
    fun w' x y => KRrcv L1 w (inl1 d) (inl1 d') x y w'.

  Hypothesis H_ret : forall w x y, KRR L1 w x y -> KRR L2 w x y.
  Hypothesis H_call : forall w Z Z' (d : D1 Z) (f : (D2 +' E2) Z'),
      KRask L1 w (inl1 d) f -> exists d', f = inl1 d'.
  Hypothesis H_ext : forall w Z Z' (e : E1 Z) (f : (D2 +' E2) Z'),
      KRask L1 w (inr1 e) f -> exists f', f = inr1 f' /\ KRask L2 w e f'.
  Hypothesis H_rcv : forall w Z Z' (e : E1 Z) (f : E2 Z') x y w',
      KRrcv L1 w (inr1 e) (inr1 f) x y w' <-> KRrcv L2 w e f x y w'.
  Hypothesis H_body : forall w Z Z' (d : D1 Z) (d' : D2 Z'),
      KRask L1 w (inl1 d) (inl1 d') ->
      wsimL1 (upd_klrel L1 (call_ans w d d')) w
        (Active (ctx1 _ d)) (Active (ctx2 _ d')).
  Hypothesis H_oom_call : forall Z (d : D1 Z), ~ oom1 _ (inl1 d).
  Hypothesis H_oom : forall Z (e : E1 Z), oom1 _ (inr1 e) -> oom2 _ e.
  Hypothesis H_ub_call : forall Z (d : D2 Z), ~ ub1 _ (inl1 d).
  Hypothesis H_ub : forall Z (f : E2 Z), ub1 _ (inr1 f) -> ub2 _ f.

  Let I1 := @interp_mrecS _ _ _ ctx1 X.
  Let I2 := @interp_mrecS _ _ _ ctx2 Y.

  Lemma ub_now_mrecK (s1 : ctree (D2 +' E2) B2 Y) r :
    ub_now ub1 (Active s1) ->
    sub (Active (I2 s1)) r ->
    ub_now ub2 r.
  Proof.
    intros (l & s2 & TR & UB) SUB.
    destruct l as [| Z f | |]; try contradiction. cbn in UB.
    destruct (trans_ask_inv TR) as (g & EQ). rewrite EQ in TR.
    destruct f as [d | f]; [now apply H_ub_call in UB |].
    eexists (ask f), _. split.
    - apply SUB. apply trans_ext_interp_mrecS. exact TR.
    - cbn. now apply H_ub.
  Qed.

  (* the continuations of two related events *)
  Lemma passive_invK w {Z Z'} (e : (D1 +' E1) Z) (f : (D2 +' E2) Z')
    (k : Z -> ctree (D1 +' E1) B1 X) (g : Z' -> ctree (D2 +' E2) B2 Y) :
    wsim1 w (Passive e k) (Passive f g) ->
    forall x, (exists y w', KRrcv L1 w e f x y w') /\
         forall y w', KRrcv L1 w e f x y w' -> wsim1 w' (Active (k x)) (Active (g y)).
  Proof.
    intros SIM x. apply wsimK_unfold in SIM.
    destruct SIM as [(_ & _ & _ & Kr)].
    destruct (Kr (rcv e x) (Active (k x)) I (trans_rcv e k x))
      as [UB | [(l' & s2 & w' & TR & HL) ALL]].
    - now apply reaches_ub_passive in UB.
    - split.
      + apply trans_passive_inv' in TR as (y & _ & ->).
        dependent destruction HL. now exists y, w'.
      + intros y w'' HXY. apply (ALL (rcv f y) (Active (g y)) w''); [apply trans_rcv |].
        now constructor.
  Qed.

  Definition mrec_relK (w : W) (a : S E1 B1 X) (b : S E2 B2 Y) : Prop :=
    (exists (t0 : ctree (D1 +' E1) B1 X) (s0 : ctree (D2 +' E2) B2 Y),
        wsim1 w (Active t0) (Active s0) /\
        sub a (Active (I1 t0)) /\ sub (Active (I2 s0)) b)
    \/ (exists Z Z' (e : E1 Z) (f : E2 Z')
          (k : Z -> ctree (D1 +' E1) B1 X) (g : Z' -> ctree (D2 +' E2) B2 Y),
          (forall x, exists y w', KRrcv L2 w e f x y w') /\
          (forall x y w', KRrcv L2 w e f x y w' -> wsim1 w' (Active (k x)) (Active (g y))) /\
          Seq a (Passive e (fun x => Guard (I1 (k x)))) /\
          Seq b (Passive f (fun y => Guard (I2 (g y))))).

  Lemma mrec_wsFK :
    forall w a b,
      wsFK ext L1 oom1 ub1 (@no_ang (D1 +' E1)) (@no_ang (D2 +' E2)) wsim1 w a b ->
    forall (t0 : ctree (D1 +' E1) B1 X) (s0 : ctree (D2 +' E2) B2 Y),
    a = Active t0 -> b = Active s0 ->
    wsF2 mrec_relK w (Active (I1 t0)) (Active (I2 s0)).
  Proof.
    apply (@wsFK_ind' _ _ _ _ _ _ _ ext L1 oom1 ub1
             (@no_ang (D1 +' E1)) (@no_ang (D2 +' E2)) wsim1
             (fun w a b => forall (t0 : ctree (D1 +' E1) B1 X)
                          (s0 : ctree (D2 +' E2) B2 Y),
                  a = Active t0 -> b = Active s0 ->
                  wsF2 mrec_relK w (Active (I1 t0)) (Active (I2 s0)))).
    intros w a b (Hτ & Hv & _ & _) t0 s0 -> ->.
    apply wsFK_step. split; [| split; [| split]].
    - intros u TR. apply trans_interp_mrecS_inv in TR
        as [(v & _ & abs & _) | [(t' & TRt & _ & SUBu)
            | [(Z & d & k & TRa & _ & SUBu) | (Z & e & k & _ & abs & _)]]].
      + discriminate abs.
      + (* a silent step of the tree *)
        eapply srun_bind;
          [eapply (srun_interp_mrecS ctx2); [exact (Hτ (Active t') TRt) | reflexivity] |].
        intros b r (s1 & p & SUB). destruct p as [u0 | (w' & EX & [[e wi] | [wi q]])].
        * apply sr_done. left. eapply ub_now_mrecK; eauto.
        * apply sr_done. right. exists w'. split; [exact EX |]. left. split; [exact e |].
          left. exists t', s1. auto.
        * apply sr_done. right. exists w'. split; [exact EX |]. right.
          eapply wsFK_sub_l; [exact SUBu |]. eapply wsFK_sub_r; [| exact SUB].
          exact (q t' s1 eq_refl eq_refl).
      + (* a call *)
        eapply srun_bind;
          [eapply (srun_interp_mrecS ctx2);
           [exact (Hv (ask (inl1 d)) (Passive (inl1 d) k) ltac:(discriminate)
                     (fun F : False => F) (fun F : False => F) TRa)
           | reflexivity] |].
        intros b r (s1 & p & SUB).
        destruct p as [u0 | [OOM | (w' & l' & s2 & EX & TR' & HL & _ & SIM)]].
        * apply sr_done. left. eapply ub_now_mrecK; eauto.
        * now apply H_oom_call in OOM.
        * dependent destruction HL. rename HR into HA.
          destruct (H_call _ _ _ _ _ HA) as (d' & ->).
          destruct (trans_ask_inv TR') as (g & EQ). rewrite EQ in TR'.
          eapply wsimK_Seq_r in SIM; [| exact EQ].
          pose proof (HK := passive_invK _ _ _ _ _ SIM).
          assert (SIMB : wsim1 w' (Active (CTree.bind (ctx1 _ d) k))
                           (Active (CTree.bind (ctx2 _ d') g))).
          { eapply wsimK_bind with (SS := call_ans w' d d');
              [exact ext_trans | | now apply H_body].
            intros w'' x y HXY. now apply (HK x). }
          eapply sr_tau;
            [apply SUB; apply trans_call_interp_mrecS; exact TR' |].
          apply sr_done. right. exists w'. split; [exact EX |]. left.
          split; [reflexivity |].
          left. exists (CTree.bind (ctx1 _ d) k), (CTree.bind (ctx2 _ d') g).
          split; [exact SIMB | split; [exact SUBu | apply sub_guard_r]].
      + discriminate abs.
    - intros l u NT NR NA TR. apply trans_interp_mrecS_inv in TR
        as [(v & TRv & -> & EQu) | [(t' & _ & abs & _)
            | [(Z & d & k & _ & abs & _) | (Z & e & k & TRa & -> & EQu)]]].
      + (* a value *)
        eapply srun_bind;
          [eapply (srun_interp_mrecS ctx2);
           [exact (Hv (val v) (Active Stuck) ltac:(discriminate)
                     (fun F : False => F) (fun F : False => F) TRv)
           | reflexivity] |].
        intros b r (s1 & p & SUB).
        destruct p as [u0 | [[] | (w' & l' & s2 & EX & TR' & HL & _ & _)]].
        * apply sr_done. left. eapply ub_now_mrecK; eauto.
        * apply sr_done. right. right. dependent destruction HL.
          exists w', (val y), (Active Stuck).
          split; [exact EX |]. split; [| split; [| split]].
          -- apply SUB. eapply trans_val_interp_mrecS; exact TR'.
          -- constructor. now apply H_ret.
          -- exact (fun F : False => F).
          -- left. exists Stuck, Stuck.
             split; [| split].
             ++ apply wsimK_is_stuck. intros l0 u0 T.
                now apply trans_stuck_inv in T.
             ++ intros l0 u0 T. rewrite EQu in T.
                now apply trans_stuck_inv in T.
             ++ intros l0 u0 T. unfold I2 in T.
                rewrite unfold_interp_mrecS in T. cbn in T.
                now apply trans_stuck_inv in T.
      + now elim NT.
      + now elim NT.
      + (* an event that is not a call *)
        eapply srun_bind;
          [eapply (srun_interp_mrecS ctx2);
           [exact (Hv (ask (inr1 e)) (Passive (inr1 e) k) ltac:(discriminate)
                     (fun F : False => F) (fun F : False => F) TRa)
           | reflexivity] |].
        intros b r (s1 & p & SUB).
        destruct p as [u0 | [OOM | (w' & l' & s2 & EX & TR' & HL & _ & SIM)]].
        * apply sr_done. left. eapply ub_now_mrecK; eauto.
        * apply sr_done. right. left. cbn. now apply H_oom.
        * dependent destruction HL. rename HR into HA.
          destruct (H_ext _ _ _ _ _ HA) as (f' & -> & HA').
          destruct (trans_ask_inv TR') as (g & EQ). rewrite EQ in TR'.
          eapply wsimK_Seq_r in SIM; [| exact EQ].
          pose proof (HK := passive_invK _ _ _ _ _ SIM).
          apply sr_done. right. right.
          exists w', (ask f'), (Passive f' (fun y => Guard (I2 (g y)))).
          split; [exact EX |]. split; [| split; [| split]].
          -- apply SUB. apply trans_ext_interp_mrecS. exact TR'.
          -- now constructor.
          -- exact (fun F : False => F).
          -- right. exists _, _, e, f', k, g.
             split; [| split; [| split; [exact EQu | reflexivity]]].
             ++ intros x. destruct (HK x) as [(y & w'' & HY) _].
                exists y, w''. now apply H_rcv.
             ++ intros x y w'' HXY. apply (HK x). now apply H_rcv.
    - intros Z0 e0 k0 [].
    - intros l u RCV TR. exfalso. destruct l; try contradiction.
      now apply trans_rcv_active_inv in TR.
  Qed.

  Theorem wsimK_interp_mrecS w
    (t : ctree (D1 +' E1) B1 X) (s : ctree (D2 +' E2) B2 Y) :
    wsim1 w (Active t) (Active s) ->
    wsimK ext L2 oom2 ub2 (@no_ang E1) (@no_ang E2) w
      (Active (interp_mrecS ctx1 t)) (Active (interp_mrecS ctx2 s)).
  Proof.
    intros SIM.
    assert (HR : mrec_relK w (Active (I1 t)) (Active (I2 s))).
    { left. exists t, s. repeat split; auto using sub_refl. }
    revert HR. fold I1 I2.
    generalize (Active (I1 t)) as a, (Active (I2 s)) as b.
    clear t s SIM. revert w. unfold wsimK at 1. coinduction R CIH.
    intros w a b HR. cbn.
    eapply wsFK_mono with (R := mrec_relK); [intros ? ? ? ?; now apply CIH |].
    destruct HR as [(t0 & s0 & SIM & SUBa & SUBb)
                   | (Z & Z' & e & f & k & g & EX & ALL & EQa & EQb)].
    - eapply wsFK_sub_l; [exact SUBa |]. eapply wsFK_sub_r; [| exact SUBb].
      eapply mrec_wsFK; [apply wsimK_unfold, SIM | reflexivity..].
    - eapply wsFK_Seq_l; [symmetry; exact EQa |].
      eapply wsFK_Seq_r; [| symmetry; exact EQb].
      apply wsFK_step. split; [| split; [| split]].
      + intros t' TR. apply trans_passive_inv' in TR as (x & _ & abs).
        discriminate abs.
      + intros l t' NT NR NA TR. apply trans_passive_inv' in TR as (x & _ & ->).
        now elim NR.
      + intros Z0 e0 k0 [].
      + intros l t' RCV TR. apply trans_passive_inv' in TR as (x & EQ & ->).
        right. split.
        * destruct (EX x) as (y & w' & HY).
          exists (rcv f y), (Active (Guard (I2 (g y)))), w'.
          split; [apply (trans_rcv f (fun y => Guard (I2 (g y)))) | now constructor].
        * intros l' s2 w' T HL. apply trans_passive_inv' in T as (y & EQ' & ->).
          dependent destruction HL.
          left. exists (k x), (g y).
          split; [now apply ALL | split].
          -- eapply sub_trans; [apply sub_Seq, EQ | apply sub_guard_l].
          -- eapply sub_trans; [apply sub_guard_r | apply sub_Seq; symmetry; exact EQ'].
  Qed.

End MonoK.
