(** Loops and catching an event are monotone for
    the simulation indexed by a world.

    [wsim_iterS] (Eq/WSim.v) and [wsim_catch_ev] (Interp/WSimCatch.v)
    of the ctrees library with a world.  An iteration of a loop starts
    in the world the one before returned in.  The two selections of a
    catch agree on events related at a world, with results related at
    that world. *)

From Stdlib Require Import Program.Equality.
From Coinduction Require Import all.
From ExtLib Require Import Structures.Monad.
From ITree Require Import Basics.Basics Core.Subevent Indexed.Sum.
From CTree Require Import
  CTree Eq Eq.Main.Epsilon Eq.WBisim Eq.WSim Interp.WSimCatch.
From Vellvm Require Import Theory.WSimK.WSimK.

Import CoindNotations.
Import CTree.
Import CTreeNotations.

(** ** One step of the simulation, for proofs by coinduction *)
Section StepK.
  Context {E F C D : Type -> Type} {X Y W : Type}.
  Variable ext : W -> W -> Prop.
  Hypothesis ext_refl : forall w, ext w w.
  Variable L : @klrel E F X Y W.
  Variable oom : forall Z, E Z -> Prop.
  Variable ub : forall Z, F Z -> Prop.
  Variable angt : forall Z, E Z -> Prop.
  Variable angs : forall Z, F Z -> Prop.

  Abbreviation wsFR := (wsFK ext L oom ub angt angs).

  Lemma wsFK_ret R w (x : X) (y : Y) :
    KRR L w x y ->
    (forall t' : S E C X, Seq t' (Active Stuck) -> R w t' (Active Stuck : S F D Y)) ->
    wsFR R w (Active (Ret x)) (Active (Ret y)).
  Proof.
    intros HR HS. apply wsFK_step. split; [| split; [| split]].
    - intros t' TR. apply trans_ret_inv' in TR as [_ abs]. discriminate abs.
    - intros l t' NT NR NA TR. apply trans_ret_inv' in TR as [EQ ->].
      apply sr_done. right. right. exists w, (val y), (Active Stuck).
      split; [apply ext_refl |].
      split; [apply trans_ret | split; [now constructor | split]].
      + exact (fun F : False => F).
      + now apply HS.
    - intros Z e k AN TR. apply trans_ret_inv' in TR as [_ abs]. discriminate abs.
    - intros l t' RCV TR. apply trans_ret_inv' in TR as [_ ->]. destruct RCV.
  Qed.

  Lemma wsFK_stepS R w (t : ctree E C X) (s : ctree F D Y) :
    (forall u, Seq u (Active t) -> R w u (Active s)) ->
    wsFR R w (Active (Step t)) (Active (Step s)).
  Proof.
    intros H. apply wsFK_step. split; [| split; [| split]].
    - intros u TR. apply trans_step_inv' in TR as [EQ _].
      eapply sr_tau; [apply trans_step |]. apply sr_done. right.
      exists w. split; [apply ext_refl |]. left.
      split; [reflexivity | now apply H].
    - intros l u NT NR NA TR. apply trans_step_inv' in TR as [_ ->]. now elim NT.
    - intros Z e k AN TR. apply trans_step_inv' in TR as [_ abs]. discriminate abs.
    - intros l u RCV TR. apply trans_step_inv' in TR as [_ ->]. destruct RCV.
  Qed.
End StepK.

(** ** Loops *)
Section IterSK.
  Context {E F C D : Type -> Type} {A A' B B' W : Type}.
  Variable ext : W -> W -> Prop.
  Hypothesis ext_refl : forall w, ext w w.
  Hypothesis ext_trans : forall w1 w2 w3, ext w1 w2 -> ext w2 w3 -> ext w1 w3.
  Variable L : @klrel E F B B' W.
  Variable Ra : W -> rel A A'.
  Variable Rb : W -> rel B B'.
  Variable oom : forall Z, E Z -> Prop.
  Variable ub : forall Z, F Z -> Prop.
  Variable angt : forall Z, E Z -> Prop.
  Variable angs : forall Z, F Z -> Prop.
  Variable step : A -> ctree E C (A + B).
  Variable step' : A' -> ctree F D (A' + B').

  Hypothesis HRb : forall w b b', Rb w b b' -> KRR L w b b'.
  Hypothesis Hstep : forall w a a', Ra w a a' ->
      wsimK ext (upd_klrel L (fun w => sum_rel (Ra w) (Rb w))) oom ub angt angs w
        (Active (step a)) (Active (step' a')).

  Let kI (lr : A + B) : ctree E C B :=
        match lr with inl l => Step (iterS step l) | inr r => Ret r end.
  Let kI' (lr : A' + B') : ctree F D B' :=
        match lr with inl l => Step (iterS step' l) | inr r => Ret r end.

  Theorem wsimK_iterS w a a' :
    Ra w a a' ->
    wsimK ext L oom ub angt angs w (Active (iterS step a)) (Active (iterS step' a')).
  Proof.
    intros HA.
    eapply wsimK_Seq_l; [constructor; symmetry; apply iterS_unfold |].
    eapply wsimK_Seq_r; [constructor; symmetry; apply iterS_unfold |].
    eapply (@wsimK_bindS_gen _ _ _ _ _ _ _ _ _ ext ext_trans L
              (fun w => sum_rel (Ra w) (Rb w)) oom ub angt angs
              kI kI' w (Active (step a)) (Active (step' a')));
      [| now apply Hstep].
    intros w1 [i | r] [i' | r'] HS; try destruct HS; cbn.
    - apply wsFK_stepS; [exact ext_refl |]. intros u EQ. left.
      exists (Active (step i)), (Active (step' i')).
      split; [now apply Hstep | split].
      + rewrite EQ. constructor. apply iterS_unfold.
      + constructor. apply iterS_unfold.
    - apply wsFK_ret; [exact ext_refl | now apply HRb |].
      intros t' EQ. right. now apply wsimK_stuck_Seq.
  Qed.

End IterSK.

(** ** Catching an event *)
Section CatchK.
  Context {E1 E2 B1 B2 : Type -> Type} {X Y Exc1 Exc2 W : Type}.
  Variable ext : W -> W -> Prop.
  Variable L : @klrel E1 E2 X Y W.
  Variable RR2 : W -> rel (Exc1 + X) (Exc2 + Y).
  Variable oom : forall Z, E1 Z -> Prop.
  Variable ub : forall Z, E2 Z -> Prop.
  Variable sel1 : forall Z, E1 Z -> option Exc1.
  Variable sel2 : forall Z, E2 Z -> option Exc2.

  Abbreviation wsim1 := (wsimK ext L oom ub (@no_ang E1) (@no_ang E2)).
  Abbreviation wsF2 :=
    (wsFK ext (upd_klrel L RR2) oom ub (@no_ang E1) (@no_ang E2)).

  Hypothesis H_ret : forall w x y, KRR L w x y -> RR2 w (inr x) (inr y).
  Hypothesis H_sel : forall w Z Z' (e : E1 Z) (f : E2 Z'),
      KRask L w e f ->
      match sel1 _ e, sel2 _ f with
      | Some x, Some y => RR2 w (inl x) (inl y)
      | None, None => True
      | _, _ => False
      end.
  Hypothesis H_oom : forall Z (e : E1 Z), oom _ e -> sel1 _ e = None.
  Hypothesis H_ub : forall Z (f : E2 Z), ub _ f -> sel2 _ f = None.

  Let C1 := @catch_ev E1 B1 Exc1 sel1 X.
  Let C2 := @catch_ev E2 B2 Exc2 sel2 Y.

  Lemma ub_now_catchK (s1 : ctree E2 B2 Y) (r : S E2 B2 (Exc2 + Y)) :
    ub_now ub (Active s1) ->
    sub (Active (C2 s1)) r ->
    ub_now ub r.
  Proof.
    intros (l & s2 & TR & UB) SUB.
    destruct l as [| Z f | |]; try contradiction. cbn in UB.
    destruct (trans_ask_inv TR) as (g & EQ). rewrite EQ in TR.
    eexists (ask f), _. split.
    - apply SUB. apply trans_ev_catch_ev; [now apply H_ub | exact TR].
    - exact UB.
  Qed.

  Lemma passive_invC w {Z Z'} (e : E1 Z) (f : E2 Z')
    (k : Z -> ctree E1 B1 X) (g : Z' -> ctree E2 B2 Y) :
    wsim1 w (Passive e k) (Passive f g) ->
    forall x, (exists y w', KRrcv L w e f x y w') /\
         forall y w', KRrcv L w e f x y w' -> wsim1 w' (Active (k x)) (Active (g y)).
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

  Definition catch_relK (w : W) (a : S E1 B1 (Exc1 + X)) (b : S E2 B2 (Exc2 + Y)) : Prop :=
    (exists (t0 : ctree E1 B1 X) (s0 : ctree E2 B2 Y),
        wsim1 w (Active t0) (Active s0) /\
        sub a (Active (C1 t0)) /\ sub (Active (C2 s0)) b)
    \/ (exists Z Z' (e : E1 Z) (f : E2 Z')
          (k : Z -> ctree E1 B1 X) (g : Z' -> ctree E2 B2 Y),
          (forall x, exists y w', KRrcv L w e f x y w') /\
          (forall x y w', KRrcv L w e f x y w' -> wsim1 w' (Active (k x)) (Active (g y))) /\
          Seq a (Passive e (fun x => Guard (C1 (k x)))) /\
          Seq b (Passive f (fun y => Guard (C2 (g y))))).

  Lemma catch_relK_stuck w (u : S E1 B1 (Exc1 + X)) :
    Seq u (Active Stuck) -> catch_relK w u (Active Stuck).
  Proof.
    intros EQu. left. exists Stuck, Stuck. split; [| split].
    - apply wsimK_is_stuck. intros l0 u0 T. now apply trans_stuck_inv in T.
    - intros l0 u0 T. rewrite EQu in T. now apply trans_stuck_inv in T.
    - intros l0 u0 T. unfold C2 in T.
      rewrite unfold_catch_ev in T. cbn in T. now apply trans_stuck_inv in T.
  Qed.

  Lemma catch_wsFK :
    forall w a b, wsFK ext L oom ub (@no_ang E1) (@no_ang E2) wsim1 w a b ->
    forall (t0 : ctree E1 B1 X) (s0 : ctree E2 B2 Y),
    a = Active t0 -> b = Active s0 ->
    wsF2 catch_relK w (Active (C1 t0)) (Active (C2 s0)).
  Proof.
    apply (@wsFK_ind' _ _ _ _ _ _ _ ext L oom ub (@no_ang E1) (@no_ang E2) wsim1
             (fun w a b => forall (t0 : ctree E1 B1 X) (s0 : ctree E2 B2 Y),
                  a = Active t0 -> b = Active s0 ->
                  wsF2 catch_relK w (Active (C1 t0)) (Active (C2 s0)))).
    intros w a b (Hτ & Hv & _ & _) t0 s0 -> ->.
    apply wsFK_step. split; [| split; [| split]].
    - intros u TR. apply trans_catch_ev_inv in TR
        as [(v & _ & abs & _) | [(Z & e & k & x & _ & _ & abs & _)
            | [(t' & TRt & _ & SUBu) | (Z & e & k & _ & _ & abs & _)]]].
      + discriminate abs.
      + discriminate abs.
      + (* a silent step of the tree *)
        eapply srun_bind;
          [eapply (srun_catch_ev sel2); [exact (Hτ (Active t') TRt) | reflexivity] |].
        intros b r (s1 & p & SUB). destruct p as [u0 | (w' & EX & [[e wi] | [wi q]])].
        * apply sr_done. left. eapply ub_now_catchK; eauto.
        * apply sr_done. right. exists w'. split; [exact EX |]. left. split; [exact e |].
          left. exists t', s1. auto.
        * apply sr_done. right. exists w'. split; [exact EX |]. right.
          eapply wsFK_sub_l; [exact SUBu |]. eapply wsFK_sub_r; [| exact SUB].
          exact (q t' s1 eq_refl eq_refl).
      + discriminate abs.
    - intros l u NT NR NA TR. apply trans_catch_ev_inv in TR
        as [(v & TRv & -> & EQu) | [(Z & e & k & x & TRa & HS & -> & EQu)
            | [(t' & _ & abs & _) | (Z & e & k & TRa & HS & -> & EQu)]]].
      + (* a value *)
        eapply srun_bind;
          [eapply (srun_catch_ev sel2);
           [exact (Hv (val v) (Active Stuck) ltac:(discriminate)
                     (fun F : False => F) (fun F : False => F) TRv)
           | reflexivity] |].
        intros b r (s1 & p & SUB).
        destruct p as [u0 | [[] | (w' & l' & s2 & EX & TR' & HL & _ & _)]].
        * apply sr_done. left. eapply ub_now_catchK; eauto.
        * apply sr_done. right. right. dependent destruction HL.
          exists w', (val (inr y : Exc2 + Y)), (Active Stuck).
          split; [exact EX |]. split; [| split; [| split]].
          -- apply SUB. eapply trans_val_catch_ev; exact TR'.
          -- constructor. now apply H_ret.
          -- exact (fun F : False => F).
          -- now apply catch_relK_stuck.
      + (* a selected event: both return *)
        eapply srun_bind;
          [eapply (srun_catch_ev sel2);
           [exact (Hv (ask e) (Passive e k) ltac:(discriminate)
                     (fun F : False => F) (fun F : False => F) TRa)
           | reflexivity] |].
        intros b r (s1 & p & SUB).
        destruct p as [u0 | [OOM | (w' & l' & s2 & EX & TR' & HL & _ & _)]].
        * apply sr_done. left. eapply ub_now_catchK; eauto.
        * cbn in OOM. apply H_oom in OOM. congruence.
        * dependent destruction HL. rename HR into HA.
          pose proof (HSel := H_sel _ _ _ _ _ HA). rewrite HS in HSel.
          destruct (sel2 _ f) as [y |] eqn:HS2; [| contradiction].
          destruct (trans_ask_inv TR') as (g & EQ). rewrite EQ in TR'.
          apply sr_done. right. right.
          exists w', (val (inl y : Exc2 + Y)), (Active Stuck).
          split; [exact EX |]. split; [| split; [| split]].
          -- apply SUB. eapply trans_exc_catch_ev; [exact HS2 | exact TR'].
          -- constructor. exact HSel.
          -- exact (fun F : False => F).
          -- now apply catch_relK_stuck.
      + now elim NT.
      + (* an event that is not selected *)
        eapply srun_bind;
          [eapply (srun_catch_ev sel2);
           [exact (Hv (ask e) (Passive e k) ltac:(discriminate)
                     (fun F : False => F) (fun F : False => F) TRa)
           | reflexivity] |].
        intros b r (s1 & p & SUB).
        destruct p as [u0 | [OOM | (w' & l' & s2 & EX & TR' & HL & _ & SIM)]].
        * apply sr_done. left. eapply ub_now_catchK; eauto.
        * apply sr_done. right. left. exact OOM.
        * dependent destruction HL. rename HR into HA.
          pose proof (HSel := H_sel _ _ _ _ _ HA). rewrite HS in HSel.
          destruct (sel2 _ f) as [y |] eqn:HS2; [contradiction |].
          destruct (trans_ask_inv TR') as (g & EQ). rewrite EQ in TR'.
          eapply wsimK_Seq_r in SIM; [| exact EQ].
          pose proof (HK := passive_invC _ _ _ _ _ SIM).
          apply sr_done. right. right.
          exists w', (ask f), (Passive f (fun y => Guard (C2 (g y)))).
          split; [exact EX |]. split; [| split; [| split]].
          -- apply SUB. apply trans_ev_catch_ev; [exact HS2 | exact TR'].
          -- now constructor.
          -- exact (fun F : False => F).
          -- right. exists _, _, e, f, k, g.
             split; [| split; [| split; [exact EQu | reflexivity]]].
             ++ intros x. now destruct (HK x).
             ++ intros x y w'' HXY. now apply (HK x).
    - intros Z0 e0 k0 [].
    - intros l u RCV TR. exfalso. destruct l; try contradiction.
      now apply trans_rcv_active_inv in TR.
  Qed.

  Theorem wsimK_catch_ev w (t : ctree E1 B1 X) (s : ctree E2 B2 Y) :
    wsim1 w (Active t) (Active s) ->
    wsimK ext (upd_klrel L RR2) oom ub (@no_ang E1) (@no_ang E2) w
      (Active (catch_ev sel1 t)) (Active (catch_ev sel2 s)).
  Proof.
    intros SIM.
    assert (HR : catch_relK w (Active (C1 t)) (Active (C2 s))).
    { left. exists t, s. repeat split; auto using sub_refl. }
    revert HR. fold C1 C2.
    generalize (Active (C1 t)) as a, (Active (C2 s)) as b.
    clear t s SIM. revert w. unfold wsimK at 1. coinduction R CIH.
    intros w a b HR. cbn.
    eapply wsFK_mono with (R := catch_relK); [intros ? ? ? ?; now apply CIH |].
    destruct HR as [(t0 & s0 & SIM & SUBa & SUBb)
                   | (Z & Z' & e & f & k & g & EX & ALL & EQa & EQb)].
    - eapply wsFK_sub_l; [exact SUBa |]. eapply wsFK_sub_r; [| exact SUBb].
      eapply catch_wsFK; [apply wsimK_unfold, SIM | reflexivity..].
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
          exists (rcv f y), (Active (Guard (C2 (g y)))), w'.
          split; [apply (trans_rcv f (fun y => Guard (C2 (g y)))) | now constructor].
        * intros l' s2 w' T HL. apply trans_passive_inv' in T as (y & EQ' & ->).
          dependent destruction HL.
          left. exists (k x), (g y).
          split; [now apply ALL | split].
          -- eapply sub_trans; [apply sub_Seq, EQ | apply sub_guard_l].
          -- eapply sub_trans; [apply sub_guard_r | apply sub_Seq; symmetry; exact EQ'].
  Qed.

End CatchK.
