(** * Catching an event is monotone for the refinement

    [catch_ev sel t] runs [t] until it asks an event that [sel] selects,
    and returns what [sel] gives for it; a normal return is tagged [inr].
    The denotation's [run_exc] is the instance that catches an unwind
    ([Semantics.Denotation]).

    Two related trees, caught by selections that agree on related
    events, are related.  The proof follows [CTree.Interp.WSimRec].

    Nothing here is about LLVM IR: this file is to move to the ctrees
    library. *)

From Stdlib Require Import Program.Equality.

From Coinduction Require Import all.

From ExtLib Require Import
     Structures.Monad.

From ITree Require Import
     Basics.Basics
     Core.Subevent
     Indexed.Sum.

From CTree Require Import
     CTree
     Eq
     Eq.Main.Epsilon
     Eq.WBisim
     Eq.WSim.

Import CoindNotations.
Import CTree.
Import CTreeNotations.

Definition catch_ev {E B : Type -> Type} {Exc : Type}
  (sel : forall X, E X -> option Exc) {A} (t : ctree E B A) : ctree E B (Exc + A) :=
  CTree.iter
    (fun u : ctree E B A =>
       match observe u with
       | RetF a    => Ret (inr (inr a))
       | StuckF    => Stuck
       | GuardF u' => Ret (inl u')
       | StepF u'  => Step (Ret (inl u'))
       | VisF e k  =>
           match sel _ e with
           | Some x => Ret (inr (inl x))
           | None   => Vis e (fun y => Ret (inl (k y)))
           end
       | BrF c k   => Br c (fun y => Ret (inl (k y)))
       end) t.

Section Unfold.
  Context {E B : Type -> Type} {Exc : Type} (sel : forall X, E X -> option Exc).

  Definition _catch_ev {A : Type} (ot : ctreeF E B A _) : ctree E B (Exc + A) :=
    match ot with
    | RetF r => Ret (inr r)
    | StuckF => Stuck
    | StepF t => Step (Guard (catch_ev sel t))
    | GuardF t => Guard (catch_ev sel t)
    | VisF e k =>
        match sel _ e with
        | Some x => Ret (inl x)
        | None => Vis e (fun y => Guard (catch_ev sel (k y)))
        end
    | BrF c k => Br c (fun x => Guard (catch_ev sel (k x)))
    end.

  Lemma unfold_catch_ev A (t : ctree E B A) :
    catch_ev sel t ≅ _catch_ev (observe t).
  Proof.
    unfold catch_ev.
    rewrite unfold_iter.
    destruct observe; cbn.
    - rewrite bind_ret_l; reflexivity.
    - rewrite bind_stuck; reflexivity.
    - rewrite bind_step. rewrite bind_ret_l.
      step. constructor.
      step. constructor. reflexivity.
    - rewrite bind_ret_l; reflexivity.
    - destruct (sel X e); cbn.
      + rewrite bind_ret_l; reflexivity.
      + rewrite bind_vis.
        step. constructor. intros.
        rewrite bind_ret_l.
        reflexivity.
    - rewrite bind_br.
      step. constructor. intros.
      rewrite bind_ret_l.
      reflexivity.
  Qed.

  #[global] Instance equ_catch_ev {A} :
    Proper (equ eq ==> equ eq) (@catch_ev E B Exc sel A).
  Proof.
    cbn.
    coinduction C CIH.
    intros t u H.
    rewrite !unfold_catch_ev.
    step in H. inv H; cbn.
    - reflexivity.
    - reflexivity.
    - constructor. now apply CIH.
    - constructor. step. constructor. now apply CIH.
    - destruct (sel X e).
      + reflexivity.
      + constructor. intros. step. constructor. apply CIH. apply REL.
    - constructor. intros. step. constructor. apply CIH. apply REL.
  Qed.

  Lemma epsilon_catch_ev {X} :
    forall (t t' : ctree E B X),
      epsilon t t' ->
      epsilon (catch_ev sel t) (catch_ev sel t').
  Proof.
    intros t t' H; red in H.
    rewrite (ctree_eta t), (ctree_eta t').
    genobs t ot. genobs t' ot'. clear t Heqot t' Heqot'.
    induction H.
    - constructor. rewrite H. reflexivity.
    - rewrite unfold_catch_ev. cbn.
      apply epsilon_br with (x := x).
      apply epsilon_guard.
      apply IHepsilon_.
    - rewrite unfold_catch_ev. cbn.
      apply epsilon_guard.
      apply IHepsilon_.
  Qed.

  (** The transitions of a tree are transitions of the caught tree; a
      selected event is a return. *)
  Lemma trans_val_catch_ev {X} (t : ctree E B X) u (v : X) :
    trans (val v) (Active t) u ->
    trans (val (inr v : Exc + X)) (Active (catch_ev sel t)) (Active Stuck).
  Proof.
    intros TR. apply trans_val_epsilon in TR.
    apply epsilon_catch_ev in TR.
    eapply epsilon_trans; [exact TR |].
    rewrite unfold_catch_ev. cbn. apply trans_ret.
  Qed.

  Lemma trans_τ_catch_ev {X} (t t' : ctree E B X) :
    trans τ (Active t) (Active t') ->
    trans τ (Active (catch_ev sel t)) (Active (Guard (catch_ev sel t'))).
  Proof.
    intros TR. apply trans_τ_epsilon in TR as (u & EPS & EQ).
    apply epsilon_catch_ev in EPS.
    eapply epsilon_trans; [exact EPS |].
    rewrite unfold_catch_ev. cbn. rewrite EQ. apply trans_step.
  Qed.

  Lemma trans_ev_catch_ev {X Z} (t : ctree E B X) (e : E Z) k :
    sel _ e = None ->
    trans (ask e) (Active t) (Passive e k) ->
    trans (ask e) (Active (catch_ev sel t))
      (Passive e (fun x => Guard (catch_ev sel (k x)))).
  Proof.
    intros HS TR. apply trans_ask_epsilon in TR as (k' & EPS & EQ).
    apply epsilon_catch_ev in EPS.
    eapply epsilon_trans; [exact EPS |].
    rewrite unfold_catch_ev. cbn. rewrite HS.
    dependent destruction EQ.
    assert (EQP : Seq (Passive e (fun x => Guard (catch_ev sel (k x))))
                    (Passive e (fun x => Guard (catch_ev sel (k' x))))).
    { apply equ_Seq_passive. intros x. now rewrite (EQ x). }
    rewrite EQP. apply trans_ask.
  Qed.

  Lemma trans_exc_catch_ev {X Z} (t : ctree E B X) (e : E Z) k x :
    sel _ e = Some x ->
    trans (ask e) (Active t) (Passive e k) ->
    trans (val (inl x : Exc + X)) (Active (catch_ev sel t)) (Active Stuck).
  Proof.
    intros HS TR. apply trans_ask_epsilon in TR as (k' & EPS & EQ).
    apply epsilon_catch_ev in EPS.
    eapply epsilon_trans; [exact EPS |].
    rewrite unfold_catch_ev. cbn. rewrite HS. apply trans_ret.
  Qed.

  (** The transitions of a caught tree. *)
  Definition catch_res {X} (l : @label E (Exc + X)) (t : ctree E B X)
    (u : S E B (Exc + X)) : Prop :=
    (exists v, trans (val v) (Active t) (Active Stuck) /\
          l = val (inr v : Exc + X) /\ Seq u (Active Stuck))
    \/ (exists Z (e : E Z) k x, trans (ask e) (Active t) (Passive e k) /\
                          sel _ e = Some x /\
                          l = val (inl x : Exc + X) /\ Seq u (Active Stuck))
    \/ (exists t', trans τ (Active t) (Active t') /\ l = τ /\
             sub u (Active (catch_ev sel t')))
    \/ (exists Z (e : E Z) k, trans (ask e) (Active t) (Passive e k) /\
                        sel _ e = None /\ l = ask e /\
                        Seq u (Passive e (fun x => Guard (catch_ev sel (k x))))).

  Lemma catch_res_sub {X} (l : @label E (Exc + X)) t1 t0 u :
    sub (Active t1) (Active t0) -> catch_res l t1 u -> catch_res l t0 u.
  Proof.
    intros SUB [(v & TR & ? & ?) | [(Z & e & k & x & TR & ? & ? & ?)
                | [(t' & TR & ? & ?) | (Z & e & k & TR & ? & ? & ?)]]].
    - left. exists v. auto.
    - right. left. exists Z, e, k, x. auto.
    - right. right. left. exists t'. auto.
    - right. right. right. exists Z, e, k. auto.
  Qed.

  Lemma catch_head {X} (l : @label E (Exc + X)) (t : ctree E B X) u :
    trans l (Active (catch_ev sel t)) u ->
    match observe t with
    | GuardF _ | BrF _ _ => True
    | _ => catch_res l t u
    end.
  Proof.
    intros TR. pose proof (ET := ctree_eta t).
    destruct (observe t) eqn:OBS; auto;
      rewrite unfold_catch_ev, OBS in TR; cbn in TR.
    - apply trans_ret_inv' in TR as [EQu ->].
      left. exists r. split; [rewrite ET; apply trans_ret | auto].
    - now apply trans_stuck_inv in TR.
    - apply trans_step_inv' in TR as [EQu ->].
      right. right. left. exists t0. split; [rewrite ET; apply trans_step |].
      split; [reflexivity |].
      eapply sub_trans; [apply sub_Seq, EQu | apply sub_guard_l].
    - destruct (sel X0 e) as [x |] eqn:HS.
      + apply trans_ret_inv' in TR as [EQu ->].
        right. left. exists _, e, k, x.
        split; [rewrite ET; apply trans_ask | auto].
      + apply trans_vis_inv' in TR as [EQu ->].
        right. right. right. exists _, e, k.
        split; [rewrite ET; apply trans_ask | auto].
  Qed.

  Lemma trans_catch_ev_inv_aux {X} (l : @label E (Exc + X)) a u :
    trans l a u ->
    forall T (t0 : ctree E B X),
      a = Active T -> T ≅ catch_ev sel t0 -> catch_res l t0 u.
  Proof.
    intros TR. cbn in TR. induction TR; intros T t0 EA ET;
      inversion EA; subst; clear EA.
    - (* a branch *)
      assert (TR0 : trans l (Active (catch_ev sel t0)) u)
        by (rewrite <- ET; eapply Transbr; eauto).
      pose proof (HD := catch_head _ _ _ TR0). pose proof (ETA := ctree_eta t0).
      destruct (observe t0) eqn:OBS; try exact HD;
        rewrite unfold_catch_ev, OBS in ET; cbn in ET; rewrite H in ET; inv_equ.
      eapply catch_res_sub with (t1 := Guard (k0 x)).
      + intros l' u' TR'. rewrite ETA. eapply trans_br.
        apply trans_guard_inv. exact TR'.
      + eapply IHTR; [reflexivity |].
        rewrite (unfold_catch_ev _ (Guard (k0 x))). cbn. rewrite H0. apply EQ.
    - (* a guard *)
      assert (TR0 : trans l (Active (catch_ev sel t0)) u)
        by (rewrite <- ET; eapply Transguard; eauto).
      pose proof (HD := catch_head _ _ _ TR0). pose proof (ETA := ctree_eta t0).
      destruct (observe t0) eqn:OBS; try exact HD;
        rewrite unfold_catch_ev, OBS in ET; cbn in ET; rewrite H in ET; inv_equ.
      eapply catch_res_sub; [| eapply IHTR; [reflexivity | exact ET]].
      intros l' u' TR'. rewrite ETA. now apply trans_guard.
    - (* a step *)
      assert (TR0 : trans τ (Active (catch_ev sel t0)) (Active u))
        by (rewrite <- ET; eapply Transstep; eauto).
      pose proof (HD := catch_head _ _ _ TR0). pose proof (ETA := ctree_eta t0).
      destruct (observe t0) eqn:OBS; try exact HD;
        rewrite unfold_catch_ev, OBS in ET; cbn in ET; rewrite H in ET; inv_equ.
    - (* an event *)
      assert (TR0 : trans (ask e) (Active (catch_ev sel t0)) (Passive e k))
        by (rewrite <- ET; eapply Transask; eauto).
      pose proof (HD := catch_head _ _ _ TR0). pose proof (ETA := ctree_eta t0).
      destruct (observe t0) eqn:OBS; try exact HD;
        rewrite unfold_catch_ev, OBS in ET; cbn in ET; rewrite H in ET; inv_equ.
    - (* a value *)
      assert (TR0 : trans (val r) (Active (catch_ev sel t0)) (Active u))
        by (rewrite <- ET; eapply Transval; eauto).
      pose proof (HD := catch_head _ _ _ TR0). pose proof (ETA := ctree_eta t0).
      destruct (observe t0) eqn:OBS; try exact HD;
        rewrite unfold_catch_ev, OBS in ET; cbn in ET; rewrite H in ET; inv_equ.
  Qed.

  Lemma trans_catch_ev_inv {X} (l : @label E (Exc + X)) (t : ctree E B X) u :
    trans l (Active (catch_ev sel t)) u -> catch_res l t u.
  Proof.
    intros TR. eapply trans_catch_ev_inv_aux; [exact TR | reflexivity..].
  Qed.

  (* runs of a tree are runs of the caught tree, up to guards *)
  Lemma srun_catch_ev {X} (P : bool -> S E B X -> Prop) :
    forall b a, srun (@no_ang E) P b a ->
    forall s0, a = Active s0 ->
    srun (@no_ang E) (fun b' r => exists s1, P b' (Active s1) /\
                               sub (Active (catch_ev sel s1)) r)
      b (Active (catch_ev sel s0)).
  Proof.
    induction 1 as [b a p | b a a1 TR _ IH | b a Z e k AN _ _ _]; intros s0 ->.
    - apply sr_done. exists s0. split; [exact p | apply sub_refl].
    - destruct (trans_τ_inv TR) as (s' & EQ). inversion EQ; subst.
      eapply sr_tau; [apply trans_τ_catch_ev; exact TR |].
      eapply srun_start; [apply sub_guard_r | | | exact (IH _ eq_refl)].
      + intros (s1 & p & SUB). exists s1. split; [exact p |].
        eapply sub_trans; [exact SUB | apply sub_guard_r].
      + auto.
    - destruct AN.
  Qed.

End Unfold.

(** ** The theorem

    [L] relates the trees; the caught trees are related by the same
    relation on events, and [RR2] on what they return.  The two
    selections agree on related events, with related results.  A
    selected event is neither out-of-memory nor undefined behaviour. *)
Section Mono.
  Context {E1 E2 B1 B2 : Type -> Type} {X Y Exc1 Exc2 : Type}.
  Variable L : lrel E1 E2 X Y.
  Variable RR2 : rel (Exc1 + X) (Exc2 + Y).
  Variable oom : forall Z, E1 Z -> Prop.
  Variable ub : forall Z, E2 Z -> Prop.
  Variable sel1 : forall Z, E1 Z -> option Exc1.
  Variable sel2 : forall Z, E2 Z -> option Exc2.

  Abbreviation wsim1 := (wsim L oom ub (@no_ang E1) (@no_ang E2)).
  Abbreviation wsF2 :=
    (wsF (upd_rel L RR2) oom ub (@no_ang E1) (@no_ang E2)).

  Hypothesis H_ret : forall x y, RR L x y -> RR2 (inr x) (inr y).
  Hypothesis H_sel : forall Z Z' (e : E1 Z) (f : E2 Z'),
      Rask L e f ->
      match sel1 _ e, sel2 _ f with
      | Some x, Some y => RR2 (inl x) (inl y)
      | None, None => True
      | _, _ => False
      end.
  Hypothesis H_oom : forall Z (e : E1 Z), oom _ e -> sel1 _ e = None.
  Hypothesis H_ub : forall Z (f : E2 Z), ub _ f -> sel2 _ f = None.

  Let C1 := @catch_ev E1 B1 Exc1 sel1 X.
  Let C2 := @catch_ev E2 B2 Exc2 sel2 Y.

  Lemma ub_now_catch (s1 : ctree E2 B2 Y) (r : S E2 B2 (Exc2 + Y)) :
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

  (* the continuations of two related events *)
  Lemma passive_inv {Z Z'} (e : E1 Z) (f : E2 Z')
    (k : Z -> ctree E1 B1 X) (g : Z' -> ctree E2 B2 Y) :
    wsim1 (Passive e k) (Passive f g) ->
    forall x, (exists y, Rrcv L e f x y) /\
         forall y, Rrcv L e f x y -> wsim1 (Active (k x)) (Active (g y)).
  Proof.
    intros SIM x. apply wsim_unfold in SIM.
    destruct SIM as [(_ & _ & _ & Kr)].
    destruct (Kr (rcv e x) (Active (k x)) I (trans_rcv e k x))
      as [UB | [(l' & s2 & TR & HL) ALL]].
    - now apply reaches_ub_passive in UB.
    - split.
      + apply trans_passive_inv' in TR as (y & _ & ->).
        dependent destruction HL. now exists y.
      + intros y HXY. apply (ALL (rcv f y) (Active (g y))); [apply trans_rcv |].
        now constructor.
  Qed.

  Definition catch_rel (a : S E1 B1 (Exc1 + X)) (b : S E2 B2 (Exc2 + Y)) : Prop :=
    (exists (t0 : ctree E1 B1 X) (s0 : ctree E2 B2 Y),
        wsim1 (Active t0) (Active s0) /\
        sub a (Active (C1 t0)) /\ sub (Active (C2 s0)) b)
    \/ (exists Z Z' (e : E1 Z) (f : E2 Z')
          (k : Z -> ctree E1 B1 X) (g : Z' -> ctree E2 B2 Y),
          (forall x, exists y, Rrcv L e f x y) /\
          (forall x y, Rrcv L e f x y -> wsim1 (Active (k x)) (Active (g y))) /\
          Seq a (Passive e (fun x => Guard (C1 (k x)))) /\
          Seq b (Passive f (fun y => Guard (C2 (g y))))).

  (* both trees have stopped *)
  Lemma catch_rel_stuck (u : S E1 B1 (Exc1 + X)) :
    Seq u (Active Stuck) -> catch_rel u (Active Stuck).
  Proof.
    intros EQu. left. exists Stuck, Stuck. split; [| split].
    - apply wsim_is_stuck. intros l0 u0 T. now apply trans_stuck_inv in T.
    - intros l0 u0 T. rewrite EQu in T. now apply trans_stuck_inv in T.
    - intros l0 u0 T. unfold C2 in T.
      rewrite unfold_catch_ev in T. cbn in T. now apply trans_stuck_inv in T.
  Qed.

  Lemma catch_wsF :
    forall a b, wsF L oom ub (@no_ang E1) (@no_ang E2) wsim1 a b ->
    forall (t0 : ctree E1 B1 X) (s0 : ctree E2 B2 Y),
    a = Active t0 -> b = Active s0 ->
    wsF2 catch_rel (Active (C1 t0)) (Active (C2 s0)).
  Proof.
    apply (@wsF_ind' _ _ _ _ _ _ L oom ub (@no_ang E1) (@no_ang E2) wsim1
             (fun a b => forall (t0 : ctree E1 B1 X) (s0 : ctree E2 B2 Y),
                  a = Active t0 -> b = Active s0 ->
                  wsF2 catch_rel (Active (C1 t0)) (Active (C2 s0)))).
    intros a b (Hτ & Hv & _ & _) t0 s0 -> ->.
    apply wsF_step. split; [| split; [| split]].
    - intros u TR. apply trans_catch_ev_inv in TR
        as [(v & _ & abs & _) | [(Z & e & k & x & _ & _ & abs & _)
            | [(t' & TRt & _ & SUBu) | (Z & e & k & _ & _ & abs & _)]]].
      + discriminate abs.
      + discriminate abs.
      + (* a silent step of the tree *)
        eapply srun_bind;
          [eapply (srun_catch_ev sel2); [exact (Hτ (Active t') TRt) | reflexivity] |].
        intros b r (s1 & p & SUB). destruct p as [u0 | [[e w] | [w q]]].
        * apply sr_done. left. eapply ub_now_catch; eauto.
        * apply sr_done. right. left. split; [exact e |].
          left. exists t', s1. auto.
        * apply sr_done. right. right.
          eapply wsF_sub_l; [exact SUBu |]. eapply wsF_sub_r; [| exact SUB].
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
        destruct p as [u0 | [[] | (l' & s2 & TR' & HL & _ & _)]].
        * apply sr_done. left. eapply ub_now_catch; eauto.
        * apply sr_done. right. right. dependent destruction HL.
          exists (val (inr y : Exc2 + Y)), (Active Stuck).
          split; [| split; [| split]].
          -- apply SUB. eapply trans_val_catch_ev; exact TR'.
          -- constructor. now apply H_ret.
          -- exact (fun F : False => F).
          -- now apply catch_rel_stuck.
      + (* a selected event: both return *)
        eapply srun_bind;
          [eapply (srun_catch_ev sel2);
           [exact (Hv (ask e) (Passive e k) ltac:(discriminate)
                     (fun F : False => F) (fun F : False => F) TRa)
           | reflexivity] |].
        intros b r (s1 & p & SUB).
        destruct p as [u0 | [OOM | (l' & s2 & TR' & HL & _ & _)]].
        * apply sr_done. left. eapply ub_now_catch; eauto.
        * cbn in OOM. apply H_oom in OOM. congruence.
        * dependent destruction HL. rename HR into HA.
          pose proof (HSel := H_sel _ _ _ _ HA). rewrite HS in HSel.
          destruct (sel2 _ f) as [y |] eqn:HS2; [| contradiction].
          destruct (trans_ask_inv TR') as (g & EQ). rewrite EQ in TR'.
          apply sr_done. right. right.
          exists (val (inl y : Exc2 + Y)), (Active Stuck).
          split; [| split; [| split]].
          -- apply SUB. eapply trans_exc_catch_ev; [exact HS2 | exact TR'].
          -- constructor. exact HSel.
          -- exact (fun F : False => F).
          -- now apply catch_rel_stuck.
      + now elim NT.
      + (* an event that is not selected *)
        eapply srun_bind;
          [eapply (srun_catch_ev sel2);
           [exact (Hv (ask e) (Passive e k) ltac:(discriminate)
                     (fun F : False => F) (fun F : False => F) TRa)
           | reflexivity] |].
        intros b r (s1 & p & SUB).
        destruct p as [u0 | [OOM | (l' & s2 & TR' & HL & _ & SIM)]].
        * apply sr_done. left. eapply ub_now_catch; eauto.
        * apply sr_done. right. left. exact OOM.
        * dependent destruction HL. rename HR into HA.
          pose proof (HSel := H_sel _ _ _ _ HA). rewrite HS in HSel.
          destruct (sel2 _ f) as [y |] eqn:HS2; [contradiction |].
          destruct (trans_ask_inv TR') as (g & EQ). rewrite EQ in TR'.
          apply (wsim_Seq_r EQ) in SIM.
          pose proof (HK := passive_inv _ _ _ _ SIM).
          apply sr_done. right. right.
          exists (ask f), (Passive f (fun y => Guard (C2 (g y)))).
          split; [| split; [| split]].
          -- apply SUB. apply trans_ev_catch_ev; [exact HS2 | exact TR'].
          -- now constructor.
          -- exact (fun F : False => F).
          -- right. exists _, _, e, f, k, g.
             split; [| split; [| split; [exact EQu | reflexivity]]].
             ++ intros x. now destruct (HK x).
             ++ intros x y HXY. now apply (HK x).
    - intros Z0 e0 k0 [].
    - intros l u RCV TR. exfalso. destruct l; try contradiction.
      now apply trans_rcv_active_inv in TR.
  Qed.

  Theorem wsim_catch_ev (t : ctree E1 B1 X) (s : ctree E2 B2 Y) :
    wsim1 (Active t) (Active s) ->
    wsim (upd_rel L RR2) oom ub (@no_ang E1) (@no_ang E2)
      (Active (catch_ev sel1 t)) (Active (catch_ev sel2 s)).
  Proof.
    intros SIM.
    assert (HR : catch_rel (Active (C1 t)) (Active (C2 s))).
    { left. exists t, s. repeat split; auto using sub_refl. }
    revert HR. fold C1 C2.
    generalize (Active (C1 t)) as a, (Active (C2 s)) as b.
    clear t s SIM. unfold wsim at 1. coinduction R CIH.
    intros a b HR. cbn.
    eapply wsF_mono with (R := catch_rel); [intros ? ? ?; now apply CIH |].
    destruct HR as [(t0 & s0 & SIM & SUBa & SUBb)
                   | (Z & Z' & e & f & k & g & EX & ALL & EQa & EQb)].
    - eapply wsF_sub_l; [exact SUBa |]. eapply wsF_sub_r; [| exact SUBb].
      eapply catch_wsF; [apply wsim_unfold, SIM | reflexivity..].
    - eapply wsF_Seq_l; [symmetry; exact EQa |].
      eapply wsF_Seq_r; [| symmetry; exact EQb].
      apply wsF_step. split; [| split; [| split]].
      + intros t' TR. apply trans_passive_inv' in TR as (x & _ & abs).
        discriminate abs.
      + intros l t' NT NR NA TR. apply trans_passive_inv' in TR as (x & _ & ->).
        now elim NR.
      + intros Z0 e0 k0 [].
      + intros l t' RCV TR. apply trans_passive_inv' in TR as (x & EQ & ->).
        right. split.
        * destruct (EX x) as (y & HY).
          exists (rcv f y), (Active (Guard (C2 (g y)))).
          split; [apply (trans_rcv f (fun y => Guard (C2 (g y)))) | now constructor].
        * intros l' s2 T HL. apply trans_passive_inv' in T as (y & EQ' & ->).
          dependent destruction HL.
          left. exists (k x), (g y).
          split; [now apply ALL | split].
          -- eapply sub_trans; [apply sub_Seq, EQ | apply sub_guard_l].
          -- eapply sub_trans; [apply sub_guard_r | apply sub_Seq; symmetry; exact EQ'].
  Qed.

End Mono.
