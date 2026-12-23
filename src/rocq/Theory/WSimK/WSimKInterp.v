(** Interpretation is monotone for the simulation
    indexed by a world.

    [wsim_interp_state] of the ctrees library (Interp/WSimInterp.v) with
    a world.  Before interpretation only an answer moves the world, so
    the trees are related with [Logic.eq] for the order of worlds, and
    their relation on answers says where an answer may lead.  A handler
    runs from the world of its question and returns in a world of its
    choosing, in which the states are related again and the answer is
    one that the relation on answers allows from the question's world. *)

From Stdlib Require Import Program.Equality.
From Coinduction Require Import all.
From ExtLib Require Import Structures.Monad.
From ITree Require Import Core.Subevent Events.State CategoryOps.
Import Basics.Monads.
From CTree Require Import
  CTree Fold FoldCTree FoldStateT Eq Eq.Main.Epsilon Eq.WBisim Eq.WSim
  Interp.WSimInterp.
From Vellvm Require Import Theory.WSimK.WSimK.

Import CoindNotations.
Import CTree.
Import CTreeNotations.

Section MonoK.
  Context {E1 E2 F1 F2 B1 B2 C1 C2 : Type -> Type} {X Y St1 St2 W : Type}
    `{HasB1 : B1 -< C1} `{HasB2 : B2 -< C2}.
  Variable ext : W -> W -> Prop.
  Hypothesis ext_refl : forall w, ext w w.
  Hypothesis ext_trans : forall w1 w2 w3, ext w1 w2 -> ext w2 w3 -> ext w1 w3.
  Variable L1 : @klrel E1 E2 X Y W.
  Variable L2 : @klrel F1 F2 (St1 * X) (St2 * Y) W.
  Variable oom1 : forall Z, E1 Z -> Prop.
  Variable ub1 : forall Z, E2 Z -> Prop.
  Variable oom2 : forall Z, F1 Z -> Prop.
  Variable ub2 : forall Z, F2 Z -> Prop.
  Variable angt2 : forall Z, F1 Z -> Prop.
  Variable angs2 : forall Z, F2 Z -> Prop.
  Variable Rs : W -> St1 -> St2 -> Prop.
  Variable h1 : E1 ~> stateT St1 (ctree F1 C1).
  Variable h2 : E2 ~> stateT St2 (ctree F2 C2).

  Abbreviation wsimK1 := (wsimK Logic.eq L1 oom1 ub1 (@no_ang E1) (@no_ang E2)).
  Abbreviation wsFK2 := (wsFK ext L2 oom2 ub2 angt2 angs2).

  (* what a handler returns, for a question asked at [w]: in the world
     [w'], states related there and an answer that [L1] allows *)
  Definition ans_relK (w : W) {Z Z'} (e : E1 Z) (f : E2 Z') :
    W -> rel (St1 * Z) (St2 * Z') :=
    fun w' sx sy => Rs w' (fst sx) (fst sy) /\ KRrcv L1 w e f (snd sx) (snd sy) w'.

  Abbreviation wsimKh w0 e f :=
    (wsimK ext (upd_klrel L2 (ans_relK w0 e f)) oom2 ub2 angt2 angs2).

  Hypothesis H_ret : forall w x y σ σ',
      KRR L1 w x y -> Rs w σ σ' -> KRR L2 w (σ, x) (σ', y).
  Hypothesis H_h : forall w Z Z' (e : E1 Z) (f : E2 Z') σ σ',
      KRask L1 w e f -> Rs w σ σ' ->
      wsimKh w e f w (Active (h1 _ e σ)) (Active (h2 _ f σ')).
  Hypothesis H_oom : forall Z (e : E1 Z) σ,
      oom1 _ e -> ooms oom2 angt2 (Active (h1 _ e σ)).
  Hypothesis H_ub : forall Z (f : E2 Z) σ',
      ub1 _ f -> reaches_ub ub2 angs2 (Active (h2 _ f σ')).

  Let h1' := stepping h1.
  Let h2' := stepping h2.

  Lemma sub_ask_interpK {Z} (f : E2 Z) g (s1 : ctree E2 B2 Y) σ' :
    trans (ask f) (Active s1) (Passive f g) ->
    sub (Active (h2 _ f σ' >>= kstep h2 g)) (Active (interp_state h2' s1 σ')).
  Proof.
    intros TR l u TRh.
    eapply trans_ask_interp_state with (h := h2') (st := σ') in TR.
    eapply epsilon_trans; [exact TR |]. rewrite <- stepping_bind in TRh.
    exact TRh.
  Qed.

  Lemma ub_now_interpK (s1 : ctree E2 B2 Y) σ' r :
    ub_now ub1 (Active s1) ->
    sub (Active (interp_state h2' s1 σ')) r ->
    reaches_ub ub2 angs2 r.
  Proof.
    intros (l & s2 & TR & UB) SUB.
    destruct l as [| Z f | |]; try contradiction. cbn in UB.
    destruct (trans_ask_inv TR) as (g & EQ). rewrite EQ in TR.
    eapply reaches_ub_sub; [exact SUB |].
    eapply reaches_ub_sub; [exact (sub_ask_interpK f g s1 σ' TR) |].
    change (reaches_ub ub2 angs2 (bindS (Active (h2 _ f σ')) (kstep h2 g))).
    apply reaches_ub_bindS, H_ub, UB.
  Qed.

  (* interpretations of related trees, possibly inside two related handlers *)
  Definition interp_relK (w : W) (a : S F1 C1 (St1 * X)) (b : S F2 C2 (St2 * Y)) : Prop :=
    (exists (t0 : ctree E1 B1 X) (s0 : ctree E2 B2 Y) σ σ',
        wsimK1 w (Active t0) (Active s0) /\ Rs w σ σ' /\
        sub a (Active (interp_state h1' t0 σ)) /\
        sub (Active (interp_state h2' s0 σ')) b)
    \/ (exists w0 Z Z' (e : E1 Z) (f : E2 Z')
          (k : Z -> ctree E1 B1 X) (g : Z' -> ctree E2 B2 Y) p q,
          (forall x y w', KRrcv L1 w0 e f x y w' ->
                     wsimK1 w' (Active (k x)) (Active (g y))) /\
          wsimKh w0 e f w p q /\
          Seq a (bindS p (kstep h1 k)) /\ Seq b (bindS q (kstep h2 g))).

  (* inside the handlers *)
  Lemma interp_bindK w0 Z Z' (e : E1 Z) (f : E2 Z')
    (k : Z -> ctree E1 B1 X) (g : Z' -> ctree E2 B2 Y) :
    (forall x y w', KRrcv L1 w0 e f x y w' ->
               wsimK1 w' (Active (k x)) (Active (g y))) ->
    forall w p q, wsimKh w0 e f w p q ->
             wsFK2 interp_relK w (bindS p (kstep h1 k)) (bindS q (kstep h2 g)).
  Proof.
    intros HK w p q SIM.
    eapply wsFK_mono;
      [| eapply wsFK_bind with (R0 := interp_relK) (SS := ans_relK w0 e f);
         [exact ext_trans | | apply wsimK_unfold, SIM]].
    - intros w1 a b [(st & ss & SIMp & EQ & EQ') | HR]; [| exact HR].
      right. exists w0, Z, Z', e, f, k, g, st, ss. auto.
    - intros w1 sx sy [HS HA]. apply wsFK_step. split; [| split; [| split]].
      + intros u TR. apply trans_step_inv' in TR as [EQ _].
        eapply sr_tau; [apply trans_step |]. apply sr_done. right.
        exists w1. split; [apply ext_refl |]. left.
        split; [reflexivity |].
        right. left. exists (k (snd sx)), (g (snd sy)), (fst sx), (fst sy).
        split; [eapply HK, HA | split; [exact HS | split]].
        * eapply sub_trans; [apply sub_Seq, EQ | apply sub_guard_l].
        * apply sub_guard_r.
      + intros l u NT NR NA TR. apply trans_step_inv' in TR as [_ ->]. now elim NT.
      + intros Z0 e0 k0 AN TR. apply trans_step_inv' in TR as [_ abs].
        discriminate abs.
      + intros l u RCV TR. apply trans_step_inv' in TR as [_ ->]. destruct RCV.
  Qed.

  (* at an interpreted tree *)
  Lemma interp_wsFK :
    forall w a b, wsFK Logic.eq L1 oom1 ub1 (@no_ang E1) (@no_ang E2) wsimK1 w a b ->
    forall (t0 : ctree E1 B1 X) (s0 : ctree E2 B2 Y),
    a = Active t0 -> b = Active s0 ->
    forall σ σ', Rs w σ σ' ->
    wsFK2 interp_relK w
      (Active (interp_state h1' t0 σ)) (Active (interp_state h2' s0 σ')).
  Proof.
    apply (@wsFK_ind' _ _ _ _ _ _ _ Logic.eq L1 oom1 ub1 (@no_ang E1) (@no_ang E2) wsimK1
             (fun w a b => forall (t0 : ctree E1 B1 X) (s0 : ctree E2 B2 Y),
                  a = Active t0 -> b = Active s0 ->
                  forall σ σ', Rs w σ σ' ->
                  wsFK2 interp_relK w (Active (interp_state h1' t0 σ))
                    (Active (interp_state h2' s0 σ')))).
    intros w a b (Hτ & Hv & _ & _) t0 s0 -> -> σ σ' HRs.
    (* the tree asks an event: its handler runs *)
    assert (DC : forall Z (e : E1 Z) k,
               trans (ask e) (Active t0) (Passive e k) ->
               wsFK2 interp_relK w
                 (Active (h1 _ e σ >>= kstep h1 k))
                 (Active (interp_state h2' s0 σ'))).
    { intros Z e k TRa. eapply wsFK_srun_r with (b := false).
      eapply srun_mono;
        [| eapply (srun_interp_state h2' angs2);
           [exact (Hv (ask e) (Passive e k) ltac:(discriminate)
                     (fun F : False => F) (fun F : False => F) TRa)
           | reflexivity]].
      intros b r (s1 & p & SUB).
      destruct p as [u | [OOM | (w' & l' & s2 & EX & TR' & HL & _ & SIM)]].
      - right. apply wsFK_ub. eapply ub_now_interpK; eauto.
      - right. apply wsFK_ooms; [exact ext_refl |].
        change (ooms oom2 angt2 (bindS (Active (h1 _ e σ)) (kstep h1 k))).
        apply ooms_bindS, H_oom, OOM.
      - right. subst w'. dependent destruction HL. rename HR into HA.
        destruct (trans_ask_inv TR') as (g & EQ). rewrite EQ in TR'.
        eapply wsimK_Seq_r with (s0 := Passive f g) in SIM; [| exact EQ].
        assert (HK : forall x y w', KRrcv L1 w e f x y w' ->
                                wsimK1 w' (Active (k x)) (Active (g y))).
        { intros x y w' HXY. apply wsimK_unfold in SIM.
          destruct SIM as [(_ & _ & _ & Kr)].
          destruct (Kr (rcv e x) (Active (k x)) I (trans_rcv e k x))
            as [UB | [_ ALL]].
          - now apply reaches_ub_passive in UB.
          - apply (ALL (rcv f y) (Active (g y)) w'); [apply trans_rcv |].
            now constructor. }
        eapply wsFK_sub_r;
          [| eapply sub_trans; [exact (sub_ask_interpK f g s1 σ' TR') | exact SUB]].
        change (wsFK2 interp_relK w (bindS (Active (h1 _ e σ)) (kstep h1 k))
                  (bindS (Active (h2 _ f σ')) (kstep h2 g))).
        eapply interp_bindK with (w0 := w) (e := e) (f := f); [exact HK |].
        apply H_h; [exact HA | exact HRs]. }
    apply wsFK_step. split; [| split; [| split]].
    - intros u TR. apply trans_interp_stepping_inv in TR
        as [(v & _ & abs & _) | [(t' & TRt & _ & SUBu) | (Z & e & k & TRa & TRh)]].
      + discriminate abs.
      + eapply srun_bind;
          [eapply (srun_interp_state h2' angs2); [exact (Hτ (Active t') TRt) | reflexivity] |].
        intros b r (s1 & p & SUB).
        destruct p as [u0 | (w' & EX & [[e wi] | [wi q]])].
        * eapply srun_any; [| eapply srun_mono; [| exact (ub_now_interpK s1 σ' r u0 SUB)]].
          -- intros ?. apply kf_tau_up.
          -- intros ? ? u'. now left.
        * subst w'. apply sr_done. right. exists w. split; [apply ext_refl |].
          left. split; [exact e |].
          left. exists t', s1, σ, σ'. auto.
        * subst w'. apply sr_done. right. exists w. split; [apply ext_refl |]. right.
          eapply wsFK_sub_l; [exact SUBu |]. eapply wsFK_sub_r; [| exact SUB].
          exact (q t' s1 eq_refl eq_refl σ σ' HRs).
      + destruct (DC Z e k TRa) as [(Dτ & _)]. exact (Dτ u TRh).
    - intros l u NT NR NA TR. apply trans_interp_stepping_inv in TR
        as [(v & TRv & -> & EQu) | [(t' & _ & abs & _) | (Z & e & k & TRa & TRh)]].
      + eapply srun_bind;
          [eapply (srun_interp_state h2' angs2);
           [exact (Hv (val v) (Active Stuck) ltac:(discriminate)
                     (fun F : False => F) (fun F : False => F) TRv)
           | reflexivity] |].
        intros b r (s1 & p & SUB).
        destruct p as [u0 | [[] | (w' & l' & s2 & EX & TR' & HL & _ & _)]].
        * eapply srun_any; [| eapply srun_mono; [| exact (ub_now_interpK s1 σ' r u0 SUB)]].
          -- auto.
          -- intros ? ? u'. now left.
        * subst w'. apply sr_done. right. right. dependent destruction HL.
          pose proof (EQ2 := trans_val_inv' TR'). rewrite EQ2 in TR'.
          exists w, (val (σ', y)), (Active Stuck).
          split; [apply ext_refl |]. split; [| split; [| split]].
          -- apply SUB. eapply trans_val_interp_state; exact TR'.
          -- constructor. now apply H_ret.
          -- exact (fun F : False => F).
          -- left. exists Stuck, Stuck, σ, σ'.
             split; [| split; [exact HRs | split]].
             ++ apply wsimK_is_stuck. intros l0 u0 T.
                now apply trans_stuck_inv in T.
             ++ intros l0 u0 T. rewrite EQu in T.
                now apply trans_stuck_inv in T.
             ++ intros l0 u0 T. rewrite interp_state_stuck in T.
                now apply trans_stuck_inv in T.
      + now elim NT.
      + destruct (DC Z e k TRa) as [(_ & Dv & _)]. exact (Dv l u NT NR NA TRh).
    - intros Z0 e0 k0 AN TR. apply trans_interp_stepping_inv in TR
        as [(v & _ & abs & _) | [(t' & _ & abs & _) | (Z & e & k & TRa & TRh)]].
      + discriminate abs.
      + discriminate abs.
      + destruct (DC Z e k TRa) as [(_ & _ & Da & _)]. exact (Da Z0 e0 k0 AN TRh).
    - intros l u RCV TR. exfalso. destruct l; try contradiction.
      now apply trans_rcv_active_inv in TR.
  Qed.

  Theorem wsimK_interp_state w (t : ctree E1 B1 X) (s : ctree E2 B2 Y) σ σ' :
    wsimK1 w (Active t) (Active s) -> Rs w σ σ' ->
    wsimK ext L2 oom2 ub2 angt2 angs2 w
      (Active (interp_state (stepping h1) t σ))
      (Active (interp_state (stepping h2) s σ')).
  Proof.
    intros SIM HRs.
    assert (HR : interp_relK w (Active (interp_state h1' t σ))
                   (Active (interp_state h2' s σ'))).
    { left. exists t, s, σ, σ'. repeat split; auto using sub_refl. }
    revert HR. fold h1' h2'.
    generalize (Active (interp_state h1' t σ)) as a,
               (Active (interp_state h2' s σ')) as b.
    clear t s σ σ' SIM HRs. revert w. unfold wsimK at 1. coinduction R CIH.
    intros w a b HR. cbn.
    eapply wsFK_mono with (R := interp_relK); [intros ? ? ? ?; now apply CIH |].
    destruct HR as [(t0 & s0 & σ & σ' & SIM & HRs & SUBa & SUBb)
                   | (w0 & Z & Z' & e & f & k & g & p & q & HK & SIMp & EQa & EQb)].
    - eapply wsFK_sub_l; [exact SUBa |]. eapply wsFK_sub_r; [| exact SUBb].
      eapply interp_wsFK; [apply wsimK_unfold, SIM | reflexivity.. | exact HRs].
    - eapply wsFK_Seq_l; [symmetry; exact EQa |].
      eapply wsFK_Seq_r; [| symmetry; exact EQb].
      now apply interp_bindK with (w0 := w0) (e := e) (f := f).
  Qed.

End MonoK.


(** ** The same for [interp], through [interp_state] at the state [unit]

    [wsim_interp] of the library with a world.  A handler is related
    from the world of its question, and returns in the world that the
    relation on answers allows. *)
Section Mono1K.
  Context {E1 E2 F1 F2 B1 B2 C1 C2 : Type -> Type} {X Y W : Type}
    `{HasB1 : B1 -< C1} `{HasB2 : B2 -< C2}.
  Variable ext : W -> W -> Prop.
  Hypothesis ext_refl : forall w, ext w w.
  Hypothesis ext_trans : forall w1 w2 w3, ext w1 w2 -> ext w2 w3 -> ext w1 w3.
  Variable L1 : @klrel E1 E2 X Y W.
  Variable L2 : @klrel F1 F2 X Y W.
  Variable oom1 : forall Z, E1 Z -> Prop.
  Variable ub1 : forall Z, E2 Z -> Prop.
  Variable oom2 : forall Z, F1 Z -> Prop.
  Variable ub2 : forall Z, F2 Z -> Prop.
  Variable angt2 : forall Z, F1 Z -> Prop.
  Variable angs2 : forall Z, F2 Z -> Prop.
  Variable h1 : E1 ~> ctree F1 C1.
  Variable h2 : E2 ~> ctree F2 C2.

  (* what a handler returns, for a question asked at [w] *)
  Definition ans1K (w : W) {Z Z'} (e : E1 Z) (f : E2 Z') : W -> rel Z Z' :=
    fun w' x y => KRrcv L1 w e f x y w'.

  Hypothesis H_ret : forall w x y, KRR L1 w x y -> KRR L2 w x y.
  Hypothesis H_h : forall w Z Z' (e : E1 Z) (f : E2 Z'),
      KRask L1 w e f ->
      wsimK ext (upd_klrel L2 (ans1K w e f)) oom2 ub2 angt2 angs2 w
        (Active (h1 _ e)) (Active (h2 _ f)).
  Hypothesis H_oom : forall Z (e : E1 Z),
      oom1 _ e -> ooms oom2 angt2 (Active (h1 _ e)).
  Hypothesis H_ub : forall Z (f : E2 Z),
      ub1 _ f -> reaches_ub ub2 angs2 (Active (h2 _ f)).

  Let SSu : W -> rel (unit * X) (unit * Y) := fun w a b => KRR L1 w (snd a) (snd b).

  Theorem wsimK_interp w (t : ctree E1 B1 X) (s : ctree E2 B2 Y) :
    wsimK Logic.eq L1 oom1 ub1 (@no_ang E1) (@no_ang E2) w (Active t) (Active s) ->
    wsimK ext L2 oom2 ub2 angt2 angs2 w
      (Active (interp (stepping1 h1) t)) (Active (interp (stepping1 h2) s)).
  Proof.
    intros SIM.
    eapply wsimK_Seq_l; [constructor; symmetry; apply interp_stepping_lift |].
    eapply wsimK_Seq_r; [constructor; symmetry; apply interp_stepping_lift |].
    unfold CTree.map. eapply wsimK_bind with (SS := SSu); [exact ext_trans | |].
    { intros w1 [[] x] [[] y] HS. apply wsimK_ret; [exact ext_refl | now apply H_ret]. }
    eapply (@wsimK_interp_state _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ext ext_refl ext_trans
              L1 (upd_klrel L2 SSu) oom1 ub1 oom2 ub2 angt2 angs2 (fun _ _ _ => True)
              (lift_handler h1) (lift_handler h2));
      [| | | | exact SIM | exact I].
    - intros w1 x y σ σ' HR _. exact HR.
    - intros w1 Z Z' e f σ σ' HA _. unfold lift_handler, CTree.map.
      eapply wsimK_bind with (SS := ans1K w1 e f); [exact ext_trans | | exact (H_h _ _ _ _ _ HA)].
      intros w2 x y HXY. apply wsimK_ret; [exact ext_refl |]. split; [exact I | exact HXY].
    - intros Z e σ OOM. unfold lift_handler, CTree.map.
      apply (ooms_bindS (fun x => Ret (tt, x)) (H_oom _ _ OOM)).
    - intros Z f σ' UB. unfold lift_handler, CTree.map.
      apply (reaches_ub_bindS (fun x => Ret (tt, x)) (H_ub _ _ UB)).
  Qed.

End Mono1K.
