(** A loop whose iterations ask an event, for the
    simulation indexed by a world.

    [wsim_iter_event] (Eq/WSim.v) of the ctrees library with a world.
    A loop of [iter] passes from one iteration to the next by a guard,
    which the simulation does not see; so an iteration that goes on
    must first ask an event.  The next iteration starts in the world
    the answer and the rest of the iteration lead to. *)

From Stdlib Require Import Program.Equality.
From Coinduction Require Import all.
From ExtLib Require Import Structures.Monad.
From ITree Require Import Basics.Basics Core.Subevent Indexed.Sum.
From CTree Require Import
  CTree Eq Eq.Main.Epsilon Eq.WBisim Eq.WSim.
From Vellvm Require Import Theory.WSimK.WSimK Theory.WSimK.WSimKCatch.

Import CoindNotations.
Import CTree.
Import CTreeNotations.

Section EventStep.
  Context {E F C D : Type -> Type} {X Y W : Type}.
  Variable ext : W -> W -> Prop.
  Hypothesis ext_refl : forall w, ext w w.
  Variable L : @klrel E F X Y W.
  Variable oom : forall Z, E Z -> Prop.
  Variable ub : forall Z, F Z -> Prop.
  Variable angt : forall Z, E Z -> Prop.
  Variable angs : forall Z, F Z -> Prop.

  (* an event, one step of the simulation: for coinductive proofs *)
  Lemma wsFK_event R w {Z Z'} (e : E Z) (f : F Z')
    (k : Z -> ctree E C X) (k' : Z' -> ctree F D Y) :
    KRask L w e f -> ~ angt _ e -> ~ angs _ f ->
    (forall u, Seq u (Passive e k) -> R w u (Passive f k')) ->
    wsFK ext L oom ub angt angs R w (Active (Vis e k)) (Active (Vis f k')).
  Proof.
    intros HA NAt NAs H. apply wsFK_step.
    split; [| split; [| split]].
    - intros t' TR. apply trans_vis_inv' in TR as [_ abs]. discriminate abs.
    - intros l t' NT NR NA TR. apply trans_vis_inv' in TR as [EQ ->].
      apply sr_done. right. right. exists w, (ask f), (Passive f k').
      split; [apply ext_refl |].
      split; [apply trans_ask | split; [now constructor | split; [exact NAs |]]].
      now apply H.
    - intros Z0 e0 k0 AN TR. apply trans_vis_inv' in TR as [_ abs].
      dependent destruction abs. now apply NAt in AN.
    - intros l t' RCV TR. apply trans_vis_inv' in TR as [_ ->]. destruct RCV.
  Qed.
End EventStep.

Section IterEventK.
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

  (* an iteration that goes on, and one that cannot *)
  Let S1 : W -> rel (A + B) (A' + B') := fun w => sum_rel (Ra w) (Rb w).
  Let S0 : W -> rel (A + B) (A' + B') := fun w => sum_rel (fun _ _ => False) (Rb w).

  Variant iter_bodyK (w : W) (t : ctree E C (A + B)) (s : ctree F D (A' + B')) : Prop :=
  | ibk_end :
      wsimK ext (upd_klrel L S0) oom ub angt angs w (Active t) (Active s) -> iter_bodyK w t s
  | ibk_event Z Z' (e : E Z) (f : F Z') k k' :
      equ eq t (Vis e k) -> equ eq s (Vis f k') ->
      KRask L w e f -> ~ angt _ e -> ~ angs _ f ->
      (forall x, exists y w', KRrcv L w e f x y w') ->
      (forall x y w', KRrcv L w e f x y w' ->
              wsimK ext (upd_klrel L S1) oom ub angt angs w' (Active (k x)) (Active (k' y))) ->
      iter_bodyK w t s.

  Hypothesis HRb : forall w b b', Rb w b b' -> KRR L w b b'.
  Hypothesis Hstep : forall w a a', Ra w a a' -> iter_bodyK w (step a) (step' a').

  Let kI (lr : A + B) : ctree E C B :=
        match lr with inl l => Guard (iter step l) | inr r => Ret r end.
  Let kI' (lr : A' + B') : ctree F D B' :=
        match lr with inl l => Guard (iter step' l) | inr r => Ret r end.

  Let WW : W -> S E C B -> S F D B' -> Prop := wsimK ext L oom ub angt angs.
  Let T0 := bind_cloK ext L S0 oom ub angt angs kI kI' WW.
  Let T := bind_cloK ext L S1 oom ub angt angs kI kI' T0.
  Let T' := bind_cloK ext L S0 oom ub angt angs kI kI'
              (bind_cloK ext L S1 oom ub angt angs kI kI' WW).

  Lemma iterK_T'_T w t r : T' w t r -> T w t r.
  Proof.
    intros [H | [H | H]].
    - right. left. exact H.
    - left. exact H.
    - right. right. exact H.
  Qed.

  Lemma iterK_k0 w lr lr' :
    S0 w lr lr' ->
    wsFK ext L oom ub angt angs T' w (Active (kI lr)) (Active (kI' lr')).
  Proof.
    destruct lr as [i | r], lr' as [i' | r']; intros HS; try destruct HS; cbn.
    apply wsFK_ret; [exact ext_refl | now apply HRb |].
    intros t' EQ. right. right. now apply wsimK_stuck_Seq.
  Qed.

  (* one iteration *)
  Lemma iterK_once w a a' :
    Ra w a a' ->
    wsFK ext L oom ub angt angs T w (Active (iter step a)) (Active (iter step' a')).
  Proof.
    intros HA.
    destruct (Hstep _ _ _ HA) as [SIM | Z Z' e f k k' EQ EQ' HA' NAt NAs EX ALL].
    - eapply wsFK_Seq_l; [constructor; symmetry; apply iter_unfold |].
      eapply wsFK_Seq_r; [| constructor; symmetry; apply iter_unfold].
      eapply wsFK_mono; [exact iterK_T'_T |].
      apply wsimK_unfold in SIM.
      exact (@wsFK_bind _ _ _ _ _ _ _ _ _ ext ext_trans L S0 oom ub angt angs kI kI' _ iterK_k0
               w (Active (step a)) (Active (step' a')) SIM).
    - assert (EQt : equ eq (iter step a) (Vis e (fun x => k x >>= kI))).
      { rewrite (iter_unfold step a), EQ, bind_vis. reflexivity. }
      assert (EQs : equ eq (iter step' a') (Vis f (fun x => k' x >>= kI'))).
      { rewrite (iter_unfold step' a'), EQ', bind_vis. reflexivity. }
      eapply wsFK_Seq_l; [constructor; symmetry; exact EQt |].
      eapply wsFK_Seq_r; [| constructor; symmetry; exact EQs].
      apply wsFK_event; auto.
      intros u Hu. left. exists (Passive e k), (Passive f k').
      split; [| split; [exact Hu | reflexivity]].
      apply wsimK_passive; auto.
  Qed.

  Lemma iterK_k1 w lr lr' :
    S1 w lr lr' ->
    wsFK ext L oom ub angt angs T w (Active (kI lr)) (Active (kI' lr')).
  Proof.
    destruct lr as [i | r], lr' as [i' | r']; intros HS; try destruct HS; cbn.
    - eapply wsFK_sub_l; [apply sub_guard_l |].
      eapply wsFK_sub_r; [| apply sub_guard_r]. now apply iterK_once.
    - apply wsFK_ret; [exact ext_refl | now apply HRb |].
      intros t' EQ. right. right. now apply wsimK_stuck_Seq.
  Qed.

  Lemma iterK_T_step w t r : T w t r -> wsFK ext L oom ub angt angs T w t r.
  Proof.
    intros [(st & ss & SIM & EQ & EQ') | [(st & ss & SIM & EQ & EQ') | SIM]].
    - eapply wsFK_Seq_l; [symmetry; exact EQ |].
      eapply wsFK_Seq_r; [| symmetry; exact EQ'].
      apply wsimK_unfold in SIM.
      exact (@wsFK_bind _ _ _ _ _ _ _ _ _ ext ext_trans L S1 oom ub angt angs kI kI' _ iterK_k1
               w st ss SIM).
    - eapply wsFK_Seq_l; [symmetry; exact EQ |].
      eapply wsFK_Seq_r; [| symmetry; exact EQ'].
      eapply wsFK_mono; [exact iterK_T'_T |].
      apply wsimK_unfold in SIM.
      exact (@wsFK_bind _ _ _ _ _ _ _ _ _ ext ext_trans L S0 oom ub angt angs kI kI' _ iterK_k0
               w st ss SIM).
    - eapply wsFK_mono; [| apply wsimK_unfold, SIM].
      intros ? ? ? ?. right. right. assumption.
  Qed.

  Theorem wsimK_iter_event w a a' :
    Ra w a a' ->
    wsimK ext L oom ub angt angs w (Active (iter step a)) (Active (iter step' a')).
  Proof.
    intros HA.
    assert (HT : T w (Active (iter step a)) (Active (iter step' a'))).
    { destruct (Hstep _ _ _ HA) as [SIM | Z Z' e f k k' EQ EQ' HA' NAt NAs EX ALL].
      - right. left. exists (Active (step a)), (Active (step' a')).
        split; [exact SIM | split; constructor; apply iter_unfold].
      - left. exists (Active (step a)), (Active (step' a')).
        split; [| split; constructor; apply iter_unfold].
        eapply wsimK_Seq_l; [constructor; symmetry; exact EQ |].
        eapply wsimK_Seq_r; [constructor; symmetry; exact EQ' |].
        apply wsimK_event; auto. }
    revert HT.
    generalize (Active (iter step a) : S E C B) as t,
               (Active (iter step' a') : S F D B') as r.
    clear HA. revert w. unfold wsimK at 1. coinduction R CIH. intros w t r HT; cbn.
    eapply wsFK_mono; [| apply iterK_T_step, HT].
    intros ? ? ? ?. now apply CIH.
  Qed.

End IterEventK.
