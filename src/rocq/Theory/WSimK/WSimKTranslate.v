(** The simulation indexed by a world, and
    [translate].

    [wsim_translate] of the ctrees library (Interp/WSimTranslate.v) with
    a world.  The transitions of a translated tree are the library's
    ([trS], [trL], [trans_tr], [trans_tr_inv]). *)

From Stdlib Require Import Program.Equality.
From Coinduction Require Import all.
From ITree Require Import Core.Subevent.
From CTree Require Import CTree Fold Eq Eq.WBisim Eq.WSim Interp.WSimTranslate.
From Vellvm Require Import Theory.WSimK.WSimK.

Import CoindNotations.
Import CTree.
Import CTreeNotations.

Section MonoK.
  Context {E1 E2 F1 F2 C D : Type -> Type} {X Y W : Type}.
  Variable ext : W -> W -> Prop.
  Variable L1 : @klrel E1 F1 X Y W.
  Variable L2 : @klrel E2 F2 X Y W.
  Variable oom1 : forall Z, E1 Z -> Prop.
  Variable ub1 : forall Z, F1 Z -> Prop.
  Variable angt1 : forall Z, E1 Z -> Prop.
  Variable angs1 : forall Z, F1 Z -> Prop.
  Variable oom2 : forall Z, E2 Z -> Prop.
  Variable ub2 : forall Z, F2 Z -> Prop.
  Variable angt2 : forall Z, E2 Z -> Prop.
  Variable angs2 : forall Z, F2 Z -> Prop.
  Variable h1 : E1 ~> E2.
  Variable h2 : F1 ~> F2.

  Abbreviation wsimK1 := (wsimK (C := C) (D := D) ext L1 oom1 ub1 angt1 angs1).
  Abbreviation wsFK1 := (wsFK (C := C) (D := D) ext L1 oom1 ub1 angt1 angs1).
  Abbreviation wsFK2 := (wsFK (C := C) (D := D) ext L2 oom2 ub2 angt2 angs2).

  Hypothesis H_ret : forall w x y, KRR L1 w x y -> KRR L2 w x y.
  Hypothesis H_ask : forall w Z Z' (e : E1 Z) (f : F1 Z'),
      KRask L1 w e f -> KRask L2 w (h1 _ e) (h2 _ f).
  (* in both directions: the simulation takes every related answer *)
  Hypothesis H_rcv : forall w Z Z' (e : E1 Z) (f : F1 Z') x y w',
      KRrcv L2 w (h1 _ e) (h2 _ f) x y w' <-> KRrcv L1 w e f x y w'.
  Hypothesis H_oom : forall Z (e : E1 Z), oom1 _ e -> oom2 _ (h1 _ e).
  Hypothesis H_ub : forall Z (f : F1 Z), ub1 _ f -> ub2 _ (h2 _ f).
  Hypothesis H_angt : forall Z (e : E1 Z), angt2 _ (h1 _ e) <-> angt1 _ e.
  Hypothesis H_angs : forall Z (f : F1 Z), angs2 _ (h2 _ f) <-> angs1 _ f.

  Lemma at_tr w l l' :
    build_rel (at_world L1 w) l l' -> build_rel (at_world L2 w) (trL h1 l) (trL h2 l').
  Proof.
    intros [| ? ? e f HR | ? ? e f x y HR | x y HR]; cbn; constructor; cbn in *; auto.
  Qed.

  Lemma krcv_tr w l l' w' : krcv L1 w l l' w' -> krcv L2 w (trL h1 l) (trL h2 l') w'.
  Proof. intros [A B e f x y w1 H]. cbn. constructor. now apply H_rcv. Qed.

  Lemma krcv_tr_inv w l l' w' :
    is_rcv l -> krcv L2 w (trL h1 l) (trL h2 l') w' -> krcv L1 w l l' w'.
  Proof.
    intros RCV HL. destruct l; try contradiction.
    destruct l'; cbn in HL; dependent destruction HL.
    constructor. now apply H_rcv.
  Qed.

  Lemma ub_now_trK s : ub_now ub1 s -> ub_now ub2 (trS (B := D) (X := Y) h2 s).
  Proof.
    intros (l & s2 & TR & UB). exists (trL h2 l), (trS h2 s2).
    split; [now apply trans_tr |]. destruct l; cbn in *; auto.
  Qed.

  Lemma srun_trK (P : bool -> S F1 D Y -> Prop) (Q : bool -> S F2 D Y -> Prop) :
    (forall b s, P b s -> Q b (trS h2 s)) ->
    forall b s, srun angs1 P b s -> srun angs2 Q b (trS h2 s).
  Proof.
    intros HPQ b s A. induction A as [| ? ? ? TR _ IH | ? ? ? e k AN TR _ IH].
    - apply sr_done. auto.
    - eapply sr_tau; [exact (trans_tr h2 _ _ _ TR) | exact IH].
    - eapply sr_ang with (e := h2 _ e) (k := fun x => translate h2 (k x)).
      + now apply H_angs.
      + exact (trans_tr h2 _ _ _ TR).
      + exact IH.
  Qed.

  Definition tr_relK (w : W) (a : S E2 C X) (b : S F2 D Y) : Prop :=
    exists t s, wsimK1 w t s /\ Seq a (trS h1 t) /\ Seq b (trS h2 s).

  Lemma tr_relK_intro w t s a :
    wsimK1 w t s -> Seq a (trS h1 t) -> tr_relK w a (trS h2 s).
  Proof. intros SIM EQ. exists t, s. split; [exact SIM | split; [exact EQ | reflexivity]]. Qed.

  Lemma tr_wsFK w t s : wsFK1 wsimK1 w t s -> wsFK2 tr_relK w (trS h1 t) (trS h2 s).
  Proof.
    revert w t s.
    apply (@wsFK_ind' _ _ _ _ _ _ _ ext L1 oom1 ub1 angt1 angs1 wsimK1
             (fun w t s => wsFK2 tr_relK w (trS h1 t) (trS h2 s))).
    intros w t s (Hτ & Hv & Ha & Hr).
    apply wsFK_step. split; [| split; [| split]].
    - (* a silent step *)
      intros t2 TR.
      destruct (trans_tr_inv h1 _ _ _ TR _ (reflexivity _)) as (l & u & TR0 & EL & EQ).
      destruct l; try discriminate.
      eapply srun_trK; [| exact (Hτ u TR0)].
      intros b s' [UB | (w' & EX & [[-> SIM] | [_ Wi]])].
      + left. now apply ub_now_trK.
      + right. exists w'. split; [exact EX |]. left. split; [reflexivity |].
        eapply tr_relK_intro; eauto.
      + right. exists w'. split; [exact EX |]. right.
        eapply wsFK_Seq_l; [symmetry; exact EQ | exact Wi].
    - (* a visible step *)
      intros l2 t2 NT NR NA TR.
      destruct (trans_tr_inv h1 _ _ _ TR _ (reflexivity _)) as (l & u & TR0 & -> & EQ).
      assert (NT0 : l <> τ) by (intros ->; now apply NT).
      assert (NR0 : ~ is_rcv l) by (destruct l; auto).
      assert (NA0 : ~ angt_label angt1 l).
      { destruct l; cbn in *; auto. intros AN. now apply NA, H_angt. }
      eapply srun_trK; [| exact (Hv l u NT0 NR0 NA0 TR0)].
      intros b s1 [UB | [OOM | (w' & l' & s2 & EX & TR' & HL & NAs & SIM)]].
      + left. now apply ub_now_trK.
      + right. left. destruct l; cbn in *; auto.
      + right. right. exists w', (trL h2 l'), (trS h2 s2).
        split; [exact EX |].
        split; [now apply trans_tr |]. split; [now apply at_tr |].
        split; [| eapply tr_relK_intro; eauto].
        destruct l'; cbn in *; auto. intros AN. now apply NAs, H_angs.
    - (* an angelic event *)
      intros Z e2 k2 AN TR.
      destruct (trans_tr_inv h1 _ _ _ TR _ (reflexivity _)) as (l & u & TR0 & EL & EQ).
      destruct l; try discriminate. cbn in EL. dependent destruction EL.
      destruct (trans_ask_inv TR0) as (g & EQu).
      rewrite EQu in TR0. apply (trS_Seq h1) in EQu.
      pose proof (EQ' := transitivity EQ EQu). clear EQ EQu. cbn in EQ'. rename EQ' into EQ. dependent destruction EQ.
      eapply srun_trK; [| exact (Ha _ e g (proj1 (H_angt _ e) AN) TR0)].
      intros b s' [UB | (w' & x & EX & [[-> SIM] | [_ Wi]])].
      + left. now apply ub_now_trK.
      + right. exists w', x. split; [exact EX |]. left. split; [reflexivity |].
        eapply tr_relK_intro; [exact SIM |]. cbn. constructor. apply EQ.
      + right. exists w', x. split; [exact EX |]. right.
        eapply wsFK_Seq_l; [| exact Wi]. cbn. constructor. symmetry. apply EQ.
    - (* an answer *)
      intros l2 t2 RCV TR.
      destruct (trans_tr_inv h1 _ _ _ TR _ (reflexivity _)) as (l & u & TR0 & -> & EQ).
      assert (RCV0 : is_rcv l) by (destruct l; auto).
      destruct (Hr l u RCV0 TR0) as [UB | [(l' & s2 & w' & TR' & HL) ALL]].
      + left. unfold reaches_ub in *. eapply srun_trK; [| exact UB].
        intros ? s'. apply ub_now_trK.
      + right. split.
        * exists (trL h2 l'), (trS h2 s2), w'.
          split; [now apply trans_tr | now apply krcv_tr].
        * intros l2' s2' w2 TR2 HL2.
          destruct (trans_tr_inv h2 _ _ _ TR2 _ (reflexivity _)) as (l0 & u0 & TR1 & -> & EQ0).
          exists u, u0. split; [| split; [exact EQ | exact EQ0]].
          apply (ALL l0 u0 w2 TR1). now apply krcv_tr_inv.
  Qed.

  Theorem wsimK_translate w (t : ctree E1 C X) (s : ctree F1 D Y) :
    wsimK1 w (Active t) (Active s) ->
    wsimK ext L2 oom2 ub2 angt2 angs2 w
      (Active (translate h1 t)) (Active (translate h2 s)).
  Proof.
    intros SIM.
    assert (HR : tr_relK w (Active (translate h1 t)) (Active (translate h2 s))).
    { exists (Active t), (Active s). split; [exact SIM | split; reflexivity]. }
    revert HR.
    generalize (Active (translate h1 t)) as a, (Active (translate h2 s)) as b.
    clear t s SIM. revert w. unfold wsimK at 1. coinduction R CIH.
    intros w a b HR. cbn.
    eapply wsFK_mono with (R := tr_relK); [intros ? ? ? ?; now apply CIH |].
    destruct HR as (t & s & SIM & EQa & EQb).
    eapply wsFK_Seq_l; [symmetry; exact EQa |].
    eapply wsFK_Seq_r; [| symmetry; exact EQb].
    apply tr_wsFK, wsimK_unfold, SIM.
  Qed.

End MonoK.
