(** * Postconditions of ctrees

    [t ⤳ Q]: every value [t] returns satisfies [Q].  This is the ctree
    counterpart of [ITree.Props.HasPost], stated with strong bisimulation:
    [t] is bisimilar to itself with returned values related by
    "equal, and satisfying [Q]".  *)

From Stdlib Require Import Morphisms RelationClasses.

From CTree Require Import
  CTree
  Eq
  Eq.Main.SBisim
  Eq.IterFacts.

From ITree Require Import
  Basics.HeterogeneousRelations.

From Vellvm Require Import
  Utils.CTreeUtil
  Theory.CTree.IterS.

Import CTreeNotations.
Import SBisimNotations.

Definition post_rel {X} (Q : X -> Prop) : X -> X -> Prop :=
  fun x y => x = y /\ Q x.

Definition has_post {E B X} (t : ctree E B X) (Q : X -> Prop) : Prop :=
  t (≃[post_rel Q]) t.

Module HasPostNotations.
  Notation "t ⤳ Q" := (has_post t Q) (at level 50).
End HasPostNotations.
Import HasPostNotations.

Section HasPost.
  Context {E B : Type -> Type}.

  Lemma has_post_weaken {X} (t : ctree E B X) (P Q : X -> Prop) :
    t ⤳ P ->
    (forall x, P x -> Q x) ->
    t ⤳ Q.
  Proof.
    unfold has_post, sbisimT; intros HP INCL.
    eapply sbisim_mono; [| apply HP].
    split3; cbn; auto.
    unfold post_rel; intros ? ? [-> ?]; split; auto.
  Qed.

  Lemma has_post_True {X} (t : ctree E B X) :
    t ⤳ (fun _ => True).
  Proof.
    assert (REFL : t ≃ t) by reflexivity.
    unfold has_post, sbisimT in *.
    eapply sbisim_mono; [| apply REFL].
    split3; cbn; auto.
    intros ? ? ->; split; auto.
  Qed.

  Lemma has_post_ret {X} (r : X) (Q : X -> Prop) :
    Q r ->
    (Ret r : ctree E B X) ⤳ Q.
  Proof.
    intros; apply sbisim_ret; split; auto.
  Qed.

  Lemma has_post_stuck {X} (Q : X -> Prop) :
    (Stuck : ctree E B X) ⤳ Q.
  Proof.
    apply is_stuck_sbisim; apply stuck_is_stuck.
  Qed.

  Lemma has_post_bind {X Y} (t : ctree E B X) (k : X -> ctree E B Y) S Q :
    t ⤳ S ->
    (forall x, S x -> k x ⤳ Q) ->
    (t >>= k) ⤳ Q.
  Proof.
    intros POST1 POST2.
    eapply sbisim_bind; [apply POST1 |].
    intros ? ? [<- ?]; now apply POST2.
  Qed.

  Lemma has_post_bind_weak {X Y} (t : ctree E B X) (k : X -> ctree E B Y) Q :
    (forall x, k x ⤳ Q) ->
    (t >>= k) ⤳ Q.
  Proof.
    intros; eapply has_post_bind; [apply has_post_True | auto].
  Qed.

  Lemma has_post_guard {X} (t : ctree E B X) Q :
    t ⤳ Q -> Guard t ⤳ Q.
  Proof.
    intros; now apply sbisim_guard_l, sbisim_guard_r.
  Qed.

  (** An event with no answer has every postcondition. *)
  Lemma has_post_trigger_cast {X} (e : E void) (Q : X -> Prop) :
    (trigger_cast' e : ctree E B X) ⤳ Q.
  Proof.
    apply sbisim_vis; [constructor | |]; intros [].
  Qed.

  Lemma has_post_iter_strong {R I}
    (body : I -> ctree E B (I + R)) (entry : I) (Inv : I -> Prop) (Q : R -> Prop) :
    (forall i, Inv i -> body i ⤳ sum_pred Inv Q) ->
    Inv entry ->
    CTree.iter body entry ⤳ Q.
  Proof.
    intros IND INIT.
    eapply sbisim_iter with (Ra := post_rel Inv) (Rb := post_rel Q).
    - intros b b'; split; [now constructor | apply build_rel_val].
    - intros i ? [<- HI].
      eapply sbisim_mono; [| apply (IND i HI)].
      split3; cbn; auto.
      intros a a0 HP; destruct HP as [<- HP].
      destruct a; cbn in HP; cbn; unfold post_rel; auto.
    - split; auto.
  Qed.

  Lemma has_post_iterS_strong {R I}
    (body : I -> ctree E B (I + R)) (entry : I) (Inv : I -> Prop) (Q : R -> Prop) :
    (forall i, Inv i -> body i ⤳ sum_pred Inv Q) ->
    Inv entry ->
    CTree.iterS body entry ⤳ Q.
  Proof.
    intros IND INIT.
    eapply sbisim_iterS with (Ra := post_rel Inv) (Rb := post_rel Q).
    - auto.
    - intros i ? [<- HI].
      eapply sbisim_mono; [| apply (IND i HI)].
      split3; cbn; auto.
      intros a a0 HP; destruct HP as [<- HP].
      destruct a; cbn in HP; cbn; unfold post_rel; auto.
    - split; auto.
  Qed.

  (** Continuations need only be related on the values that can be returned. *)
  Lemma sbisim_post_bind {X Y Y'} (RR : Y -> Y' -> Prop) Q
    (t : ctree E B X) (k1 : X -> ctree E B Y) (k2 : X -> ctree E B Y') :
    t ⤳ Q ->
    (forall x, Q x -> k1 x (≃[RR]) k2 x) ->
    t >>= k1 (≃[RR]) t >>= k2.
  Proof.
    intros POST EQ.
    eapply sbisim_bind; [apply POST |].
    intros ? ? [<- ?]; now apply EQ.
  Qed.

  (** The same, for bisimilarity. *)
  Lemma sbisim_post_bind_eq {X Y} Q (t : ctree E B X) (k1 k2 : X -> ctree E B Y) :
    t ⤳ Q ->
    (forall x, Q x -> k1 x ≃ k2 x) ->
    t >>= k1 ≃ t >>= k2.
  Proof.
    intros POST EQ.
    eapply sbisim_bind; [apply POST |].
    intros ? ? [<- ?]; now apply EQ.
  Qed.

End HasPost.
