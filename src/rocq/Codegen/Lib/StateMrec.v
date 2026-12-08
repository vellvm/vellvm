(** * Moving an interpretation inside [mrec].

    [interp h (mrec ctx d)] equals an [mrec] whose bodies run under [h] and re-trigger inner
    calls; likewise for [interp_state], where calls carry the state ([StCall d s]). *)

From Stdlib Require Import Program.
From Coinduction Require Import all.
From ITree Require Import ITree Eq Events.State Events.StateFacts InterpFacts RecursionFacts TranslateFacts.

Import ITree.Basics.Basics.Monads.

(** [interp_mrec ctx] of a tree without calls only adds [Tau]s. *)
Lemma interp_mrec_translate_inr {D E R} (ctx : D ~> itree (D +' E)) (u : itree E R) :
  interp_mrec ctx (translate inr1 u) ≳ u.
Proof.
  revert u. coinduction c CIH. intros u.
  rewrite unfold_translate, unfold_interp_mrec.
  repeat red. destruct (observe u) as [r | u' | X e k]; cbn [_interp_mrec _interp _interp_state].
  - constructor; reflexivity.
  - constructor. apply CIH.
  - constructor. intros x. rewrite tau_euttge. apply CIH.
Qed.

Lemma bind_tau_euttge {E A B} (t : itree E A) (k : A -> itree E B) :
  ITree.bind t (fun x => Tau (k x)) ≳ ITree.bind t k.
Proof. setoid_rewrite tau_euttge. reflexivity. Qed.

(** ** [interp] *)

Section InterpMrec.
  Context {D E F : Type -> Type} (ctx : D ~> itree (D +' E)) (h : E ~> itree F).

  (** Calls stay events; other events are handled by [h]. *)
  Definition lift_h : (D +' E) ~> itree (D +' F) :=
    fun _ e => match e with
            | inl1 d => ITree.trigger (inl1 d)
            | inr1 e => translate inr1 (h _ e)
            end.

  Definition ctx_h : D ~> itree (D +' F) := fun _ d => interp lift_h (ctx _ d).

  Lemma interp_interp_mrec_commute {R} (t : itree (D +' E) R) :
    interp h (interp_mrec ctx t) ≈ interp_mrec ctx_h (interp lift_h t).
  Proof.
    revert t. coinduction c CIH. intros t.
    rewrite (unfold_interp_mrec ctx _ t), (unfold_interp t).
    destruct (observe t) as [r | t' | X [d | e] k]; cbn [_interp_mrec _interp lift_h].
    - rewrite interp_ret, (unfold_interp_mrec ctx_h); cbn [_interp_mrec]. constructor; reflexivity.
    - rewrite interp_tau, (unfold_interp_mrec ctx_h); cbn [_interp_mrec]. constructor. apply CIH.
    - rewrite interp_tau, bind_trigger, (unfold_interp_mrec ctx_h); cbn [_interp_mrec]. constructor.
      rewrite bind_tau_euttge. unfold ctx_h. rewrite <- interp_bind. apply CIH.
    - rewrite interp_vis, interp_mrec_bind, interp_mrec_translate_inr.
      eapply eqit_bind_chain with (UU := eq); [reflexivity |].
      intros x _ <-. rewrite (unfold_interp_mrec ctx_h); cbn [_interp_mrec]. constructor.
      rewrite interp_tau, tau_euttge. apply CIH.
  Qed.

  Lemma interp_mrec_commute {A} (d : D A) : interp h (mrec ctx d) ≈ mrec ctx_h d.
  Proof. apply interp_interp_mrec_commute. Qed.
End InterpMrec.

(** ** [interp_state]: a call carries the caller's state and returns the callee's final state. *)

Variant StCallE (D : Type -> Type) (S : Type) : Type -> Type :=
| StCall {A} (d : D A) (s : S) : StCallE D S (S * A).
Arguments StCall {D S A}.

Section InterpStateMrec.
  Context {D E F : Type -> Type} {S : Type}.
  Context (ctx : D ~> itree (D +' E)) (h : E ~> stateT S (itree F)).

  Definition lift_hs : (D +' E) ~> stateT S (itree (StCallE D S +' F)) :=
    fun _ e s => match e with
              | inl1 d => ITree.trigger (inl1 (StCall d s))
              | inr1 e => translate inr1 (h _ e s)
              end.

  Definition ctx_hs : StCallE D S ~> itree (StCallE D S +' F) :=
    fun _ c => match c with StCall d s => interp_state lift_hs (ctx _ d) s end.

  Lemma interp_state_interp_mrec_commute {R} (t : itree (D +' E) R) s :
    interp_state h (interp_mrec ctx t) s ≈ interp_mrec ctx_hs (interp_state lift_hs t s).
  Proof.
    revert t s. coinduction c CIH. intros t s.
    rewrite (unfold_interp_mrec ctx _ t), (unfold_interp_state lift_hs t).
    destruct (observe t) as [r | t' | X [d | e] k]; cbn [_interp_mrec _interp_state lift_hs].
    - rewrite interp_state_ret, (unfold_interp_mrec ctx_hs); cbn [_interp_mrec ctx_hs]. constructor; reflexivity.
    - rewrite interp_state_tau, (unfold_interp_mrec ctx_hs); cbn [_interp_mrec ctx_hs]. constructor. apply CIH.
    - rewrite interp_state_tau, bind_trigger, (unfold_interp_mrec ctx_hs); cbn [_interp_mrec ctx_hs]. constructor.
      change (ctx_hs _ (StCall d s)) with (interp_state lift_hs (ctx _ d) s).
      rewrite bind_tau_euttge, <- interp_state_bind. apply CIH.
    - rewrite interp_state_vis, interp_mrec_bind, interp_mrec_translate_inr.
      eapply eqit_bind_chain with (UU := eq); [reflexivity |].
      intros x _ <-. rewrite (unfold_interp_mrec ctx_hs); cbn [_interp_mrec ctx_hs]. constructor.
      rewrite interp_state_tau, tau_euttge. apply CIH.
  Qed.

  Lemma interp_state_mrec_commute {A} (d : D A) s :
    interp_state h (mrec ctx d) s ≈ mrec ctx_hs (StCall d s).
  Proof. apply interp_state_interp_mrec_commute. Qed.
End InterpStateMrec.
