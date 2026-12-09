(** * Generic lemmas for [Source/Adequacy.v].

    [interp_state] over [interp_mrec] where call answers carry a small copy
    [S'] of the state ([to]/[of] with [of (to s) = s]): VeLLVM's universes
    forbid its state in event answers, but not a copy of it. *)

From Stdlib Require Import Program.
From Coinduction Require Import all.
From ITree Require Import ITree Eq Events.State Events.StateFacts InterpFacts RecursionFacts TranslateFacts.
From Vellvm.Codegen Require Import Lib.StateMrec.

Import ITree.Basics.Basics.Monads ITreeNotations.
Local Open Scope itree_scope.

Section SplitMrec.
  Context {D E F : Type -> Type} {S S' : Type}.
  Context (tos : S -> S') (ofs : S' -> S) (of_to : forall s, ofs (tos s) = s).
  Context (ctx : D ~> itree (D +' E)) (h : E ~> stateT S (itree F)).

  (** A call with the caller's state; the answer carries the callee's final state. *)
  Variant DS : Type -> Type :=
  | DSCall {A} (d : D A) (s : S) : DS (A * S').

  Definition lift_s : (D +' E) ~> stateT S (itree (DS +' F)) :=
    fun _ e s => match e with
              | inl1 d => ITree.map (fun '(a, s') => (ofs s', a)) (ITree.trigger (inl1 (DSCall d s)))
              | inr1 e => translate inr1 (h _ e s)
              end.

  Definition ctx_s : DS ~> itree (DS +' F) :=
    fun _ c => match c in DS T return itree (DS +' F) T with
            | DSCall d s => ITree.map (fun '(s1, a) => (a, tos s1)) (interp_state lift_s (ctx _ d) s)
            end.

  Lemma call_step {R X} (d : D X) (k : X -> itree (D +' E) R) s :
    interp_mrec ctx_s (ITree.map (fun '(a, s') => (ofs s', a)) (ITree.trigger (inl1 (DSCall d s))) >>= fun sx => Tau (interp_state lift_s (k (snd sx)) (fst sx)))
    ≳ Tau (interp_mrec ctx_s (interp_state lift_s (ctx _ d >>= k) s)).
  Proof.
    unfold ITree.map. rewrite bind_bind, bind_trigger.
    rewrite unfold_interp_mrec; cbn [_interp_mrec observe ctx_s]. apply eqit_Tau.
    setoid_rewrite bind_ret_l. unfold ctx_s, ITree.map.
    rewrite bind_bind, interp_state_bind, !interp_mrec_bind.
    eapply eqit_bind; [reflexivity |]. intros [s1 a]; cbn.
    rewrite bind_ret_l, of_to; cbn.
    rewrite (unfold_interp_mrec ctx_s _ (Tau _)); cbn [_interp_mrec observe]. apply tau_euttge.
  Qed.

  Lemma interp_state_interp_mrec_split {R} (t : itree (D +' E) R) s :
    interp_state h (interp_mrec ctx t) s ≈ interp_mrec ctx_s (interp_state lift_s t s).
  Proof.
    revert t s. coinduction c CIH. intros t s.
    rewrite (unfold_interp_mrec ctx _ t), (unfold_interp_state lift_s t).
    destruct (observe t) as [r | t' | X [d | e] k]; cbn [_interp_mrec _interp_state lift_s].
    - rewrite interp_state_ret, (unfold_interp_mrec ctx_s); cbn [_interp_mrec]. constructor; reflexivity.
    - rewrite interp_state_tau, (unfold_interp_mrec ctx_s); cbn [_interp_mrec]. constructor. apply CIH.
    - rewrite interp_state_tau, call_step. constructor. apply CIH.
    - rewrite interp_state_vis, interp_mrec_bind, interp_mrec_translate_inr.
      eapply eqit_bind_chain with (UU := eq); [reflexivity |].
      intros x _ <-. rewrite (unfold_interp_mrec ctx_s); cbn [_interp_mrec]. constructor.
      rewrite interp_state_tau, tau_euttge. apply CIH.
  Qed.

  Lemma interp_state_mrec_split {A} (d : D A) s :
    interp_state h (mrec ctx d) s ≈ ITree.map (fun '(a, s') => (ofs s', a)) (mrec ctx_s (DSCall d s)).
  Proof.
    unfold mrec. rewrite interp_state_interp_mrec_split. cbn [ctx_s].
    unfold ITree.map. rewrite interp_mrec_bind, bind_bind.
    rewrite <- (bind_ret_r (interp_mrec ctx_s (interp_state lift_s (ctx A d) s))) at 1.
    eapply eqit_bind; [reflexivity |]. intros [s1 a].
    rewrite (unfold_interp_mrec ctx_s _ (Ret _)); cbn [_interp_mrec observe].
    cbn. rewrite bind_ret_l, of_to. reflexivity.
  Qed.
End SplitMrec.
Arguments DSCall {D S S' A}.
