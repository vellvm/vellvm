(** * Trees with no reachable [Stuck]

    [nostuck ch Q t]: following [t] along the answers [ch] gives to its
    choices, no [Stuck] node is reached, every choice has an answer, and
    every value returned satisfies [Q].  An event may be answered by
    anything.

    This is a statement about nodes, coinductive in every constructor: a
    tree that goes through [Guard]s forever satisfies it.  (Strong
    bisimilarity identifies such a tree with [Stuck], so the predicate is
    not invariant under [≃]; it is under [≅].)

    Rules: [bind], and the folds ([fold_ctree], [fold_state]), which is
    where the choices of one tree are answered by another.

    Nothing here is about LLVM: this file depends on the ctrees library
    only. *)

From Stdlib Require Import Morphisms.

From ExtLib Require Import
     Structures.Functor
     Structures.Monad.

From ITree Require Import
     Basics.Basics.
Import Basics.Monads.

From Coinduction Require Import all.

From CTree Require Import
     CTree
     Eq
     Interp.Fold
     Interp.FoldCTree
     Interp.FoldStateT
     Interp.Recursion
     Interp.RecursionFacts
     Interp.WSimRec.

Import CTreeNotations.
Import EquNotations.
Import CoindNotations.

Section NoStuck.
  Context {E B : Type -> Type} {X : Type}.
  (* the answer to a choice, if it has one *)
  Variable ch : forall Y, B Y -> option Y.
  Variable Q : X -> Prop.

  Definition nsb (R : ctree E B X -> Prop) (t : ctree E B X) : Prop :=
    match observe t with
    | RetF x => Q x
    | StuckF => False
    | StepF t => R t
    | GuardF t => R t
    | VisF e k => forall x, R (k x)
    | BrF c k => match ch _ c with Some x => R (k x) | None => False end
    end.

  Program Definition nsF : mon (ctree E B X -> Prop) := {| body := nsb |}.
  Next Obligation.
    rename H into INC, H0 into HR. unfold nsb in *.
    destruct (observe a); auto.
    destruct (ch _ c); auto.
  Qed.

  Definition nostuck : ctree E B X -> Prop := gfp nsF.

  Lemma nostuck_unfold t : nostuck t <-> nsb nostuck t.
  Proof.
    split; intros H.
    - apply (gfp_pfp nsF). exact H.
    - apply (b_chain (chain_gfp nsF)). exact H.
  Qed.

  (** Chain elements, and so [nostuck], are closed under [≅]. *)
  Lemma chain_equ {R : Chain nsF} :
    forall t u, t ≅ u -> `R t -> `R u.
  Proof.
    apply tower.
    - intros ? INC t u EQ H ? ?. eapply INC; eauto.
    - intros R' IH t u EQ H.
      cbn in *. unfold nsb in *.
      step in EQ. cbn in EQ. revert H.
      destruct EQ; auto.
      + now subst.
      + intros; eapply IH; eauto.
      + intros; eapply IH; eauto.
      + intros H x. eapply IH; eauto.
      + destruct (ch _ c); auto. intros; eapply IH; eauto.
  Qed.

  #[global] Instance chain_equ_proper {R : Chain nsF} :
    Proper (equ eq ==> iff) `R.
  Proof.
    intros t u EQ; split; apply chain_equ; [assumption | now symmetry].
  Qed.

  #[global] Instance nostuck_equ_proper : Proper (equ eq ==> iff) nostuck.
  Proof. apply (@chain_equ_proper (chain_gfp nsF)). Qed.

End NoStuck.

Arguments nostuck {E B X} ch Q t.

Section Rules.
  Context {E B : Type -> Type}.
  Variable ch : forall Y, B Y -> option Y.

  Lemma nostuck_weaken {X} (P Q : X -> Prop) (t : ctree E B X) :
    nostuck ch P t -> (forall x, P x -> Q x) -> nostuck ch Q t.
  Proof.
    intros H INCL. revert t H. unfold nostuck at 2. coinduction R CIH.
    intros t H. apply nostuck_unfold in H. cbn. unfold nsb in *.
    destruct (observe t); auto.
    destruct (ch _ c); auto.
  Qed.

  Lemma nostuck_ret {X} (Q : X -> Prop) (x : X) :
    Q x -> nostuck ch Q (Ret x : ctree E B X).
  Proof. intros. apply nostuck_unfold. exact H. Qed.

  Lemma nostuck_step {X} (Q : X -> Prop) (t : ctree E B X) :
    nostuck ch Q t -> nostuck ch Q (Step t).
  Proof. intros. apply nostuck_unfold. exact H. Qed.

  Lemma nostuck_guard {X} (Q : X -> Prop) (t : ctree E B X) :
    nostuck ch Q t -> nostuck ch Q (Guard t).
  Proof. intros. apply nostuck_unfold. exact H. Qed.

  Lemma nostuck_vis {X Y} (Q : X -> Prop) (e : E Y) (k : Y -> ctree E B X) :
    (forall y, nostuck ch Q (k y)) -> nostuck ch Q (Vis e k).
  Proof. intros. apply nostuck_unfold. exact H. Qed.

  Lemma nostuck_br {X Y} (Q : X -> Prop) (c : B Y) (k : Y -> ctree E B X) y :
    ch _ c = Some y -> nostuck ch Q (k y) -> nostuck ch Q (Br c k).
  Proof. intros EQ H. apply nostuck_unfold. unfold nsb. cbn. now rewrite EQ. Qed.

  (** [bind], up to: the continuation need only be in the chain. *)
  Lemma bind_chain {X Y} (S : X -> Prop) (Q : Y -> Prop) {R : Chain (nsF ch Q)} :
    forall (t : ctree E B X) (k : X -> ctree E B Y),
      nostuck ch S t ->
      (forall x, S x -> `R (k x)) ->
      `R (CTree.bind t k).
  Proof.
    apply tower.
    - intros ? INC t k Ht Hk ? ?.
      apply INC; auto.
      intros x Sx. apply leq_infx in H. apply H. now apply Hk.
    - intros R' IH t k Ht Hk.
      apply nostuck_unfold in Ht. unfold nsb in Ht.
      destruct (observe t) eqn:Ot.
      + eapply (@chain_equ _ _ _ ch Q (chain_b R'));
          [symmetry; rewrite (ctree_eta t), Ot, bind_ret_l; reflexivity |].
        now apply Hk.
      + contradiction.
      + eapply (@chain_equ _ _ _ ch Q (chain_b R'));
          [symmetry; rewrite (ctree_eta t), Ot, bind_step; reflexivity |].
        cbn. apply IH; auto.
        intros; apply (b_chain R'); now apply Hk.
      + eapply (@chain_equ _ _ _ ch Q (chain_b R'));
          [symmetry; rewrite (ctree_eta t), Ot, bind_guard; reflexivity |].
        cbn. apply IH; auto.
        intros; apply (b_chain R'); now apply Hk.
      + eapply (@chain_equ _ _ _ ch Q (chain_b R'));
          [symmetry; rewrite (ctree_eta t), Ot, bind_vis; reflexivity |].
        cbn. intros x. apply IH; auto.
        intros; apply (b_chain R'); now apply Hk.
      + eapply (@chain_equ _ _ _ ch Q (chain_b R'));
          [symmetry; rewrite (ctree_eta t), Ot, bind_br; reflexivity |].
        cbn. unfold nsb. cbn. destruct (ch _ c); [| contradiction].
        apply IH; auto.
        intros; apply (b_chain R'); now apply Hk.
  Qed.

  Lemma nostuck_bind {X Y} (S : X -> Prop) (Q : Y -> Prop)
    (t : ctree E B X) (k : X -> ctree E B Y) :
    nostuck ch S t ->
    (forall x, S x -> nostuck ch Q (k x)) ->
    nostuck ch Q (CTree.bind t k).
  Proof. apply (@bind_chain _ _ S Q (chain_gfp _)). Qed.

  Lemma nostuck_True {X} (Q : X -> Prop) (t : ctree E B X) :
    nostuck ch Q t -> nostuck ch (fun _ => True) t.
  Proof. intros; eapply nostuck_weaken; eauto. Qed.

  Lemma nostuck_bind_weak {X Y} (Q : Y -> Prop)
    (t : ctree E B X) (k : X -> ctree E B Y) :
    nostuck ch (fun _ => True) t ->
    (forall x, nostuck ch Q (k x)) ->
    nostuck ch Q (CTree.bind t k).
  Proof. intros; eapply nostuck_bind; eauto. Qed.

  Lemma nostuck_branch {Y} (c : B Y) y :
    ch _ c = Some y -> nostuck ch (eq y) (CTree.branch c : ctree E B Y).
  Proof. intros; eapply nostuck_br; eauto. now apply nostuck_ret. Qed.

  Lemma nostuck_trigger {Y} (e : E Y) :
    nostuck ch (fun _ => True) (CTree.trigger e : ctree E B Y).
  Proof. apply nostuck_vis. intros; now apply nostuck_ret. Qed.

End Rules.

(** ** Iteration and recursion *)
Section Iter.
  Context {E B : Type -> Type}.
  Variable ch : forall Y, B Y -> option Y.

  Definition sum_post {I R} (Inv : I -> Prop) (Q : R -> Prop) (x : I + R) : Prop :=
    match x with inl i => Inv i | inr r => Q r end.

  Lemma nostuck_iter {I R} (Inv : I -> Prop) (Q : R -> Prop)
    (body : I -> ctree E B (I + R)) :
    (forall i, Inv i -> nostuck ch (sum_post Inv Q) (body i)) ->
    forall i, Inv i -> nostuck ch Q (CTree.iter body i).
  Proof.
    intros Hbody. unfold nostuck. coinduction S CIH. intros i Hi.
    eapply (@chain_equ _ _ _ ch Q (chain_b S));
      [symmetry; apply unfold_iter |].
    eapply bind_chain; [apply Hbody; exact Hi |].
    intros [i' | r] H; cbn in *.
    - now apply CIH.
    - exact H.
  Qed.

  (* [iterS]: as [iter], with a [Step] per iteration *)
  Lemma unfold_iterS {I R} (body : I -> ctree E B (I + R)) i :
    CTree.iterS body i
      ≅ CTree.bind (body i)
          (fun lr => match lr with
                  | inl l => Step (CTree.iterS body l)
                  | inr r => Ret r
                  end).
  Proof. now step. Qed.

  Lemma nostuck_iterS {I R} (Inv : I -> Prop) (Q : R -> Prop)
    (body : I -> ctree E B (I + R)) :
    (forall i, Inv i -> nostuck ch (sum_post Inv Q) (body i)) ->
    forall i, Inv i -> nostuck ch Q (CTree.iterS body i).
  Proof.
    intros Hbody. unfold nostuck. coinduction S CIH. intros i Hi.
    eapply (@chain_equ _ _ _ ch Q (chain_b S));
      [symmetry; apply unfold_iterS |].
    eapply bind_chain; [apply Hbody; exact Hi |].
    intros [i' | r] H; cbn in *.
    - now apply CIH.
    - exact H.
  Qed.

  (** A recursive call is answered by the body of the callee. *)
  Lemma nostuck_interp_mrec {D : Type -> Type} (ctx : D ~> ctree (D +' E) B) :
    (forall Y (d : D Y), nostuck ch (fun _ => True) (ctx _ d)) ->
    forall {R} (Q : R -> Prop) (t : ctree (D +' E) B R),
      nostuck ch Q t -> nostuck ch Q (interp_mrec ctx t).
  Proof.
    intros Hctx R Q. unfold nostuck at 2. coinduction S CIH. intros t H.
    eapply (@chain_equ _ _ _ ch Q (chain_b S));
      [symmetry; apply unfold_interp_mrec |].
    apply nostuck_unfold in H. unfold nsb in H.
    destruct (observe t) eqn:Ot; cbn.
    - exact H.
    - contradiction.
    - apply (b_chain S). cbn. now apply CIH.
    - now apply CIH.
    - destruct e as [d | e]; cbn.
      + apply CIH. eapply nostuck_bind_weak; [apply Hctx | exact H].
      + intros x. apply (b_chain S). cbn. now apply CIH.
    - unfold nsb. cbn. destruct (ch _ c); [| contradiction].
      apply (b_chain S). cbn. now apply CIH.
  Qed.

  Lemma nostuck_mrec {D : Type -> Type} (ctx : D ~> ctree (D +' E) B) :
    (forall Y (d : D Y), nostuck ch (fun _ => True) (ctx _ d)) ->
    forall Y (d : D Y), nostuck ch (fun _ => True) (mrec ctx d).
  Proof. intros H Y d. unfold mrec. apply nostuck_interp_mrec; auto. Qed.

  (** The same for the knot that takes a [Step] at each call. *)
  Lemma nostuck_interp_mrecS {D : Type -> Type} (ctx : D ~> ctree (D +' E) B) :
    (forall Y (d : D Y), nostuck ch (fun _ => True) (ctx _ d)) ->
    forall {R} (Q : R -> Prop) (t : ctree (D +' E) B R),
      nostuck ch Q t -> nostuck ch Q (interp_mrecS ctx t).
  Proof.
    intros Hctx R Q. unfold nostuck at 2. coinduction S CIH. intros t H.
    eapply (@chain_equ _ _ _ ch Q (chain_b S));
      [symmetry; apply unfold_interp_mrecS |].
    apply nostuck_unfold in H. unfold nsb in H.
    destruct (observe t) eqn:Ot; cbn.
    - exact H.
    - contradiction.
    - apply (b_chain S). cbn. now apply CIH.
    - now apply CIH.
    - destruct e as [d | e]; cbn.
      + apply (b_chain S). cbn. apply CIH.
        eapply nostuck_bind_weak; [apply Hctx | exact H].
      + intros x. apply (b_chain S). cbn. now apply CIH.
    - unfold nsb. cbn. destruct (ch _ c); [| contradiction].
      apply (b_chain S). cbn. now apply CIH.
  Qed.

  Lemma nostuck_mrecS {D : Type -> Type} (ctx : D ~> ctree (D +' E) B) :
    (forall Y (d : D Y), nostuck ch (fun _ => True) (ctx _ d)) ->
    forall Y (d : D Y), nostuck ch (fun _ => True) (mrecS ctx d).
  Proof. intros H Y d. unfold mrecS. apply nostuck_interp_mrecS; auto. Qed.

End Iter.

(** ** Renaming the events *)
Section Translate.
  Context {E F B : Type -> Type}.
  Variable ch : forall Y, B Y -> option Y.
  Variable h : E ~> F.

  Lemma nostuck_translate {X} (Q : X -> Prop) : forall (t : ctree E B X),
      nostuck ch Q t -> nostuck ch Q (translate h t).
  Proof.
    unfold nostuck at 2. coinduction R CIH. intros t H.
    apply nostuck_unfold in H. unfold nsb in H.
    eapply (@chain_equ _ _ _ ch Q (chain_b R));
      [symmetry; apply unfold_translate |].
    destruct (observe t) eqn:Ot; cbn.
    - exact H.
    - contradiction.
    - now apply CIH.
    - now apply CIH.
    - intros x. now apply CIH.
    - unfold nsb. cbn. destruct (ch _ c); [| contradiction].
      now apply CIH.
  Qed.

End Translate.

(** ** Folds

    The choices of the folded tree are answered by [ch1]; the scheduler [g]
    must return that answer.  The handler may do anything that is not
    stuck, under the answers [ch2] to the choices of the result. *)
Section FoldCTree.
  Context {E F C D : Type -> Type}.
  Variable ch1 : forall Y, C Y -> option Y.
  Variable ch2 : forall Y, D Y -> option Y.
  Variable (h : E ~> ctree F D) (g : C ~> ctree F D).
  Hypothesis Hh : forall Y (e : E Y), nostuck ch2 (fun _ => True) (h _ e).
  Hypothesis Hg : forall Y (c : C Y) x,
      ch1 _ c = Some x -> nostuck ch2 (eq x) (g _ c).

  Lemma nostuck_fold_ctree {X} (Q : X -> Prop) : forall (t : ctree E C X),
      nostuck ch1 Q t -> nostuck ch2 Q (@fold_ctree _ _ _ _ h g _ t).
  Proof.
    unfold nostuck at 2. coinduction R CIH. intros t H.
    apply nostuck_unfold in H. unfold nsb in H.
    eapply (@chain_equ _ _ _ ch2 Q (chain_b R));
      [symmetry; apply unfold_fold_ctree |].
    destruct (observe t) eqn:Ot.
    - exact H.
    - contradiction.
    - cbn. apply (b_chain R). cbn. now apply CIH.
    - cbn. now apply CIH.
    - eapply bind_chain; [apply Hh |].
      intros x _. cbn. now apply CIH.
    - destruct (ch1 _ c) eqn:CH; [| contradiction].
      eapply bind_chain; [apply Hg; eassumption |].
      intros ? <-. cbn. now apply CIH.
  Qed.

End FoldCTree.

Section FoldState.
  Context {E F C D : Type -> Type} {S : Type}.
  Variable ch1 : forall Y, C Y -> option Y.
  Variable ch2 : forall Y, D Y -> option Y.
  Variable (h : E ~> stateT S (ctree F D)) (g : C ~> stateT S (ctree F D)).
  (* an invariant of the state *)
  Variable I : S -> Prop.
  Hypothesis Hh : forall Y (e : E Y) s,
      I s -> nostuck ch2 (fun sx => I (fst sx)) (h _ e s).
  Hypothesis Hg : forall Y (c : C Y) x s,
      I s -> ch1 _ c = Some x ->
      nostuck ch2 (fun sy => fst sy = s /\ snd sy = x) (g _ c s).

  Lemma nostuck_fold_state {X} (Q : X -> Prop) : forall (t : ctree E C X) s,
      nostuck ch1 Q t -> I s ->
      nostuck ch2 (fun sx => I (fst sx) /\ Q (snd sx)) (fold_state h g t s).
  Proof.
    unfold nostuck at 2. coinduction R CIH. intros t s H Is.
    apply nostuck_unfold in H. unfold nsb in H.
    eapply (@chain_equ _ _ _ ch2 _ (chain_b R));
      [symmetry; apply unfold_fold_state |].
    destruct (observe t) eqn:Ot.
    - cbn. split; assumption.
    - contradiction.
    - cbn. apply (b_chain R). cbn. now apply CIH.
    - cbn. now apply CIH.
    - eapply bind_chain; [apply Hh; assumption |].
      intros [s' x] Is'. cbn. now apply CIH.
    - destruct (ch1 _ c) eqn:CH; [| contradiction].
      eapply bind_chain; [apply Hg; eassumption |].
      intros [s' y] [E1 E2]; cbn in *; subst. now apply CIH.
  Qed.

End FoldState.
