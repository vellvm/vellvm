(** * Facts about [CTree.iterS]

    [iterS] is [iter] with a [Step] on the back edge in place of a [Guard]:
    each iteration is a visible silent step, so that a loop that runs
    forever is not a stuck tree.  The library defines it and has no lemma
    about it. *)

From Coinduction Require Import all.

From CTree Require Import
  CTree
  Utils
  Eq
  Eq.Main.SBisim.

Import CTree.
Import CTreeNotations.
Import EquNotations.
Import SBisimNotations.


Lemma unfold_iterS {E B R I} (step : I -> ctree E B (I + R)) i :
  iterS step i
  ≅ lr <- step i;;
    match lr with
    | inl l => Step (iterS step l)
    | inr r => Ret r
    end.
Proof.
  now step.
Qed.

Theorem sbisim_iterS {E F C D A A' B B'}
  (L : lrel E F B B') (Ra : rel A A') (Rb : rel B B')
  (HRb : forall b b', Rb b b' -> RR L b b') :
  forall (step : A -> ctree E C (A + B)) (step' : A' -> ctree F D (A' + B')),
    (forall a a', Ra a a' -> step a (≃ upd_rel L (sum_rel Ra Rb)) step' a') ->
    forall a a', Ra a a' ->
            iterS step a (≃ L) iterS step' a'.
Proof.
  intros step step' H.
  unfold sbisimT. coinduction R CH. intros a a' Ha.
  rewrite !unfold_iterS.
  eapply (@bind_chain_gen _ _ _ _ _ _ _ _ L (sum_rel Ra Rb) (chain_b R)).
  - apply H, Ha.
  - intros [] [] Hx; try destruct Hx.
    + apply sb_step. now apply CH.
    + apply sb_ret. now apply HRb.
Qed.

(** [F'] is a prefix of the loop body [F]: at each index it either exits,
    handing the index over, or behaves like [F].  Then running [F] is
    running [F'] and, should it exit, carrying on with [F].

    The second loop is entered at the index the first one stopped at, so
    where the bodies agree [F] must not itself hand an index over (written
    with the relation of [has_post]). *)
Lemma iterS_prefix {E B A V} (F F' : A -> ctree E B (A + (A + V))) :
  (forall a,
      F' a ≅ Ret (inr (inl a)) \/
      (F' a ≅ F a /\
       F a (≃[fun x y => x = y /\ forall a', x <> inr (inl a')]) F a)) ->
  forall a,
    iterS F a
    ≃
    x <- iterS F' a;;
    match x with
    | inl a' => iterS F a'
    | inr v => Ret (inr v)
    end.
Proof.
  intros H.
  unfold sbisimT. coinduction R CH. intros a.
  destruct (H a) as [EQ|[EQ POST]].
  - rewrite (unfold_iterS F'), EQ, !bind_ret_l. reflexivity.
  - rewrite (unfold_iterS F), (unfold_iterS F'), EQ, bind_bind.
    eapply (@bind_chain_gen _ _ _ _ _ _ _ _ Leq
              (fun x y => x = y /\ forall a', x <> inr (inl a')) (chain_b R)).
    + apply POST.
    + intros x ? [<- NEQ]. destruct x as [a' | [a' | v]].
      * rewrite bind_step. apply sb_step. apply CH.
      * now contradiction (NEQ a').
      * rewrite bind_ret_l. reflexivity.
Qed.
