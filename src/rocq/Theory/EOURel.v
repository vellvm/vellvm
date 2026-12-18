(** * A relation on pure computations

    Two computations of [EOU] are related, source first, when their results
    are, up to the cuts of refinement: the source may have undefined
    behaviour or fail, and the target may run out of memory, whatever the
    other does. *)

From Stdlib Require Import List.

From ExtLib Require Import Structures.Monads.

From ITree Require Import Basics.HeterogeneousRelations.

From Vellvm Require Import
  Utils
  Semantics.EOU.

Import ListNotations.
Import MonadNotation.
Open Scope monad_scope.

Variant eou_rel {X1 X2} (RR : X1 -> X2 -> Prop) : EOU X1 -> EOU X2 -> Prop :=
| ER_ret x1 x2 : RR x1 x2 -> eou_rel RR (raise_ret x1) (raise_ret x2)
| ER_ub s e2   : eou_rel RR (raise_ub s) e2
| ER_err s e2  : eou_rel RR (raise_error s) e2
| ER_oom e1 s  : eou_rel RR e1 (raise_oom s).

#[export] Hint Constructors eou_rel : core.

(** ** The relation and the structure of the monad *)

(** [eou_rel] is reflexive at [eq]: parameter-independent pure
    computations (e.g. type guards, which mention no value) are related
    to themselves for free, with no case analysis on their input. *)
Lemma eou_rel_refl {A} (m : EOU A) : eou_rel eq m m.
Proof.
  destruct m; auto.
Qed.

(** Compatibility of [eou_rel] with the monadic structure of [EOU]. *)
Lemma eou_rel_bind {A1 A2 B1 B2} (RA : A1 -> A2 -> Prop) (RB : B1 -> B2 -> Prop)
  (m1 : EOU A1) (m2 : EOU A2) (k1 : A1 -> EOU B1) (k2 : A2 -> EOU B2) :
  eou_rel RA m1 m2 ->
  (forall a1 a2, RA a1 a2 -> eou_rel RB (k1 a1) (k2 a2)) ->
  eou_rel RB (bind m1 k1) (bind m2 k2).
Proof.
  intros [] KEQ; cbn; eauto.
Qed.

Lemma eou_rel_map_monad {A B1 B2} (RB : B1 -> B2 -> Prop)
  (f1 : A -> EOU B1) (f2 : A -> EOU B2) (l : list A) :
  (forall a, In a l -> eou_rel RB (f1 a) (f2 a)) ->
  eou_rel (Forall2 RB) (map_monad f1 l) (map_monad f2 l).
Proof.
  induction l as [| a l IH]; intros HIN; cbn.
  - now constructor.
  - eapply eou_rel_bind; [apply HIN; now left|].
    intros b1 b2 HB.
    eapply eou_rel_bind; [apply IH; intros; apply HIN; now right|].
    intros bs1 bs2 HBS.
    do 2 constructor; auto.
Qed.

(** Compatibility of [eou_rel] with [vec_loop] over pairwise-related
    lists of pairs. *)
Lemma eou_rel_vec_loop {A1 A2 B1 B2 C1 C2}
  (RA : A1 -> A2 -> Prop) (RB : B1 -> B2 -> Prop) (RC : C1 -> C2 -> Prop)
  (f1 : A1 -> B1 -> EOU C1) (f2 : A2 -> B2 -> EOU C2) :
  forall l1 l2,
    Forall2 (prod_rel RA RB) l1 l2 ->
    (forall a b a' b', RA a a' -> RB b b' -> eou_rel RC (f1 a b) (f2 a' b')) ->
    eou_rel (Forall2 RC) (vec_loop f1 l1) (vec_loop f2 l2).
Proof.
  intros l1 l2 F HF; induction F; cbn.
  - do 2 constructor.
  - destruct x as [a b], y as [a' b'], H as [Ha Hb]; cbn in *.
    eapply eou_rel_bind; [apply IHF|].
    intros acc1 acc2 HACC.
    eapply eou_rel_bind; [now apply HF|].
    intros v1 v2 HV.
    do 2 constructor; auto.
Qed.

(** [eou_rel_map_monad] generalized to two [Forall2]-related lists. *)
Lemma eou_rel_map_monad2 {A1 A2 B1 B2} (RA : A1 -> A2 -> Prop) (RB : B1 -> B2 -> Prop)
  (f1 : A1 -> EOU B1) (f2 : A2 -> EOU B2) :
  forall l1 l2,
    Forall2 RA l1 l2 ->
    (forall a1 a2, RA a1 a2 -> eou_rel RB (f1 a1) (f2 a2)) ->
    eou_rel (Forall2 RB) (map_monad f1 l1) (map_monad f2 l2).
Proof.
  intros l1 l2 F HF; induction F; cbn.
  - do 2 constructor.
  - eapply eou_rel_bind; [now apply HF|].
    intros b1 b2 HB.
    eapply eou_rel_bind; [apply IHF|].
    intros bs1 bs2 HBS.
    do 2 constructor; auto.
Qed.

(** [eou_rel] is monotone in its result relation: massaging the
    accumulator invariant of [eou_rel_map_monad_acc2] into the shape
    expected at each recursive call needs nothing more than
    strengthening the postcondition. *)
Lemma eou_rel_mono {A1 A2} (RR RR' : A1 -> A2 -> Prop) (m1 : EOU A1) (m2 : EOU A2) :
  (forall a1 a2, RR a1 a2 -> RR' a1 a2) ->
  eou_rel RR m1 m2 -> eou_rel RR' m1 m2.
Proof.
  intros SUB []; constructor; auto.
Qed.

(** [eou_rel_map_monad2] for [map_monad_acc]: the tail-recursive,
    accumulator-passing sibling of [map_monad] used by
    [get_consecutive_ptrs]/[read_bytes] for performance
    (see [Semantics/Implementations/Memory.v]). The accumulator
    invariant tracks, for any pair of related accumulators, that the
    result is the accumulator (reversed) followed by a [RB]-related
    suffix; [rev_append (b :: acc) bs' = rev_append acc (b :: bs')]
    holds by a single unfolding step of [rev_append], which is what
    lets the induction thread through the accumulator update. *)
Lemma eou_rel_map_monad_acc2 {A1 A2 B1 B2} (RA : A1 -> A2 -> Prop) (RB : B1 -> B2 -> Prop)
  (f1 : A1 -> EOU B1) (f2 : A2 -> EOU B2) :
  forall l1 l2,
    Forall2 RA l1 l2 ->
    (forall a1 a2, RA a1 a2 -> eou_rel RB (f1 a1) (f2 a2)) ->
    eou_rel (Forall2 RB) (map_monad_acc f1 l1) (map_monad_acc f2 l2).
Proof.
  intros l1 l2 F HF.
  unfold map_monad_acc.
  assert (H : forall xs1 xs2, Forall2 RA xs1 xs2 -> forall acc1 acc2,
           eou_rel
             (fun r1 r2 =>
                exists bs1 bs2,
                  r1 = rev_append acc1 bs1 /\
                  r2 = rev_append acc2 bs2 /\
                  Forall2 RB bs1 bs2)
             ((fix loop acc l :=
                 match l with
                 | [] => ret (rev_append acc [])
                 | a::l' => b <- f1 a;; loop (b::acc) l'
                 end) acc1 xs1)
             ((fix loop acc l :=
                 match l with
                 | [] => ret (rev_append acc [])
                 | a::l' => b <- f2 a;; loop (b::acc) l'
                 end) acc2 xs2)).
  { intros xs1 xs2 FA; induction FA as [| x1 x2 xs1 xs2 Rx FA' IH]; intros acc1 acc2; cbn.
    - constructor.
    exists [], []; auto.
    - eapply eou_rel_bind; [now apply HF |].
    intros b1 b2 HB.
    eapply eou_rel_mono; [| apply (IH (b1::acc1) (b2::acc2))].
    intros r1 r2 (bs1 & bs2 & -> & -> & HBS).
    exists (b1::bs1), (b2::bs2); auto.
  }
  eapply eou_rel_mono; [| apply (H l1 l2 F [] [])].
  intros r1 r2 (bs1 & bs2 & -> & -> & HBS); auto.
Qed.
