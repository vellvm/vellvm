(** * Refinement between Codegen trees: [ruttc] with source UB/failure and target OOM as cuts.
    Source OOM is not a cut: every Codegen IR runs the same stack check, so a source OOM must be
    matched by a target OOM. With OOM a cut on both sides, [refines] would not be transitive. *)

From Stdlib Require Import String Program FSets.FMapPositive.
From Stdlib Require ProofIrrelevance.
From ITree Require Import ITree Eq HeterogeneousRelations.
From Vellvm Require Import Utils.rutt_cutoff.
From Vellvm.Codegen Require Import Sem.Events.

Variant cut_oom : pred1 CgE := CutOOM s : cut_oom void (CgOOM s).
Variant cut_src : pred1 CgE :=
| CutUB s : cut_src void (CgUB s)
| CutFail s : cut_src void (CgFail s).

Definition refines {R1 R2} (RR : R1 -> R2 -> Prop)
  (src : itree CgE R1) (tgt : itree CgE R2) : Prop :=
  ruttc cut_src cut_oom FF4 FF6 RR src tgt.

(** Bodies with calls [D]: calls are related by [RCall]/[RCall'], no call is a cut. *)
Definition frefines {D1 D2 R1 R2} (RCall : prerel D1 D2) (RCall' : postrel D1 D2)
  (RR : R1 -> R2 -> Prop) (src : itree (D1 +' CgE) R1) (tgt : itree (D2 +' CgE) R2) : Prop :=
  ruttc (sum_pred1 FF1 cut_src) (sum_pred1 FF1 cut_oom)
    (sum_prerel RCall FF4) (sum_postrel RCall' FF6) RR src tgt.

(** Same calls, same answers. *)
Variant call_eq {D : Type -> Type} : prerel D D :=
  CallEq A (d : D A) : call_eq A A d d.
Variant ans_eq {D : Type -> Type} : postrel D D :=
  AnsEq A (d : D A) (a : A) : ans_eq A A d a d a.
Definition frefines_id {D R} (src tgt : itree (D +' CgE) R) : Prop :=
  frefines (@call_eq D) (@ans_eq D) eq src tgt.

(** ** Inversions without [Eqdep.eq_rect_eq]

    [dependent destruction] on these relations pulls in [Eqdep.Eq_rect_eq.eq_rect_eq]. The
    lemmas below state the inversion by matching on the indices instead. *)

Lemma sum_prerel_inv {E1 E2 D1 D2} (P1 : prerel E1 D1) (P2 : prerel E2 D2) A B e f :
  sum_prerel P1 P2 A B e f ->
  match e, f with
  | inl1 e, inl1 f => P1 _ _ e f
  | inr1 e, inr1 f => P2 _ _ e f
  | _, _ => False
  end.
Proof. destruct 1; auto. Qed.

Lemma sum_postrel_inv {E1 E2 D1 D2} (P1 : postrel E1 D1) (P2 : postrel E2 D2) A B e a f b :
  sum_postrel P1 P2 A B e a f b ->
  match e, f with
  | inl1 e, inl1 f => P1 _ _ e a f b
  | inr1 e, inr1 f => P2 _ _ e a f b
  | _, _ => False
  end.
Proof. destruct 1; auto. Qed.

Lemma sum_pred1_inv {E1 E2} (P1 : pred1 E1) (P2 : pred1 E2) A e :
  sum_pred1 P1 P2 A e -> match e with inl1 e => P1 _ e | inr1 e => P2 _ e end.
Proof. destruct 1; auto. Qed.

Lemma ans_eq_sig {D : Type -> Type} A B (d1 : D A) a (d2 : D B) b :
  ans_eq A B d1 a d2 b -> existT (fun X : Type => X) A a = existT _ B b.
Proof. intros []. reflexivity. Qed.

(** Equal answers at one type: needs UIP on [Type], taken from proof irrelevance. *)
Lemma ans_eq_inv {D : Type -> Type} A (d1 d2 : D A) a b : ans_eq A A d1 a d2 b -> a = b.
Proof.
  intros H. exact (ProofIrrelevance.ProofIrrelevanceTheory.EqdepTheory.inj_pairT2 _ _ _ _ _ (ans_eq_sig _ _ _ _ _ _ H)).
Qed.

(** Inverts every [sum_*] and [FF*] hypothesis. *)
Ltac inv_sums := repeat match goal with
  | H : sum_prerel _ _ _ _ _ _ |- _ => apply sum_prerel_inv in H; simpl in H
  | H : sum_postrel _ _ _ _ _ _ _ _ |- _ => apply sum_postrel_inv in H; simpl in H
  | H : sum_pred1 _ _ _ _ |- _ => apply sum_pred1_inv in H; simpl in H
  | H : FF1 _ _ |- _ => destruct H
  | H : FF4 _ _ _ _ |- _ => destruct H
  | H : FF6 _ _ _ _ _ _ |- _ => destruct H
  end.

Section Wrappers.
  Context {R1 R2 : Type}.

  Lemma refines_ret (RR : R1 -> R2 -> Prop) x y : RR x y -> refines RR (Ret x) (Ret y).
  Proof. apply ruttc_ret. Qed.

  Lemma refines_bind {T1 T2} (RT : T1 -> T2 -> Prop) (RR : R1 -> R2 -> Prop) t1 t2 k1 k2 :
    refines RT t1 t2 -> (forall a b, RT a b -> refines RR (k1 a) (k2 b)) ->
    refines RR (ITree.bind t1 k1) (ITree.bind t2 k2).
  Proof. apply ruttc_bind. Qed.

  Lemma refines_eutt_l (RR : R1 -> R2 -> Prop) t1 t1' t2 :
    t1 ≈ t1' -> refines RR t1' t2 -> refines RR t1 t2.
  Proof. apply ruttc_eutt_l. Qed.

  Lemma frefines_ret {D1 D2} RCall RCall' (RR : R1 -> R2 -> Prop) x y :
    RR x y -> @frefines D1 D2 _ _ RCall RCall' RR (Ret x) (Ret y).
  Proof. apply ruttc_ret. Qed.

  Lemma frefines_bind {D1 D2 T1 T2} RCall RCall' (RT : T1 -> T2 -> Prop) (RR : R1 -> R2 -> Prop)
    t1 t2 k1 k2 :
    @frefines D1 D2 _ _ RCall RCall' RT t1 t2 ->
    (forall a b, RT a b -> frefines RCall RCall' RR (k1 a) (k2 b)) ->
    frefines RCall RCall' RR (ITree.bind t1 k1) (ITree.bind t2 k2).
  Proof. apply ruttc_bind. Qed.

  Lemma frefines_iter {D1 D2 I1 I2} RCall RCall' (II : I1 -> I2 -> Prop) (RR : R1 -> R2 -> Prop) f1 f2 :
    (forall i1 i2, II i1 i2 -> @frefines D1 D2 _ _ RCall RCall' (sum_rel II RR) (f1 i1) (f2 i2)) ->
    forall i1 i2, II i1 i2 -> frefines RCall RCall' RR (ITree.iter f1 i1) (ITree.iter f2 i2).
  Proof. intros; eapply ruttc_iter; eauto. Qed.
End Wrappers.

Lemma frefines_mrec {D1 D2} (RCall : prerel D1 D2) (RCall' : postrel D1 D2)
  (bodies1 : D1 ~> itree (D1 +' CgE)) (bodies2 : D2 ~> itree (D2 +' CgE)) :
  (forall A B (d1 : D1 A) (d2 : D2 B), RCall A B d1 d2 ->
     frefines RCall RCall' (fun a b => RCall' A B d1 a d2 b) (bodies1 A d1) (bodies2 B d2)) ->
  forall A B (d1 : D1 A) (d2 : D2 B), RCall A B d1 d2 ->
    refines (fun a b => RCall' A B d1 a d2 b) (mrec bodies1 d1) (mrec bodies2 d2).
Proof. intros H A B d1 d2 HR. eapply ruttc_mrec; eauto. Qed.

Lemma frefines_id_refl {D R} (t : itree (D +' CgE) R) : frefines_id t t.
Proof.
  unfold frefines_id, frefines. revert t.
  coinduction c cih. intros t. rccbn.
  destruct (observe t) as [r|u|A [d|ce] k].
  - now constructor.
  - constructor; apply cih.
  - constructor; [now do 2 constructor|].
    intros a b H. inv_sums. apply ans_eq_inv in H. subst. apply cih.
  - destruct ce; [apply EqCutL|apply EqCutR|apply EqCutL]; now do 2 constructor.
Qed.

Lemma frefines_fail_l {D1 D2 R1 R2} RC RC' (RR : R1 -> R2 -> Prop) msg (t : itree (D2 +' CgE) R2) :
  @frefines D1 D2 _ _ RC RC' RR (fail msg) t.
Proof. unfold fail, cg_abort. apply ruttc_trigger_cutl. now do 2 constructor. Qed.

Lemma frefines_fail_bind_l {D1 D2 R1 R2 S} RC RC' (RR : R1 -> R2 -> Prop) msg
  (k : S -> itree (D1 +' CgE) R1) (t : itree (D2 +' CgE) R2) :
  @frefines D1 D2 _ _ RC RC' RR (ITree.bind (fail msg) k) t.
Proof.
  unfold fail, cg_abort, frefines. rewrite bind_bind. apply ruttc_trigger_cutl. now do 2 constructor.
Qed.

Lemma frefines_ub_l {D1 D2 R1 R2} RC RC' (RR : R1 -> R2 -> Prop) msg (t : itree (D2 +' CgE) R2) :
  @frefines D1 D2 _ _ RC RC' RR (ub msg) t.
Proof. unfold ub, cg_abort. apply ruttc_trigger_cutl. now do 2 constructor. Qed.

Lemma frefines_ub_bind_l {D1 D2 R1 R2 S} RC RC' (RR : R1 -> R2 -> Prop) msg
  (k : S -> itree (D1 +' CgE) R1) (t : itree (D2 +' CgE) R2) :
  @frefines D1 D2 _ _ RC RC' RR (ITree.bind (ub msg) k) t.
Proof. unfold ub, cg_abort, frefines. rewrite bind_bind. apply ruttc_trigger_cutl. now do 2 constructor. Qed.

Lemma frefines_call {D1 D2 R1 R2 A B} RC RC' (RR : R1 -> R2 -> Prop) (c : D1 A) (d : D2 B)
  (k1 : A -> itree (D1 +' CgE) R1) (k2 : B -> itree (D2 +' CgE) R2) :
  RC A B c d -> (forall a b, RC' A B c a d b -> frefines RC RC' RR (k1 a) (k2 b)) ->
  frefines RC RC' RR (ITree.bind (trigger c) k1) (ITree.bind (trigger d) k2).
Proof.
  intros H Hk. apply ruttc_trigger'.
  - cbn. constructor. exact H.
  - intros a b Hab. apply Hk. cbn in Hab. exact (sum_postrel_inv _ _ _ _ _ _ _ _ Hab).
Qed.

(** Same prefix on both sides. *)
Lemma frefines_same {D R1 R2 X} (RR : R1 -> R2 -> Prop) (t : itree (D +' CgE) X) k1 k2 :
  (forall x, frefines (@call_eq D) (@ans_eq D) RR (k1 x) (k2 x)) ->
  frefines (@call_eq D) (@ans_eq D) RR (ITree.bind t k1) (ITree.bind t k2).
Proof. intros H. eapply frefines_bind; [apply frefines_id_refl|]. intros ? ? <-; auto. Qed.

Ltac fail_l := first [apply frefines_fail_l | apply frefines_fail_bind_l].
