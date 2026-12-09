(** * List and finite-map facts shared by the pass proofs. *)

From Stdlib Require Import List Bool PArith Arith Lia SetoidList FSets.FMapPositive.
Import ListNotations.

Ltac andb := repeat match goal with
  | H : (_ && _)%bool = true |- _ => apply andb_true_iff in H; destruct H
  end.

(** ** Lists *)

Lemma existsb_eqb_In (b : positive) l : existsb (Pos.eqb b) l = true <-> In b l.
Proof.
  rewrite existsb_exists. split.
  - intros [x [H E]]. apply Pos.eqb_eq in E; subst; auto.
  - intros H; exists b; rewrite Pos.eqb_refl; auto.
Qed.

Fixpoint nodup_pos (l : list positive) : bool :=
  match l with [] => true | x :: l => negb (existsb (Pos.eqb x) l) && nodup_pos l end.

Lemma nodup_pos_NoDup l : nodup_pos l = true -> NoDup l.
Proof.
  induction l as [|x l IH]; simpl; intros H; constructor.
  - apply andb_prop in H as [H _]. apply negb_true_iff in H.
    intros Hx. apply existsb_eqb_In in Hx. congruence.
  - apply andb_prop in H as [_ H]. auto.
Qed.

Lemma nodup_pos_complete l : NoDup l -> nodup_pos l = true.
Proof.
  induction 1 as [|x l Hx _ IH]; cbn; auto. rewrite IH, andb_true_r.
  apply negb_true_iff. destruct (existsb (Pos.eqb x) l) eqn:E; auto.
  apply existsb_eqb_In in E. contradiction.
Qed.

Lemma combine_seq_nth {A} (l : list A) k i x :
  In (i, x) (combine (seq k (length l)) l) -> exists j, i = (k + j)%nat /\ nth_error l j = Some x.
Proof.
  revert k; induction l as [|a l IH]; intros k; cbn; [intros []|].
  intros [H|H].
  - injection H as <- <-. exists 0%nat. split; [lia|auto].
  - destruct (IH _ H) as (j & -> & Hj). exists (S j). split; [lia|auto].
Qed.

Lemma In_combine_seq {A} (l : list A) k i x :
  nth_error l i = Some x -> In ((k + i)%nat, x) (combine (seq k (length l)) l).
Proof.
  revert k i; induction l as [|y l IH]; intros k [|i] H; cbn in *; try discriminate.
  - injection H as ->. left. f_equal. lia.
  - right. replace (k + S i)%nat with (S k + i)%nat by lia. auto.
Qed.

Lemma nth_error_combine {A B} (a : list A) (b : list B) : forall k,
  nth_error (combine a b) k =
  match nth_error a k, nth_error b k with Some x, Some y => Some (x, y) | _, _ => None end.
Proof.
  revert b. induction a as [|x a IH]; intros [|y b] [|k]; cbn; auto.
  destruct (nth_error a k); auto.
Qed.

Lemma Forall2_nth_l {A B} (R : A -> B -> Prop) l1 l2 : Forall2 R l1 l2 ->
  forall k x, nth_error l1 k = Some x -> exists y, nth_error l2 k = Some y /\ R x y.
Proof.
  induction 1 as [|a b l1 l2 Hab _ IH]; intros [|k] x H; cbn in H; try discriminate.
  - injection H as <-. cbn. eauto.
  - cbn. eauto.
Qed.

Lemma NoDup_map_inj {A B} (h : A -> B) l :
  NoDup l -> (forall a b, In a l -> In b l -> h a = h b -> a = b) -> NoDup (map h l).
Proof.
  induction 1 as [|x l Hx Hl IH]; intros Hi; cbn; constructor.
  - intros Hin. apply in_map_iff in Hin as (y & Hy & Hin).
    assert (y = x) as -> by (apply Hi; cbn; auto). contradiction.
  - apply IH. intros a b Ha Hb. apply Hi; cbn; auto.
Qed.

Lemma flat_map_map' {A B C} (g : B -> list C) (h : A -> B) l :
  flat_map g (map h l) = flat_map (fun x => g (h x)) l.
Proof. induction l; cbn; f_equal; auto. Qed.

Lemma fold_max_ge l : forall a, (a <= fold_left Pos.max l a)%positive.
Proof. induction l as [|x l IH]; intros a; cbn; [lia|]. etransitivity; [|apply IH]. lia. Qed.

Lemma fold_max_in l : forall a r, In r l -> (r <= fold_left Pos.max l a)%positive.
Proof.
  induction l as [|x l IH]; intros a r H; [destruct H|]. cbn. destruct H as [<-|H]; auto.
  etransitivity; [|apply fold_max_ge]. lia.
Qed.

Lemma fold_nmax_ge l : forall a, (a <= fold_left Nat.max l a)%nat.
Proof. induction l as [|x l IH]; intros a; cbn; [lia|]. etransitivity; [|apply IH]. lia. Qed.

Lemma fold_nmax_in l : forall a r, In r l -> (r <= fold_left Nat.max l a)%nat.
Proof.
  induction l as [|x l IH]; intros a r H; [destruct H|]. cbn. destruct H as [<-|H]; auto.
  etransitivity; [|apply fold_nmax_ge]. lia.
Qed.

(** ** Positive maps *)

Lemma find_map {A B} (f : A -> B) (m : PositiveMap.tree A) i :
  PositiveMap.find i (PositiveMap.map f m) = option_map f (PositiveMap.find i m).
Proof. unfold PositiveMap.map. now rewrite PositiveMap.gmapi. Qed.

Lemma elements_nodup {A} (m : PositiveMap.tree A) : NoDup (map fst (PositiveMap.elements m)).
Proof.
  pose proof (PositiveMap.elements_3w m) as H. induction H as [|[k x] l Hn _ IH]; constructor; auto.
  intros Hin. apply Hn. apply in_map_iff in Hin as ([k' y] & Hk & Hin). cbn in Hk; subst.
  apply InA_alt. exists (k, y). split; [reflexivity|auto].
Qed.

Lemma fold_add_notin {A} (l : list (positive * A)) m0 b : ~ In b (map fst l) ->
  PositiveMap.find b (fold_left (fun m '(k, x) => PositiveMap.add k x m) l m0) = PositiveMap.find b m0.
Proof.
  revert m0; induction l as [|[k x] l IH]; intros m0 H; cbn in *; auto.
  rewrite IH by tauto. rewrite PositiveMap.gso; auto.
Qed.

Lemma fold_add_find {A} (l : list (positive * A)) m0 b x : NoDup (map fst l) -> In (b, x) l ->
  PositiveMap.find b (fold_left (fun m '(k, x) => PositiveMap.add k x m) l m0) = Some x.
Proof.
  revert m0; induction l as [|[k y] l IH]; intros m0 Hn H; [contradiction|]. inversion Hn; subst.
  cbn. destruct H as [H|H].
  - inversion H; subst. rewrite fold_add_notin by auto. apply PositiveMap.gss.
  - now apply IH.
Qed.
