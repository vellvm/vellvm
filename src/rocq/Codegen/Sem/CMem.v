(** * The flat memory of every Codegen IR: bytes plus an accessibility set. *)

From Stdlib Require Import ZArith List Bool Lia.
From Stdlib Require Import FSets.FMapPositive MSets.MSetPositive.
From Vellvm Require Import Numeric.Integers.
From Vellvm.Codegen Require Import Sem.Word.
Import ListNotations.
Open Scope Z_scope.

(** Addresses are [Z]; maps are keyed through the bijection [zkey]. VeLLVM's [IntMap]
    is not used: its universe sits above [itree]'s, and [cmem] travels in call events. *)
Definition zkey (a : Z) : positive :=
  match a with Z0 => xH | Zpos p => xO p | Zneg p => xI p end.

(** [cmem] must live in [Set]: it travels in call events, whose universes VeLLVM fixes. *)
Record cmem : Set := { cm_bytes : PositiveMap.tree i8 (* absent = 0 *); cm_acc : PositiveMap.tree unit }.

Definition cmem_empty : cmem := {| cm_bytes := PositiveMap.empty _; cm_acc := PositiveMap.empty _ |}.

Definition byte_at (m : cmem) (a : Z) : i8 :=
  match PositiveMap.find (zkey a) (cm_bytes m) with Some b => b | None => zero end.

Definition accessible (m : cmem) (a : Z) : bool := PositiveMap.mem (zkey a) (cm_acc m).

Definition range (a : Z) (n : nat) : list Z := map (fun i => a + Z.of_nat i) (seq 0 n).

Definition all_acc (m : cmem) (a : Z) (n : nat) : bool := forallb (accessible m) (range a n).

Definition peek (m : cmem) (a : Z) (n : nat) : Z := decode_le (map (byte_at m) (range a n)).

Fixpoint poke_bytes (bs : PositiveMap.tree i8) (a : Z) (l : list i8) : PositiveMap.tree i8 :=
  match l with
  | [] => bs
  | b :: l => poke_bytes (PositiveMap.add (zkey a) b bs) (a + 1) l
  end.

Definition poke (m : cmem) (a : Z) (n : nat) (x : Z) : cmem :=
  {| cm_bytes := poke_bytes (cm_bytes m) a (encode_le n x); cm_acc := cm_acc m |}.

Definition load (m : cmem) (a : Z) (n : nat) : option Z :=
  if all_acc m a n then Some (peek m a n) else None.

Definition store (m : cmem) (a : Z) (n : nat) (x : Z) : option cmem :=
  if all_acc m a n then Some (poke m a n x) else None.

Definition mark (m : cmem) (a : Z) (n : nat) : cmem :=
  {| cm_bytes := cm_bytes m;
     cm_acc := fold_left (fun acc x => PositiveMap.add (zkey x) tt acc) (range a n) (cm_acc m) |}.

Definition unmark (m : cmem) (a : Z) (n : nat) : cmem :=
  {| cm_bytes := cm_bytes m;
     cm_acc := fold_left (fun acc x => PositiveMap.remove (zkey x) acc) (range a n) (cm_acc m) |}.

(** ** Bytes and accessibility of [cmem]. *)
Definition zb : i8 := repr 0.
Definition inr8 (a : Z) (n : nat) (b : Z) : bool := (a <=? b) && (b <? a + Z.of_nat n).

Lemma inr8_spec a n b : inr8 a n b = true <-> a <= b < a + Z.of_nat n.
Proof. unfold inr8. rewrite andb_true_iff, Z.leb_le, Z.ltb_lt. tauto. Qed.

Lemma inr8_false a n b : inr8 a n b = false <-> ~ (a <= b < a + Z.of_nat n).
Proof. rewrite <- inr8_spec. destruct (inr8 a n b); split; congruence. Qed.

Lemma zkey_inj a b : zkey a = zkey b -> a = b.
Proof. destruct a, b; cbn; intros H; try discriminate; inversion H; auto. Qed.

Lemma find_poke_bytes l : forall bs a b,
  PositiveMap.find (zkey b) (poke_bytes bs a l) =
  if inr8 a (length l) b then nth_error l (Z.to_nat (b - a)) else PositiveMap.find (zkey b) bs.
Proof.
  induction l as [|x l IH]; intros bs a b; cbn [poke_bytes length].
  - destruct (inr8 a 0 b) eqn:E; auto. apply inr8_spec in E. lia.
  - rewrite IH. destruct (inr8 (a + 1) (length l) b) eqn:E1.
    + apply inr8_spec in E1. replace (inr8 a (S (length l)) b) with true by (symmetry; apply inr8_spec; lia).
      replace (Z.to_nat (b - a)) with (S (Z.to_nat (b - (a + 1)))) by lia. reflexivity.
    + apply inr8_false in E1. destruct (Z.eq_dec b a) as [->|Hne].
      * rewrite PositiveMap.gss. replace (inr8 a (S (length l)) a) with true by (symmetry; apply inr8_spec; lia).
        rewrite Z.sub_diag. reflexivity.
      * rewrite PositiveMap.gso by (intros H; apply zkey_inj in H; auto).
        replace (inr8 a (S (length l)) b) with false by (symmetry; apply inr8_false; lia). reflexivity.
Qed.

Lemma byte_poke_out m a n x b : ~ (a <= b < a + Z.of_nat n) -> byte_at (poke m a n x) b = byte_at m b.
Proof.
  intros H. unfold byte_at, poke. cbn [cm_bytes]. rewrite find_poke_bytes, encode_le_length.
  replace (inr8 a n b) with false by (symmetry; apply inr8_false; auto). reflexivity.
Qed.

Lemma byte_poke_in m a n x b : a <= b < a + Z.of_nat n ->
  byte_at (poke m a n x) b = nth (Z.to_nat (b - a)) (encode_le n x) zb.
Proof.
  intros H. unfold byte_at, poke. cbn [cm_bytes]. rewrite find_poke_bytes, encode_le_length.
  replace (inr8 a n b) with true by (symmetry; apply inr8_spec; auto).
  rewrite (nth_error_nth' _ zb) by (rewrite encode_le_length; lia). reflexivity.
Qed.

Lemma encode_le_zero n : encode_le n 0 = repeat zb n.
Proof. induction n; cbn; auto. rewrite IHn. reflexivity. Qed.

Lemma byte_poke_zero m a n b :
  byte_at (poke m a n 0) b = if inr8 a n b then zb else byte_at m b.
Proof.
  destruct (inr8 a n b) eqn:E.
  - apply inr8_spec in E. rewrite byte_poke_in by auto. rewrite encode_le_zero. apply nth_repeat.
  - apply inr8_false in E. apply byte_poke_out; auto.
Qed.

Lemma peek_ext m m' a n : (forall b, a <= b < a + Z.of_nat n -> byte_at m b = byte_at m' b) ->
  peek m a n = peek m' a n.
Proof.
  intros H. unfold peek, range. rewrite !List.map_map. f_equal. apply map_ext_in.
  intros i Hi. apply in_seq in Hi. apply H. lia.
Qed.

Lemma map_nth_seq' {A} (l : list A) d : map (fun i => nth i l d) (seq 0 (length l)) = l.
Proof.
  induction l as [|x l IH]; cbn; auto. f_equal. rewrite <- seq_shift, List.map_map. cbn. exact IH.
Qed.

Lemma peek_poke m a n x : peek (poke m a n x) a n = x mod 2 ^ (8 * Z.of_nat n).
Proof.
  unfold peek, range. rewrite List.map_map.
  rewrite (map_ext_in _ (fun i => nth i (encode_le n x) zb)).
  - replace (seq 0 n) with (seq 0 (length (encode_le n x))) by (rewrite encode_le_length; auto).
    rewrite map_nth_seq'. apply decode_encode_le.
  - intros i Hi. apply in_seq in Hi. rewrite byte_poke_in by lia. f_equal. lia.
Qed.

Lemma peek_poke_out m a n x b k : (b + Z.of_nat k <= a \/ a + Z.of_nat n <= b) ->
  peek (poke m a n x) b k = peek m b k.
Proof. intros H. apply peek_ext. intros c Hc. apply byte_poke_out. lia. Qed.

Lemma mem_fold_add l : forall acc b,
  PositiveMap.mem (zkey b) (fold_left (fun acc x => PositiveMap.add (zkey x) tt acc) l acc) =
  existsb (Z.eqb b) l || PositiveMap.mem (zkey b) acc.
Proof.
  induction l as [|x l IH]; intros acc b; cbn; auto.
  rewrite IH, !(@PositiveMap.mem_find unit). destruct (Z.eqb_spec b x) as [->|Hne].
  - rewrite PositiveMap.gss. destruct (existsb _ _); auto.
  - rewrite PositiveMap.gso by (intros H; apply zkey_inj in H; auto). reflexivity.
Qed.

Lemma mem_fold_remove l : forall (acc : PositiveMap.tree unit) b,
  PositiveMap.mem (zkey b) (fold_left (fun acc x => PositiveMap.remove (zkey x) acc) l acc) =
  negb (existsb (Z.eqb b) l) && PositiveMap.mem (zkey b) acc.
Proof.
  induction l as [|x l IH]; intros acc b; cbn; auto.
  rewrite IH, !(@PositiveMap.mem_find unit). destruct (Z.eqb_spec b x) as [->|Hne].
  - rewrite PositiveMap.grs. destruct (existsb _ _); auto.
  - rewrite PositiveMap.gro by (intros H; apply zkey_inj in H; auto). reflexivity.
Qed.

Lemma existsb_range a n b : existsb (Z.eqb b) (range a n) = inr8 a n b.
Proof.
  destruct (existsb _ _) eqn:E; symmetry.
  - apply existsb_exists in E as (x & Hx & Hb). apply Z.eqb_eq in Hb; subst.
    unfold range in Hx. apply in_map_iff in Hx as (i & <- & Hi). apply in_seq in Hi. apply inr8_spec. lia.
  - apply inr8_false. intros Hb. assert (Hin : In b (range a n)).
    { unfold range. apply in_map_iff. exists (Z.to_nat (b - a)). split; [lia|]. apply in_seq. lia. }
    assert (existsb (Z.eqb b) (range a n) = true) by (apply existsb_exists; exists b; split; auto; apply Z.eqb_refl).
    congruence.
Qed.

Lemma acc_mark m a n b : accessible (mark m a n) b = inr8 a n b || accessible m b.
Proof. unfold accessible, mark. cbn [cm_acc]. rewrite mem_fold_add, existsb_range. reflexivity. Qed.

Lemma acc_unmark m a n b : accessible (unmark m a n) b = negb (inr8 a n b) && accessible m b.
Proof. unfold accessible, unmark. cbn [cm_acc]. rewrite mem_fold_remove, existsb_range. reflexivity. Qed.

Lemma acc_poke m a n x b : accessible (poke m a n x) b = accessible m b.
Proof. reflexivity. Qed.

Lemma all_acc_spec m a n : all_acc m a n = true -> forall b, a <= b < a + Z.of_nat n -> accessible m b = true.
Proof.
  unfold all_acc. rewrite forallb_forall. intros H b Hb. apply H.
  unfold range. apply in_map_iff. exists (Z.to_nat (b - a)). split; [lia|]. apply in_seq. lia.
Qed.

Lemma load_range m a n v : load m a n = Some v -> 0 <= v < 2 ^ (8 * Z.of_nat n).
Proof.
  unfold load, peek. destruct all_acc; intros H; inversion H; subst.
  pose proof (decode_le_range (map (byte_at m) (range a n))) as R.
  unfold range in R. now rewrite !length_map, length_seq in R.
Qed.
