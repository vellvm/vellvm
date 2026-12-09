(** * Machine words and little-endian byte encoding. *)

From Stdlib Require Import ZArith List Lia.
From Vellvm Require Import Numeric.Integers.
Import ListNotations.
Open Scope Z_scope.

Abbreviation i64 := (@bit_int 64%positive).
Abbreviation i8 := (@bit_int 8%positive).

(** ** Values modulo [2^w] and 64-bit words *)

Definition norm (w x : Z) : Z := x mod 2 ^ w.
Definition sgn (w x : Z) : Z := if x <? 2 ^ (w - 1) then x else x - 2 ^ w.

Lemma norm_range w x : 0 <= w -> 0 <= norm w x < 2 ^ w.
Proof. intros. unfold norm. apply Z.mod_pos_bound. now apply Z.pow_pos_nonneg. Qed.

Lemma mod64 : @modulus 64 = 2 ^ 64.
Proof. reflexivity. Qed.

Lemma unsigned64_range (x : i64) : 0 <= unsigned x < 2 ^ 64.
Proof. exact (unsigned_range x). Qed.

Lemma unsigned_repr_norm (v : Z) : unsigned (repr v : i64) = norm 64 v.
Proof. now rewrite unsigned_repr_eq, mod64. Qed.

Lemma unsigned_repr_small (v : Z) : 0 <= v < 2 ^ 64 -> unsigned (repr v : i64) = v.
Proof. intros. rewrite unsigned_repr_eq, mod64. now apply Z.mod_small. Qed.

Lemma signed_zero (y : i64) : (signed y =? 0) = (unsigned y =? 0).
Proof.
  pose proof (unsigned64_range y). unfold signed. rewrite mod64. change (@half_modulus 64) with (2 ^ 63).
  destruct (Rocqlib.zlt _ _); [reflexivity|].
  destruct (Z.eqb_spec (unsigned y - 2 ^ 64) 0), (Z.eqb_spec (unsigned y) 0); first [reflexivity | exfalso; lia].
Qed.

(** ** Words of [w] bits *)

Lemma modulus_w (w : positive) : @modulus w = 2 ^ Zpos w.
Proof. rewrite modulus_power. apply two_p_equiv. Qed.

Lemma half_modulus_w (w : positive) : @half_modulus w = 2 ^ (Zpos w - 1).
Proof. rewrite half_modulus_power. apply two_p_equiv. Qed.

Lemma unsigned_range_w {w} (x : @bit_int w) : 0 <= unsigned x < 2 ^ Zpos w.
Proof. rewrite <- modulus_w. apply unsigned_range. Qed.

Lemma unsigned_repr_w {w} v : unsigned (repr v : @bit_int w) = norm (Zpos w) v.
Proof. now rewrite unsigned_repr_eq, modulus_w. Qed.

Lemma signed_sgn_w {w} (x : @bit_int w) : signed x = sgn (Zpos w) (unsigned x).
Proof.
  unfold signed, sgn. rewrite half_modulus_w, modulus_w.
  destruct (Rocqlib.zlt _ _) as [H|H];
    [rewrite (proj2 (Z.ltb_lt _ _) H) | rewrite (proj2 (Z.ltb_ge _ _) (Z.ge_le _ _ H))]; reflexivity.
Qed.

Lemma pow_split w : 0 < w <= 64 -> 2 ^ 64 = 2 ^ w * 2 ^ (64 - w) /\ 2 ^ 63 = 2 ^ (w - 1) * 2 ^ (64 - w) /\
  2 ^ w = 2 * 2 ^ (w - 1) /\ 0 < 2 ^ (w - 1) /\ 0 < 2 ^ (64 - w).
Proof.
  intros H. rewrite <- !Z.pow_add_r by lia. repeat split.
  - f_equal; lia.
  - f_equal; lia.
  - rewrite <- (Z.pow_1_r 2) at 2. rewrite <- Z.pow_add_r by lia. f_equal; lia.
  - apply Z.pow_pos_nonneg; lia.
  - apply Z.pow_pos_nonneg; lia.
Qed.

Lemma norm_norm64 w x : 0 < w <= 64 -> norm w (norm 64 x) = norm w x.
Proof.
  intros H. destruct (pow_split w H) as (E & _ & _ & _ & P). unfold norm.
  apply Z.mod_mod_divide. exists (2 ^ (64 - w)). lia.
Qed.

Lemma norm_w64 w x : 0 < w <= 64 -> norm 64 (norm w x) = norm w x.
Proof.
  intros H. pose proof (norm_range w x ltac:(lia)). assert (2 ^ w <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia).
  unfold norm at 1. apply Z.mod_small. lia.
Qed.

Lemma and63 (y : i64) : unsigned (and y (repr 63)) = unsigned y mod 64.
Proof.
  unfold and. rewrite unsigned_repr_eq, mod64, (unsigned_repr_eq 63), mod64.
  change (63 mod 2 ^ 64) with (Z.ones 6). rewrite Z.land_ones by lia.
  change (2 ^ 6) with 64. apply Z.mod_small. pose proof (Z.mod_pos_bound (unsigned y) 64). lia.
Qed.

Fixpoint encode_le (n : nat) (x : Z) : list i8 :=
  match n with
  | O => []
  | S n => repr x :: encode_le n (x / 256)
  end.

Fixpoint decode_le (bs : list i8) : Z :=
  match bs with
  | [] => 0
  | b :: bs => unsigned b + 256 * decode_le bs
  end.

Lemma encode_le_length n x : length (encode_le n x) = n.
Proof. revert x; induction n; cbn; auto. Qed.

Lemma decode_encode_le n x : decode_le (encode_le n x) = x mod 2 ^ (8 * Z.of_nat n).
Proof.
  revert x; induction n; intros x; cbn [encode_le decode_le].
  - now rewrite Z.mod_1_r.
  - rewrite IHn, unsigned_repr_eq.
    replace (8 * Z.of_nat (S n)) with (8 + 8 * Z.of_nat n) by lia.
    rewrite Z.pow_add_r by lia.
    change (2 ^ 8) with 256. change (@modulus 8) with 256.
    rewrite Z.rem_mul_r by (try lia; apply Z.pow_pos_nonneg; lia). lia.
Qed.

Lemma decode_le_range bs : 0 <= decode_le bs < 2 ^ (8 * Z.of_nat (List.length bs)).
Proof.
  induction bs as [|b bs IH]; cbn [decode_le List.length]; [lia|].
  pose proof (unsigned_range b) as Hb. change (@modulus 8) with 256 in Hb.
  replace (8 * Z.of_nat (S (List.length bs))) with (8 + 8 * Z.of_nat (List.length bs)) by lia.
  rewrite Z.pow_add_r by lia. change (2 ^ 8) with 256. lia.
Qed.
