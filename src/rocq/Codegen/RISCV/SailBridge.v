(** * RVM words ([i64], VeLLVM's [Numeric/Integers.v]) against Sail words ([bv 64], stdpp).

    Both sides are [Z] modulo [2^64]; every lemma reduces to that. *)

From Stdlib Require Import ZArith Lia.
From stdpp Require bitvector.definitions.
From Vellvm Require Import Numeric.Rocqlib Numeric.Integers.
From Vellvm.Codegen Require Import Sem.Word.
Open Scope Z_scope.

Abbreviation bv := stdpp.bitvector.definitions.bv.
Abbreviation Z_to_bv := stdpp.bitvector.definitions.Z_to_bv.
Abbreviation bv_unsigned := stdpp.bitvector.definitions.bv_unsigned.
Abbreviation bv_signed := stdpp.bitvector.definitions.bv_signed.
Module BV := stdpp.bitvector.definitions.

Definition to_bv (x : i64) : bv 64 := Z_to_bv 64 (unsigned x).

Lemma modulus64 : @modulus 64%positive = 2 ^ 64.
Proof. reflexivity. Qed.
Lemma half_modulus64 : @half_modulus 64%positive = 2 ^ 63.
Proof. reflexivity. Qed.
Lemma bv_modulus64 : BV.bv_modulus 64 = 2 ^ 64.
Proof. reflexivity. Qed.

Lemma to_bv_unsigned x : bv_unsigned (to_bv x) = unsigned x.
Proof.
  unfold to_bv. rewrite BV.Z_to_bv_small; [reflexivity|].
  pose proof (unsigned_range x). rewrite modulus64 in H. unfold BV.bv_modulus. cbn. lia.
Qed.

(** The central fact: [repr] and [Z_to_bv 64] wrap the same way. *)
Lemma to_bv_repr z : to_bv (repr z) = Z_to_bv 64 z.
Proof.
  apply BV.bv_eq. rewrite to_bv_unsigned, unsigned_repr_eq, BV.Z_to_bv_unsigned, modulus64.
  reflexivity.
Qed.

Lemma to_bv_inj x y : to_bv x = to_bv y -> x = y.
Proof.
  intros H. apply (f_equal bv_unsigned) in H. rewrite !to_bv_unsigned in H.
  rewrite <- (repr_unsigned x), <- (repr_unsigned y), H. reflexivity.
Qed.

Lemma to_bv_of_bv (b : bv 64) : to_bv (repr (bv_unsigned b)) = b.
Proof. rewrite to_bv_repr. apply BV.Z_to_bv_bv_unsigned. Qed.

Lemma to_bv_signed x : bv_signed (to_bv x) = signed x.
Proof.
  unfold bv_signed, BV.bv_swrap, BV.bv_wrap, BV.bv_half_modulus.
  rewrite to_bv_unsigned, bv_modulus64. unfold signed.
  pose proof (unsigned_range x). rewrite modulus64 in H.
  rewrite modulus64, half_modulus64. change (2 ^ 64 / 2) with (2 ^ 63).
  destruct (zlt (unsigned x) (2 ^ 63)).
  - rewrite Z.mod_small by lia. lia.
  - replace (unsigned x + 2 ^ 63) with ((unsigned x - 2 ^ 63) + 1 * 2 ^ 64) by lia.
    rewrite Z.mod_add, Z.mod_small by lia. lia.
Qed.

(** ** Arithmetic and logic *)

Ltac bv_wrapped := apply BV.bv_eq; rewrite BV.Z_to_bv_unsigned;
  rewrite ?BV.bv_add_unsigned, ?BV.bv_sub_unsigned, ?BV.bv_mul_unsigned, ?BV.bv_shiftl_unsigned,
    ?BV.bv_ashiftr_unsigned, ?to_bv_unsigned, ?to_bv_signed; reflexivity.

Lemma to_bv_add x y : to_bv (add x y) = BV.bv_add (to_bv x) (to_bv y).
Proof. rewrite add_unsigned, to_bv_repr. bv_wrapped. Qed.

Lemma to_bv_sub x y : to_bv (sub x y) = BV.bv_sub (to_bv x) (to_bv y).
Proof. unfold sub. rewrite to_bv_repr. bv_wrapped. Qed.

Lemma to_bv_mul x y : to_bv (mul x y) = BV.bv_mul (to_bv x) (to_bv y).
Proof. unfold mul. rewrite to_bv_repr. bv_wrapped. Qed.

(** Operations whose [bv] result is built without wrapping. *)
Lemma to_bv_bv (b : bv 64) z : bv_unsigned b = z -> Z_to_bv 64 z = b.
Proof. intros <-. apply BV.Z_to_bv_bv_unsigned. Qed.

Lemma to_bv_and x y : to_bv (and x y) = BV.bv_and (to_bv x) (to_bv y).
Proof. unfold and. rewrite to_bv_repr. apply to_bv_bv. now rewrite BV.bv_and_unsigned, !to_bv_unsigned. Qed.

Lemma to_bv_or x y : to_bv (or x y) = BV.bv_or (to_bv x) (to_bv y).
Proof. unfold or. rewrite to_bv_repr. apply to_bv_bv. now rewrite BV.bv_or_unsigned, !to_bv_unsigned. Qed.

Lemma to_bv_xor x y : to_bv (xor x y) = BV.bv_xor (to_bv x) (to_bv y).
Proof. unfold xor. rewrite to_bv_repr. apply to_bv_bv. now rewrite BV.bv_xor_unsigned, !to_bv_unsigned. Qed.

Lemma to_bv_shl x y : to_bv (shl x y) = BV.bv_shiftl (to_bv x) (to_bv y).
Proof. unfold shl. rewrite to_bv_repr. bv_wrapped. Qed.

Lemma to_bv_shru x y : to_bv (shru x y) = BV.bv_shiftr (to_bv x) (to_bv y).
Proof. unfold shru. rewrite to_bv_repr. apply to_bv_bv. now rewrite BV.bv_shiftr_unsigned, !to_bv_unsigned. Qed.

Lemma to_bv_shr x y : to_bv (shr x y) = BV.bv_ashiftr (to_bv x) (to_bv y).
Proof. unfold shr. rewrite to_bv_repr. bv_wrapped. Qed.

(** ** Comparisons *)

Lemma eq_bv x y : eq x y = (bv_unsigned (to_bv x) =? bv_unsigned (to_bv y)).
Proof. rewrite !to_bv_unsigned. unfold eq. destruct (zeq _ _); symmetry; [apply Z.eqb_eq | apply Z.eqb_neq]; auto. Qed.

Lemma eq_bv_iff x y : eq x y = true <-> to_bv x = to_bv y.
Proof.
  rewrite eq_bv, Z.eqb_eq. split; [|now intros ->].
  intros H. now apply BV.bv_eq.
Qed.

Lemma lt_bv x y : lt x y = (bv_signed (to_bv x) <? bv_signed (to_bv y)).
Proof. rewrite !to_bv_signed. unfold lt. destruct (zlt _ _); symmetry; [apply Z.ltb_lt | apply Z.ltb_ge]; lia. Qed.

Lemma ltu_bv x y : ltu x y = (bv_unsigned (to_bv x) <? bv_unsigned (to_bv y)).
Proof. rewrite !to_bv_unsigned. unfold ltu. destruct (zlt _ _); symmetry; [apply Z.ltb_lt | apply Z.ltb_ge]; lia. Qed.

(** ** Extension: immediates and narrower words *)

Lemma to_bv_zero_extend {n} (b : bv n) : (n <= 64)%N ->
  BV.bv_zero_extend 64 b = to_bv (repr (bv_unsigned b)).
Proof. intros _. rewrite to_bv_repr. apply BV.bv_eq. now rewrite BV.Z_to_bv_unsigned, BV.bv_zero_extend_unsigned'. Qed.

Lemma to_bv_sign_extend {n} (b : bv n) :
  BV.bv_sign_extend 64 b = to_bv (repr (bv_signed b)).
Proof. rewrite to_bv_repr. apply BV.bv_eq. now rewrite BV.Z_to_bv_unsigned, BV.bv_sign_extend_unsigned. Qed.

(** A [k]-bit two's-complement immediate [i], stored as [Z_to_bv k i]. *)
Lemma bv_signed_imm k i : (0 < k)%N -> - 2 ^ (Z.of_N k - 1) <= i < 2 ^ (Z.of_N k - 1) ->
  bv_signed (Z_to_bv k i) = i.
Proof.
  intros Hk Hi. rewrite BV.Z_to_bv_signed. apply BV.bv_swrap_small.
  unfold BV.bv_half_modulus, BV.bv_modulus.
  assert (E : 2 ^ Z.of_N k = 2 ^ (Z.of_N k - 1) * 2)
    by (rewrite Z.mul_comm, <- Z.pow_succ_r by lia; f_equal; lia).
  rewrite E, Z.div_mul by lia. lia.
Qed.

Lemma to_bv_imm k i : (0 < k)%N -> - 2 ^ (Z.of_N k - 1) <= i < 2 ^ (Z.of_N k - 1) ->
  BV.bv_sign_extend 64 (Z_to_bv k i) = to_bv (repr i).
Proof. intros. rewrite to_bv_sign_extend, bv_signed_imm; auto. Qed.

Lemma to_bv_uimm k i : (k <= 64)%N -> 0 <= i < 2 ^ Z.of_N k ->
  BV.bv_zero_extend 64 (Z_to_bv k i) = to_bv (repr i).
Proof.
  intros Hk Hi. rewrite to_bv_zero_extend by lia. f_equal. f_equal.
  apply BV.Z_to_bv_small. unfold BV.bv_modulus. lia.
Qed.
