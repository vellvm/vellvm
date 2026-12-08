(** * Machine words and little-endian byte encoding. *)

From Stdlib Require Import ZArith List Lia.
From Vellvm Require Import Numeric.Integers.
Import ListNotations.
Open Scope Z_scope.

Abbreviation i64 := (@bit_int 64%positive).
Abbreviation i8 := (@bit_int 8%positive).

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
