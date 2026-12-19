(** * Finite pointer-sized integers

    [IPBit sz] is the [IPtr] of [sz]-bit unsigned integers: addresses and
    [iptr] values are in [0, 2^sz), and going outside is out of memory.  The
    width is that of the program's data layout (see [ParamsFinite] in
    ParamsV.v). *)

(* Used in [to_Z_inj] *)
From Stdlib Require Import ProofIrrelevance.

From Vellvm Require Import
  Utils
  Syntax
  EOU
  IPtr
  Integers
  VellvmIntegers.

Definition from_Z_bits {sz : positive} : Z -> EOU (@bit_int sz) :=
  (fun (x : Z) =>
     if (x <=? @Integers.max_unsigned sz)%Z && (x >=? 0)%Z
     then ret (@Integers.repr sz x)
     else raise_oom "IPBit from_Z oom.").

#[local]Instance VMemInt_intptr_ix {sz : positive} : VMemInt (@bit_int sz)
  :=
  { (* Comparisons *)
    mequ := @Integers.eq sz;
    mcmp := @Integers.cmp sz;
    mcmpu := @Integers.cmpu sz;
    msamesign := fun _ _ => true;
    
    (* Constants *)
    mbitwidth := Some sz;
    mzero := @Integers.zero sz;
    mone := @Integers.one sz;

    (* Arithmetic *)
    madd := fun x y =>
              if (Integers.eq (Integers.add_carry x y (@Integers.zero sz)) (@Integers.one sz))
              then raise_oom "IPBit addition overflow."
              else ret (Integers.add x y);
    madd_carry := fun x y c => (@Integers.zero sz);
    madd_overflow := fun x y c => (@Integers.zero sz);

    msub := fun x y =>
              if (@Integers.unsigned sz y >? @Integers.unsigned sz x)%Z
              then raise_oom "IPBit subtraction underflow."
              else ret (@Integers.sub sz x y);
    msub_borrow := fun x y c => (@Integers.zero sz);
    msub_overflow := fun x y c => (@Integers.zero sz);

    mmul :=
      fun x y =>
        let res := ((Integers.unsigned x) * (Integers.unsigned y))%Z in
        if (res >? @Integers.max_unsigned sz)
        then raise_oom "IPBit multiplication overflow."
        else ret (@Integers.repr sz res);

    mdivu := @Integers.divu sz;
    mdivs := fun _ _ => raise_oom "IPBit signed division.";

    mmodu := @Integers.modu sz;
    mmods := fun _ _ => raise_oom "IPBit signed modulo.";

    mshl :=
      fun x y =>
        let res_Z := Z.shiftl (@Integers.unsigned sz x) (@Integers.unsigned sz y) in
        if res_Z >? @Integers.max_unsigned sz
        then raise_oom "IP64Bit left shift overflow."
        else ret (@Integers.repr sz res_Z);
    mshr := @Integers.shr sz;
    mshru := @Integers.shru sz;

    mnegative := fun _ => raise_oom "IP64Bit taking negative of a number.";

    (* Logic *)
    mand := @Integers.and sz;
    mor := @Integers.or sz;
    mxor := @Integers.xor sz;

    (* Bounds *)
    mmin_signed := ret (@Integers.min_signed sz);
    mmax_signed := ret (@Integers.max_signed sz);
    mmax_unsigned := ret (@Integers.max_unsigned sz);

    (* Conversion *)
    munsigned := @Integers.unsigned sz;
    msigned := @Integers.signed sz;

    mrepr := @from_Z_bits sz;

    mdtyp_of_int := DTYPE_Iptr
  }.

Definition IPBit (sz : positive) : IPtr :=
  {|
    iptr := @bit_int sz;
    zero_iptr := @Integers.zero sz;

    eq_dec_iptr := @Integers.eq_dec sz;
    eqb_iptr := @Integers.eq sz;

    to_Z := @Integers.unsigned sz;

    VMemInt_iptr := @VMemInt_intptr_ix sz;

    (* TODO: negatives;;;; ???? *)
    to_unsigned := @Integers.unsigned sz;
    from_Z (x : Z)  := @from_Z_bits sz x;

    show_iptr p := show (@Integers.unsigned sz p);

  |}.

Lemma IPBitTheory (sz : positive) : @IPtrTheory (IPBit sz).
Proof.
  constructor; auto.
  - intros z i FROM.
    cbn in FROM; unfold from_Z_bits in FROM.
    break_match_hyp; inversion FROM.
    cbn; apply Integers.unsigned_repr;
    lia.
  - intros z1 z2 i Z1 Z2.
    cbn in *; unfold from_Z, from_Z_bits in *.
    break_match_hyp; inversion Z2.
    break_match_hyp; inversion Z1.
    pose proof (@Integers.unsigned_repr sz z1);
    pose proof (@Integers.unsigned_repr sz z2);
    forward H; try lia;
    forward H2; try lia;
    congruence.
  - intros i;
    cbn; unfold from_Z, from_Z_bits, to_Z;
    break_match.
    + rewrite Integers.repr_unsigned; auto.
    + pose proof Integers.unsigned_range i;
      unfold Integers.max_unsigned in *;
      lia.
  - cbn; unfold from_Z_bits.
    pose proof (Integers.unsigned_range (@Integers.zero sz)) as R.
    replace (0 <=? Integers.max_unsigned)%Z with true
      by (symmetry; apply Z.leb_le; unfold Integers.max_unsigned; lia).
    reflexivity.
  - intros x y EQ;
    cbn in *; unfold to_Z in *.
    destruct x, y;
    unfold Integers.unsigned in *;
    cbn in *; subst.
  (* TODO : do we need this? Should we assume and leverage it more broadly? *)
    rewrite (proof_irrelevance _ intrange intrange0); auto.
  - intros z1 z2 z i1 i2 F1 F2 R; cbn in *; unfold from_Z_bits in *.
    assert (B : forall x, ((x <=? @Integers.max_unsigned sz)%Z && (x >=? 0)%Z = true)
                     <-> (0 <= x <= @Integers.max_unsigned sz)%Z)
      by (intros; rewrite Bool.andb_true_iff, Z.leb_le, Z.geb_le; lia).
    destruct ((z1 <=? Integers.max_unsigned)%Z && (z1 >=? 0)%Z) eqn:E1; [| discriminate].
    destruct ((z2 <=? Integers.max_unsigned)%Z && (z2 >=? 0)%Z) eqn:E2; [| discriminate].
    apply B in E1, E2.
    assert (E : (0 <= z <= @Integers.max_unsigned sz)%Z) by lia.
    apply B in E; rewrite E; eexists; reflexivity.
  - intros x y; cbn; repeat split; repeat break_match; exact I.
  - intros x y; cbn; repeat split; repeat break_match; intros [].
  - intros z; cbn; unfold from_Z_bits; break_match; split; auto; intros [].
Qed.

(* The 64-bit instance, by name *)
#[local]Instance IP64Bit : IPtr := IPBit 64.
#[local]Instance IP64BitTheory : IPtrTheory := IPBitTheory 64.
