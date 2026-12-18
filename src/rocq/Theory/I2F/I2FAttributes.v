(** * Infinite to finite: the checks of attributes and metadata

    The pure checks of [Semantics/Attributes.v] on related values, in
    [EOU].  Ported from [Theory/I2F/I2F_attributes.v]. *)

From Equations Require Import Equations.

From Stdlib Require Import Lia Logic.ProofIrrelevance Program.Equality List String ZArith.

From ExtLib Require Import Structures.Monads.

From ITree Require Import Basics.HeterogeneousRelations.

From Vellvm Require Import
  Theory.EOURel
  Utils
  Syntax
  Semantics
  VellvmIntegers
  Integers
  Interfaces.IPtr
  Interfaces.Params
  Implementations.DataLayout
  Implementations.Pointer
  Implementations.Provenance
  Implementations.IPtrInfinite
  Implementations.IPtrFinite
  Implementations.Memory
  Implementations.ParamsV
  Theory.MemoryBytesFacts
  Theory.I2F.I2FRelations
  Theory.I2F.I2FBasics
  Theory.I2F.I2FValues.

Import ListNotations.
Import MonadNotation.
Open Scope monad_scope.

Section I2FAttributes.
  Variable dl : data_layout.

  #[local] Abbreviation PInf := (I2FRelations.PInf dl).
  #[local] Abbreviation PFin := (I2FRelations.PFin dl).
  #[local] Abbreviation I2F_Iptr := (@I2FRelations.I2F_Iptr dl).
  #[local] Abbreviation I2F_Addr := (@I2FRelations.I2F_Addr dl).
  #[local] Abbreviation I2F_memory_bit := (@I2FRelations.I2F_memory_bit dl).
  #[local] Abbreviation I2F_dvalue_bv := (@I2FRelations.I2F_dvalue_bv dl _).
  #[local] Abbreviation I2F_dvalue_base := (@I2FRelations.I2F_dvalue_base dl).
  #[local] Abbreviation I2F_dvalue := (@I2FRelations.I2F_dvalue dl).
  (* the width of an address of the finite model *)
  #[local] Abbreviation pbits := (ptr_index_bits dl).
  #[local] Abbreviation IP64Bit := (IPBit pbits).
  (* keep the width folded *)
  #[local] Arguments ptr_index_bits : simpl never.
  (* [Integers.eq] is the one in scope otherwise *)
  #[local] Abbreviation eq := Logic.eq.

  Hint Constructors I2FRelations.I2F_memory_bit : core.
  Hint Constructors I2FRelations.I2F_dvalue_bv : core.
  Hint Constructors I2FRelations.I2F_dvalue_base : core.
  Hint Constructors I2FRelations.I2F_dvalue : core.
  Hint Unfold I2FRelations.I2F_Addr : core.
  Hint Unfold I2FRelations.I2F_Iptr : core.

  (** Related pointers have the same address, so every alignment check
      ([ptr_aligned_to]) gives the same answer on both sides. *)
  Hint Constructors eou_rel : core.
  Hint Constructors I2F_EOUP : core.
  Hint Constructors MaybePoisonRel : core.


(** The explicit-alignment checks: related pointers are aligned alike
    ([I2F_Addr_ptr_aligned_to]), so both sides continue, or the infinite
    side raises UB. *)
Lemma I2F_assert_aligned_to a1 a2 align msg :
  I2F_dvalue a1 a2 ->
  eou_rel (fun _ _ => True)
    (@assert_aligned_to PInf a1 align msg) (@assert_aligned_to PFin a2 align msg).
Proof.
  intros H; unfold assert_aligned_to.
  inv H; [inv H0 | |]; cbn; try now constructor.
  break_match_goal; [ | now constructor].
  (* The two conditions differ in hidden instance arguments, so equate
     them by [apply] (up to conversion) rather than rewriting. *)
  match goal with
  | |- eou_rel _ (if ?b1 then _ else _) (if ?b2 then _ else _) =>
      assert (EQ : b1 = b2) by (apply I2F_Addr_ptr_aligned_to; assumption);
      rewrite EQ; destruct b2
  end; now constructor.
Qed.

(** The alignment of a load or a store: the one written, or the one the
    layout gives the type, which is the same in both models. *)
Lemma I2F_assert_access_alignment dt a1 a2 anns msg :
  I2F_dvalue a1 a2 ->
  eou_rel (fun _ _ => True)
    (@assert_access_alignment PInf dt a1 anns msg)
    (@assert_access_alignment PFin dt a2 anns msg).
Proof.
  intros H; unfold assert_access_alignment.
  destruct (find_option ann_align anns); [now apply I2F_assert_aligned_to |].
  inv H; [inv H0 | |]; cbn; try now constructor.
  match goal with
  | |- eou_rel _ (if ?b1 then _ else _) (if ?b2 then _ else _) =>
      assert (EQ : b1 = b2) by (apply I2F_Addr_ptr_aligned_to; assumption);
      rewrite EQ; destruct b2
  end; now constructor.
Qed.

Lemma I2F_assert_alignment a1 a2 anns msg :
  I2F_dvalue a1 a2 ->
  eou_rel (fun _ _ => True)
    (@assert_alignment PInf a1 anns msg) (@assert_alignment PFin a2 anns msg).
Proof. apply I2F_assert_aligned_to. Qed.

(** Value attributes.  Each poison-producing stage keeps related values
    related: both sides test the same address or the same integer. *)
Lemma I2F_value_attr_nonnull attrs v1 v2 :
  I2F_dvalue v1 v2 ->
  I2F_dvalue (@value_attr_nonnull PInf attrs v1) (@value_attr_nonnull PFin attrs v2).
Proof.
  intros H; pose proof H as H'; unfold value_attr_nonnull.
  inv H; [inv H0 | |]; cbn; auto.
  match goal with
  | |- I2F_dvalue (if ?b1 then _ else _) (if ?b2 then _ else _) =>
      assert (EQ : b1 = b2)
        by (f_equal; destruct p, p'; destruct H as [HI ->]; red in HI; subst; reflexivity);
      rewrite EQ; destruct b2; auto
  end.
Qed.

Lemma I2F_value_attr_align attrs v1 v2 :
  I2F_dvalue v1 v2 ->
  I2F_dvalue (@value_attr_align PInf attrs v1) (@value_attr_align PFin attrs v2).
Proof.
  intros H; pose proof H as H'; unfold value_attr_align.
  inv H; [inv H0 | |]; cbn; auto.
  break_match_goal; auto.
  match goal with
  | |- I2F_dvalue (if ?b1 then _ else _) (if ?b2 then _ else _) =>
      assert (EQ : b1 = b2) by (apply I2F_Addr_ptr_aligned_to; exact H);
      rewrite EQ; destruct b2; auto
  end.
Qed.

Lemma I2F_value_attr_range attrs v1 v2 :
  I2F_dvalue v1 v2 ->
  I2F_dvalue (@value_attr_range PInf attrs v1) (@value_attr_range PFin attrs v2).
Proof.
  intros H; pose proof H as H'; unfold value_attr_range.
  inv H; [inv H0 | |]; cbn; auto.
  repeat break_match_goal; auto.
Qed.

(** [nofpclass]: related floats are equal, so both sides test the same
    class, element by element. *)
Lemma I2F_fp_class b1 b2 :
  I2F_dvalue_base b1 b2 -> @fp_class PInf b1 = @fp_class PFin b2.
Proof. intros H; inversion H; subst; cbn; auto. Qed.

Lemma I2F_value_nofpclass mask dt v1 v2 :
  I2F_dvalue v1 v2 ->
  I2F_dvalue (@value_nofpclass PInf mask dt v1) (@value_nofpclass PFin mask dt v2).
Proof.
  (* [value_nofpclass] recurses on the type, so it computes once the type's
     head constructor is known *)
  intros H; revert dt.
  induction H as [b1 b2 HB | p s1 s2 F IH | vec s1 s2 F IH] using I2F_dvalue_ind;
    intros dt.
  - destruct dt; cbn;
      (rewrite (I2F_fp_class HB);
       destruct (@fp_class PFin b2); [| constructor; auto];
       destruct (Z.land mask z =? 0)%Z; repeat constructor; auto).
  - (* struct: each field at its own type, then canonicalised; a value
       whose shape does not match the type is left alone *)
    destruct dt as [? | q dts | ? ? ?]; cbn -[canonicalize_agg];
      try (constructor; exact F).
    apply I2F_canonicalize_agg.
    revert dts IH; induction F as [| x y xs ys Rxy F IHl]; intros dts IH;
      inv IH; destruct dts as [| t ts]; cbn; constructor; auto.
  - destruct dt as [? | ? ? | ? ? t]; cbn -[canonicalize_agg];
      try (constructor; exact F).
    apply I2F_canonicalize_agg.
    clear F; induction IH; cbn; constructor; auto.
Qed.

Lemma I2F_value_attr_nofpclass attrs dt v1 v2 :
  I2F_dvalue v1 v2 ->
  I2F_dvalue (@value_attr_nofpclass PInf attrs dt v1) (@value_attr_nofpclass PFin attrs dt v2).
Proof.
  intros H; unfold value_attr_nofpclass.
  destruct (find_option attr_nofpclass attrs); auto using I2F_value_nofpclass.
Qed.

Lemma I2F_value_attrs_poison attrs dt v1 v2 :
  I2F_dvalue v1 v2 ->
  I2F_dvalue (@value_attrs_poison PInf attrs dt v1) (@value_attrs_poison PFin attrs dt v2).
Proof.
  intros H; unfold value_attrs_poison.
  apply I2F_value_attr_nofpclass, I2F_value_attr_range, I2F_value_attr_align,
    I2F_value_attr_nonnull, H.
Qed.

(** Applying value attributes: related values give the same [noundef]
    verdict ([I2F_dvalue_well_defined]), so both sides pass on related
    values, or the infinite side raises UB. *)
Lemma I2F_apply_value_attrs attrs msg dt v1 v2 :
  I2F_dvalue v1 v2 ->
  eou_rel I2F_dvalue
    (@apply_value_attrs PInf attrs msg dt v1) (@apply_value_attrs PFin attrs msg dt v2).
Proof.
  intros H; unfold apply_value_attrs; cbv zeta.
  pose proof (I2F_value_attrs_poison attrs dt H) as HP.
  match goal with
  | |- eou_rel _ (if ?b1 then _ else _) (if ?b2 then _ else _) =>
      assert (EQ : b1 = b2)
        by (f_equal; f_equal; apply I2F_dvalue_well_defined; exact HP);
      rewrite EQ; destruct b2
  end; now constructor.
Qed.

(** Load and call metadata [!range]: both sides test the same integer,
    lane by lane for vectors. *)
Lemma I2F_value_metadata_range_base rs v1 v2 :
  I2F_dvalue v1 v2 ->
  I2F_dvalue (@value_metadata_range_base PInf rs v1) (@value_metadata_range_base PFin rs v2).
Proof.
  intros H; pose proof H as H'; unfold value_metadata_range_base.
  inv H; [inv H0 | |]; cbn; auto.
  repeat break_match_goal; auto.
Qed.

Lemma I2F_value_metadata_range r dt v1 v2 :
  I2F_dvalue v1 v2 ->
  I2F_dvalue (@value_metadata_range PInf r dt v1) (@value_metadata_range PFin r dt v2).
Proof.
  intros H.
  destruct r as [rs|]; cbn -[canonicalize_agg]; auto.
  inversion H; subst; try (apply I2F_value_metadata_range_base; auto).
  destruct v; [| apply I2F_value_metadata_range_base; auto].
  apply I2F_canonicalize_agg.
  match goal with
  | HF : Forall2 I2F_dvalue _ _ |- _ =>
      induction HF; cbn; constructor; auto using I2F_value_metadata_range_base
  end.
Qed.

Lemma I2F_forallb_well_defined vs1 vs2 :
  Forall2 I2F_dvalue vs1 vs2 ->
  forallb (@dvalue_well_defined PInf) vs1 = forallb (@dvalue_well_defined PFin) vs2.
Proof.
  induction 1 as [|v1 v2 vs1 vs2 H F IH]; cbn; auto.
  rewrite (I2F_dvalue_well_defined H), IH; reflexivity.
Qed.

(** The noreturn/nounwind/nocreateundeforpoison check sees related call
    results, which are both returns or both unwinds, and related arguments:
    both sides agree on which are well defined. *)
Lemma I2F_check_call_result fattrs msg args1 args2 r1 r2 :
  Forall2 I2F_dvalue args1 args2 ->
  sum_rel I2F_dvalue I2F_dvalue r1 r2 ->
  eou_rel (fun _ _ => True)
    (@check_call_result PInf fattrs msg args1 r1) (@check_call_result PFin fattrs msg args2 r2).
Proof.
  intros HA H; unfold check_call_result.
  rewrite (I2F_forallb_well_defined HA).
  destruct H as [e1 e2 He | v1 v2 Hv];
    [| rewrite (I2F_dvalue_well_defined Hv)];
    repeat break_match_goal; now constructor.
Qed.

(** Related function values are rejected alike: poison is UB on the
    infinite side, a non-pointer is a failure on both sides, and related
    addresses agree on being null. *)
Lemma I2F_check_callee f1 f2 :
  I2F_dvalue f1 f2 ->
  eou_rel (fun _ _ => True) (@check_callee PInf f1) (@check_callee PFin f2).
Proof.
  intros H; unfold check_callee.
  inv H; [inv H0 | |]; cbn; try now constructor.
  destruct p as [z1 pr1], p' as [z2 pr2]; destruct H as [HI ->]; red in HI; subst; cbn.
  destruct (unsigned z2 =? 0)%Z; now constructor.
Qed.

(** Related pointers have the same address. *)
Lemma I2F_dvalue_ptr_address : forall v1 v2,
    I2F_dvalue v1 v2 ->
    @dvalue_ptr_address PInf v1 = @dvalue_ptr_address PFin v2.
Proof.
  intros v1 v2 R.
  inversion R; subst; cbn; auto.
  match goal with
  | HB : I2F_dvalue_base _ _ |- _ => inversion HB; subst; cbn; auto
  end.
  match goal with
  | HA : I2F_Addr ?a ?a' |- _ => destruct a, a'; destruct HA as [HI ->]; red in HI; subst
  end.
  reflexivity.
Qed.

(** The integer operands of [llvm.assume] bundles. *)
Lemma I2F_bundle_uint v1 v2 :
  I2F_dvalue v1 v2 -> @bundle_uint PInf v1 = @bundle_uint PFin v2.
Proof.
  intros R; inversion R; subst; cbn; auto.
  match goal with HB : I2F_dvalue_base _ _ |- _ => inversion HB; subst; cbn; auto end.
Qed.

Lemma I2F_bundle_sint v1 v2 :
  I2F_dvalue v1 v2 -> @bundle_sint PInf v1 = @bundle_sint PFin v2.
Proof.
  intros R; inversion R; subst; cbn; auto.
  match goal with HB : I2F_dvalue_base _ _ |- _ => inversion HB; subst; cbn; auto end.
Qed.


(** [select_switch] on related selectors and tables: the same block. *)
Lemma I2F_select_switch :
  forall v1 v2,
    I2F_dvalue v1 v2 ->
    forall sw1 sw2,
      Forall2 (prod_rel I2F_dvalue Logic.eq) sw1 sw2 ->
      forall db,
        @select_switch PInf v1 db sw1 = @select_switch PFin v2 db sw2.
Proof.
  intros v1 v2 HV sw1 sw2 F; induction F; intros db; cbn; [reflexivity |].
  destruct x as [xv xid], y as [yv yid].
  destruct H as [HXY EQ]; cbn in HXY, EQ; subst.
  inversion HV; subst; cbn; auto.
  all: inversion HXY; subst; cbn; auto.
  all: inv H0; cbn; auto.
  all: inv H; cbn; auto.
  destruct (Pos.eq_dec _ _); [| reflexivity].
  destruct e; cbv [eq_rec_r eq_rec eq_rect Logic.eq_sym].
  break_match_goal; auto.
Qed.



End I2FAttributes.
