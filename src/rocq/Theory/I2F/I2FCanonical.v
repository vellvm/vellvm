(** * Infinite to finite: canonical values

    Related values are of the same types: [dvalue_is_canonical], the
    test that decides [dvalue_has_dtyp], gives the same answer on the
    two.  Used where a value is tested against the type it is used at
    ([assert_typed]) and for the values [freeze] may draw. *)

From Stdlib Require Import Program.Equality List String ZArith Bool.

From CTree Require Import
  CTree
  Eq
  Eq.WSim
  Interp.Fold
  Interp.Recursion
  Interp.WSimInterp
  Interp.WSimRec.

From ITree Require Import
  Basics.Basics.

From Vellvm Require Import
  Utils
  Syntax
  Params
  Integers
  EOU
  Implementations.DataLayout
  Implementations.ParamsV
  Semantics.DynamicValues
  Semantics.LLVMEvents
  Semantics.Handlers
  Semantics.Operations
  Semantics.Denotation
  Semantics.InterpretationStack
  Theory.Refinement.InterpRefinement
  Theory.I2F.I2FRelations
  Theory.I2F.I2FBasics
  Theory.I2F.I2FValues.

Import ListNotations.

Section I2F.
  Variable dl : data_layout.

  #[local] Abbreviation PInf := (I2FRelations.PInf dl).
  #[local] Abbreviation PFin := (I2FRelations.PFin dl).
  #[local] Abbreviation I2F_Iptr := (@I2FRelations.I2F_Iptr dl).
  #[local] Abbreviation I2F_Addr := (@I2FRelations.I2F_Addr dl).
  #[local] Abbreviation I2F_memory_bit := (@I2FRelations.I2F_memory_bit dl).
  #[local] Abbreviation I2F_dvalue_bv := (@I2FRelations.I2F_dvalue_bv dl _).
  #[local] Abbreviation I2F_dvalue_base := (@I2FRelations.I2F_dvalue_base dl).
  #[local] Abbreviation I2F_dvalue := (@I2FRelations.I2F_dvalue dl).

  #[local] Arguments ptr_index_bits : simpl never.
  #[local] Arguments eq_dec_ptr : simpl never.

  (** ** Which values may be drawn *)

  Lemma I2F_eq_dec_ptr {p q p' q'} :
    I2F_Addr p' p -> I2F_Addr q' q ->
    (if @eq_dec_ptr _ (@PTR PInf) p q then true else false)
    = (if @eq_dec_ptr _ (@PTR PFin) p' q' then true else false).
  Proof.
    intros HP HQ. pose proof (I2F_Addr_eq HP HQ) as [H1 H2].
    destruct (eq_dec_ptr p q), (eq_dec_ptr p' q'); auto; exfalso; auto.
  Qed.

  Lemma I2F_all_pointer_bits_from p p' bits bits' :
    I2F_Addr p' p -> Forall2 I2F_memory_bit bits' bits ->
    forall j, @all_pointer_bits_from PInf p j bits = @all_pointer_bits_from PFin p' j bits'.
  Proof.
    intros HP F. induction F as [| b b' bs bs' Hb F IH]; intros j; cbn; [reflexivity |].
    destruct Hb as [q q' idx HQ | |]; auto.
    f_equal; [f_equal; exact (I2F_eq_dec_ptr HP HQ) | apply IH].
  Qed.

  Lemma I2F_is_pointer_chunk sz {bits bits'} :
    Forall2 I2F_memory_bit bits' bits ->
    @is_pointer_chunk PInf sz bits = @is_pointer_chunk PFin sz bits'.
  Proof.
    intros F. unfold is_pointer_chunk.
    destruct F as [| b b' bs bs' Hb F]; [reflexivity |].
    destruct Hb as [q q' idx HQ | |]; auto.
    f_equal. apply I2F_all_pointer_bits_from; [exact HQ |].
    constructor; [now constructor | exact F].
  Qed.

  Lemma I2F_forallb_poison_bits {bits bits'} :
    Forall2 I2F_memory_bit bits' bits ->
    forallb (@is_poison_bit PInf) bits = forallb (@is_poison_bit PFin) bits'.
  Proof.
    intros F; induction F as [| b b' bs bs' Hb F IH]; cbn; auto.
    destruct Hb; cbn; auto.
  Qed.

  Lemma I2F_dvalue_bv_canonical {sz} {bv : @dvalue_bv PInf sz} {bv' : @dvalue_bv PFin sz} :
    I2F_dvalue_bv bv' bv ->
    dvalue_bv_canonical bv = dvalue_bv_canonical bv'.
  Proof.
    intros [i | p p' n HA | bits bits' F]; cbn; auto.
    rewrite (Forall2_length F), (I2F_is_pointer_chunk sz F),
      (@I2F_forallb_int_bits dl _ _ F), (I2F_forallb_poison_bits F).
    reflexivity.
  Qed.

  Lemma I2F_dvalue_is_canonical : forall v2 v1,
      I2F_dvalue v2 v1 ->
      forall dt, @dvalue_is_canonical PInf dt v1 = @dvalue_is_canonical PFin dt v2.
  Proof.
    apply (@I2F_dvalue_ind dl
             (fun v2 v1 => forall dt, @dvalue_is_canonical PInf dt v1
                                 = @dvalue_is_canonical PFin dt v2));
      [intros b b' Hb dt | intros p s1 s2 HF IH dt | intros v s1 s2 HF IH dt].
    - destruct Hb as [| | | | | | | sz bv bv' HBV]; destruct dt as [tb | |];
        try reflexivity.
      cbn. destruct tb; try reflexivity. cbn.
      now rewrite (I2F_dvalue_bv_canonical HBV).
    - destruct dt as [| q dts |]; try reflexivity. cbn.
      rewrite (@I2F_agg_is_poison dl (DTYPE_Struct q dts) _ _ HF). f_equal.
      clear HF. revert dts.
      induction IH as [| x y xs ys Hxy _ IHl]; intros [| t ts]; auto.
      now rewrite Hxy, IHl.
    - destruct dt as [| | w sz t]; try reflexivity. cbn.
      rewrite (@I2F_agg_is_poison dl (DTYPE_Array w sz t) _ _ HF), (Forall2_length HF).
      f_equal. clear HF.
      induction IH as [| x y xs ys Hxy _ IHl]; cbn; auto.
      now rewrite Hxy, IHl.
  Qed.

End I2F.
