(** * The denotation is monotone: the attributes on values

    The pure part of [Semantics/Attributes.v] on values that refine:
    the attributes that make poison ([nonnull], [align], [range],
    [nofpclass]), the metadata [!range], and [noundef].  Each keeps the
    refinement and keeps the type, so [apply_value_attrs] is monotone at
    the type.  After [Theory/I2F/I2FAttributes.v]; the one thing asked
    of the relation on pointers is that related pointers have the same
    address. *)

From Stdlib Require Import Program.Equality List String ZArith Lia.

From Vellvm Require Import
  Theory.EOURel Utils.Tactics
  Utils Syntax Params EOU
  Semantics.DynamicValues Semantics.MemoryBytes Semantics.Attributes
  Theory.ValueRefinement Theory.OperationMonotone Theory.AggregateMonotone
  Theory.OperationTyped Theory.DenotationRelations Theory.FreezeMonotone.

Import ListNotations.

Section Attributes.
  Context {Pa : Params}.

  Variable RP : ptr -> ptr -> Prop.
  Hypothesis RP_addr : forall p' p, RP p' p -> ptr_to_int p' = ptr_to_int p.

  Abbreviation vref := (vref RP).
  Abbreviation vat := (vat RP).
  Abbreviation has := dvalue_has_dtyp.
  Abbreviation wd := dvalue_well_defined.
  Abbreviation poison := (DVALUE_Base DVALUE_Poison).

  (** ** Poison in the place of a scalar *)

  (* where a base value is of a type, poison is *)
  Lemma has_base_poison b t : has (DVALUE_Base b) t -> has poison t.
  Proof.
    intros H. inversion H as [dv tb HB HC | t' HE | |]; subst.
    - now constructor.
    - exact H.
  Qed.

  Lemma RP_aligned p' p n : RP p' p -> ptr_aligned_to p' n = ptr_aligned_to p n.
  Proof. intros H. unfold ptr_aligned_to. now rewrite (RP_addr H). Qed.

  (** ** The attributes that make poison, one at a time

      Where the source is poison it stays poison, and anything refines
      it.  Otherwise the two sides test the same address or the same
      number. *)

  Lemma value_attr_nonnull_mono attrs v' v :
    vref v' v -> vref (value_attr_nonnull attrs v') (value_attr_nonnull attrs v).
  Proof.
    intros H. inversion H as [| b' b HB | |]; subst; try exact H; [constructor |].
    destruct HB as [| p' p HP | | | | | |]; try exact H; [constructor |].
    cbn. rewrite (RP_addr HP). destruct (_ && _)%bool; [constructor | exact H].
  Qed.

  Lemma value_attr_nonnull_typed attrs v t :
    has v t -> has (value_attr_nonnull attrs v) t.
  Proof.
    intros H. destruct v as [[] | |]; cbn; try exact H.
    destruct (_ && _)%bool; [exact (has_base_poison H) | exact H].
  Qed.

  Lemma value_attr_align_mono attrs v' v :
    vref v' v -> vref (value_attr_align attrs v') (value_attr_align attrs v).
  Proof.
    intros H. unfold value_attr_align.
    inversion H as [| b' b HB | |]; subst; try exact H; [constructor |].
    destruct HB as [| p' p HP | | | | | |]; try exact H; [constructor |].
    destruct (find_option attr_align attrs); [| exact H].
    rewrite (RP_aligned _ HP). destruct (ptr_aligned_to _ _); [exact H | constructor].
  Qed.

  Lemma value_attr_align_typed attrs v t :
    has v t -> has (value_attr_align attrs v) t.
  Proof.
    intros H. unfold value_attr_align. destruct v as [[] | |]; try exact H.
    destruct (find_option attr_align attrs); [| exact H].
    destruct (ptr_aligned_to _ _); [exact H | exact (has_base_poison H)].
  Qed.

  Lemma value_attr_range_mono attrs v' v :
    vref v' v -> vref (value_attr_range attrs v') (value_attr_range attrs v).
  Proof.
    intros H. unfold value_attr_range.
    inversion H as [| b' b HB | |]; subst; try exact H; [constructor |].
    destruct HB; try exact H; [constructor |].
    destruct (find_option attr_range attrs) as [[lo hi] |]; [| exact H].
    destruct (in_wrapping_range _ _ _ _); [exact H | constructor].
  Qed.

  Lemma value_attr_range_typed attrs v t :
    has v t -> has (value_attr_range attrs v) t.
  Proof.
    intros H. unfold value_attr_range. destruct v as [[] | |]; try exact H.
    destruct (find_option attr_range attrs) as [[lo hi] |]; [| exact H].
    destruct (in_wrapping_range _ _ _ _); [exact H | exact (has_base_poison H)].
  Qed.

  (** ** [nofpclass]: element by element, rebuilt in canonical form *)

  (* [value_nofpclass] is a fixpoint on the type, so it computes once
     the head of the type is known *)
  Lemma value_nofpclass_mono mask v' v :
    vref v' v -> forall dt, vref (value_nofpclass mask dt v') (value_nofpclass mask dt v).
  Proof.
    intros H. revert v' v H.
    refine (dvalue_refine_ind (RP := RP)
              (P := fun v' v => forall dt, dvalue_refine RP (value_nofpclass mask dt v')
                                                 (value_nofpclass mask dt v))
              _ _ _ _);
      [intros v' dt | intros b' b HB dt | intros p s' s F IH dt | intros vec s' s F IH dt].
    - destruct dt; apply dvalue_refine_Poison.
    - destruct dt; destruct HB; cbn; try (repeat constructor; assumption);
        destruct (Z.land mask _ =? 0)%Z; repeat constructor.
    - (* a struct: each field at its own type; a value whose shape is
         not that of the type is left as it is *)
      destruct dt as [? | q dts | ? ? ?]; cbn -[canonicalize_agg];
        try (constructor; exact F).
      apply canonicalize_struct_mono.
      revert dts IH. induction F as [| x y xs ys Rxy F IHl]; intros dts IH;
        inversion IH; subst; destruct dts as [| t ts]; cbn; constructor; auto.
    - destruct dt as [? | ? ? | vf sz t]; cbn -[canonicalize_agg];
        try (constructor; exact F).
      apply canonicalize_array_mono.
      clear F. induction IH; cbn; constructor; auto.
  Qed.

  Lemma value_nofpclass_typed mask v :
    forall dt, has v dt -> has (value_nofpclass mask dt v) dt.
  Proof.
    induction v as [b | p fields IH | vec elts IH] using dvalue_ind; intros dt H.
    - destruct dt; cbn; (destruct (fp_class b); [| exact H]);
        (destruct (Z.land mask _ =? 0)%Z; [exact H | exact (has_base_poison H)]).
    - inversion H as [| | p' fs dts NP HF |]; subst. cbn -[canonicalize_agg].
      apply canonicalize_struct_typed.
      clear H NP. revert IH. induction HF as [| x t xs ts Hx HF IHl]; intros IH;
        [constructor |].
      inversion IH; subst. constructor; auto.
    - inversion H as [| | | vf xs sz t NV NP HF HL]; subst. cbn -[canonicalize_agg].
      apply canonicalize_array_typed; [exact NV | | now rewrite length_map].
      apply Forall_map. clear H NP HL.
      induction HF as [| x xs Hx HF IHl]; [constructor |].
      inversion IH; subst. constructor; auto.
  Qed.

  Lemma value_attr_nofpclass_mono attrs dt v' v :
    vref v' v -> vref (value_attr_nofpclass attrs dt v') (value_attr_nofpclass attrs dt v).
  Proof.
    intros H. unfold value_attr_nofpclass.
    destruct (find_option attr_nofpclass attrs); [now apply value_nofpclass_mono | exact H].
  Qed.

  Lemma value_attr_nofpclass_typed attrs dt v :
    has v dt -> has (value_attr_nofpclass attrs dt v) dt.
  Proof.
    intros H. unfold value_attr_nofpclass.
    destruct (find_option attr_nofpclass attrs); [now apply value_nofpclass_typed | exact H].
  Qed.

  (** ** All of them *)

  Lemma value_attrs_poison_mono attrs dt v' v :
    vref v' v -> vref (value_attrs_poison attrs dt v') (value_attrs_poison attrs dt v).
  Proof.
    intros H. unfold value_attrs_poison.
    apply value_attr_nofpclass_mono, value_attr_range_mono, value_attr_align_mono,
      value_attr_nonnull_mono, H.
  Qed.

  Lemma value_attrs_poison_typed attrs dt v :
    has v dt -> has (value_attrs_poison attrs dt v) dt.
  Proof.
    intros H. unfold value_attrs_poison.
    apply value_attr_nofpclass_typed, value_attr_range_typed, value_attr_align_typed,
      value_attr_nonnull_typed, H.
  Qed.

  Lemma value_attrs_poison_vat attrs dt v' v :
    vat dt v' v -> vat dt (value_attrs_poison attrs dt v') (value_attrs_poison attrs dt v).
  Proof.
    intros (R & T' & T).
    split; [now apply value_attrs_poison_mono |]. split; now apply value_attrs_poison_typed.
  Qed.

  (** ** [noundef]

      A value that refines a well-defined one is well defined: the
      target has poison, or a poison bit, only where the source has. *)

  Lemma base_refine_wd b' b :
    base_refine RP b' b -> dvalue_base_well_defined b = true -> dvalue_base_well_defined b' = true.
  Proof.
    intros H W. destruct H as [| | | | | | | sz bv' bv HB]; try reflexivity; try discriminate W.
    pose proof (refine_no_poison HB (bv_wd (sz := sz) bv W)) as NP.
    destruct bv'; cbn in *; [reflexivity | reflexivity | now rewrite NP].
  Qed.

  Lemma vref_wd v' v : vref v' v -> wd v = true -> wd v' = true.
  Proof.
    intros H. revert v' v H.
    refine (dvalue_refine_ind (RP := RP) (P := fun v' v => wd v = true -> wd v' = true) _ _ _ _);
      [intros v' | intros b' b HB | intros p s' s F IH | intros vec s' s F IH]; cbn; intros W.
    - discriminate W.
    - exact (base_refine_wd HB W).
    - revert W. induction IH as [| x y xs ys Hxy _ IHl]; cbn; [auto |].
      inversion F; subst. intros [W1 W2]%andb_prop. now rewrite Hxy, IHl.
    - revert W. induction IH as [| x y xs ys Hxy _ IHl]; cbn; [auto |].
      inversion F; subst. intros [W1 W2]%andb_prop. now rewrite Hxy, IHl.
  Qed.

  (* the source is undefined, or both pass the value on *)
  Lemma apply_value_attrs_mono attrs msg dt v' v :
    vat dt v' v ->
    eou_rel (vat dt) (apply_value_attrs attrs msg dt v') (apply_value_attrs attrs msg dt v).
  Proof.
    intros H. unfold apply_value_attrs.
    pose proof (value_attrs_poison_vat attrs H) as HP.
    destruct (existsb attr_is_noundef attrs); cbn [andb]; [| now constructor].
    destruct (wd (value_attrs_poison attrs dt v)) eqn:W; cbn [negb]; [| now constructor].
    rewrite (vref_wd (vat_vref HP) W). now constructor.
  Qed.

  (** ** The metadata [!range] *)

  Lemma value_metadata_range_base_mono rs v' v :
    vref v' v -> vref (value_metadata_range_base rs v') (value_metadata_range_base rs v).
  Proof.
    intros H. unfold value_metadata_range_base.
    inversion H as [| b' b HB | |]; subst; try exact H; [constructor |].
    destruct HB; try exact H; [constructor |].
    destruct (in_metadata_ranges _ _ _); [exact H | constructor].
  Qed.

  Lemma value_metadata_range_base_typed rs v t :
    has v t -> has (value_metadata_range_base rs v) t.
  Proof.
    intros H. unfold value_metadata_range_base. destruct v as [[] | |]; try exact H.
    destruct (in_metadata_ranges _ _ _); [exact H | exact (has_base_poison H)].
  Qed.

  (* at any type: a vector is rebuilt at the type given, whatever it is *)
  Lemma canonicalize_agg_mono dt l' l :
    Forall2 vref l' l -> vref (canonicalize_agg dt l') (canonicalize_agg dt l).
  Proof.
    intros F. destruct dt as [tb | p ts | vf sz t].
    - unfold canonicalize_agg. destruct (agg_is_poison _ l'), (agg_is_poison _ l); constructor.
    - now apply canonicalize_struct_mono.
    - now apply canonicalize_array_mono.
  Qed.

  Lemma value_metadata_range_mono r dt v' v :
    vref v' v -> vref (value_metadata_range r dt v') (value_metadata_range r dt v).
  Proof.
    intros H. destruct r as [rs |]; cbn -[canonicalize_agg]; [| exact H].
    inversion H as [| b' b HB | p s' s F | vec s' s F]; subst.
    - constructor.
    - now apply value_metadata_range_base_mono.
    - exact H.
    - destruct vec; [| exact H].
      apply canonicalize_agg_mono.
      clear H. induction F as [| x y xs ys Hxy F IHF]; cbn; [constructor |].
      constructor; [now apply value_metadata_range_base_mono | exact IHF].
  Qed.

  Lemma value_metadata_range_typed r dt v :
    has v dt -> has (value_metadata_range r dt v) dt.
  Proof.
    intros H. destruct r as [rs |]; cbn -[canonicalize_agg]; [| exact H].
    destruct v as [b | p fs | [] elts]; try exact H.
    - now apply value_metadata_range_base_typed.
    - inversion H as [| | | vf xs sz t NV NP HF HL]; subst.
      apply canonicalize_array_typed; [exact NV | | now rewrite length_map].
      apply Forall_map. eapply Forall_impl; [| exact HF].
      intros x. apply value_metadata_range_base_typed.
  Qed.

  Lemma value_metadata_range_vat r dt v' v :
    vat dt v' v -> vat dt (value_metadata_range r dt v') (value_metadata_range r dt v).
  Proof.
    intros (R & T' & T).
    split; [now apply value_metadata_range_mono |]. split; now apply value_metadata_range_typed.
  Qed.

End Attributes.
