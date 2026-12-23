(** * The denotation is monotone: [freeze], on values

    What the proof that [freeze] is monotone (Theory/FreezeMonotoneK.v)
    uses of the values and says nothing of a world.  Where the source
    has poison it draws once and the target may do anything a value of
    the type allows: the target's [freeze] gives a value without
    poison, and the source draws that value with the provenance taken
    off ([strip]), which [draw_ok] accepts and the target's value
    refines.  For that the relation on pointers has to let a pointer
    refine the pointer without provenance at its address
    ([RP_strip]). *)

From Stdlib Require Import Program.Equality List String ZArith Lia.

From CTree Require Import
  CTree Eq Eq.WSim Interp.Fold Interp.Recursion Interp.WSimInterp Interp.WSimRec.

From ITree Require Import Basics.Basics.

From Vellvm Require Import
  Theory.EOURel
  Utils Numeric Syntax Params EOU VellvmIntegers
  Semantics.DynamicValues Semantics.MemoryBytes Semantics.LLVMEvents Semantics.Handlers
  Semantics.Operations Semantics.Denotation Semantics.InterpretationStack
  Theory.Refinement.InterpRefinement
  Theory.ValueRefinement Theory.FreezeFacts Theory.MemoryBytesFacts
  Theory.DenotationRelations Theory.DenotationRules.

Import ListNotations.

Section Freeze.
  Context {Pa : Params}.
  Variable RP : ptr -> ptr -> Prop.

  Abbreviation vref := (vref RP).
  Abbreviation vat := (vat RP).

  Abbreviation has := dvalue_has_dtyp.
  Abbreviation wd := dvalue_well_defined.
  Abbreviation bitsof := dvalue_bv_to_memory_bits.

  (** ** The bits of a byte value, and its canonical forms *)

  Lemma vref_B_inv sz (a b : dvalue_bv sz) :
    vref (DVALUE_Base (DVALUE_B sz a)) (DVALUE_Base (DVALUE_B sz b)) -> bv_refine RP a b.
  Proof. intros H. dependent destruction H. dependent destruction H. assumption. Qed.

  Lemma typed_bv sz x :
    has x (DTYPE_Base (DTYPE_B sz)) -> wd x = true ->
    exists bv : dvalue_bv sz, x = DVALUE_Base (DVALUE_B sz bv).
  Proof.
    intros H W. inversion H as [dv t HB HC | t HE | |]; subst.
    - destruct dv; cbn in HB, W; try discriminate.
      apply Pos.eqb_eq in HB. subst. eexists; reflexivity.
    - cbn in W. discriminate.
  Qed.

  Lemma bv_typed sz (bv : dvalue_bv sz) dt :
    has (DVALUE_Base (DVALUE_B sz bv)) dt ->
    length (bitsof bv) = Pos.to_nat sz /\ dt = DTYPE_Base (DTYPE_B sz).
  Proof.
    intros H. inversion H as [dv t HB HC | | |]; subst.
    destruct t; cbn in HB; try discriminate. apply Pos.eqb_eq in HB. subst.
    split; [| reflexivity]. cbn in HC.
    destruct bv; cbn [dvalue_bv_to_memory_bits];
      rewrite ?memory_bits_from_map, ?length_map, ?Nseq_length; try lia.
    cbn in HC. apply andb_prop in HC as [HC _]. apply andb_prop in HC as [HC _].
    apply andb_prop in HC as [HC _]. apply N.eqb_eq in HC. lia.
  Qed.

  Lemma existsb_map_false {A B} (f : B -> bool) (g : A -> B) l :
    (forall x, f (g x) = false) -> existsb f (List.map g l) = false.
  Proof. intros H. induction l; cbn; [reflexivity |]. now rewrite H, IHl. Qed.

  Lemma bv_wd sz (bv : dvalue_bv sz) :
    wd (DVALUE_Base (DVALUE_B sz bv)) = true ->
    existsb is_poison_bit (bitsof bv) = false.
  Proof.
    destruct bv; cbn [dvalue_bv_to_memory_bits]; intros W;
      rewrite ?memory_bits_from_map.
    1, 2: now apply existsb_map_false.
    cbn in W. now apply Bool.negb_true_iff in W.
  Qed.

  Lemma freeze_bits_length fill : forall bits, length (freeze_bits fill bits) = length bits.
  Proof. intros bits. revert fill. induction bits; intros; cbn; auto. Qed.

  (* an integer put together from integer bits has those bits *)
  Lemma BYTE_I_of_bits sz (bis : list (@bit_int 1)) :
    length bis = Pos.to_nat sz ->
    bitsof (BYTE_I (VellvmIntegers.repr (int_bits_to_Z (List.map (@Bit_bit Pa) bis))) : dvalue_bv sz)
    = List.map (@Bit_bit Pa) bis.
  Proof.
    intros Hl. cbn [dvalue_bv_to_memory_bits]. rewrite memory_bits_from_map.
    transitivity (List.map (fun i => @Bit_bit Pa (nth (N.to_nat (i - 0)) bis (VellvmIntegers.repr 0)))
                    (Nseq 0 (length bis))).
    - rewrite Hl, positive_N_nat. apply map_ext_in; intros i Hi; apply In_Nseq in Hi; f_equal.
      rewrite extract_bit_vint_spec by lia.
      rewrite int_bits_to_Z_map.
      pose proof (concat_bits_Z_range bis) as Hr; rewrite Hl in Hr.
      set (z := concat_bits_Z (List.map VellvmIntegers.unsigned bis)) in *.
      assert (Ez : VellvmIntegers.unsigned (@VellvmIntegers.repr (@bit_int sz) _ z) = z).
      { cbn [VellvmIntegers.unsigned VellvmIntegers.repr VInt_Bounded].
        rewrite Integers.unsigned_repr_eq.
        replace (@Integers.modulus sz) with (2 ^ Z.pos sz)%Z
          by (rewrite Integers.modulus_def; symmetry; apply two_power_pos_eq).
        apply Z.mod_small. rewrite positive_nat_Z in Hr. lia. }
      rewrite Ez; subst z.
      replace (Z.of_N i) with (Z.of_nat (N.to_nat (i - 0))) by lia.
      rewrite concat_bits_Z_nth by lia.
      apply Integers.repr_unsigned.
    - rewrite <- (map_map (fun i => nth (N.to_nat (i - 0)) bis (VellvmIntegers.repr 0)) (@Bit_bit Pa)).
      rewrite map_Nseq_nth; reflexivity.
  Qed.

  (* and a chunk of a pointer has its bits *)
  Lemma BYTE_Pointer_of_bits sz p j l :
    is_pointer_chunk sz (Bit_ptr p j :: l) = true ->
    length (Bit_ptr p j :: l) = Pos.to_nat sz ->
    bitsof (BYTE_Pointer sz p (j / Npos sz)) = Bit_ptr p j :: l.
  Proof.
    intros C L. unfold is_pointer_chunk in C.
    apply andb_prop in C as [C A]. apply andb_prop in C as [_ C]. apply N.eqb_eq in C.
    apply all_pointer_bits_from_map in A. rewrite L in A. rewrite A.
    cbn [dvalue_bv_to_memory_bits]. rewrite memory_bits_from_map, positive_N_nat.
    replace (N.pos sz * (j / N.pos sz))%N with j; [reflexivity |].
    pose proof (N.div_mod j (N.pos sz) ltac:(lia)). lia.
  Qed.

  Lemma freeze_mixed_bits_bits sz fill bits :
    length bits = Pos.to_nat sz ->
    bitsof (freeze_mixed_bits sz fill bits) = freeze_bits fill bits.
  Proof.
    intros L. unfold freeze_mixed_bits.
    rewrite <- (freeze_bits_length fill) in L.
    destruct (forallb is_int_bit (freeze_bits fill bits)) eqn:AI.
    - apply all_int_bits_map in AI as [bis E]. rewrite E in L |- *.
      apply BYTE_I_of_bits. now rewrite length_map in L.
    - destruct (freeze_bits fill bits) as [| [] l] eqn:E; try reflexivity.
      destruct (is_pointer_chunk sz _) eqn:C; [| reflexivity].
      now apply BYTE_Pointer_of_bits.
  Qed.

  Lemma no_poison_not_all l :
    l <> [] -> existsb (@is_poison_bit Pa) l = false -> forallb is_poison_bit l = false.
  Proof.
    destruct l as [| b l]; [congruence |]. cbn. intros _ [-> _]%Bool.orb_false_iff. reflexivity.
  Qed.

  Lemma freeze_mixed_bits_typed sz fill bits :
    length bits = Pos.to_nat sz ->
    existsb is_poison_bit (freeze_bits fill bits) = false ->
    has (DVALUE_Base (DVALUE_B sz (freeze_mixed_bits sz fill bits)))
      (DTYPE_Base (DTYPE_B sz)).
  Proof.
    intros L NP. constructor; [cbn; apply Pos.eqb_refl |].
    cbn [dvalue_base_canonical]. unfold freeze_mixed_bits.
    rewrite <- (freeze_bits_length fill) in L.
    assert (NE : freeze_bits fill bits <> []) by (intros E; rewrite E in L; cbn in L; lia).
    pose proof (no_poison_not_all NE NP) as NA.
    destruct (forallb is_int_bit (freeze_bits fill bits)) eqn:AI; [reflexivity |].
    assert (LN : N.eqb (N.of_nat (length (freeze_bits fill bits))) (Npos sz) = true)
      by (apply N.eqb_eq; lia).
    destruct (freeze_bits fill bits) as [| [] l] eqn:E.
    1, 3, 4: cbn [dvalue_bv_canonical is_pointer_chunk]; rewrite LN, AI, NA; reflexivity.
    destruct (is_pointer_chunk sz _) eqn:C.
    - cbn [dvalue_bv_canonical]. unfold is_pointer_chunk in C.
      apply andb_prop in C as [C _]. apply andb_prop in C as [C _]. exact C.
    - cbn [dvalue_bv_canonical]. rewrite LN, C, AI, NA. reflexivity.
  Qed.

  (** ** Filling the poison bits *)
  Abbreviation bref := (bit_refine RP).

  Lemma freeze_bits_refine_l fill : forall bits' bits,
      Forall2 bref bits' bits -> Forall2 bref (freeze_bits fill bits') bits.
  Proof.
    intros bits' bits F. revert fill.
    induction F as [| b' b l' l Hb F IH]; intros fill; cbn [freeze_bits]; constructor; auto.
    destruct Hb; [constructor | destruct fill | destruct fill]; constructor; auto.
  Qed.

  Lemma freeze_bits_refine_r : forall A fill bits,
      Forall2 bref A fill -> Forall2 bref A bits -> Forall2 bref A (freeze_bits fill bits).
  Proof.
    intros A fill bits F. revert bits.
    induction F as [| a f A fill Ha F IH]; intros bits G; inversion G; subst;
      cbn [freeze_bits tl]; constructor; auto.
    match goal with H : bref a ?y |- _ => destruct y; auto end.
  Qed.

  Lemma freeze_bits_no_poison : forall bits fill,
      (length bits <= length fill)%nat ->
      existsb is_poison_bit fill = false ->
      existsb is_poison_bit (freeze_bits fill bits) = false.
  Proof.
    induction bits as [| b bits IH]; intros fill L NP; cbn [freeze_bits]; [reflexivity |].
    destruct fill as [| f fill]; cbn in L; [lia |].
    cbn in NP. apply Bool.orb_false_iff in NP as [Nf NP].
    cbn [existsb tl]. rewrite (IH fill ltac:(lia) NP), Bool.orb_false_r.
    destruct b; cbn; auto.
  Qed.

  Lemma refine_no_poison : forall bits' bits,
      Forall2 bref bits' bits -> existsb is_poison_bit bits = false ->
      existsb is_poison_bit bits' = false.
  Proof.
    induction 1 as [| b' b l' l Hb F IH]; cbn; [reflexivity |].
    intros [Nb N]%Bool.orb_false_iff. rewrite (IH N), Bool.orb_false_r.
    destruct Hb; cbn in *; auto; discriminate.
  Qed.

  Lemma freeze_mixed_bits_wd sz fill bits :
    existsb is_poison_bit (freeze_bits fill bits) = false ->
    wd (DVALUE_Base (DVALUE_B sz (freeze_mixed_bits sz fill bits))) = true.
  Proof.
    intros NP. unfold freeze_mixed_bits.
    destruct (forallb is_int_bit _); [reflexivity |].
    destruct (freeze_bits fill bits) as [| b l]; [reflexivity |].
    destruct b;
      try (cbn [dvalue_well_defined dvalue_base_well_defined]; now rewrite NP).
    destruct (is_pointer_chunk sz _); [reflexivity |].
    cbn [dvalue_well_defined dvalue_base_well_defined]; now rewrite NP.
  Qed.

  Lemma wd_not_poison v : wd v = true -> dvalue_is_poison v = false.
  Proof. destruct v as [[] | |]; cbn; auto; discriminate. Qed.

  Definition frozen (dt : dtyp) (x : dvalue) : Prop := has x dt /\ wd x = true.

  Lemma draw_ok_frozen dt x : draw_ok dt x = true -> frozen dt x.
  Proof.
    unfold draw_ok. intros [[C W]%andb_prop _]%andb_prop.
    split; [now apply dvalue_is_canonical_sound | exact W].
  Qed.

  (** ** Aggregates of frozen values are values *)

  Lemma agg_struct p fs dts :
    Forall2 has fs dts -> forallb wd fs = true ->
    agg_is_poison (DTYPE_Struct p dts) fs = false.
  Proof.
    intros F W. unfold agg_is_poison. cbn [dtyp_is_empty].
    destruct (forallb dtyp_is_empty dts) eqn:E; [reflexivity |]. cbn [negb andb].
    destruct (fields_all_poison dts fs) eqn:A; [| reflexivity]. exfalso.
    revert W E A. induction F as [| v t fs dts Hv F IH]; cbn.
    - intros _ E; discriminate E.
    - intros [Wv W]%andb_prop. rewrite (wd_not_poison _ Wv), Bool.orb_false_r.
      destruct (dtyp_is_empty t); cbn; [| intros _ A; discriminate A].
      intros E A. now apply IH.
  Qed.

  Lemma agg_array v sz t xs :
    forallb wd xs = true -> length xs = N.to_nat sz ->
    agg_is_poison (DTYPE_Array v sz t) xs = false.
  Proof.
    intros W L. unfold agg_is_poison. cbn [dtyp_is_empty].
    destruct xs as [| x xs].
    - cbn in L. destruct (N.eqb_spec sz 0); [reflexivity | lia].
    - cbn in W. apply andb_prop in W as [Wx _].
      cbn. rewrite (wd_not_poison _ Wx). cbn. apply Bool.andb_false_r.
  Qed.

  (** ** Taking the provenance off a value

      What [freeze] asks of the relation on pointers: a pointer refines
      the pointer without provenance at its address. *)
  Hypothesis RP_strip : forall p,
      exists q, int_to_ptr (ptr_to_int p) nil_prov = raise_ret q /\ RP p q.

  Definition strip_ptr (p : ptr) : ptr :=
    match int_to_ptr (ptr_to_int p) nil_prov with
    | raise_ret q => q
    | _ => p
    end.

  Lemma strip_ptr_RP p : RP p (strip_ptr p).
  Proof. destruct (RP_strip p) as (q & E & R). unfold strip_ptr. now rewrite E. Qed.

  Lemma strip_ptr_np p : ptr_no_provenance (strip_ptr p) = true.
  Proof.
    destruct (RP_strip p) as (q & E & R). unfold strip_ptr. rewrite E.
    unfold ptr_no_provenance. rewrite (ptr_to_int_int_to_ptr _ _ E), E.
    destruct (eq_dec_ptr q q); congruence.
  Qed.

  Definition strip_bit (b : memory_bit) : memory_bit :=
    match b with
    | Bit_ptr p i => Bit_ptr (strip_ptr p) i
    | _ => b
    end.

  Definition strip_base (b : dvalue_base) : dvalue_base :=
    match b with
    | DVALUE_Pointer p => DVALUE_Pointer (strip_ptr p)
    | DVALUE_B sz bv =>
        DVALUE_B sz (freeze_mixed_bits sz [] (List.map strip_bit (bitsof bv)))
    | _ => b
    end.

  Fixpoint strip (v : dvalue) : dvalue :=
    match v with
    | DVALUE_Base b => DVALUE_Base (strip_base b)
    | DVALUE_Struct p fs => DVALUE_Struct p (List.map strip fs)
    | DVALUE_Array w es => DVALUE_Array w (List.map strip es)
    end.

  Lemma freeze_bits_nil bits : freeze_bits [] bits = bits.
  Proof. induction bits as [| [] ?]; cbn; f_equal; auto. Qed.

  Lemma strip_bits_refine bits : Forall2 (bit_refine RP) bits (List.map strip_bit bits).
  Proof.
    induction bits as [| [] ?]; cbn; constructor; auto; constructor. apply strip_ptr_RP.
  Qed.

  Lemma strip_bits_poison bits :
    existsb is_poison_bit (List.map strip_bit bits) = existsb is_poison_bit bits.
  Proof. induction bits as [| [] ?]; cbn; auto. Qed.

  Lemma strip_bits_np bits :
    forallb memory_bit_no_provenance (List.map strip_bit bits) = true.
  Proof. induction bits as [| [] ?]; cbn; auto. now rewrite strip_ptr_np. Qed.

  Lemma freeze_mixed_bits_no_provenance sz bits :
    forallb memory_bit_no_provenance bits = true ->
    dvalue_base_no_provenance (DVALUE_B sz (freeze_mixed_bits sz [] bits)) = true.
  Proof.
    intros H. unfold freeze_mixed_bits. rewrite freeze_bits_nil.
    destruct (forallb is_int_bit bits); [reflexivity |].
    destruct bits as [| [] l]; try exact H.
    destruct (is_pointer_chunk sz _); [| exact H].
    cbn in H |- *. now apply andb_prop in H as [H _].
  Qed.

  Definition STRIP (dt : dtyp) (v : dvalue) : Prop :=
    has (strip v) dt /\ wd (strip v) = true
    /\ dvalue_no_provenance (strip v) = true /\ vref v (strip v).

  Lemma strip_base_facts b dt :
    has (DVALUE_Base b) dt -> wd (DVALUE_Base b) = true -> STRIP dt (DVALUE_Base b).
  Proof.
    intros H W. unfold STRIP. cbn [strip].
    destruct b as [p | | | | | | | sz d]; cbn [strip_base];
      first
        [ cbn in W; discriminate W
        | split; [exact H | split; [exact W | split; [reflexivity | do 2 constructor]]]
        | idtac ].
    - split; [| split; [reflexivity | split; [apply strip_ptr_np | do 2 constructor; apply strip_ptr_RP]]].
      inversion H as [dv t HB HC | | |]; subst. constructor; [destruct t; auto | reflexivity].
    - destruct (bv_typed H) as [L ->].
      assert (L' : length (List.map strip_bit (bitsof d)) = Pos.to_nat sz)
        by now rewrite length_map.
      assert (NP : existsb is_poison_bit (freeze_bits [] (List.map strip_bit (bitsof d))) = false)
        by (rewrite freeze_bits_nil, strip_bits_poison; now apply bv_wd).
      split; [now apply freeze_mixed_bits_typed | split; [now apply freeze_mixed_bits_wd | split]].
      + apply freeze_mixed_bits_no_provenance, strip_bits_np.
      + do 2 constructor. unfold bv_refine. rewrite freeze_mixed_bits_bits, freeze_bits_nil by exact L'.
        apply strip_bits_refine.
  Qed.

  Abbreviation STRIPS := (fun v => forall dt, has v dt -> wd v = true -> STRIP dt v).

  Lemma strip_fields vs :
    Forall STRIPS vs ->
    forall dts, Forall2 has vs dts -> forallb wd vs = true ->
    Forall2 has (List.map strip vs) dts
    /\ forallb wd (List.map strip vs) = true
    /\ forallb dvalue_no_provenance (List.map strip vs) = true
    /\ Forall2 vref vs (List.map strip vs).
  Proof.
    induction 1 as [| v vs Hv _ IH]; intros dts F W; inversion F; subst; cbn.
    - repeat split; constructor.
    - cbn in W. apply andb_prop in W as [Wv W].
      destruct (Hv _ ltac:(eassumption) Wv) as (A1 & A2 & A3 & A4).
      destruct (IH _ ltac:(eassumption) W) as (I1 & I2 & I3 & I4).
      rewrite A2, A3, I2, I3. repeat split; constructor; auto.
  Qed.

  Lemma strip_elts vs t :
    Forall STRIPS vs ->
    Forall (fun x => has x t) vs -> forallb wd vs = true ->
    Forall (fun x => has x t) (List.map strip vs)
    /\ forallb wd (List.map strip vs) = true
    /\ forallb dvalue_no_provenance (List.map strip vs) = true
    /\ Forall2 vref vs (List.map strip vs).
  Proof.
    induction 1 as [| v vs Hv _ IH]; intros F W; inversion F; subst; cbn.
    - repeat split; constructor.
    - cbn in W. apply andb_prop in W as [Wv W].
      destruct (Hv _ ltac:(eassumption) Wv) as (A1 & A2 & A3 & A4).
      destruct (IH ltac:(eassumption) W) as (I1 & I2 & I3 & I4).
      rewrite A2, A3, I2, I3. repeat split; constructor; auto.
  Qed.

  Lemma strip_facts : forall v, STRIPS v.
  Proof.
    induction v as [b | p fields IH | w elts IH] using dvalue_ind; intros dt H W.
    - now apply strip_base_facts.
    - inversion H; subst. cbn in W.
      destruct (strip_fields IH ltac:(eassumption) W) as (A1 & A2 & A3 & A4).
      unfold STRIP. cbn [strip dvalue_well_defined dvalue_no_provenance].
      repeat split; auto; constructor; auto. now apply agg_struct.
    - inversion H; subst. cbn in W.
      destruct (strip_elts IH ltac:(eassumption) W) as (A1 & A2 & A3 & A4).
      unfold STRIP. cbn [strip dvalue_well_defined dvalue_no_provenance].
      repeat split; auto; constructor; auto.
      + apply agg_array; [assumption | now rewrite length_map].
      + now rewrite length_map.
  Qed.

  Lemma strip_ok dt r' :
    has r' dt -> wd r' = true -> exists r, draw_ok dt r = true /\ vref r' r.
  Proof.
    intros H W. destruct (strip_facts H W) as (A1 & A2 & A3 & A4).
    exists (strip r'). split; [| exact A4]. unfold draw_ok.
    now rewrite (dvalue_is_canonical_complete A1), A2, A3.
  Qed.

  Definition frozen2 (dt : dtyp) (r' r : dvalue) : Prop :=
    vat dt r' r /\ wd r' = true /\ wd r = true.

  (** ** The target alone: lists *)

  Definition frozens (ts : list dtyp) (xs : list dvalue) : Prop :=
    Forall2 (fun x t => frozen t x) xs ts.

  Lemma frozens_rev_append a xs : frozens a xs -> forall b ys, frozens b ys ->
    frozens (rev_append a b) (rev_append xs ys).
  Proof.
    induction 1 as [| x t xs a Hx _ IH]; intros b ys B; cbn; [exact B |].
    apply IH. now constructor.
  Qed.

  Lemma frozens_has ts xs : frozens ts xs -> Forall2 has xs ts.
  Proof. induction 1 as [| ? ? ? ? [? ?]]; constructor; auto. Qed.

  Lemma frozens_wd ts xs : frozens ts xs -> forallb wd xs = true.
  Proof. induction 1 as [| ? ? ? ? [? W] _ IH]; cbn; [reflexivity |]. now rewrite W, IH. Qed.

  Lemma Forall_frozen_wd t xs : Forall (frozen t) xs -> forallb wd xs = true.
  Proof. induction 1 as [| ? ? [? W] _ IH]; cbn; [reflexivity |]. now rewrite W, IH. Qed.

  Inductive frozens2 : list dtyp -> list dvalue -> list dvalue -> Prop :=
  | frozens2_nil : frozens2 [] [] []
  | frozens2_cons t x' x ts xs' xs : frozen2 t x' x -> frozens2 ts xs' xs -> frozens2 (t :: ts) (x' :: xs') (x :: xs).

  Lemma frozens2_rev_append a xs' xs : frozens2 a xs' xs -> forall b ys' ys, frozens2 b ys' ys ->
    frozens2 (rev_append a b) (rev_append xs' ys') (rev_append xs ys).
  Proof.
    induction 1 as [| t x' x ts xs' xs Hx _ IH]; intros b ys' ys B; cbn; [exact B |].
    apply IH. now constructor.
  Qed.

  Lemma frozens2_facts ts xs' xs : frozens2 ts xs' xs ->
    Forall2 vref xs' xs /\ Forall2 has xs' ts /\ Forall2 has xs ts
    /\ forallb wd xs' = true /\ forallb wd xs = true.
  Proof.
    induction 1 as [| t x' x ts xs' xs [(V & H' & H) [W' W]] _ (IV & IH' & IH & IW' & IW)]; cbn.
    - repeat split; constructor.
    - rewrite W', W, IW', IW. repeat split; constructor; auto.
  Qed.

  Lemma Forall2_frozen2_facts t xs' xs : Forall2 (frozen2 t) xs' xs ->
    Forall2 vref xs' xs /\ Forall (fun x => has x t) xs' /\ Forall (fun x => has x t) xs
    /\ forallb wd xs' = true /\ forallb wd xs = true /\ length xs = length xs'.
  Proof.
    induction 1 as [| x' x xs' xs [(V & H' & H) [W' W]] _ (IV & IH' & IH & IW' & IW & IL)]; cbn.
    - repeat split; constructor.
    - rewrite W', W, IW', IW, IL. repeat split; constructor; auto.
  Qed.

End Freeze.
