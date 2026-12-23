(** * The denotation is monotone: [freeze]

    For related operands at a type, the two trees of [freeze] are
    related.  Where the source has poison it draws once and the target
    may do anything a value of the type allows: the target's [freeze]
    then runs alone and gives a value without poison, and the source
    draws that value with the provenance taken off ([strip]), which
    [draw_ok] accepts and the target's value refines.  For that the
    relation on pointers has to let a pointer refine the pointer
    without provenance at its address ([RP_strip]).

    The first section is on values, over a relation on pointers: the
    bits of a byte value, [strip], the aggregates.  The second is on
    the trees, at the simulation indexed by a world, and uses the first
    at the relation [RP K w] of one world. *)

From Stdlib Require Import
  Program.Equality List String ZArith Lia.

From CTree Require Import
  CTree Eq Eq.WSim Interp.Fold Interp.Recursion Interp.WSimInterp Interp.WSimRec.

From ITree Require Import
  Basics.Basics.

From Vellvm Require Import
  Theory.EOURel Utils Numeric Syntax Params EOU VellvmIntegers Semantics.DynamicValues
  Semantics.MemoryBytes Semantics.LLVMEvents Semantics.Handlers Semantics.Operations
  Semantics.Denotation Semantics.InterpretationStack Theory.Refinement.InterpRefinement
  Theory.ValueRefinement Theory.FreezeFacts Theory.MemoryBytesFacts Theory.DenotationRelations
  Theory.DenotationRules Theory.WSimK.WSimK Theory.World.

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

Section FreezeK.
  Context {Pa : Params}.
  Variable K : world.
  Context {KL : world_laws K}.

  Abbreviation mono_top := (mono_topK K).
  Abbreviation tgt_all := (tgt_allK K).

  Abbreviation has := dvalue_has_dtyp.
  Abbreviation wd := dvalue_well_defined.
  Abbreviation bitsof := dvalue_bv_to_memory_bits.
  Abbreviation DV := (draw_value (E := MCFGEtop) (B := DrawB)).
  Abbreviation FRZ := (freeze (Pa := Pa) (E := MCFGEtop) (B := DrawB)).
  Abbreviation FRZB := (freeze_base (Pa := Pa) (E := MCFGEtop) (B := DrawB)).
  Abbreviation FF := (@freeze_fields Pa MCFGEtop DrawB _ _ _ _).
  Abbreviation FE := (@freeze_elts Pa MCFGEtop DrawB _ _ _ _).

  (* the relations on the results, as families *)
  Definition frozen2K (dt : dtyp) : K -> rel dvalue dvalue :=
    fun w => frozen2 (RP K w) dt.
  Definition frozens2K (ts : list dtyp) : K -> rel (list dvalue) (list dvalue) :=
    fun w => frozens2 (RP K w) ts.

  #[export] Instance Later_frozen2 dt r' r : Later (fun w => frozen2 (RP K w) dt r' r).
  Proof. unfold frozen2. typeclasses eauto. Qed.

  #[export] Instance Later_frozens2 ts xs' xs : Later (fun w => frozens2 (RP K w) ts xs' xs).
  Proof.
    intros w w' EX. induction 1 as [| t x' x ts xs' xs Hx _ IH]; constructor; [| exact IH].
    exact (@later _ _ (fun w => frozen2 (RP K w) t x' x) _ w w' EX Hx).
  Qed.

  (** ** The draw *)

  (* the target draws: any value that [draw_ok] accepts *)
  Lemma tgt_drawK dt d :
    default_dvalue_of_dtyp dt = raise_ret d ->
    tgt_all (fun x => draw_ok dt x = true) (DV dt).
  Proof.
    intros D Y RR w s HK. unfold draw_value. rewrite D.
    eapply wsimK_Seq_l with (t := Active (Br _ _));
      [constructor; symmetry; apply bind_branch |].
    apply wsimK_br_l. intros v. destruct (draw_ok dt v) eqn:OK.
    - now apply HK.
    - apply wsimK_stuck_Seq. reflexivity.
  Qed.

  (* the source draws the value it needs, and goes on *)
  Lemma src_draw_bindK {X Y} (RR : K -> rel X Y) w dt r (x : X) (k : dvalue -> MCFGtop Y) :
    draw_ok dt r = true ->
    mono_top RR w (Ret x) (k r) ->
    mono_top RR w (Ret x) (CTree.bind (DV dt) k).
  Proof.
    intros OK H.
    eapply wsimK_Seq_l with (t := Active (CTree.bind (Ret tt) (fun _ : unit => Ret x)));
      [apply ActAct; exact (@Equ.bind_ret_l _ _ _ _ tt (fun _ : unit => Ret x)) |].
    unfold draw_value. destruct (default_dvalue_of_dtyp dt).
    1-3: eapply mono_topK_bind with (KL := KL) (SS := fun _ _ _ => False)
           (t := Ret tt) (k := fun _ : unit => Ret x);
      [apply mono_topK_fail | intros ? ? ? ? []].
    eapply mono_topK_bind with (KL := KL) (SS := fun w' _ y => w' = w /\ y = r)
      (t := Ret tt) (k := fun _ : unit => Ret x).
    - eapply wsimK_Seq_r with (s := Active (Br _ _));
        [constructor; symmetry; apply bind_branch |].
      eapply wsimK_br_r with (x := r). rewrite OK.
      apply wsimK_ret; [reflexivity | split; reflexivity].
    - intros ? [] y _ [-> ->]. exact H.
  Qed.

  Lemma src_drawK {X} (RR : K -> rel X dvalue) w dt r (x : X) :
    draw_ok dt r = true -> RR w x r -> mono_top RR w (Ret x) (DV dt).
  Proof.
    intros OK H.
    eapply wsimK_Seq_r with (s := Active (CTree.bind (DV dt) (fun y => Ret y)));
      [apply ActAct; apply Equ.bind_ret_r |].
    apply src_draw_bindK with (r := r); [exact OK |]. now tret.
  Qed.

  (** ** A byte value *)

  Ltac tgt_id :=
    cbn; unfold CTree.map;
    match goal with
    | |- tgt_allK _ _ (CTree.bind (Ret ?b) _) =>
        eapply tgt_allK_bind with (P := fun x => x = b);
        [apply tgt_allK_ret; reflexivity | intros ? ->; apply tgt_allK_ret]
    end.

  (* the target alone: no world, so any relation on pointers *)
  Lemma tgt_base_bvK (R : ptr -> ptr -> Prop) sz (bv' : dvalue_bv sz) bits dt :
    has (DVALUE_Base (DVALUE_B sz bv')) dt ->
    Forall2 (bit_refine R) (bitsof bv') bits ->
    tgt_all (fun r' => exists bvr : dvalue_bv sz,
                 r' = DVALUE_Base (DVALUE_B sz bvr) /\ frozen dt r'
                 /\ Forall2 (bit_refine R) (bitsof bvr) bits)
      (FRZB dt (DVALUE_B sz bv')).
  Proof.
    intros H F. destruct (bv_typed H) as [L ->].
    destruct bv' as [p i | x | bits'].
    1, 2: tgt_id; eexists; split; [reflexivity | split; [split; [exact H | reflexivity] | exact F]].
    cbn [freeze_base]. destruct (existsb is_poison_bit bits') eqn:EP.
    2: { tgt_id. eexists; split; [reflexivity | split; [split; [exact H |] | exact F]].
         cbn. now rewrite EP. }
    eapply tgt_allK_bind; [eapply tgt_drawK; reflexivity |].
    intros x OK. apply draw_ok_frozen in OK as [Hx Wx].
    destruct (typed_bv Hx Wx) as [bvx ->]. apply tgt_allK_ret.
    cbn [dvalue_bv_to_memory_bits] in L.
    destruct (bv_typed Hx) as [Lx _]. pose proof (bv_wd _ Wx) as Nx.
    assert (NP : existsb is_poison_bit (freeze_bits (bitsof bvx) bits') = false)
      by (apply freeze_bits_no_poison; [lia | exact Nx]).
    eexists; split; [reflexivity | split; [split |]].
    - now apply freeze_mixed_bits_typed.
    - now apply freeze_mixed_bits_wd.
    - rewrite freeze_mixed_bits_bits by exact L. now apply freeze_bits_refine_l.
  Qed.

  Ltac src_id :=
    cbn; unfold CTree.map;
    match goal with
    | |- context [CTree.bind (Ret ?b) ?k] =>
        eapply wsimK_Seq_r with (s := Active (k b));
        [apply ActAct; symmetry; exact (@Equ.bind_ret_l _ _ _ _ b k) |];
        tret
    end.

  Lemma frz_bvK w sz (bv' bv : dvalue_bv sz) dt :
    bv_refine (RP K w) bv' bv ->
    has (DVALUE_Base (DVALUE_B sz bv')) dt -> has (DVALUE_Base (DVALUE_B sz bv)) dt ->
    mono_top (frozen2K dt) w (FRZB dt (DVALUE_B sz bv')) (FRZB dt (DVALUE_B sz bv)).
  Proof.
    intros R H' H. apply (tgt_base_bvK H' R).
    intros r' (bvr & -> & [Hr Wr] & F).
    destruct (bv_typed H) as [L ->].
    assert (ID : wd (DVALUE_Base (DVALUE_B sz bv)) = true ->
                 frozen2K (DTYPE_Base (DTYPE_B sz)) w (DVALUE_Base (DVALUE_B sz bvr))
                   (DVALUE_Base (DVALUE_B sz bv))).
    { intros W. split; [split; [| split] | split]; auto. do 2 constructor. exact F. }
    destruct bv as [p i | x | bits].
    1, 2: src_id; apply ID; reflexivity.
    cbn [freeze_base]. destruct (existsb is_poison_bit bits) eqn:EP.
    2: { src_id. apply ID. cbn. now rewrite EP. }
    destruct (strip_ok (RP K w) (RP_strip KL w) Hr Wr) as (r & OK & V).
    destruct (draw_ok_frozen _ _ OK) as [Hs Ws].
    destruct (typed_bv Hs Ws) as [bvs ->]. apply vref_B_inv in V.
    apply src_draw_bindK with (r := DVALUE_Base (DVALUE_B sz bvs)); [exact OK |].
    tret.
    cbn [dvalue_bv_to_memory_bits] in L, F.
    destruct (bv_typed Hs) as [Ls _]. pose proof (bv_wd _ Ws) as Ns.
    assert (NP : existsb is_poison_bit (freeze_bits (bitsof bvs) bits) = false)
      by (apply freeze_bits_no_poison; [lia | exact Ns]).
    split; [split; [| split] | split]; auto.
    - do 2 constructor. unfold bv_refine. rewrite freeze_mixed_bits_bits by exact L.
      now apply freeze_bits_refine_r.
    - now apply freeze_mixed_bits_typed.
    - now apply freeze_mixed_bits_wd.
  Qed.

  (** ** The target alone, at any value *)

  Lemma tgt_frz_baseK dt b d :
    has (DVALUE_Base b) dt -> default_dvalue_of_dtyp dt = raise_ret d ->
    tgt_all (frozen dt) (FRZB dt b).
  Proof.
    intros H D. destruct b.
    all: first
      [ cbn [freeze_base]; eapply tgt_allK_impl; [apply draw_ok_frozen | eapply tgt_drawK; exact D]
      | eapply tgt_allK_impl;
        [| apply (tgt_base_bvK H (bits_refine_psn (fun _ _ => True) _))];
        intros ? (_ & _ & HQ & _); exact HQ
      | tgt_id; split; [exact H | reflexivity] ].
  Qed.

  (** ** The target alone *)
  Abbreviation TGT := (fun v => forall dt d,
      has v dt -> default_dvalue_of_dtyp dt = raise_ret d -> tgt_all (frozen dt) (FRZ dt v)).

  Lemma tgt_fieldsK fs :
    Forall TGT fs ->
    forall dts, Forall2 has fs dts ->
    Forall (fun t => exists d, default_dvalue_of_dtyp t = raise_ret d) dts ->
    forall acc tsr, frozens tsr acc ->
    tgt_all (frozens (rev_append tsr dts)) (FF fs dts acc).
  Proof.
    induction 1 as [| v fs Hv _ IH]; intros dts F D acc tsr A; inversion F; subst; cbn.
    - apply tgt_allK_ret. apply frozens_rev_append; [exact A | constructor].
    - inversion D as [| ? ? [d Hd] D']; subst.
      eapply tgt_allK_bind; [eapply Hv; eauto |]. intros x Qx.
      match goal with HF : Forall2 has fs _ |- _ =>
        apply (IH _ HF D' (x :: acc) (_ :: tsr)) end.
      now constructor.
  Qed.

  Lemma tgt_eltsK t d es :
    Forall TGT es -> Forall (fun x => has x t) es ->
    default_dvalue_of_dtyp t = raise_ret d ->
    forall acc, Forall (frozen t) acc ->
    tgt_all (fun r => Forall (frozen t) r /\ length r = (length acc + length es)%nat)
      (FE t es acc).
  Proof.
    induction 1 as [| v es Hv _ IH]; intros F D acc A; inversion F; subst; cbn.
    - apply tgt_allK_ret. rewrite rev_append_rev, app_nil_r. split.
      + now apply Forall_rev.
      + rewrite length_rev. lia.
    - eapply tgt_allK_bind; [eapply Hv; eauto |]. intros x Qx.
      eapply tgt_allK_impl; [| apply IH with (acc := x :: acc); auto].
      cbn. intros r [? ?]. split; [assumption | lia].
  Qed.

  Theorem tgt_frzK : forall v, TGT v.
  Proof.
    induction v as [b | p fields IH | w elts IH] using dvalue_ind; intros dt d H D.
    - rewrite freeze_Base_eq. eapply tgt_frz_baseK; eauto.
    - inversion H; subst. apply default_struct_inv in D as (ds & -> & DF).
      rewrite freeze_Struct_eq.
      assert (DA : Forall (fun t => exists d, default_dvalue_of_dtyp t = raise_ret d) dts)
        by (clear - DF; induction DF; constructor; eauto).
      eapply tgt_allK_bind;
        [apply (tgt_fieldsK IH ltac:(eassumption) DA (acc := []) (tsr := [])); constructor |].
      intros xs UX. cbn [rev_append] in UX. apply tgt_allK_ret.
      pose proof (frozens_has UX). pose proof (frozens_wd UX).
      split; [constructor; [now apply agg_struct | assumption] | assumption].
    - inversion H; subst. apply default_array_inv in D as (dv & -> & Dt).
      rewrite freeze_Array_eq.
      eapply tgt_allK_bind;
        [apply (tgt_eltsK IH ltac:(eassumption) Dt (acc := [])); constructor |].
      intros xs [FQ L]. cbn in L. apply tgt_allK_ret.
      pose proof (Forall_frozen_wd FQ) as W.
      split; [| exact W].
      constructor; auto.
      + apply agg_array; [exact W | congruence].
      + eapply Forall_impl; [| exact FQ]. now intros ? [? ?].
      + congruence.
  Qed.

  (** ** Both sides *)

  Lemma src_poisonK w v' dt :
    has v' dt -> mono_top (frozen2K dt) w (FRZ dt v') (DV dt).
  Proof.
    intros H. destruct (default_dvalue_of_dtyp dt) as [| | | d] eqn:D.
    1-3: unfold draw_value; rewrite D; apply mono_topK_fail.
    apply (tgt_frzK H D). intros r' [Hr Wr].
    destruct (strip_ok (RP K w) (RP_strip KL w) Hr Wr) as (r & OK & V).
    apply src_drawK with (r := r); [exact OK |].
    destruct (draw_ok_frozen _ _ OK). repeat split; auto.
  Qed.

  (* the two trees are related from every world later than [w] *)
  Definition BOTH (w : K) (v' v : dvalue) : Prop :=
    forall w', ext K w w' -> forall dt,
      has v' dt -> has v dt -> mono_top (frozen2K dt) w' (FRZ dt v') (FRZ dt v).

  #[export] Instance Later_BOTH v' v : Later (fun w => BOTH w v' v).
  Proof. intros w w' EX H w'' EX'. apply H. eapply (ext_trans KL); eauto. Qed.

  Lemma frz_fieldsK w s' s :
    Forall2 (BOTH w) s' s ->
    forall dts, Forall2 has s' dts -> Forall2 has s dts ->
    forall acc' acc tsr, frozens2K tsr w acc' acc ->
    mono_top (frozens2K (rev_append tsr dts)) w (FF s' dts acc') (FF s dts acc).
  Proof.
    revert w s. induction s' as [| v' s' IH]; intros w s HB dts F' F acc' acc tsr A;
      inversion HB as [| ? v ? s0 Hv HB']; subst; inversion F'; subst; inversion F; subst; cbn.
    - tret. apply frozens2_rev_append; [exact A | constructor].
    - tbind; [apply (Hv _ (ext_refl KL w)); eassumption |].
      unfold frozens2K in A. tnext x' x HR.
      match goal with HF' : Forall2 has s' _, HF : Forall2 has s0 _ |- _ =>
        apply (IH _ _ HB' _ HF' HF (x' :: acc') (x :: acc) (_ :: tsr)) end.
      now constructor.
  Qed.

  Lemma frz_eltsK t w s' s :
    Forall2 (BOTH w) s' s ->
    Forall (fun x => has x t) s' -> Forall (fun x => has x t) s ->
    forall acc' acc, Forall2 (frozen2K t w) acc' acc ->
    mono_top (fun w r' r => Forall2 (frozen2K t w) r' r
                            /\ length r' = (length acc' + length s')%nat)
      w (FE t s' acc') (FE t s acc).
  Proof.
    revert w s. induction s' as [| v' s' IH]; intros w s HB F' F acc' acc A;
      inversion HB as [| ? v ? s0 Hv HB']; subst; inversion F'; subst; inversion F; subst; cbn.
    - tret. split.
      + apply Forall2_rev_append; [exact A | constructor].
      + rewrite rev_append_rev, app_nil_r, length_rev. lia.
    - tbind; [apply (Hv _ (ext_refl KL w)); eassumption |].
      unfold frozen2K in A. tnext x' x HR.
      tweaken;
        [| apply IH with (acc' := x' :: acc') (acc := x :: acc); auto; constructor; auto].
      cbn. intros w2 r' r _ [? ?]. split; [assumption | lia].
  Qed.

  Theorem freeze_mono_frozenK w : forall v' v, vref (RP K w) v' v -> BOTH w v' v.
  Proof.
    refine (dvalue_refine_ind (RP := RP K w) (P := BOTH w) _ _ _ _).
    - intros v' w1 EX dt H' H. rewrite (freeze_Base_eq _ _ _ _ dt DVALUE_Poison).
      cbn [freeze_base]. now apply src_poisonK.
    - intros b' b Hb w1 EX dt H' H. later EX.
      destruct Hb.
      1: { rewrite (freeze_Base_eq _ _ _ _ dt DVALUE_Poison).
           cbn [freeze_base]. now apply src_poisonK. }
      7: { rewrite !freeze_Base_eq. now apply frz_bvK. }
      all: rewrite !freeze_Base_eq; cbn; unfold CTree.map; apply mono_idK;
        (split; [split; [repeat constructor; auto | auto] | split; reflexivity]).
    - intros p s' s F IHF w1 EX dt H' H. later EX.
      inversion H'; subst; inversion H; subst.
      rewrite !freeze_Struct_eq.
      tbind;
        [apply (frz_fieldsK IHF ltac:(eassumption) ltac:(eassumption) (frozens2_nil _)) |].
      tnext xs' xs A. cbn [rev_append] in A. tret.
      destruct (frozens2_facts A) as (V & T' & T & W' & W).
      split; [split; [now constructor | split] | split; assumption];
        (constructor; [now apply agg_struct | assumption]).
    - intros a s' s F IHF w1 EX dt H' H. later EX.
      inversion H'; subst; inversion H; subst.
      rewrite !freeze_Array_eq.
      tbind;
        [apply (frz_eltsK IHF ltac:(eassumption) ltac:(eassumption) (acc' := []) (acc := []));
         constructor |].
      tnext xs' xs [A L]. cbn in L. tret.
      destruct (Forall2_frozen2_facts A) as (V & T' & T & W' & W & LL).
      split; [split; [now constructor | split] | split; assumption];
        (constructor; auto; [apply agg_array; auto; congruence | congruence]).
  Qed.

  (** ** [freeze] is monotone *)
  Theorem freeze_monoK w dt v' v :
    vat (RP K w) dt v' v ->
    mono_top (fun w => vat (RP K w) dt) w
      (freeze (E := MCFGEtop) (B := DrawB) dt v') (freeze (E := MCFGEtop) (B := DrawB) dt v).
  Proof.
    intros (R & H' & H). tweaken;
      [| apply (@freeze_mono_frozenK w v' v R w (ext_refl KL w) dt H' H)].
    now intros ? ? ? _ [? _].
  Qed.

End FreezeK.
