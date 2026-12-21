(** * Infinite to finite: [freeze]

    [freeze] replaces poison by a value that it draws, a branch of the
    tree ([DrawB]).  For a value that the target draws, the source draws
    a related one; it is acceptable ([draw_ok]) when the target's is. *)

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
  Theory.I2F.I2FValues
  Theory.I2F.I2FCanonical
  Theory.I2F.I2FExp.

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


  (* a pointer of the finite model without provenance is one in the
     infinite model *)
  Lemma I2F_ptr_no_provenance p p' :
    I2F_Addr p' p ->
    @ptr_no_provenance PFin p' = true -> @ptr_no_provenance PInf p = true.
  Proof.
    destruct p as [z pr], p' as [i pr']. intros [HI ->].
    unfold ptr_no_provenance. cbn.
    destruct (IPtrFinite.from_Z_bits _) as [| | | a]; try discriminate.
    match goal with |- context [if ?c then _ else _] => destruct c as [EQ |] end;
      [| discriminate].
    intros _. inversion EQ; subst.
    match goal with |- context [if ?c then _ else _] => destruct c as [| NE] end;
      [reflexivity | exfalso; apply NE; reflexivity].
  Qed.

  (* and the other way: the two models agree on it *)
  Lemma I2F_ptr_no_provenance_eq p p' :
    I2F_Addr p' p ->
    @ptr_no_provenance PInf p = @ptr_no_provenance PFin p'.
  Proof.
    intros H. destruct (@ptr_no_provenance PFin p') eqn:E.
    - exact (I2F_ptr_no_provenance _ _ H E).
    - destruct (@ptr_no_provenance PInf p) eqn:E2; [| reflexivity].
      rewrite <- E. symmetry.
      destruct p as [z pr], p' as [i pr']. destruct H as [HI ->].
      unfold ptr_no_provenance in E2 |- *. cbn in E2.
      match type of E2 with context [if ?c then _ else _] => destruct c as [EQ |] end;
        [| discriminate].
      inversion EQ; subst.
      pose proof (int_to_ptr_ptr_to_int ((i, nil_prov) : @ptr _ (@PTR PFin))) as R.
      cbn in R |- *. rewrite (R _ eq_refl).
      match goal with |- context [if ?c then _ else _] => destruct c as [| NE] end;
        [reflexivity | exfalso; apply NE; reflexivity].
  Qed.

  Lemma I2F_dvalue_no_provenance : forall v2 v1,
      I2F_dvalue v2 v1 ->
      @dvalue_no_provenance PFin v2 = true -> @dvalue_no_provenance PInf v1 = true.
  Proof.
    apply (@I2F_dvalue_ind dl
             (fun v2 v1 => @dvalue_no_provenance PFin v2 = true
                        -> @dvalue_no_provenance PInf v1 = true));
      [intros b b' Hb | intros p s1 s2 _ IH | intros v s1 s2 _ IH]; cbn.
    - destruct Hb as [p p' HA | | | | | | | sz bv bv' HBV]; cbn; auto.
      + now apply I2F_ptr_no_provenance.
      + destruct HBV as [i | p p' n HA | bits bits' F]; cbn; auto.
        * now apply I2F_ptr_no_provenance.
        * induction F as [| x y xs ys Hxy _ IHb]; cbn; auto.
          rewrite !andb_true_iff. intros [A B]. split; [| auto].
          destruct Hxy as [q q' idx HQ | |]; cbn in *; auto.
          eapply I2F_ptr_no_provenance; eauto.
    - induction IH as [| x y xs ys Hxy _ IHl]; cbn; auto.
      rewrite !andb_true_iff. intros [A B]. auto.
    - induction IH as [| x y xs ys Hxy _ IHl]; cbn; auto.
      rewrite !andb_true_iff. intros [A B]. auto.
  Qed.

  Lemma I2F_draw_ok dt v1 v2 :
    I2F_dvalue v2 v1 ->
    @draw_ok PFin dt v2 = true -> @draw_ok PInf dt v1 = true.
  Proof.
    intros HV. unfold draw_ok.
    rewrite (I2F_dvalue_is_canonical HV dt), (@I2F_dvalue_well_defined dl _ _ HV).
    rewrite !andb_true_iff. intros [[A B] C]. repeat split; auto.
    eapply I2F_dvalue_no_provenance; eauto.
  Qed.

  (** ** The default value

      It is a value or an error, in every model: [draw_value] tests it
      and both sides take the same branch. *)
  Definition EOU_plain {X} (c : EOU X) : Prop :=
    match c with raise_ub _ | raise_oom _ => False | _ => True end.

  Lemma default_dvalue_plain (Pa : Params) dt :
    EOU_plain (@default_dvalue_of_dtyp Pa dt).
  Proof.
    induction dt; cbn.
    - destruct t; cbn; auto. destruct fp; cbn; auto.
    - assert (HM : EOU_plain (map_monad default_dvalue_of_dtyp fields)).
      { induction fields as [| a l IHl]; cbn; [exact I |].
        pose proof (H a (or_introl eq_refl)) as HA.
        destruct (default_dvalue_of_dtyp a); cbn in *; auto.
        specialize (IHl (fun u HU => H u (or_intror HU))).
        destruct (map_monad _ l); cbn in *; auto. }
      destruct (map_monad _ fields); cbn in *; auto.
    - destruct (default_dvalue_of_dtyp dt); cbn in *; auto.
  Qed.

  (** ** The draw *)
  Abbreviation F2I_topV := (F2I_top (dl := dl) (@F2I_dvalue dl)).

  Lemma F2I_draw_value dt :
    F2I_topV
      (draw_value (Pa := PFin) (E := @MCFGEtop PFin) (B := @DrawB PFin) dt)
      (draw_value (Pa := PInf) (E := @MCFGEtop PInf) (B := @DrawB PInf) dt).
  Proof.
    unfold draw_value.
    pose proof (@I2F_default_dvalue_of_dtyp dl dt) as HD.
    pose proof (default_dvalue_plain PInf dt) as P1.
    pose proof (default_dvalue_plain PFin dt) as P2.
    destruct (@default_dvalue_of_dtyp PInf dt), (@default_dvalue_of_dtyp PFin dt);
      try contradiction; try (inversion HD; fail).
    - apply F2I_top_raise.
    - unfold F2I_top, raise, trigger_cast'. apply wsim_ub_vis. exact I.
    - unfold F2I_top.
      eapply wsim_Seq_l with (t := Active (Br _ _));
        [constructor; symmetry; apply bind_branch |].
      eapply wsim_Seq_r with (s := Active (Br _ _));
        [constructor; symmetry; apply bind_branch |].
      apply wsim_br_l. intros v.
      destruct (draw_ok dt v) eqn:OK.
      + destruct (F2I_dvalue_total v) as [w HW].
        eapply wsim_br_r with (x := w).
        rewrite (I2F_draw_ok dt HW OK). apply wsim_ret. exact HW.
      + apply wsim_stuck_Seq. reflexivity.
  Qed.

  (** ** Unfolding [freeze]

      [freeze] is one [fix] over the value with two inner loops.  The
      loops are named here, and the unfolding equations hold by
      conversion. *)
  Section Unfold.
    Variable Pa : Params.
    Variables E B : Type -> Type.
    Variables (HD : DrawB -< B) (HF : FailureE -< E) (HO : OOME -< E) (HU : UBE -< E).

    Abbreviation FRZ := (@freeze Pa E B HD HF HO HU).
    Abbreviation FRZB := (@freeze_base Pa E B HD HF HO HU).
    Abbreviation MISMATCH := "freeze_fields: mismatched field types and values"%string.

    Definition freeze_fields :
      list dvalue -> list dtyp -> list dvalue -> ctree E B (list dvalue) :=
      fix loop (dvs : list dvalue) (dts : list dtyp) (acc : list dvalue) :=
        match dts, dvs with
        | [], [] => ret (rev_append acc [])
        | t :: ts, v :: vs => CTree.bind (FRZ t v) (fun v => loop vs ts (v :: acc))
        | _, _ => raise (E := E) (B := B) FK_unclassified MISMATCH
        end.

    Definition freeze_elts (t : dtyp) :
      list dvalue -> list dvalue -> ctree E B (list dvalue) :=
      fix loop (dvs : list dvalue) (acc : list dvalue) :=
        match dvs with
        | [] => ret (rev_append acc [])
        | v :: vs => CTree.bind (FRZ t v) (fun v => loop vs (v :: acc))
        end.

    Lemma freeze_Base_eq (dt : dtyp) (v : @dvalue_base Pa) :
      FRZ dt (DVALUE_Base v) = FRZB dt v.
    Proof. exact (@eq_refl _ (FRZB dt v)). Qed.

    Lemma freeze_Struct_eq (b : bool) (fields : list (@dvalue Pa)) (dt : dtyp) :
      FRZ dt (DVALUE_Struct b fields) =
        match dt with
        | DTYPE_Struct p dts =>
            CTree.bind (freeze_fields fields dts []) (fun val => ret (DVALUE_Struct p val))
        | _ => raise (E := E) (B := B) FK_unclassified "freeze: type mismatch non-struct type"%string
        end.
    Proof. destruct dt; reflexivity. Qed.

    Lemma freeze_Array_eq (b : bool) (elts : list (@dvalue Pa)) (dt : dtyp) :
      FRZ dt (DVALUE_Array b elts) =
        match dt with
        | DTYPE_Array v sz t =>
            CTree.bind (freeze_elts t elts []) (fun val => ret (DVALUE_Array v val))
        | _ => raise (E := E) (B := B) FK_unclassified "freeze: type mismatch non-array type"%string
        end.
    Proof. destruct dt; reflexivity. Qed.

  End Unfold.

  (** ** [freeze] *)
  #[local] Arguments freeze_mixed_bits : simpl never.
  #[local] Arguments draw_value : simpl never.

  Abbreviation FRZF := (freeze (Pa := PFin) (E := @MCFGEtop PFin) (B := @DrawB PFin)).
  Abbreviation FRZI := (freeze (Pa := PInf) (E := @MCFGEtop PInf) (B := @DrawB PInf)).

  Ltac tbind := eapply F2I_top_bind.
  Ltac tret := apply F2I_top_ret.
  Ltac tmap :=
    unfold CTree.map;
    eapply F2I_top_bind with (SS := fun x y => I2F_dvalue_base x y);
    [tret; repeat constructor; auto | intros ? ? HH; tret; constructor; exact HH].

  (* related draws at a byte type supply related replacement bits *)
  Lemma I2F_draw_fill (r1 : @dvalue PInf) (r2 : @dvalue PFin) :
    @F2I_dvalue dl r2 r1 ->
    Forall2 I2F_memory_bit
      (match r2 with DVALUE_Base (DVALUE_B _ bv) => dvalue_bv_to_memory_bits bv | _ => [] end)
      (match r1 with DVALUE_Base (DVALUE_B _ bv) => dvalue_bv_to_memory_bits bv | _ => [] end).
  Proof.
    intros HR; inversion HR as [b1 b2 HB | |]; subst; try constructor.
    inversion HB as [| | | | | | | sz bv bv' Hbv]; subst; try constructor.
    destruct Hbv as [i | p p' n Ha | bits bits' Hb]; cbn [dvalue_bv_to_memory_bits];
      [| | exact Hb]; unfold memory_bits_from;
      (apply Forall2_rev_append; [| constructor]);
      (apply Forall2_rev_loop_acc; [| constructor]); intros; constructor; exact Ha.
  Qed.

  Lemma I2F_freeze_mixed_bits sz fill fill' bits bits' :
    Forall2 I2F_memory_bit fill' fill ->
    Forall2 I2F_memory_bit bits' bits ->
    I2F_dvalue_bv (@freeze_mixed_bits PFin sz fill' bits') (@freeze_mixed_bits PInf sz fill bits).
  Proof.
    intros HF F; unfold freeze_mixed_bits.
    pose proof (I2F_freeze_bits F HF) as F'.
    rewrite (I2F_forallb_int_bits F'), (I2F_int_bits_to_Z F').
    destruct (forallb is_int_bit (freeze_bits fill' bits')); [constructor |].
    rewrite (I2F_is_pointer_chunk sz F').
    destruct F' as [| b b' bs bs' Hb F']; [now constructor |].
    destruct Hb as [q q' idx HQ | |];
      [destruct (is_pointer_chunk sz _) |..]; constructor; auto; constructor; auto; constructor; auto.
  Qed.

  Lemma F2I_freeze_base dt (a : @dvalue_base PInf) (b : @dvalue_base PFin) :
    I2F_dvalue_base b a ->
    F2I_topV
      (freeze_base (Pa := PFin) (E := @MCFGEtop PFin) (B := @DrawB PFin) dt b)
      (freeze_base (Pa := PInf) (E := @MCFGEtop PInf) (B := @DrawB PInf) dt a).
  Proof.
    intros HB. destruct HB as [| | | | | | | sz bv bv' HBV]; cbn;
      try tmap; try apply F2I_draw_value.
    destruct HBV as [i | p p' n HA | bits bits' F]; try tmap.
    rewrite (@I2F_existsb_poison_bits dl _ _ F).
    destruct (existsb is_poison_bit bits'); [| tmap].
    tbind; [apply (F2I_draw_value (DTYPE_B sz)) |].
    intros x y HXY. tret. do 2 constructor.
    apply I2F_freeze_mixed_bits; [apply I2F_draw_fill; exact HXY | exact F].
  Qed.

  Lemma F2I_freeze_fields s1 s2 :
    Forall2 (fun (b : @dvalue PFin) (a : @dvalue PInf) =>
               forall dt, F2I_topV (FRZF dt b) (FRZI dt a)) s2 s1 ->
    forall dts acc1 acc2,
      Forall2 (@F2I_dvalue dl) acc2 acc1 ->
      F2I_top (dl := dl) (Forall2 (@F2I_dvalue dl))
        (freeze_fields _ _ _ _ s2 dts acc2) (freeze_fields _ _ _ _ s1 dts acc1).
  Proof.
    intros HF. induction HF as [| v2 v1 vs2 vs1 Hv HF IH];
      intros [| t ts] acc1 acc2 HACC; cbn.
    - tret. now apply Forall2_rev_append.
    - apply F2I_top_raise.
    - apply F2I_top_raise.
    - tbind; [apply Hv |]. intros r2 r1 HR. apply IH. now constructor.
  Qed.

  Lemma F2I_freeze_elts t s1 s2 :
    Forall2 (fun (b : @dvalue PFin) (a : @dvalue PInf) =>
               forall dt, F2I_topV (FRZF dt b) (FRZI dt a)) s2 s1 ->
    forall acc1 acc2,
      Forall2 (@F2I_dvalue dl) acc2 acc1 ->
      F2I_top (dl := dl) (Forall2 (@F2I_dvalue dl))
        (freeze_elts _ _ _ _ t s2 acc2) (freeze_elts _ _ _ _ t s1 acc1).
  Proof.
    intros HF. induction HF as [| v2 v1 vs2 vs1 Hv HF IH]; intros acc1 acc2 HACC; cbn.
    - tret. now apply Forall2_rev_append.
    - tbind; [apply Hv |]. intros r2 r1 HR. apply IH. now constructor.
  Qed.

  Theorem F2I_freeze_all : F2I_freeze dl.
  Proof.
    unfold F2I_freeze. intros dt v w HV. revert dt.
    revert v w HV.
    apply (@I2F_dvalue_ind dl (fun v w => forall dt, F2I_topV (FRZF dt v) (FRZI dt w))).
    - intros a b HB dt. rewrite 2 freeze_Base_eq. now apply F2I_freeze_base.
    - intros p s1 s2 _ IH dt. rewrite 2 freeze_Struct_eq.
      destruct dt; try apply F2I_top_raise.
      tbind; [apply F2I_freeze_fields; [exact IH | constructor] |].
      intros x y HXY. tret. constructor. now apply F2I_Forall2.
    - intros v s1 s2 _ IH dt. rewrite 2 freeze_Array_eq.
      destruct dt; try apply F2I_top_raise.
      tbind; [apply F2I_freeze_elts; [exact IH | constructor] |].
      intros x y HXY. tret. constructor. now apply F2I_Forall2.
  Qed.

End I2F.
