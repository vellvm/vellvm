(** * Facts about [freeze]

    The executable semantics resolves the choice [freeze] makes with the
    default value of the type ([draw_default], Handlers/Draw.v).  This file
    proves that the default is one of the values the model accepts
    ([draw_ok], Operations/Freeze.v), so the executable semantics is never
    stuck at that point.  It also names the two loops of [freeze], for
    the proofs that follow it through a value. *)

From Stdlib Require Import List String.

From CTree Require Import
  CTree.

From Vellvm Require Import
  Numeric
  Utils
  Syntax
  Params
  EOU
  VellvmIntegers
  DynamicValues
  LLVMEvents
  Operations.

Import ListNotations.

Section DrawDefault.
  Context {Pa : Params}.

  (* An [EOU] bind that succeeds. *)
  Local Ltac inv_bind H :=
    apply EOU_bind_ret_inv in H; destruct H as (? & ? & H).

  Lemma default_base_inv : forall t v,
      default_dvalue_of_dtyp (DTYPE_Base t) = raise_ret v ->
      exists b, v = DVALUE_Base b /\ default_dvalue_base_of_dtyp_base t = raise_ret b.
  Proof.
    intros t v H; cbn in H.
    destruct (default_dvalue_base_of_dtyp_base t); inv H; eauto.
  Qed.

  Lemma default_struct_inv : forall p fields v,
      default_dvalue_of_dtyp (DTYPE_Struct p fields) = raise_ret v ->
      exists vs, v = DVALUE_Struct p vs /\
            Forall2 (fun t v => default_dvalue_of_dtyp t = raise_ret v) fields vs.
  Proof.
    intros p fields v H; cbn in H.
    destruct (map_monad default_dvalue_of_dtyp fields) as [| | | vs] eqn:EQ; inv H.
    exists vs; split; auto.
    now apply map_monad_EOU_Forall2.
  Qed.

  Lemma default_array_inv : forall vec sz t v,
      default_dvalue_of_dtyp (DTYPE_Array vec sz t) = raise_ret v ->
      exists dv, v = DVALUE_Array vec (repeat dv (N.to_nat sz)) /\
            default_dvalue_of_dtyp t = raise_ret dv.
  Proof.
    intros vec sz t v H; cbn in H.
    destruct (default_dvalue_of_dtyp t) as [| | | dv] eqn:EQ; inv H.
    exists dv; split; auto.
    now rewrite repeat_acc_eq, N_to_nat_safe_eq.
  Qed.

  (** The default value is never poison. *)
  Lemma default_dvalue_not_poison : forall dt v,
      default_dvalue_of_dtyp dt = raise_ret v ->
      dvalue_is_poison v = false.
  Proof.
    intros [t | p fields | vec sz t] v H.
    - apply default_base_inv in H as (b & -> & H).
      destruct t as [| | | | [] | | | | | |]; cbn in H; inv H; reflexivity.
    - apply default_struct_inv in H as (vs & -> & _); reflexivity.
    - apply default_array_inv in H as (dv & -> & _); reflexivity.
  Qed.

  (** It is well defined: no poison anywhere in it. *)
  Lemma default_dvalue_well_defined : forall dt v,
      default_dvalue_of_dtyp dt = raise_ret v ->
      dvalue_well_defined v = true.
  Proof.
    induction dt as [t | p fields IH | vec sz t IH]; intros v H.
    - apply default_base_inv in H as (b & -> & H).
      destruct t as [| | | | [] | | | | | |]; cbn in H; inv H; reflexivity.
    - apply default_struct_inv in H as (vs & -> & H). cbn.
      induction H as [| t v ts vs Hd _ IHF]; cbn; auto.
      rewrite (IH t (or_introl eq_refl) v Hd); cbn.
      apply IHF; intros u Hu; apply IH; now right.
    - apply default_array_inv in H as (dv & -> & H). cbn.
      apply forallb_forall; intros x Hx.
      apply repeat_spec in Hx; subst; auto.
  Qed.

  (** It carries no provenance: its pointers are [null]. *)
  Lemma null_no_provenance : ptr_no_provenance null = true.
  Proof.
    unfold ptr_no_provenance.
    rewrite (int_to_ptr_ptr_to_int _ null_provenance).
    cbn. destruct (eq_dec_ptr null null); congruence.
  Qed.

  Lemma default_dvalue_no_provenance : forall dt v,
      default_dvalue_of_dtyp dt = raise_ret v ->
      dvalue_no_provenance v = true.
  Proof.
    induction dt as [t | p fields IH | vec sz t IH]; intros v H.
    - apply default_base_inv in H as (b & -> & H).
      destruct t as [| | | | [] | | | | | |]; cbn in H; inv H; cbn; auto.
      apply null_no_provenance.
    - apply default_struct_inv in H as (vs & -> & H). cbn.
      induction H as [| t v ts vs Hd _ IHF]; cbn; auto.
      rewrite (IH t (or_introl eq_refl) v Hd); cbn.
      apply IHF; intros u Hu; apply IH; now right.
    - apply default_array_inv in H as (dv & -> & H). cbn.
      apply forallb_forall; intros x Hx.
      apply repeat_spec in Hx; subst; auto.
  Qed.

  (** It is a value of the type, in canonical form. *)

  (* If every field of non-empty type had a poison default, there would be
     no field of non-empty type. *)
  Lemma default_fields_all_poison : forall fields vs,
      Forall2 (fun t v => default_dvalue_of_dtyp t = raise_ret v) fields vs ->
      fields_all_poison fields vs = true ->
      forallb dtyp_is_empty fields = true.
  Proof.
    induction 1 as [| t v ts vs Hd _ IHF]; cbn; auto.
    rewrite (default_dvalue_not_poison _ Hd), Bool.orb_false_r.
    intros [-> ?]%andb_prop; cbn; auto.
  Qed.

  Lemma default_dvalue_canonical : forall dt v,
      default_dvalue_of_dtyp dt = raise_ret v ->
      dvalue_is_canonical dt v = true.
  Proof.
    induction dt as [t | p fields IH | vec sz t IH]; intros v H.
    - apply default_base_inv in H as (b & -> & H).
      destruct t as [| | | | [] | | | | | |]; cbn in H; inv H; cbn; auto;
        now rewrite Pos.eqb_refl.
    - apply default_struct_inv in H as (vs & -> & H).
      cbn [dvalue_is_canonical].
      rewrite Bool.eqb_reflx; cbn [andb].
      apply andb_true_intro; split.
      + unfold agg_is_poison.
        destruct (fields_all_poison fields vs) eqn:EQ.
        * cbn [dtyp_is_empty]. now rewrite (default_fields_all_poison H EQ).
        * now rewrite Bool.andb_false_r.
      + induction H as [| t v ts vs Hd _ IHF]; auto.
        rewrite (IH t (or_introl eq_refl) v Hd); cbn [andb].
        apply IHF; intros u Hu; apply IH; now right.
    - pose proof (dvalue_default_NO_VOID _ H) as NV.
      apply default_array_inv in H as (dv & -> & H).
      cbn [dvalue_is_canonical].
      rewrite Bool.eqb_reflx; cbn [andb].
      cbn in NV. destruct (NO_VOID_dec t) as [_ | NNV]; [| contradiction]; cbn [andb].
      rewrite repeat_length, Nnat.N2Nat.id, N.eqb_refl; cbn [andb].
      apply andb_true_intro; split.
      + unfold agg_is_poison; cbn [dtyp_is_empty].
        destruct (N.eqb_spec sz 0) as [-> | NZ]; auto.
        destruct (N.to_nat sz) eqn:EQ; [lia |]. cbn.
        rewrite (default_dvalue_not_poison _ H). cbn.
        now rewrite Bool.andb_false_r.
      + apply forallb_forall; intros x Hx.
        apply repeat_spec in Hx; subst; auto.
  Qed.

  (** Hence [freeze] accepts it. *)
  Theorem default_dvalue_draw_ok : forall dt v,
      default_dvalue_of_dtyp dt = raise_ret v ->
      draw_ok dt v = true.
  Proof.
    intros dt v H. unfold draw_ok.
    now rewrite (default_dvalue_canonical _ H),
      (default_dvalue_well_defined _ H),
      (default_dvalue_no_provenance _ H).
  Qed.

End DrawDefault.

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
