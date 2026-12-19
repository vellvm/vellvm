(** * The aggregate operations and getelementptr are monotone

    As for the scalar operations (Theory/OperationMonotone.v): an
    operation on operands that refine those of the source refines the
    operation of the source.  For the three vector operations that test
    their types first, failure is decided by the types, as in
    Theory/OperationFailure.v. *)

From Stdlib Require Import List ZArith String Lia.

From ExtLib Require Import Structures.Monads Structures.Functor.

From ITree Require Import Basics.HeterogeneousRelations.

From Vellvm Require Import
  Utils
  Syntax
  Params
  EOU
  Integers
  VellvmIntegers
  DynamicValues
  Operations.

From Vellvm.Theory Require Import EOURel ValueRefinement OperationFailure OperationMonotone.

Import ListNotations.
Import MonadNotation.
Open Scope monad_scope.

Section Aggregates.
  Context {Pa : Params}.
  Variable RP : ptr -> ptr -> Prop.

  Abbreviation base_refine := (base_refine RP).
  Abbreviation dvalue_refine := (dvalue_refine RP).
  Abbreviation dvalue_refine_at := (dvalue_refine_at RP).

  (** ** The vector operations: failure is decided by the types *)

  Lemma extract_element_err vt it v i :
    dvalue_has_dtyp v vt -> dvalue_has_dtyp i it ->
    (is_err (extract_element vt it v i) <-> vector_index_supported vt it = false).
  Proof.
    intros Tv Ti. unfold extract_element. apply err_iff_unsupported. intros S.
    destruct vt as [| | [|] sz t]; try discriminate S.
    destruct it as [[] | |]; try discriminate S.
    apply has_dtyp_base_inv in Ti as (b & -> & Hb). unfold base_typed in Hb.
    destruct b; try discriminate Hb;
      inversion Tv; subst; cbn; repeat break_match_goal; intros [].
  Qed.

  Lemma insert_element_err vt it v e i :
    dvalue_has_dtyp v vt -> dvalue_has_dtyp i it ->
    (is_err (insert_element vt it v e i) <-> vector_index_supported vt it = false).
  Proof.
    intros Tv Ti. unfold insert_element. apply err_iff_unsupported. intros S.
    destruct vt as [| | [|] sz t]; try discriminate S.
    destruct it as [[] | |]; try discriminate S.
    apply has_dtyp_base_inv in Ti as (b & -> & Hb). unfold base_typed in Hb.
    destruct b; try discriminate Hb;
      inversion Tv; subst; cbn; repeat break_match_goal; intros [].
  Qed.

  Lemma shuffle_vector_err vt vt2 mt v1 v2 m :
    dvalue_has_dtyp v1 vt -> dvalue_has_dtyp v2 vt2 -> dvalue_has_dtyp m mt ->
    (is_err (shuffle_vector vt vt2 mt v1 v2 m) <-> shuffle_supported vt vt2 mt = false).
  Proof.
    intros T1 T2 Tm. unfold shuffle_vector. apply err_iff_unsupported. intros S.
    unfold shuffle_supported in S. apply andb_prop in S as [EQ S].
    apply dtyp_eqb_eq in EQ. subst vt2.
    destruct vt as [| | [|] sz t]; try discriminate S.
    destruct mt as [| | [|] n mt]; try discriminate S.
    apply vector_elts_typed in T1 as (l1 & ->), T2 as (l2 & ->).
    inversion Tm; subst; cbn; intros [].
  Qed.

  Lemma extract_element_no_ub vt it v i : no_ub (extract_element vt it v i).
  Proof. unfold extract_element. repeat break_match_goal; exact I. Qed.

  Lemma insert_element_no_ub vt it v e i : no_ub (insert_element vt it v e i).
  Proof. unfold insert_element. repeat break_match_goal; exact I. Qed.

  Lemma shuffle_vector_no_ub vt vt2 mt v1 v2 m : no_ub (shuffle_vector vt vt2 mt v1 v2 m).
  Proof. unfold shuffle_vector. repeat break_match_goal; exact I. Qed.

  (** ** The vector operations are monotone *)

  (* an index of a type [iN] is a number or poison; a number is refined
     by itself only *)
  Lemma refine_at_index w i' i :
    dvalue_refine_at (DTYPE_Base (DTYPE_I w)) i' i ->
    i = DVALUE_Base DVALUE_Poison \/ (exists x, i = DVALUE_Base (DVALUE_I w x) /\ i' = i).
  Proof.
    intros H. apply (refine_at_base_inv (RP := RP)) in H as (b' & b & -> & -> & R & T' & T).
    unfold base_typed in T. destruct b; try discriminate T; [| now left].
    right. cbn in T. apply Pos.eqb_eq in T. subst.
    rewrite (base_refine_rigid R eq_refl). eauto.
  Qed.

  Lemma extract_element_mono vt it v' v i' i :
    dvalue_refine_at vt v' v -> dvalue_refine_at it i' i ->
    eou_rel dvalue_refine (extract_element vt it v' i') (extract_element vt it v i).
  Proof.
    intros Hv Hi.
    destruct (vector_index_supported vt it) eqn:S;
      [| unfold extract_element; rewrite S; apply ER_err].
    assert (NE : ~ is_err (extract_element vt it v' i')).
    { destruct Hv as (_ & T & _), Hi as (_ & Ti & _).
      rewrite (extract_element_err T Ti), S. discriminate. }
    pose proof (extract_element_no_ub vt it v' i') as NU.
    destruct vt as [| | [|] sz t]; try discriminate S.
    destruct it as [[] | |]; try discriminate S.
    destruct Hv as (R & T' & T).
    inversion T as [| | | ? xs ? ? _ _ _ _]; subst.
    - (* the source is poison *)
      apply eou_rel_top; auto. constructor.
    - inversion R as [| | | a xs' xs0 FS]; subst.
      destruct (refine_at_index Hi) as [-> | (x & -> & ->)].
      + (* the index is poison in the source *)
        replace (extract_element _ _ (DVALUE_Array true xs) _)
          with (raise_ret (DVALUE_Base DVALUE_Poison) : EOU dvalue)
          by (destruct xs; reflexivity).
        apply eou_rel_top; auto. constructor.
      + (* the index is a number: the lanes are related, one by one *)
        unfold extract_element. cbn [vector_index_supported negb].
        destruct FS as [| y' y xs' xs Hy FS]; [repeat constructor |].
        cbn [vector_index]. rewrite !split_acc_eq.
        pose proof (Forall2_split (Integers.unsigned x) (Forall2_cons _ _ Hy FS)) as SP.
        destruct (split [] _ (y' :: xs')) as [[[? ?] ?] |], (split [] _ (y :: xs)) as [[[? ?] ?] |];
          try contradiction; [| repeat constructor].
        destruct SP as (_ & ? & _). now constructor.
  Qed.

  (* [insert_element] in terms of the lanes *)
  Lemma insert_element_elts sz t w v e i l :
    dvalue_has_dtyp v (DTYPE_Array true sz t) -> vector_elts sz v = Some l ->
    insert_element (DTYPE_Array true sz t) (DTYPE_Base (DTYPE_I w)) v e i =
      match vector_index i with
      | Some k =>
          match split_acc k l with
          | None => ret (DVALUE_Base DVALUE_Poison)
          | Some (pre, _, post) =>
              ret (canonicalize_agg (DTYPE_Array true sz t) (pre ++ [e] ++ post))
          end
      | None =>
          match i with
          | DVALUE_Base DVALUE_Poison => ret (DVALUE_Base DVALUE_Poison)
          | _ => raise_error "insertelement: non-integer index"
          end
      end.
  Proof. intros T E. inversion T; subst; cbn in E; inversion E; subst; reflexivity. Qed.

  Lemma insert_element_mono vt it v' v e' e i' i :
    dvalue_refine_at vt v' v -> dvalue_refine e' e -> dvalue_refine_at it i' i ->
    eou_rel dvalue_refine (insert_element vt it v' e' i') (insert_element vt it v e i).
  Proof.
    intros Hv He Hi.
    destruct (vector_index_supported vt it) eqn:S;
      [| unfold insert_element; rewrite S; apply ER_err].
    assert (NE : ~ is_err (insert_element vt it v' e' i')).
    { destruct Hv as (_ & T & _), Hi as (_ & Ti & _).
      rewrite (insert_element_err _ T Ti), S. discriminate. }
    pose proof (insert_element_no_ub vt it v' e' i') as NU.
    destruct vt as [| | [|] sz t]; try discriminate S.
    destruct it as [[] | |]; try discriminate S.
    pose proof Hv as (R & T' & T).
    apply (refine_at_elts (RP := RP)) in Hv as (l' & l & E' & E & F).
    rewrite (insert_element_elts sz0 e i T E).
    rewrite (insert_element_elts sz0 e' i' T' E') in *.
    destruct (refine_at_index Hi) as [-> | (x & -> & ->)].
    - (* the index is poison in the source *)
      apply eou_rel_top; auto. constructor.
    - cbn [vector_index]. rewrite !split_acc_eq.
      pose proof (Forall2_split (Integers.unsigned x) F) as SP.
      destruct (split [] _ l') as [[[? ?] ?] |], (split [] _ l) as [[[? ?] ?] |];
        try contradiction; [| repeat constructor].
      destruct SP as (? & _ & ?). constructor. apply canonicalize_array_mono.
      apply Forall2_app; [assumption | constructor; assumption].
  Qed.

  Lemma shuffle_vector_mono vt vt2 mt v1' v1 v2' v2 m' m :
    dvalue_refine_at vt v1' v1 -> dvalue_refine_at vt2 v2' v2 ->
    dvalue_refine_at mt m' m ->
    eou_rel dvalue_refine
      (shuffle_vector vt vt2 mt v1' v2' m') (shuffle_vector vt vt2 mt v1 v2 m).
  Proof.
    intros H1 H2 Hm.
    destruct (shuffle_supported vt vt2 mt) eqn:S;
      [| unfold shuffle_vector; rewrite S; apply ER_err].
    assert (NE : ~ is_err (shuffle_vector vt vt2 mt v1' v2' m')).
    { destruct H1 as (_ & T1 & _), H2 as (_ & T2 & _), Hm as (_ & Tm & _).
      rewrite (shuffle_vector_err T1 T2 Tm), S. discriminate. }
    pose proof (shuffle_vector_no_ub vt vt2 mt v1' v2' m') as NU.
    unfold shuffle_vector in *. rewrite S in *. cbn [negb] in *.
    unfold shuffle_supported in S. apply andb_prop in S as [EQ S].
    apply dtyp_eqb_eq in EQ. subst vt2.
    destruct vt as [| | [|] sz t]; try discriminate S.
    destruct mt as [| | [|] n mt]; try discriminate S.
    apply (refine_at_elts (RP := RP)) in H1 as (l1' & l1 & E1' & E1 & F1).
    apply (refine_at_elts (RP := RP)) in H2 as (l2' & l2 & E2' & E2 & F2).
    rewrite E1, E2, E1', E2' in *.
    destruct Hm as (Rm & Tm' & Tm).
    inversion Tm as [| | | ? idxs ? ? _ _ _ _]; subst.
    - (* the mask is poison in the source *)
      apply eou_rel_top; auto. constructor.
    - inversion Rm as [| | | a idxs' idxs0 FM]; subst.
      rewrite (Forall2_length FM). constructor. apply canonicalize_array_mono.
      clear - FM F1 F2. induction FM as [| ix' ix idxs' idxs Hix _ IH]; cbn; constructor; auto.
      destruct (vector_index ix) as [k |] eqn:K; [| constructor].
      assert (ix' = ix) as ->.
      { destruct ix as [[] | |]; try discriminate K. now apply (dvalue_refine_rigid Hix). }
      rewrite K.
      pose proof (Forall2_nth_error (Forall2_app F1 F2) (Z.to_nat k)) as N.
      destruct (nth_error (l1' ++ l2') _), (nth_error (l1 ++ l2) _); try contradiction;
        [assumption | constructor].
  Qed.
End Aggregates.
