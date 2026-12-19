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
    unfold vector_index_supported in S. apply andb_prop in S as [VO S].
    destruct vt as [| | [|] sz t]; try discriminate VO.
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
    unfold vector_index_supported in S. apply andb_prop in S as [VO S].
    destruct vt as [| | [|] sz t]; try discriminate VO.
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
    apply andb_prop in EQ as [EQ VO].
    apply dtyp_eqb_eq in EQ. subst vt2.
    destruct vt as [| | [|] sz t]; try discriminate VO.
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
    unfold extract_element in *. rewrite S in *. cbn [negb] in *.
    unfold vector_index_supported in S. apply andb_prop in S as [VO S].
    destruct vt as [| | [|] sz t]; try discriminate VO.
    destruct it as [[] | |]; try discriminate S.
    destruct Hv as (R & T' & T).
    inversion T as [| | | ? xs ? ? _ _ _ _]; subst.
    - (* the source is poison *)
      apply eou_rel_top; auto. constructor.
    - inversion R as [| | | a xs' xs0 FS]; subst.
      destruct (refine_at_index Hi) as [-> | (x & -> & ->)].
      + (* the index is poison in the source *)
        destruct xs; cbn [vector_index]; apply eou_rel_top; auto; constructor.
      + (* the index is a number: the lanes are related, one by one *)
        destruct FS as [| y' y xs' xs Hy FS]; [repeat constructor |].
        cbn [vector_index]. rewrite !split_acc_eq.
        pose proof (Forall2_split (Integers.unsigned x) (Forall2_cons _ _ Hy FS)) as SP.
        destruct (split [] _ (y' :: xs')) as [[[? ?] ?] |], (split [] _ (y :: xs)) as [[[? ?] ?] |];
          try contradiction; [| repeat constructor].
        destruct SP as (_ & ? & _). now constructor.
  Qed.

  (* [insert_element] in terms of the lanes *)
  Lemma insert_element_elts sz t w v e i l :
    vector_dtyp_ok (DTYPE_Array true sz t) = true ->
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
  Proof.
    intros VO T E. unfold insert_element, vector_index_supported. rewrite VO. cbn [andb negb].
    inversion T; subst; cbn in E; inversion E; subst; reflexivity.
  Qed.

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
    unfold vector_index_supported in S. apply andb_prop in S as [VO S].
    destruct vt as [| | [|] sz t]; try discriminate VO.
    destruct it as [[] | |]; try discriminate S.
    pose proof Hv as (R & T' & T).
    apply (refine_at_elts (RP := RP)) in Hv as (l' & l & E' & E & F).
    rewrite (insert_element_elts sz0 e i VO T E).
    rewrite (insert_element_elts sz0 e' i' VO T' E') in *.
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
    apply andb_prop in EQ as [EQ VO].
    apply dtyp_eqb_eq in EQ. subst vt2.
    destruct vt as [| | [|] sz t]; try discriminate VO.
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

  (** ** extractvalue and insertvalue

      Both walk the type along the indices.  Where the aggregate is
      poison the walk goes on with [poison_of_dtyp] of the field, which
      need not be a value of the field's type (the empty value of a type
      with a [void] in it is not).  So the induction is over values that
      fit the type: they have it, or are its [poison_of_dtyp]. *)

  Lemma empty_dvalue_refine dt :
    dvalue_refine (empty_dvalue_of_dtyp dt) (empty_dvalue_of_dtyp dt).
  Proof.
    induction dt as [t | p fields IH | vf sz t IH]; cbn.
    - constructor.
    - apply dvalue_refine_Struct. induction fields as [| f fields IHf]; cbn; constructor.
      + apply IH. now left.
      + apply IHf. intros; apply IH. now right.
    - apply dvalue_refine_Array. induction (N.to_nat sz); cbn; constructor; auto.
  Qed.

  Lemma poison_of_dtyp_refine dt : dvalue_refine (poison_of_dtyp dt) (poison_of_dtyp dt).
  Proof.
    unfold poison_of_dtyp. destruct (dtyp_is_empty dt); [apply empty_dvalue_refine | constructor].
  Qed.

  Definition fits (dt : dtyp) (v : dvalue) : Prop :=
    dvalue_has_dtyp v dt \/ v = poison_of_dtyp dt.

  Lemma fits_refine_poison dt v : fits dt v -> dvalue_refine v (poison_of_dtyp dt).
  Proof.
    intros [T | ->]; [| apply poison_of_dtyp_refine].
    unfold poison_of_dtyp. destruct (dtyp_is_empty dt) eqn:E; [| constructor].
    rewrite (empty_dtyp_unique T E). apply empty_dvalue_refine.
  Qed.

  Lemma fits_struct p ts v :
    fits (DTYPE_Struct p ts) v ->
    v = DVALUE_Base DVALUE_Poison
    \/ exists fs, v = DVALUE_Struct p fs /\ Forall2 (fun f t => fits t f) fs ts.
  Proof.
    intros [T | ->].
    - inversion T as [| | p0 fs dts _ F |]; subst; [now left | right].
      exists fs. split; [reflexivity |]. clear - F. induction F; constructor; auto. now left.
    - unfold poison_of_dtyp. destruct (dtyp_is_empty _) eqn:E; [right | now left].
      cbn. eexists. split; [reflexivity |]. cbn in E.
      induction ts as [| t ts IH]; cbn; constructor; cbn in E; apply andb_prop in E as [E1 E2].
      + right. unfold poison_of_dtyp. now rewrite E1.
      + now apply IH.
  Qed.

  Lemma fits_array sz t v :
    fits (DTYPE_Array false sz t) v ->
    v = DVALUE_Base DVALUE_Poison
    \/ exists xs, v = DVALUE_Array false xs /\ length xs = N.to_nat sz /\ Forall (fits t) xs.
  Proof.
    intros [T | ->].
    - inversion T as [| | | vf xs sz0 dt0 _ _ F L]; subst; [now left | right].
      exists xs. repeat split; auto. eapply Forall_impl; [| exact F]. intros; now left.
    - unfold poison_of_dtyp. destruct (dtyp_is_empty _) eqn:E; [right | now left].
      cbn. eexists. split; [reflexivity |]. split; [apply repeat_length |].
      apply Forall_forall. intros x Hx. pose proof (repeat_spec _ _ _ Hx); subst x.
      right. unfold poison_of_dtyp.
      destruct sz; [destruct Hx |]; cbn in E; now rewrite E.
  Qed.

  (* what [split] finds *)
  Lemma split_h_spec {A} (l : list A) : forall pre i,
      (0 <= i)%Z ->
      match split_h pre i l with
      | Some (p, x, q) =>
          (pre ++ l = p ++ x :: q)%list /\ Z.of_nat (length p) = (Z.of_nat (length pre) + i)%Z
      | None => (Z.of_nat (length l) <= i)%Z
      end.
  Proof.
    induction l as [| h tl IH]; intros pre i Hi; cbn [split_h].
    - cbn. lia.
    - destruct (i =? 0)%Z eqn:Z0.
      + apply Z.eqb_eq in Z0. subst. split; [reflexivity | lia].
      + apply Z.eqb_neq in Z0. specialize (IH (pre ++ [h])%list (i - 1)%Z ltac:(lia)).
        destruct (split_h (pre ++ [h]) (i - 1) tl) as [[[p x] q] |].
        * destruct IH as [E L]. rewrite <- app_assoc in E. rewrite length_app in L. cbn in L.
          split; [exact E | lia].
        * cbn [length]. lia.
  Qed.

  Lemma split_spec {A} i (l : list A) :
    match split [] i l with
    | Some (p, x, q) => (l = p ++ x :: q)%list /\ Z.of_nat (length p) = i
    | None => (i < 0 \/ Z.of_nat (length l) <= i)%Z
    end.
  Proof.
    unfold split. destruct (i <? 0)%Z eqn:N; [left; now apply Z.ltb_lt |].
    apply Z.ltb_ge in N. pose proof (split_h_spec l [] N) as H.
    destruct (split_h [] i l) as [[[p x] q] |]; [exact H | now right].
  Qed.

  Lemma split_indices_spec i sz a b :
    split_indices i sz = Some (a, b) ->
    (0 <= i < Z.of_N sz)%Z /\ a = Z.to_N i /\ b = Z.to_N (Z.of_N sz - (i + 1)).
  Proof.
    unfold split_indices. destruct (i <? 0)%Z eqn:N; [discriminate |].
    destruct (i <? Z.of_N sz)%Z eqn:L; [| discriminate].
    intros E; inversion E; subst. apply Z.ltb_ge in N. apply Z.ltb_lt in L. auto.
  Qed.

  (* values that fit one type, the first refining the second *)
  Definition agree (dt : dtyp) (v' v : dvalue) : Prop :=
    dvalue_refine v' v /\ fits dt v' /\ fits dt v.

  Lemma agree_poison dt : agree dt (poison_of_dtyp dt) (poison_of_dtyp dt).
  Proof. repeat split; [apply poison_of_dtyp_refine | now right..]. Qed.

  Lemma agree_fits_poison dt v' : fits dt v' -> agree dt v' (poison_of_dtyp dt).
  Proof. intros H. repeat split; [now apply fits_refine_poison | exact H | now right]. Qed.

  Lemma refine_at_agree dt v' v : dvalue_refine_at dt v' v -> agree dt v' v.
  Proof. intros (R & T' & T). repeat split; [exact R | now left..]. Qed.

  Lemma extract_value_agree idxs : forall dt v' v,
      agree dt v' v ->
      eou_rel dvalue_refine (extract_value dt v' idxs) (extract_value dt v idxs).
  Proof.
    induction idxs as [| i tl IH]; intros dt v' v (R & F' & F); cbn -[poison_of_dtyp].
    - now constructor.
    - destruct dt as [t | p ts | [|] sz t]; try apply ER_err.
      + (* a struct type *)
        destruct (split [] i ts) as [[[pre_t sub_t] post_t] |] eqn:ST;
          cbn -[poison_of_dtyp]; [| apply ER_ub].
        apply fits_struct in F as [-> | (fs & -> & Ff)].
        * (* the source is poison *)
          apply fits_struct in F' as [-> | (fs' & -> & Ff')]; [apply IH, agree_poison |].
          pose proof (Forall2_split i Ff') as SP. rewrite ST in SP.
          destruct (split [] i fs') as [[[pre' sub'] post'] |]; [| contradiction].
          destruct SP as (_ & Hs & _). cbn -[poison_of_dtyp]. now apply IH, agree_fits_poison.
        * (* the source is a struct, and so is the target *)
          inversion R as [| | q s' s FS |]; subst.
          apply fits_struct in F' as [E | (fs' & E & Ff')]; [discriminate E |].
          inversion E; subst fs'.
          pose proof (Forall2_split i FS) as SP.
          pose proof (Forall2_split i Ff) as SPs. pose proof (Forall2_split i Ff') as SPt.
          rewrite ST in SPs, SPt.
          destruct (split [] i fs) as [[[pre sub] post] |]; [| contradiction].
          destruct (split [] i s') as [[[pre' sub'] post'] |]; [| contradiction].
          cbn -[poison_of_dtyp]. apply IH. repeat split; tauto.
      + (* an array type *)
        apply fits_array in F as [-> | (xs & -> & Lx & Fx)].
        * (* the source is poison *)
          destruct (split_indices i sz) as [[a b] |] eqn:SI; cbn -[poison_of_dtyp]; [| apply ER_ub].
          apply fits_array in F' as [-> | (xs' & -> & Lx' & Fx')].
          -- apply IH, agree_poison.
          -- apply split_indices_spec in SI as (Hi & _ & _).
             pose proof (split_spec i xs') as SP.
             destruct (split [] i xs') as [[[pre' sub'] post'] |]; [| lia].
             destruct SP as [E _]. cbn -[poison_of_dtyp]. apply IH, agree_fits_poison.
             subst xs'. apply Forall_app in Fx' as [_ Fx']. now inversion Fx'.
        * (* the source is an array, and so is the target *)
          inversion R as [| | | q s' s FS]; subst.
          apply fits_array in F' as [E | (xs' & E & Lx' & Fx')]; [discriminate E |].
          inversion E; subst xs'.
          pose proof (Forall2_split i FS) as SP.
          pose proof (split_spec i xs) as SPs. pose proof (split_spec i s') as SPt.
          destruct (split [] i s') as [[[pre' sub'] post'] |], (split [] i xs) as [[[pre sub] post] |];
            try contradiction; cbn -[poison_of_dtyp]; [| apply ER_ub].
          destruct SPs as [Es _], SPt as [Et _]. subst.
          apply Forall_app in Fx as [_ Fx], Fx' as [_ Fx']. inversion Fx; inversion Fx'; subst.
          apply IH. repeat split; tauto.
  Qed.

  Lemma extract_value_mono dt v' v idxs :
    dvalue_refine_at dt v' v ->
    eou_rel dvalue_refine (extract_value dt v' idxs) (extract_value dt v idxs).
  Proof. intros H. now apply extract_value_agree, refine_at_agree. Qed.

  Lemma fields_all_poison_mono l' l :
    Forall2 dvalue_refine l' l ->
    forall ts, fields_all_poison ts l' = true -> fields_all_poison ts l = true.
  Proof.
    induction 1 as [| v' v l' l Hv _ IH]; intros [| t ts]; cbn; auto.
    intros H. apply andb_prop in H as [H1 H2]. rewrite (IH _ H2), Bool.andb_true_r.
    apply Bool.orb_true_iff in H1 as [-> | H1]; [reflexivity |].
    rewrite (dvalue_refine_is_poison Hv H1). apply Bool.orb_true_r.
  Qed.

  Lemma canonicalize_struct_mono p ts l' l :
    Forall2 dvalue_refine l' l ->
    dvalue_refine (canonicalize_agg (DTYPE_Struct p ts) l') (canonicalize_agg (DTYPE_Struct p ts) l).
  Proof.
    intros F. unfold canonicalize_agg, agg_is_poison.
    destruct (negb (dtyp_is_empty _)); cbn [andb]; [| now apply dvalue_refine_Struct].
    destruct (fields_all_poison ts l) eqn:P; [constructor |].
    destruct (fields_all_poison ts l') eqn:P'.
    - rewrite (fields_all_poison_mono F _ P') in P. discriminate.
    - now apply dvalue_refine_Struct.
  Qed.

  Lemma fits_fields_poison fs ts :
    Forall2 (fun f t => fits t f) fs ts ->
    Forall2 dvalue_refine fs (List.map poison_of_dtyp ts).
  Proof. induction 1; cbn; constructor; auto using fits_refine_poison. Qed.

  Lemma poison_fields_refine ts :
    Forall2 dvalue_refine (List.map poison_of_dtyp ts) (List.map poison_of_dtyp ts).
  Proof. induction ts; cbn; constructor; auto using poison_of_dtyp_refine. Qed.

  Lemma repeatN_succ {X} n (x : X) : repeatN (N.succ n) x = x :: repeatN n x.
  Proof. unfold repeatN. rewrite N.recursion_succ; auto. repeat intro; subst; auto. Qed.

  Lemma fits_elts_poison t : forall n l,
      Forall (fits t) l -> length l = N.to_nat n ->
      Forall2 dvalue_refine l (repeatN n (poison_of_dtyp t)).
  Proof.
    induction n using N.peano_ind; intros l F L.
    - destruct l; [constructor | discriminate L].
    - rewrite repeatN_succ. destruct l as [| x l]; [cbn in L; lia |].
      inversion F; subst. constructor; [now apply fits_refine_poison |].
      apply IHn; [assumption | cbn in L; lia].
  Qed.

  Lemma insert_value_agree idxs : forall dt v' v e' e,
      agree dt v' v -> dvalue_refine e' e ->
      eou_rel dvalue_refine (insert_value dt v' e' idxs) (insert_value dt v e idxs).
  Proof.
    induction idxs as [| i tl IH]; intros dt v' v e' e (R & F' & F) He; cbn -[poison_of_dtyp].
    - now constructor.
    - destruct dt as [t | p ts | [|] sz t]; try apply ER_err.
      + (* a struct type *)
        destruct (split [] i ts) as [[[pre_t sub_t] post_t] |] eqn:ST;
          cbn -[poison_of_dtyp]; [| apply ER_ub].
        apply fits_struct in F as [-> | (fs & -> & Ff)].
        * (* the source is poison *)
          apply fits_struct in F' as [-> | (fs' & -> & Ff')].
          -- eapply (eou_rel_bind (RA := dvalue_refine)); [apply IH; auto using agree_poison |].
             intros m' m Hm. constructor. apply canonicalize_struct_mono.
             apply Forall2_app; [apply poison_fields_refine |].
             constructor; [assumption | apply poison_fields_refine].
          -- pose proof (Forall2_split i Ff') as SP. rewrite ST in SP.
             destruct (split [] i fs') as [[[pre' sub'] post'] |]; [| contradiction].
             destruct SP as (Hp & Hs & Hq). cbn -[poison_of_dtyp].
             eapply (eou_rel_bind (RA := dvalue_refine)); [apply IH; auto using agree_fits_poison |].
             intros m' m Hm. constructor. apply canonicalize_struct_mono.
             apply Forall2_app; [now apply fits_fields_poison |].
             constructor; [assumption | now apply fits_fields_poison].
        * (* the source is a struct, and so is the target *)
          inversion R as [| | q s' s FS |]; subst.
          apply fits_struct in F' as [E | (fs' & E & Ff')]; [discriminate E |].
          inversion E; subst fs'.
          pose proof (Forall2_split i FS) as SP.
          pose proof (Forall2_split i Ff) as SPs. pose proof (Forall2_split i Ff') as SPt.
          rewrite ST in SPs, SPt.
          destruct (split [] i fs) as [[[pre sub] post] |]; [| contradiction].
          destruct (split [] i s') as [[[pre' sub'] post'] |]; [| contradiction].
          cbn -[poison_of_dtyp].
          eapply (eou_rel_bind (RA := dvalue_refine)); [apply IH; [repeat split; tauto | assumption] |].
          intros m' m Hm. constructor. apply canonicalize_struct_mono.
          apply Forall2_app; [tauto |]. constructor; [assumption | tauto].
      + (* an array type *)
        apply fits_array in F as [-> | (xs & -> & Lx & Fx)].
        * (* the source is poison *)
          destruct (split_indices i sz) as [[a b] |] eqn:SI; cbn -[poison_of_dtyp]; [| apply ER_ub].
          apply fits_array in F' as [-> | (xs' & -> & Lx' & Fx')].
          -- 
             eapply (eou_rel_bind (RA := dvalue_refine)); [apply IH; auto using agree_poison |].
             intros m' m Hm. constructor. apply canonicalize_array_mono.
             apply Forall2_app; [apply Forall2_repeatN, poison_of_dtyp_refine |].
             constructor; [assumption | apply Forall2_repeatN, poison_of_dtyp_refine].
          -- apply split_indices_spec in SI as (Hi & -> & ->).
             pose proof (split_spec i xs') as SP.
             destruct (split [] i xs') as [[[pre' sub'] post'] |]; [| lia].
             destruct SP as [E Lp]. cbn -[poison_of_dtyp]. subst xs'.
             apply Forall_app in Fx' as [Fp Fx']. inversion Fx' as [| ? ? Fs Fq]; subst.
             rewrite length_app in Lx'. cbn [length] in Lx'.
             eapply (eou_rel_bind (RA := dvalue_refine)); [apply IH; auto using agree_fits_poison |].
             intros m' m Hm. constructor. apply canonicalize_array_mono.
             apply Forall2_app; [apply fits_elts_poison; [assumption | lia] |].
             constructor; [assumption | apply fits_elts_poison; [assumption | lia]].
        * (* the source is an array, and so is the target *)
          inversion R as [| | | q s' s FS]; subst.
          apply fits_array in F' as [E | (xs' & E & Lx' & Fx')]; [discriminate E |].
          inversion E; subst xs'.
          pose proof (Forall2_split i FS) as SP.
          pose proof (split_spec i xs) as SPs. pose proof (split_spec i s') as SPt.
          destruct (split [] i s') as [[[pre' sub'] post'] |], (split [] i xs) as [[[pre sub] post] |];
            try contradiction; cbn -[poison_of_dtyp]; [| apply ER_ub].
          destruct SPs as [Es _], SPt as [Et _]. subst.
          apply Forall_app in Fx as [_ Fx], Fx' as [_ Fx']. inversion Fx; inversion Fx'; subst.
          eapply (eou_rel_bind (RA := dvalue_refine)); [apply IH; [repeat split; tauto | assumption] |].
          intros m' m Hm. constructor. apply canonicalize_array_mono.
          apply Forall2_app; [tauto |]. constructor; [assumption | tauto].
  Qed.

  Lemma insert_value_mono dt v' v e' e idxs :
    dvalue_refine_at dt v' v -> dvalue_refine e' e ->
    eou_rel dvalue_refine (insert_value dt v' e' idxs) (insert_value dt v e idxs).
  Proof. intros H He. now apply insert_value_agree; [apply refine_at_agree |]. Qed.

  (* the two walks as the instructions run them: the type is tested first *)
  Lemma eval_extract_value_mono dt v' v idxs :
    dvalue_refine_at dt v' v ->
    eou_rel dvalue_refine (eval_extract_value dt v' idxs) (eval_extract_value dt v idxs).
  Proof.
    intros H. unfold eval_extract_value.
    destruct (agg_supported dt); cbn [negb]; [now apply extract_value_mono | apply ER_err].
  Qed.

  Lemma eval_insert_value_mono dt v' v e' e idxs :
    dvalue_refine_at dt v' v -> dvalue_refine e' e ->
    eou_rel dvalue_refine (eval_insert_value dt v' e' idxs) (eval_insert_value dt v e idxs).
  Proof.
    intros H He. unfold eval_insert_value.
    destruct (agg_supported dt); cbn [negb]; [now apply insert_value_mono | apply ER_err].
  Qed.

  (** ** getelementptr

      The steps are found by walking the type.  Where an index of the
      source is a number, the target has the same number; where it is
      poison, the walk of the source goes on to the end and answers
      poison or fails, and the walk of the target fails only where that
      of the source does. *)

  (* an index: a value of an integer type *)
  Definition is_idx (v : dvalue) : Prop :=
    match v with
    | DVALUE_Base (DVALUE_I _ _ | DVALUE_Iptr _ | DVALUE_Poison) => True
    | _ => False
    end.

  Definition idx_refine (v' v : dvalue) : Prop :=
    is_idx v' /\ (v = DVALUE_Base DVALUE_Poison \/ v' = v).

  Lemma refine_idxs its : forall vs' vs,
      forallb gep_index_type its = true ->
      Forall2 dvalue_refine vs' vs ->
      Forall2 dvalue_has_dtyp vs' its -> Forall2 dvalue_has_dtyp vs its ->
      Forall2 idx_refine vs' vs.
  Proof.
    induction its as [| it its IH]; intros vs' vs S R T' T;
      inversion T'; inversion T; subst; inversion R; subst; constructor.
    - cbn in S. apply andb_prop in S as [S _].
      destruct it as [[] | |]; try discriminate S;
        match goal with
        | H' : dvalue_has_dtyp ?v' _, H : dvalue_has_dtyp ?v _ |- idx_refine ?v' ?v =>
            apply has_dtyp_base_inv in H' as (b' & -> & Hb'), H as (b & -> & Hb)
        end;
        unfold base_typed in *;
        (split; [destruct b'; try discriminate Hb'; exact I |]);
        (destruct b; try discriminate Hb; [right | now left]);
        eapply dvalue_refine_rigid; eauto.
    - cbn in S. apply andb_prop in S as [_ S]. now apply IH.
  Qed.

  (* how the walk of the target stands to that of the source *)
  Definition steps_rel {A} (c' c : EOUP A) : Prop :=
    match c with
    | raise_ret (NoPois _) => c' = c
    | raise_ret Pois => exists r, c' = raise_ret r
    | raise_oom _ => False
    | _ => True
    end.

  Lemma steps_rel_then_pois {A} (c' c : EOUP A) :
    steps_rel c' c -> steps_rel (then_pois c') (then_pois c).
  Proof.
    destruct c as [| | | []]; cbn; try tauto; [intros -> | intros [[] ->]]; cbn; eauto.
  Qed.

  Lemma steps_rel_fmap {A B} (f : A -> B) (c' c : EOUP A) :
    steps_rel c' c -> steps_rel (f <$> c') (f <$> c).
  Proof.
    destruct c as [| | | []]; cbn; try tauto; [intros -> | intros [[] ->]]; cbn; eauto.
  Qed.

  Lemma steps_rel_fmap_pois {A} (f : A -> A) (c' c : EOUP A) :
    steps_rel c' c -> steps_rel (f <$> c') (then_pois c).
  Proof.
    destruct c as [| | | []]; cbn; try tauto; [intros -> | intros [[] ->]]; cbn; eauto.
  Qed.

  Lemma then_pois_not_nopois {A} (c : EOUP A) s : then_pois c <> raise_ret (NoPois s).
  Proof. destruct c as [| | | []]; discriminate. Qed.

  Lemma fmap_nopois_inv {A B} (f : A -> B) (c : EOUP A) s :
    f <$> c = raise_ret (NoPois s) -> exists s0, c = raise_ret (NoPois s0).
  Proof. destruct c as [| | | []]; cbn; intros H; try discriminate H; eauto. Qed.

  Lemma gep_steps_h_mono : forall vs' vs,
      Forall2 idx_refine vs' vs ->
      forall t,
        steps_rel (gep_steps_h t vs') (gep_steps_h t vs)
        /\ (forall s, gep_steps_h t vs = raise_ret (NoPois s) -> vs' = vs).
  Proof.
    induction 1 as [| v' v vs' vs (I' & Hv) _ IH]; intros t; [cbn; auto |].
    cbn [gep_steps_h]. destruct (negb (gep_indexable t)); [cbn; split; [exact I | discriminate] |].
    destruct t as [b | packed ts | vec sz ta]; [cbn; split; [exact I | discriminate] | |].
    - (* a struct: the index is a constant of the source *)
      destruct Hv as [-> | ->]; [cbn; split; [exact I | discriminate] |].
      destruct v as [[] | |]; try (cbn; split; [exact I | discriminate]).
      match goal with |- context [DVALUE_I ?w0 _] => rename w0 into w end.
      destruct (Pos.eq_dec w 32) as [-> | N];
        [| do 6 (destruct w as [w | w |]; try (cbn; split; [exact I | discriminate]));
           exfalso; apply N; reflexivity].
      destruct (gep_struct_field packed ts _) as [[off t'] |]; [| cbn; split; [exact I | discriminate]].
      destruct (IH t') as [R E]. split; [now apply steps_rel_fmap |].
      intros s Hs. apply fmap_nopois_inv in Hs as [s0 Hs]. now rewrite (E _ Hs).
    - (* an array or a vector *)
      destruct (IH ta) as [R E].
      destruct Hv as [-> | ->].
      + (* poison in the source *)
        split; [| intros s Hs; now apply then_pois_not_nopois in Hs].
        destruct v' as [[] | |]; try contradiction;
          (now apply steps_rel_then_pois) || (cbn [gep_index]; now apply steps_rel_fmap_pois).
      + destruct v as [[] | |]; try contradiction; cbn [gep_index].
        * split; [now apply steps_rel_fmap |].
          intros s Hs. apply fmap_nopois_inv in Hs as [s0 Hs]. now rewrite (E _ Hs).
        * split; [now apply steps_rel_fmap |].
          intros s Hs. apply fmap_nopois_inv in Hs as [s0 Hs]. now rewrite (E _ Hs).
        * split; [now apply steps_rel_then_pois |].
          intros s Hs; now apply then_pois_not_nopois in Hs.
  Qed.

  Lemma gep_steps_mono t vs' vs :
    Forall2 idx_refine vs' vs ->
    steps_rel (gep_steps t vs') (gep_steps t vs)
    /\ (forall s, gep_steps t vs = raise_ret (NoPois s) -> vs' = vs).
  Proof.
    intros F. destruct F as [| v' v vs' vs (I' & Hv) F]; [cbn; split; [exact I | discriminate] |].
    destruct (gep_steps_h_mono F t) as [R E]. unfold gep_steps.
    destruct Hv as [-> | ->].
    - split; [| intros s Hs; now apply then_pois_not_nopois in Hs].
      destruct v' as [[] | |]; try contradiction;
        (now apply steps_rel_then_pois) || (cbn [gep_index]; now apply steps_rel_fmap_pois).
    - destruct v as [[] | |]; try contradiction; cbn [gep_index].
      + split; [now apply steps_rel_fmap |].
        intros s Hs. apply fmap_nopois_inv in Hs as [s0 Hs]. now rewrite (E _ Hs).
      + split; [now apply steps_rel_fmap |].
        intros s Hs. apply fmap_nopois_inv in Hs as [s0 Hs]. now rewrite (E _ Hs).
      + split; [now apply steps_rel_then_pois |].
        intros s Hs; now apply then_pois_not_nopois in Hs.
  Qed.

  Section Gep.
    (* related pointers have one address *)
    Hypothesis RP_addr : forall p' p, RP p' p -> ptr_to_int p' = ptr_to_int p.
    (* and the pointers at one address with their provenances are related *)
    Hypothesis RP_int_to_ptr : forall p' p z,
        RP p' p ->
        eou_rel RP (int_to_ptr z (ptr_provenance p')) (int_to_ptr z (ptr_provenance p)).

    (* with a pointer, a walk that returns gives poison, a pointer, or
       runs out of memory *)
    Lemma gep_ptr_of_steps flags t a vs r :
      gep_steps t vs = raise_ret r ->
      let c := catch_pois (DVALUE_Base DVALUE_Poison)
                 ((fun x => DVALUE_Base (DVALUE_Pointer x)) <$> handle_gep_ptr flags t a vs) ret in
      ~ is_err c /\ no_ub c.
    Proof.
      intros E. unfold handle_gep_ptr. cbn. rewrite E. destruct r as [steps |]; cbn; [| auto].
      destruct (_ || _); cbn; [auto |].
      destruct (int_to_ptr_no_ub_err (ptr_to_int a + gep_offset steps) (ptr_provenance a)) as [U N].
      destruct (int_to_ptr _ _); cbn in *; auto.
    Qed.

    Lemma eval_gep_mono flags t pt p' p its vs' vs :
      dvalue_refine_at pt p' p ->
      Forall2 dvalue_refine vs' vs ->
      Forall2 dvalue_has_dtyp vs' its -> Forall2 dvalue_has_dtyp vs its ->
      eou_rel dvalue_refine (eval_gep flags t pt p' its vs') (eval_gep flags t pt p its vs).
    Proof.
      intros Hp R T' T. unfold eval_gep.
      destruct (gep_supported pt its) eqn:S; cbn [negb]; [| apply ER_err].
      unfold gep_supported in S. destruct pt as [[] | |]; try discriminate S.
      destruct (gep_steps_mono t (refine_idxs S R T' T)) as [SR EQ].
      apply (refine_at_base_inv (RP := RP)) in Hp as (b' & b & -> & -> & Rb & Tb' & Tb).
      unfold base_typed in Tb, Tb'.
      destruct b; try discriminate Tb.
      - (* the source has a pointer, and so has the target *)
        inversion Rb as [| a' a0 Ha | | | | | |]; subst. match type of Ha with RP ?x ?y => rename x into a1; rename y into a2 end.
        destruct (gep_steps t vs) as [| | | [steps |]] eqn:Es; cbn in SR;
          try (unfold handle_gep_ptr; cbn; rewrite Es; cbn; constructor); try contradiction.
        + (* the walk of the source gives the steps: that of the target is the same *)
          rewrite (EQ _ eq_refl). unfold handle_gep_ptr. cbn. rewrite Es. cbn.
          rewrite (RP_addr Ha).
          destruct (_ || _); cbn; [repeat constructor |].
          pose proof (RP_int_to_ptr (ptr_to_int a2 + gep_offset steps) Ha) as IP.
          destruct IP; cbn; constructor. now repeat constructor.
        + (* the walk of the source gives poison *)
          destruct SR as [r Er].
          replace (catch_pois _ (_ <$> handle_gep_ptr flags t a2 vs) _)
            with (raise_ret (DVALUE_Base DVALUE_Poison) : EOU dvalue)
            by (unfold handle_gep_ptr; cbn; now rewrite Es).
          destruct (gep_ptr_of_steps flags t a1 vs' Er). apply eou_rel_top; auto. constructor.
      - (* the source has poison *)
        destruct (gep_steps t vs) as [| | | r0] eqn:Es; cbn in SR; try (cbn; constructor);
          try contradiction.
        assert (exists r, gep_steps t vs' = raise_ret r) as [r Er]
            by (destruct r0; [eauto | exact SR]).
        replace (catch_pois _ (raise_ret r0) _)
          with (raise_ret (DVALUE_Base DVALUE_Poison) : EOU dvalue) by (destruct r0; reflexivity).
        apply eou_rel_top; [constructor | |].
        + destruct b'; try discriminate Tb'.
          * match goal with |- context [handle_gep_ptr _ _ ?q _] => exact (proj1 (gep_ptr_of_steps flags t q vs' Er)) end.
          * rewrite Er. destruct r; cbn; intros [].
        + destruct b'; try discriminate Tb'.
          * match goal with |- context [handle_gep_ptr _ _ ?q _] => exact (proj2 (gep_ptr_of_steps flags t q vs' Er)) end.
          * rewrite Er. destruct r; exact I.
    Qed.
  End Gep.
End Aggregates.
