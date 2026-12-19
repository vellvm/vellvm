(** * The scalar operations are monotone

    An operation on operands that refine those of the source refines the
    operation of the source: where the source returns, the target
    returns a value that refines its result, or runs out of memory.

    The operands are related at the type the instruction names
    ([dvalue_refine_at]); the results are related without a type.  The
    lemmas assume nothing of the operation: where it is not supported
    the source fails, and a source that fails is refined by anything. *)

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

From Vellvm.Theory Require Import EOURel ValueRefinement OperationFailure.

Import ListNotations.
Import MonadNotation.
Open Scope monad_scope.

(** ** The relation on computations *)

Lemma eou_rel_fmap {A1 A2 B1 B2} (RA : A1 -> A2 -> Prop) (RB : B1 -> B2 -> Prop)
  (f1 : A1 -> B1) (f2 : A2 -> B2) (c1 : EOU A1) (c2 : EOU A2) :
  eou_rel RA c1 c2 -> (forall a1 a2, RA a1 a2 -> RB (f1 a1) (f2 a2)) ->
  eou_rel RB (f1 <$> c1) (f2 <$> c2).
Proof. intros [] HF; cbn; auto. Qed.

(* A computation that is neither undefined nor a failure refines one that
   returns a value everything refines. *)
Lemma eou_rel_top {A1 A2} (R : A1 -> A2 -> Prop) (c : EOU A1) (top : A2) :
  (forall a, R a top) -> ~ is_err c -> no_ub c -> eou_rel R c (raise_ret top).
Proof. intros H; destruct c; cbn; intros; try tauto; constructor; auto. Qed.

(* A computation is related to itself where its results are. *)
Lemma eou_rel_diag {A} (R : A -> A -> Prop) (c : EOU A) :
  (forall a, c = ret a -> R a a) -> eou_rel R c c.
Proof. destruct c; intros H; constructor; auto. Qed.

Lemma no_ub_bind {A B} (c : EOU A) (k : A -> EOU B) :
  no_ub c -> (forall a, c = ret a -> no_ub (k a)) -> no_ub (x <- c;; k x).
Proof. destruct c; cbn; auto. Qed.

Lemma no_ub_fmap {A B} (f : A -> B) (c : EOU A) : no_ub c -> no_ub (f <$> c).
Proof. destruct c; cbn; auto. Qed.

Lemma no_ub_map_monad {A B} (f : A -> EOU B) l :
  Forall (fun a => no_ub (f a)) l -> no_ub (map_monad f l).
Proof.
  induction 1 as [| a l Ha _ IH]; cbn; [exact I |].
  apply no_ub_bind; [exact Ha | intros b _].
  apply no_ub_bind; [exact IH | intros bs _; exact I].
Qed.

(* What a computation returns, if it returns. *)
Definition rets {A} (P : A -> Prop) (c : EOU A) : Prop := forall a, c = raise_ret a -> P a.

Lemma rets_ret {A} (P : A -> Prop) a : P a -> rets P (raise_ret a).
Proof. intros H a' E; inversion E; subst; auto. Qed.

Lemma rets_bind {A B} (P : B -> Prop) (c : EOU A) (k : A -> EOU B) :
  (forall a, rets P (k a)) -> rets P (x <- c;; k x).
Proof. destruct c; cbn; intros H b E; try discriminate E. eapply H; eauto. Qed.

Lemma rets_fmap {A B} (P : B -> Prop) (f : A -> B) (c : EOU A) :
  (forall a, P (f a)) -> rets P (f <$> c).
Proof. destruct c; cbn; intros H b E; inversion E; auto. Qed.

Section Monotone.
  Context {Pa : Params}.
  Variable RP : ptr -> ptr -> Prop.

  Abbreviation base_refine := (base_refine RP).
  Abbreviation dvalue_refine := (dvalue_refine RP).
  Abbreviation dvalue_refine_at := (dvalue_refine_at RP).

  (** ** Related values of a base type, and related lanes *)

  Lemma dvalue_refine_base_inv b' b :
    dvalue_refine (DVALUE_Base b') (DVALUE_Base b) -> base_refine b' b.
  Proof. intros H. inversion H; subst; [constructor | assumption]. Qed.

  (* Two base values of the type [t], the first refining the second:
     what the operations at a base type are monotone in. *)
  Definition base_refine_at (t : dtyp_base) (b' b : dvalue_base) : Prop :=
    base_refine b' b /\ base_typed t b' /\ base_typed t b.

  Lemma refine_at_base_inv t v' v :
    dvalue_refine_at (DTYPE_Base t) v' v ->
    exists b' b, v' = DVALUE_Base b' /\ v = DVALUE_Base b /\ base_refine_at t b' b.
  Proof.
    intros (H & T' & T).
    apply has_dtyp_base_inv in T' as (b' & -> & ?), T as (b & -> & ?).
    exists b', b. repeat split; auto using dvalue_refine_base_inv.
  Qed.

  Lemma vector_elts_length v sz t l :
    dvalue_has_dtyp v (DTYPE_Array true sz t) -> vector_elts sz v = Some l ->
    length l = N.to_nat sz.
  Proof.
    intros H E. inversion H; subst; cbn in E; inversion E; subst;
      [apply repeat_length | assumption].
  Qed.

  (* Related values of a vector type have related lanes. *)
  Lemma refine_at_lanes sz t v' v :
    dvalue_refine_at (DTYPE_Array true sz (DTYPE_Base t)) v' v ->
    exists bs' bs,
      vector_elts sz v' = Some (List.map DVALUE_Base bs')
      /\ vector_elts sz v = Some (List.map DVALUE_Base bs)
      /\ Forall2 (base_refine_at t) bs' bs.
  Proof.
    intros (H & T' & T).
    destruct (vector_lanes_typed T') as (bs' & E' & F').
    destruct (vector_lanes_typed T) as (bs & E & F).
    exists bs', bs. repeat split; auto.
    pose proof (vector_elts_length T' E') as L'.
    pose proof (vector_elts_length T E) as L.
    rewrite length_map in L', L.
    assert (R : Forall2 base_refine bs' bs).
    { inversion T as [| | | vf xs sz0 dt0 _ _ _ _]; subst.
      - (* the source is poison: so is every lane of it *)
        cbn in E. clear - E L L'. rewrite <- L' in L. clear L'.
        assert (Hp : Forall (fun b => b = DVALUE_Poison) bs).
        { apply Forall_forall. intros b Hb.
          assert (Hi : In (DVALUE_Base b) (repeat (DVALUE_Base DVALUE_Poison) (N.to_nat sz)))
            by (injection E as E; rewrite E; now apply in_map).
          apply repeat_spec in Hi. now inversion Hi. }
        clear E. revert bs' L. induction Hp; intros [| b' bs'] L; try discriminate L; constructor.
        + subst. constructor.
        + apply IHHp. now inversion L.
      - (* the source is a vector: so is the target, lane by lane *)
        inversion H as [| | | a s' s FS]; subst.
        cbn in E, E'. inversion E; inversion E'; subst.
        clear - FS. revert bs FS. induction bs'; intros [| b bs] FS; inversion FS; subst; constructor.
        + now apply dvalue_refine_base_inv.
        + now apply IHbs'. }
    clear - R F F'. revert F' F. induction R; intros F' F; constructor.
    - inversion F'; inversion F; subst. repeat split; auto.
    - inversion F'; inversion F; subst. auto.
  Qed.

  (** ** The result of a vector operation *)

  Lemma elts_all_poison l' l :
    Forall2 dvalue_refine l' l ->
    forallb dvalue_is_poison l' = true -> forallb dvalue_is_poison l = true.
  Proof.
    induction 1 as [| v' v l' l Hv _ IH]; cbn; [reflexivity |].
    intros H. apply andb_prop in H as [H1 H2].
    now rewrite (IH H2), (dvalue_refine_is_poison Hv H1).
  Qed.

  Lemma canonicalize_array_mono vf sz t l' l :
    Forall2 dvalue_refine l' l ->
    dvalue_refine (canonicalize_agg (DTYPE_Array vf sz t) l') (canonicalize_agg (DTYPE_Array vf sz t) l).
  Proof.
    intros F. unfold canonicalize_agg, agg_is_poison.
    destruct (negb (dtyp_is_empty _)); cbn [andb]; [| now apply dvalue_refine_Array].
    destruct (forallb dvalue_is_poison l) eqn:P; [constructor |].
    destruct (forallb dvalue_is_poison l') eqn:P'.
    - rewrite (elts_all_poison F P') in P. discriminate.
    - now apply dvalue_refine_Array.
  Qed.

  Lemma canonicalize_lanes_mono sz t bs' bs :
    Forall2 base_refine bs' bs ->
    dvalue_refine (canonicalize_agg (DTYPE_Array true sz t) (List.map DVALUE_Base bs'))
                  (canonicalize_agg (DTYPE_Array true sz t) (List.map DVALUE_Base bs)).
  Proof.
    intros F. apply canonicalize_array_mono.
    induction F; cbn; constructor; auto. now apply dvalue_refine_Base.
  Qed.

  (* a base operation that is monotone at [t], on the lanes of two vectors *)
  Lemma lanes_binop_mono (f : dvalue_base -> dvalue_base -> EOU dvalue_base) t sz rt xs' xs ys' ys :
    (forall a' a b' b, base_refine_at t a' a -> base_refine_at t b' b ->
                  eou_rel base_refine (f a' b') (f a b)) ->
    Forall2 (base_refine_at t) xs' xs -> Forall2 (base_refine_at t) ys' ys ->
    eou_rel dvalue_refine
      (ans <- vec_loop f (List.combine xs' ys');;
       ret (canonicalize_agg (DTYPE_Array true sz rt) (List.map DVALUE_Base ans)))
      (ans <- vec_loop f (List.combine xs ys);;
       ret (canonicalize_agg (DTYPE_Array true sz rt) (List.map DVALUE_Base ans))).
  Proof.
    intros Hf FX FY.
    eapply eou_rel_bind.
    - eapply eou_rel_vec_loop with (RA := base_refine_at t) (RB := base_refine_at t);
        [| intros; now apply Hf].
      clear Hf. revert ys' ys FY. induction FX; intros ys' ys FY; cbn; [constructor |].
      destruct FY; constructor; auto.
    - intros r' r F. constructor. now apply canonicalize_lanes_mono.
  Qed.

  Lemma lanes_length t (xs' xs : list dvalue_base) :
    Forall2 (base_refine_at t) xs' xs ->
    N.length (List.map DVALUE_Base xs') = N.length (List.map DVALUE_Base xs).
  Proof.
    intros F. eapply Forall2_length_N with (R := fun _ _ => True).
    induction F; cbn; constructor; auto.
  Qed.

  (* The shape the binary operations share (compare [binop_not_err] in
     OperationFailure.v).  [S] says that the operation is supported, and
     [base] proves that the base operation is monotone at the type [t]
     of a lane. *)
  Ltac binop_mono S base :=
    match goal with
    | H1 : dvalue_refine_at ?dt _ _, H2 : dvalue_refine_at ?dt _ _ |- _ =>
        let F1 := fresh "F" in let F2 := fresh "F" in
        destruct dt as [t | ? ? | [|] sz [t | ? ? | ? ? ?]]; cbn [lane_dtyp] in S; try discriminate S;
        [ apply refine_at_base_inv in H1 as (? & ? & -> & -> & ?);
          apply refine_at_base_inv in H2 as (? & ? & -> & -> & ?);
          eapply eou_rel_fmap; [base | intros; now apply dvalue_refine_Base]
        | apply refine_at_lanes in H1 as (? & ? & -> & -> & F1);
          apply refine_at_lanes in H2 as (? & ? & -> & -> & F2);
          cbv beta iota zeta;
          rewrite (lanes_length F1), (lanes_length F2);
          destruct (N.eqb (N.length _) _); [| apply ER_ub];
          rewrite !map_monad_to_base;
          refine (lanes_binop_mono _ _ _ _ F1 F2); intros; base ]
    end.

  (** ** Floating point *)

  Lemma eval_fop_base_mono fop t a' a b' b :
    fp_base t = true -> fop <> FRem ->
    base_refine_at t a' a -> base_refine_at t b' b ->
    eou_rel base_refine (eval_fop_base fop a' b') (eval_fop_base fop a b).
  Proof.
    intros Ht Hf (Ra & Ta' & Ta) (Rb & Tb' & Tb). unfold base_typed in *.
    destruct t as [| | | | [] | | | | | |]; try discriminate Ht;
      destruct a; try discriminate Ta; destruct b; try discriminate Tb;
      destruct a'; try discriminate Ta'; destruct b'; try discriminate Tb';
      inversion Ra; inversion Rb; subst;
      destruct fop; try congruence; cbn; repeat constructor.
  Qed.

  Lemma eval_fop_mono fop dt v1' v1 v2' v2 :
    dvalue_refine_at dt v1' v1 -> dvalue_refine_at dt v2' v2 ->
    eou_rel dvalue_refine (eval_fop fop dt v1' v2') (eval_fop fop dt v1 v2).
  Proof.
    intros H1 H2. unfold eval_fop.
    destruct (fop_supported fop dt) eqn:S; cbn [negb]; [| apply ER_err].
    assert (Hf : fop <> FRem) by (intros ->; discriminate).
    assert (S' : fp_supported dt = true) by (destruct fop; auto; discriminate).
    clear S. unfold fp_supported in S'.
    binop_mono S' ltac:(eapply eval_fop_base_mono; eauto).
  Qed.

  Lemma eval_fcmp_base_mono c t a' a b' b :
    fp_base t = true ->
    base_refine_at t a' a -> base_refine_at t b' b ->
    eou_rel base_refine (eval_fcmp_base c a' b') (eval_fcmp_base c a b).
  Proof.
    intros Ht (Ra & Ta' & Ta) (Rb & Tb' & Tb). unfold base_typed in *.
    destruct t as [| | | | [] | | | | | |]; try discriminate Ht;
      destruct a; try discriminate Ta; destruct b; try discriminate Tb;
      destruct a'; try discriminate Ta'; destruct b'; try discriminate Tb';
      inversion Ra; inversion Rb; subst; cbn;
      first [ solve [repeat constructor]
            | constructor; unfold float_cmp, double_cmp; break_match_goal; constructor ].
  Qed.

  Lemma eval_fcmp_mono c dt v1' v1 v2' v2 :
    dvalue_refine_at dt v1' v1 -> dvalue_refine_at dt v2' v2 ->
    eou_rel dvalue_refine (eval_fcmp c dt v1' v2') (eval_fcmp c dt v1 v2).
  Proof.
    intros H1 H2. unfold eval_fcmp.
    destruct (fp_supported dt) eqn:S; cbn [negb]; [| apply ER_err].
    unfold fp_supported in S.
    binop_mono S ltac:(eapply eval_fcmp_base_mono; eauto).
  Qed.

  Lemma eval_fneg_base_mono t a' a :
    fp_base t = true -> base_refine_at t a' a ->
    eou_rel base_refine (eval_fneg_base a') (eval_fneg_base a).
  Proof.
    intros Ht (Ra & Ta' & Ta). unfold base_typed in *.
    destruct t as [| | | | [] | | | | | |]; try discriminate Ht;
      destruct a; try discriminate Ta; destruct a'; try discriminate Ta';
      inversion Ra; subst; cbn; repeat constructor.
  Qed.

  Lemma eval_fneg_base_no_ub a : no_ub (eval_fneg_base a).
  Proof. destruct a; exact I. Qed.

  Lemma eval_fneg_mono dt v' v :
    dvalue_refine_at dt v' v ->
    eou_rel dvalue_refine (eval_fneg dt v') (eval_fneg dt v).
  Proof.
    intros H. unfold eval_fneg.
    destruct (fp_supported dt) eqn:S; cbn [negb]; [| apply ER_err].
    unfold fp_supported in S.
    destruct dt as [t | ? ? | [|] sz [t | ? ? | ? ? ?]]; cbn [lane_dtyp] in S; try discriminate S.
    - apply refine_at_base_inv in H as (b' & b & -> & -> & Hb).
      eapply eou_rel_fmap; [eapply eval_fneg_base_mono; eauto | intros; now apply dvalue_refine_Base].
    - pose proof H as (R & T' & T).
      apply refine_at_lanes in H as (bs' & bs & E' & E & F).
      assert (M : eou_rel (Forall2 base_refine)
                    (map_monad eval_fneg_base bs') (map_monad eval_fneg_base bs)).
      { eapply eou_rel_map_monad2 with (RA := base_refine_at t); [exact F |].
        intros; eapply eval_fneg_base_mono; eauto. }
      inversion T as [| | | vf xs sz0 dt0 _ _ _ _]; subst.
      + (* the source is poison, and so is its result *)
        cbn. apply (eou_rel_top dvalue_refine); [constructor | |];
          inversion T'; subst; cbn; try (intros []); try exact I;
          cbn in E'; inversion E'; subst; rewrite map_monad_to_base; cbn.
        * assert (N : ~ is_err (map_monad eval_fneg_base bs')).
          { apply not_err_map_monad. clear - F S. induction F as [| ? ? ? ? (_ & ? & _)]; constructor; auto.
            eapply eval_fneg_base_not_err; eauto. }
          destruct (map_monad eval_fneg_base bs'); auto; intros [].
        * assert (N : no_ub (map_monad eval_fneg_base bs')).
          { apply no_ub_map_monad, Forall_forall. intros; apply eval_fneg_base_no_ub. }
          destruct (map_monad eval_fneg_base bs'); auto.
      + (* the source is a vector, and so is the target *)
        inversion R as [| | | a s' s FS]; subst.
        cbn in E, E'. inversion E; inversion E'; subst.
        rewrite !map_monad_to_base.
        refine (eou_rel_bind _ _ M _).
        intros r' r Fr. constructor. now apply canonicalize_lanes_mono.
  Qed.

  (** ** Integers *)

  Lemma iptr_madd_no_ub (x y : iptr) : no_ub (madd x y).
  Proof. apply (VMemInt_iptr_no_ub x y). Qed.
  Lemma iptr_msub_no_ub (x y : iptr) : no_ub (msub x y).
  Proof. apply (VMemInt_iptr_no_ub x y). Qed.
  Lemma iptr_mmul_no_ub (x y : iptr) : no_ub (mmul x y).
  Proof. apply (VMemInt_iptr_no_ub x y). Qed.
  Lemma iptr_mshl_no_ub (x y : iptr) : no_ub (mshl x y).
  Proof. apply (VMemInt_iptr_no_ub x y). Qed.
  Lemma iptr_mnegative_no_ub (x : iptr) : no_ub (mnegative x).
  Proof. apply (VMemInt_iptr_no_ub x x). Qed.

  Ltac no_ub_go :=
    repeat first
      [ exact I
      | match goal with H : _ = DTYPE_Iptr |- _ => cbn in H; discriminate H end
      | apply iptr_madd_no_ub | apply iptr_msub_no_ub | apply iptr_mmul_no_ub
      | apply iptr_mshl_no_ub | apply iptr_mnegative_no_ub
      | apply no_ub_fmap
      | apply no_ub_bind; [| intros ? _]
      | break_match_goal
      | progress cbn ].

  (* a result of integer arithmetic is a number or poison, which refines itself *)
  Ltac rets_go :=
    repeat first
      [ solve [unfold rets; intros ? E; discriminate E]
      | solve [apply rets_ret; cbn; constructor]
      | solve [constructor]
      | apply rets_fmap; intros
      | apply rets_bind; intros
      | break_match_goal
      | progress cbn ].

  Lemma eval_int_op_bit_rets {sz} iop (x y : @bit_int sz) :
    rets (fun r => base_refine r r) (eval_int_op iop x y).
  Proof. unfold eval_int_op. destruct iop; rets_go. Qed.

  Lemma eval_int_op_iptr_rets iop (x y : iptr) :
    rets (fun r => base_refine r r) (eval_int_op iop x y).
  Proof. unfold eval_int_op. destruct iop; rets_go. Qed.

  (* what is not a division is not undefined *)
  Lemma eval_int_op_bit_no_ub {sz} iop (x y : @bit_int sz) :
    iop_is_div iop = false -> no_ub (eval_int_op iop x y).
  Proof. intros H. unfold eval_int_op. destruct iop; try discriminate H; no_ub_go. Qed.

  Lemma eval_int_op_iptr_no_ub iop (x y : iptr) :
    iop_is_div iop = false -> no_ub (eval_int_op iop x y).
  Proof. intros H. unfold eval_int_op. destruct iop; try discriminate H; no_ub_go. Qed.

  Lemma eval_int_op_bit_div_no_ub {sz} iop (x y : @bit_int sz) :
    iop_is_div iop = true ->
    (Integers.signed y =? 0)%Z = false ->
    ((match iop with SDiv _ | SRem => true | _ => false end) && (Integers.signed y =? -1))%Z = false ->
    no_ub (eval_int_op iop x y).
  Proof.
    intros H Z M. unfold eval_int_op.
    assert (U : (Integers.unsigned y =? 0)%Z = false).
    { apply Z.eqb_neq. intros Hu. apply Z.eqb_neq in Z. apply Z.
      unfold Integers.signed. rewrite Hu. destruct (Rocqlib.zlt _ _); [reflexivity |].
      pose proof (@Integers.half_modulus_pos sz). lia. }
    destruct iop; try discriminate H; cbn; cbn in M; rewrite ?U, ?Z, ?M, ?Bool.andb_false_r;
      no_ub_go.
  Qed.

  Lemma eval_int_op_iptr_div_no_ub iop (x y : iptr) :
    iop_base iop DTYPE_Iptr = true ->
    (to_Z y =? 0)%Z = false -> no_ub (eval_int_op iop x y).
  Proof.
    intros Hs Z.
    destruct (iop_is_div iop) eqn:D; [| now apply eval_int_op_iptr_no_ub].
    unfold eval_int_op. destruct iop; try discriminate D; try discriminate Hs;
      rewrite VMemInt_iptr_munsigned, Z; no_ub_go.
  Qed.

  Lemma eval_iop_integer_base_I sz iop (x y : @bit_int sz) :
    eval_iop_integer_base iop (DVALUE_I sz x) (DVALUE_I sz y) = eval_int_op iop x y.
  Proof.
    unfold eval_iop_integer_base. destruct (Pos.eq_dec sz sz) as [e | n]; [| contradiction].
    now rewrite (Eqdep_dec.UIP_dec Pos.eq_dec e eq_refl).
  Qed.

  (* the cases of two base values of an integer type *)
  Ltac int_cases Ht Ha Hb :=
    unfold base_typed in Ha, Hb;
    match type of Ha with
    | dvalue_base_has_dtyp_base ?a ?t = true =>
        match type of Hb with
        | dvalue_base_has_dtyp_base ?b t = true =>
            destruct t; try discriminate Ht;
            destruct a; try discriminate Ha; destruct b; try discriminate Hb;
            cbn in Ha, Hb;
            try (apply Pos.eqb_eq in Ha; subst); try (apply Pos.eqb_eq in Hb; subst);
            rewrite ?eval_iop_integer_base_I
        end
    end.

  Lemma eval_iop_integer_base_rets iop t a b :
    iop_base iop t = true -> base_typed t a -> base_typed t b ->
    rets (fun r => base_refine r r) (eval_iop_integer_base iop a b).
  Proof.
    intros Ht Ha Hb. int_cases Ht Ha Hb;
      first [ apply eval_int_op_bit_rets | apply eval_int_op_iptr_rets | rets_go ].
  Qed.

  Lemma eval_iop_integer_base_no_ub iop t a b :
    iop_base iop t = true -> iop_is_div iop = false -> base_typed t a -> base_typed t b ->
    no_ub (eval_iop_integer_base iop a b).
  Proof.
    intros Ht D Ha Hb. int_cases Ht Ha Hb;
      first [ now apply eval_int_op_bit_no_ub | now apply eval_int_op_iptr_no_ub
            | cbn; rewrite ?D; exact I ].
  Qed.

  Lemma eval_iop_integer_base_mono iop t a' a b' b :
    iop_base iop t = true -> base_refine_at t a' a -> base_refine_at t b' b ->
    eou_rel base_refine (eval_iop_integer_base iop a' b') (eval_iop_integer_base iop a b).
  Proof.
    intros Ht (Ra & Ta' & Ta) (Rb & Tb' & Tb).
    assert (NE : ~ is_err (eval_iop_integer_base iop a' b'))
      by (eapply eval_iop_integer_base_not_err; eauto).
    assert (NU : iop_is_div iop = false -> no_ub (eval_iop_integer_base iop a' b'))
      by (intros; eapply eval_iop_integer_base_no_ub; eauto).
    assert (SELF : forall a b, base_typed t a -> base_typed t b ->
                          eou_rel base_refine (eval_iop_integer_base iop a b)
                                  (eval_iop_integer_base iop a b))
      by (intros; apply eou_rel_diag; eapply eval_iop_integer_base_rets; eauto).
    destruct (base_rigid b) eqn:Gb.
    - (* the divisor is a number *)
      pose proof (base_refine_rigid Rb Gb) as ->. clear Rb Tb'.
      destruct (base_rigid a) eqn:Ga; [pose proof (base_refine_rigid Ra Ga) as ->; auto |].
      (* and the dividend is poison in the source *)
      destruct (iop_is_div iop) eqn:D.
      + (* a division is undefined by its divisor alone *)
        clear NU. int_cases Ht Ta Tb; try discriminate Ga; try discriminate Gb;
          unfold base_typed in Ta'; destruct a'; try discriminate Ta'; cbn in Ta';
          try (apply Pos.eqb_eq in Ta'; subst); rewrite ?eval_iop_integer_base_I in *;
          try (apply SELF; unfold base_typed; cbn; solve [auto using Pos.eqb_refl]).
        * cbn. rewrite D. cbn.
          destruct (Integers.signed x =? 0)%Z eqn:Z; [apply ER_ub |].
          match goal with |- context [if ?c then raise_ub _ else _] => destruct c eqn:M end;
            [apply ER_ub |].
          apply eou_rel_top; [constructor | exact NE |].
          now apply eval_int_op_bit_div_no_ub.
        * cbn. rewrite D. cbn.
          destruct (to_Z x =? 0)%Z eqn:Z; [apply ER_ub |].
          match goal with |- context [if ?c then raise_ub _ else _] => destruct c eqn:M end;
            [apply ER_ub |].
          apply eou_rel_top; [constructor | exact NE |].
          now apply eval_int_op_iptr_div_no_ub.
      + replace (eval_iop_integer_base iop a b) with (raise_ret DVALUE_Poison : EOU dvalue_base)
          by (int_cases Ht Ta Tb; try discriminate Ga; try discriminate Gb; cbn; now rewrite D).
        apply eou_rel_top; auto. constructor.
    - (* the divisor is poison in the source *)
      replace (eval_iop_integer_base iop a b)
        with (if iop_is_div iop then raise_ub "Division by poison." else raise_ret DVALUE_Poison
               : EOU dvalue_base)
        by (int_cases Ht Ta Tb; try discriminate Gb; reflexivity).
      destruct (iop_is_div iop) eqn:D; [apply ER_ub | apply eou_rel_top; auto; constructor].
  Qed.

  Lemma eval_iop_mono iop dt v1' v1 v2' v2 :
    dvalue_refine_at dt v1' v1 -> dvalue_refine_at dt v2' v2 ->
    eou_rel dvalue_refine (eval_iop iop dt v1' v2') (eval_iop iop dt v1 v2).
  Proof.
    intros H1 H2. unfold eval_iop.
    destruct (iop_supported iop dt) eqn:S; cbn [negb]; [| apply ER_err].
    unfold iop_supported in S.
    binop_mono S ltac:(eapply eval_iop_integer_base_mono; eauto).
  Qed.

  (** ** Comparison *)

  Lemma eval_int_icmp_rets {Int} `{VMI : VMemInt Int} s c (x y : Int) :
    rets (fun r => base_refine r r) (eval_int_icmp s c x y).
  Proof. unfold eval_int_icmp. destruct c; rets_go. Qed.

  Lemma eval_int_icmp_no_ub {Int} `{VMI : VMemInt Int} s c (x y : Int) :
    no_ub (eval_int_icmp s c x y).
  Proof.
    unfold eval_int_icmp. destruct c; cbn; try exact I;
      destruct (dtyp_base_eq_dec _ _); exact I.
  Qed.

  Lemma eval_icmp_int_base_rets s c a b :
    rets (fun r => base_refine r r) (eval_icmp_int_base s c a b).
  Proof.
    unfold eval_icmp_int_base. destruct a, b; try solve [rets_go | apply eval_int_icmp_rets].
    destruct (Pos.eq_dec _ _); [subst; apply eval_int_icmp_rets | rets_go].
  Qed.

  Lemma eval_icmp_int_base_no_ub s c a b : no_ub (eval_icmp_int_base s c a b).
  Proof.
    unfold eval_icmp_int_base. destruct a, b; try solve [no_ub_go | apply eval_int_icmp_no_ub].
    destruct (Pos.eq_dec _ _); [subst; apply eval_int_icmp_no_ub | exact I].
  Qed.

  Lemma ptr_to_addr_no_ub p : no_ub (ptr_to_addr p).
  Proof. unfold ptr_to_addr. destruct (bit_sizeof_dtyp _); exact I. Qed.

  Lemma eval_icmp_base_rets s c a b :
    rets (fun r => base_refine r r) (eval_icmp_base s c a b).
  Proof.
    unfold eval_icmp_base. destruct a, b; try apply eval_icmp_int_base_rets.
    apply rets_bind; intros. apply rets_bind; intros. apply eval_icmp_int_base_rets.
  Qed.

  Lemma eval_icmp_base_no_ub s c a b : no_ub (eval_icmp_base s c a b).
  Proof.
    unfold eval_icmp_base. destruct a, b; try apply eval_icmp_int_base_no_ub.
    apply no_ub_bind; [apply ptr_to_addr_no_ub | intros ? _].
    apply no_ub_bind; [apply ptr_to_addr_no_ub | intros ? _].
    apply eval_icmp_int_base_no_ub.
  Qed.

  Section Compare.
    (* Pointers are compared by their addresses: related pointers have
       one address. *)
    Hypothesis RP_addr : forall p' p, RP p' p -> ptr_to_int p' = ptr_to_int p.

    Lemma eval_icmp_base_mono s c t a' a b' b :
      icmp_base c t = true -> base_refine_at t a' a -> base_refine_at t b' b ->
      eou_rel base_refine (eval_icmp_base s c a' b') (eval_icmp_base s c a b).
    Proof.
      intros Ht (Ra & Ta' & Ta) (Rb & Tb' & Tb).
      assert (NE : ~ is_err (eval_icmp_base s c a' b'))
        by (eapply eval_icmp_base_not_err; eauto).
      pose proof (eval_icmp_base_no_ub s c a' b') as NU.
      unfold base_typed in Ta, Tb.
      destruct t; try discriminate Ht;
        destruct a; try discriminate Ta; destruct b; try discriminate Tb;
        first
          [ (* the two operands of the source are numbers: so are the target's *)
            rewrite (base_refine_rigid Ra eq_refl), (base_refine_rigid Rb eq_refl);
            apply eou_rel_diag, eval_icmp_base_rets
          | (* they are pointers: the target's have their addresses *)
            inversion Ra as [| p1' p1 R1 | | | | | |]; inversion Rb as [| p2' p2 R2 | | | | | |]; subst;
            unfold eval_icmp_base, ptr_to_addr;
            rewrite (RP_addr R1), (RP_addr R2);
            apply eou_rel_diag;
            apply rets_bind; intros; apply rets_bind; intros; apply eval_icmp_int_base_rets
          | (* one is poison, and so is the result *)
            cbn; apply eou_rel_top; [constructor | exact NE | exact NU] ].
    Qed.

    Lemma eval_icmp_mono s c dt v1' v1 v2' v2 :
      dvalue_refine_at dt v1' v1 -> dvalue_refine_at dt v2' v2 ->
      eou_rel dvalue_refine (eval_icmp s c dt v1' v2') (eval_icmp s c dt v1 v2).
    Proof.
      intros H1 H2. unfold eval_icmp.
      destruct (icmp_supported c dt) eqn:S; cbn [negb]; [| apply ER_err].
      unfold icmp_supported in S.
      binop_mono S ltac:(eapply eval_icmp_base_mono; eauto).
    Qed.
  End Compare.

  (** ** Select *)

  (* An empty type has one value. *)
  Lemma empty_dtyp_unique dt :
    forall v, dvalue_has_dtyp v dt -> dtyp_is_empty dt = true -> v = empty_dvalue_of_dtyp dt.
  Proof.
    induction dt as [t | p fields IH | vf sz t IH]; intros v T E; cbn in E.
    - discriminate E.
    - inversion T as [| t0 E0 | p0 fs dts _ F |]; subst; [cbn in E0; congruence |].
      cbn. f_equal. clear T. induction F as [| x d fs dts Hx _ IHF]; [reflexivity |].
      cbn in E. apply andb_prop in E as [E1 E2]. cbn. f_equal.
      + apply IH; [now left | assumption..].
      + apply IHF; [intros; apply IH; auto; now right | assumption].
    - inversion T as [| t0 E0 | | vf0 xs sz0 dt0 _ _ F L]; subst; [cbn in E0; congruence |].
      cbn. f_equal. rewrite <- L.
      destruct xs as [| x xs]; [reflexivity |].
      assert (Et : dtyp_is_empty t = true).
      { destruct sz; [discriminate L |]. exact E. }
      clear - IH F Et. induction F as [| y ys Hy _ IHF]; [reflexivity |].
      cbn. f_equal; auto.
  Qed.

  (* What a select gives at a poison condition: it is refined by every
     value of the type, and by itself. *)
  Lemma poison_of_dtyp_top dt v' v :
    dvalue_refine_at dt v' v ->
    dvalue_refine v' (poison_of_dtyp dt) /\ dvalue_refine (poison_of_dtyp dt) (poison_of_dtyp dt).
  Proof.
    intros (R & T' & T). unfold poison_of_dtyp.
    destruct (dtyp_is_empty dt) eqn:E; [| split; constructor].
    pose proof R as R0. rewrite (empty_dtyp_unique T E) in R, R0.
    rewrite (empty_dtyp_unique T' E) in R0. split; assumption.
  Qed.

  (* Related values of a vector type have related lanes, whatever the
     type of a lane. *)
  Lemma refine_at_elts sz t v' v :
    dvalue_refine_at (DTYPE_Array true sz t) v' v ->
    exists l' l,
      vector_elts sz v' = Some l' /\ vector_elts sz v = Some l /\ Forall2 dvalue_refine l' l.
  Proof.
    intros (R & T' & T).
    destruct (vector_elts_typed T') as (l' & E').
    pose proof (vector_elts_length T' E') as L'.
    exists l'. inversion T as [| | | vf xs sz0 dt0 _ _ _ _]; subst; cbn.
    - eexists. repeat split; [exact E' |].
      rewrite <- L'. clear. induction l'; cbn; constructor; [constructor | assumption].
    - inversion R as [| | | a s' s FS]; subst. cbn in E'. inversion E'; subst.
      eexists. repeat split. exact FS.
  Qed.

  Lemma eval_select_base_dvalue_mono c' c x' x y' y :
    base_refine_at (DTYPE_I 1) c' c -> dvalue_refine x' x -> dvalue_refine y' y ->
    eou_rel dvalue_refine (eval_select_base_dvalue c' x' y') (eval_select_base_dvalue c x y).
  Proof.
    intros (R & T' & T) Hx Hy. unfold base_typed in *.
    destruct c; try discriminate T.
    - (* the condition is a number: the target has it *)
      rewrite (base_refine_rigid R eq_refl).
      cbn in T. destruct sz; try discriminate T. cbn. destruct (_ =? _)%Z; constructor; assumption.
    - (* the condition is poison, and so is the result *)
      destruct c'; try discriminate T'; cbn; [| repeat constructor].
      cbn in T'. destruct sz; try discriminate T'. cbn. destruct (_ =? _)%Z; repeat constructor.
  Qed.

  Lemma eval_select_mono ct dt1 dt2 c' c v1' v1 v2' v2 :
    dvalue_refine_at ct c' c ->
    dvalue_refine_at dt1 v1' v1 -> dvalue_refine_at dt2 v2' v2 ->
    eou_rel dvalue_refine
      (eval_select ct c' dt1 dt2 v1' v2') (eval_select ct c dt1 dt2 v1 v2).
  Proof.
    intros Hc H1 H2. unfold eval_select.
    destruct (select_supported ct dt1 dt2) eqn:S; [| apply ER_err].
    unfold select_supported in S. apply andb_prop in S as [EQ S].
    apply dtyp_eqb_eq in EQ. subst dt2.
    destruct ct as [[[| |] | | | | | | | | | |] | ? ? | [|] n [[[| |] | | | | | | | | | |] | ? ? | ? ? ?]];
      try discriminate S.
    - (* an [i1] *)
      apply refine_at_base_inv in Hc as (b' & b & -> & -> & Hb).
      destruct (poison_of_dtyp_top H1) as [P1 PP]. destruct (poison_of_dtyp_top H2) as [P2 _].
      destruct H1 as (R1 & _), H2 as (R2 & _).
      pose proof (eval_select_base_dvalue_mono Hb R1 R2) as M.
      destruct Hb as (Rb & Tb' & Tb). unfold base_typed in *.
      destruct b; try discriminate Tb.
      + rewrite (base_refine_rigid Rb eq_refl) in *. exact M.
      + destruct b'; try discriminate Tb'; [| now constructor].
        cbn in Tb'. destruct sz; try discriminate Tb'. cbn.
        destruct (_ =? _)%Z; constructor; assumption.
    - (* a vector of [i1], with the lanes of the arms *)
      destruct dt1 as [| | [|] m t]; try discriminate S.
      apply andb_prop in S as [S VO]. apply N.eqb_eq in S. subst m.
      apply refine_at_lanes in Hc as (cs' & cs & -> & -> & Fc).
      apply refine_at_elts in H1 as (e1' & e1 & -> & -> & F1).
      apply refine_at_elts in H2 as (e2' & e2 & -> & -> & F2).
      rewrite !map_monad_to_base.
      refine (eou_rel_fmap (RA := Forall2 dvalue_refine) _ _ _ _ _);
        [| intros; now apply canonicalize_array_mono].
      eapply eou_rel_vec_loop with (RA := base_refine_at (DTYPE_I 1))
                                   (RB := prod_rel dvalue_refine dvalue_refine).
      + clear - Fc F1 F2. revert e1' e1 e2' e2 F1 F2.
        induction Fc; intros e1' e1 e2' e2 F1 F2; cbn; [constructor |].
        destruct F1; cbn; [constructor |]. destruct F2; cbn; [constructor |].
        constructor; [| apply IHFc; auto].
        constructor; cbn; [assumption | constructor; cbn; assumption].
      + intros c0' [x' y'] c0 [x y] Hc0 [Hx Hy]. cbn in Hx, Hy.
        now apply eval_select_base_dvalue_mono.
  Qed.

  (** ** Conversions *)

  Lemma convert_pure_base_rets conv t1 t2 x :
    conv_supported_base conv t1 t2 = true -> base_typed t1 x ->
    rets (fun r => base_refine r r) (convert_pure_base conv t1 x t2).
  Proof.
    unfold base_typed. intros S Hx.
    destruct conv, t1 as [| | | | [] | | | | | |], t2 as [| | | | [] | | | | | |];
      try discriminate S;
      destruct x; try discriminate Hx; cbn in S, Hx |- *;
      try (apply Pos.eqb_eq in Hx; subst; rewrite ?Pos.eqb_refl, ?S; cbn);
      rets_go.
  Qed.

  Lemma convert_pure_base_no_ub conv t1 t2 x :
    conv_supported_base conv t1 t2 = true -> base_typed t1 x ->
    no_ub (convert_pure_base conv t1 x t2).
  Proof.
    unfold base_typed. intros S Hx.
    destruct conv, t1 as [| | | | [] | | | | | |], t2 as [| | | | [] | | | | | |];
      try discriminate S;
      destruct x; try discriminate Hx; cbn in S, Hx |- *;
      try (apply Pos.eqb_eq in Hx; subst; rewrite ?Pos.eqb_refl, ?S; cbn);
      no_ub_go.
  Qed.

  Lemma convert_pure_base_mono conv t1 t2 x' x :
    conv_supported_base conv t1 t2 = true -> base_refine_at t1 x' x ->
    eou_rel base_refine (convert_pure_base conv t1 x' t2) (convert_pure_base conv t1 x t2).
  Proof.
    intros S (R & T' & T).
    assert (NE : ~ is_err (convert_pure_base conv t1 x' t2))
      by (now apply convert_pure_base_not_err).
    pose proof (convert_pure_base_no_ub conv t2 S T') as NU.
    destruct (base_rigid x) eqn:G.
    - rewrite (base_refine_rigid R G). now apply eou_rel_diag, convert_pure_base_rets.
    - (* the operand is poison, and so is the result *)
      replace (convert_pure_base conv t1 x t2) with (raise_ret DVALUE_Poison : EOU dvalue_base);
        [apply eou_rel_top; auto; constructor |].
      clear - S T G. unfold base_typed in T.
      destruct conv, t1 as [| | | | [] | | | | | |], t2 as [| | | | [] | | | | | |];
        try discriminate S;
        destruct x; try discriminate T; try discriminate G; cbn in S |- *;
        rewrite ?S; reflexivity.
  Qed.

  Lemma convert_pure_mono conv t1 t2 v' v :
    dvalue_refine_at t1 v' v ->
    eou_rel dvalue_refine (convert_pure conv t1 v' t2) (convert_pure conv t1 v t2).
  Proof.
    intros H. unfold convert_pure.
    destruct (conv_supported conv t1 t2) eqn:S; cbn [negb]; [| apply ER_err].
    unfold conv_supported in S.
    destruct t1 as [a | ? ? | [|] sz t1].
    - destruct t2 as [b | |]; try discriminate S. cbn in S |- *.
      apply refine_at_base_inv in H as (x' & x & -> & -> & Hx).
      eapply eou_rel_fmap; [now apply convert_pure_base_mono | intros; now apply dvalue_refine_Base].
    - discriminate S.
    - destruct (get_vector_conversion_type _ t2) as [[a b] |] eqn:G; [| discriminate S].
      assert (exists n, t1 = DTYPE_Base a /\ t2 = DTYPE_Array true n (DTYPE_Base b)) as (n & -> & ->).
      { cbn in G. destruct t1; try discriminate G. destruct t2 as [| | [|] n []]; try discriminate G.
        destruct (N.eqb _ _); inversion G. eauto. }
      apply refine_at_lanes in H as (xs' & xs & -> & -> & F).
      rewrite !map_monad_to_base.
      refine (eou_rel_bind (RA := fun l' l => l' = xs' /\ l = xs) _ _ _ _);
        [constructor; auto | intros ? ? [-> ->]].
      refine (eou_rel_bind (RA := Forall2 base_refine) _ _ _ _).
      + eapply eou_rel_map_monad2 with (RA := base_refine_at a); [exact F |].
        intros; now apply convert_pure_base_mono.
      + intros r' r Fr. constructor. now apply canonicalize_lanes_mono.
    - discriminate S.
  Qed.
End Monotone.
