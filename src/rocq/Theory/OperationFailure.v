(** * When a scalar operation fails

    Each scalar operation tests first whether it is supported at the type
    of its operands ([iop_supported] and the like).  This file shows that
    the test is the only way it fails: on operands of the type, the
    operation fails exactly when its predicate is false.

    So whether an operation fails is decided by the instruction and its
    types, and not by the values.  That is what "anything refines poison"
    needs of failure (Theory/ValueRefinement.v): a value that refines a
    poison operand does not fail where the poison did not. *)

From Stdlib Require Import List ZArith String Lia.

From ExtLib Require Import Structures.Monads Structures.Functor.

From Vellvm Require Import
  Utils
  Syntax
  Params
  EOU
  Integers
  VellvmIntegers
  DynamicValues
  Operations.

Import ListNotations.
Import MonadNotation.
Open Scope monad_scope.

(** ** Pure computations that do not fail *)

Lemma not_err_ret {A} (a : A) : ~ is_err (ret a : EOU A).
Proof. intros []. Qed.

Lemma not_err_bind {A B} (c : EOU A) (k : A -> EOU B) :
  ~ is_err c -> (forall a, c = ret a -> ~ is_err (k a)) -> ~ is_err (x <- c;; k x).
Proof. destruct c; cbn; auto. Qed.

Lemma not_err_fmap {A B} (f : A -> B) (c : EOU A) : ~ is_err c -> ~ is_err (f <$> c).
Proof. destruct c; cbn; auto. Qed.

Lemma not_err_map_monad {A B} (f : A -> EOU B) l :
  Forall (fun a => ~ is_err (f a)) l -> ~ is_err (map_monad f l).
Proof.
  induction 1 as [| a l Ha _ IH]; cbn; [intros [] |].
  apply not_err_bind; [exact Ha | intros b _].
  apply not_err_bind; [exact IH | intros bs _; intros []].
Qed.

Lemma not_err_vec_loop {A B C} (f : A -> B -> EOU C) l :
  Forall (fun p => ~ is_err (f (fst p) (snd p))) l -> ~ is_err (vec_loop f l).
Proof.
  unfold vec_loop. induction 1 as [| [a b] l Hp _ IH]; cbn; [intros [] |].
  apply not_err_bind; [exact IH | intros acc _].
  apply not_err_bind; [exact Hp | intros c _; intros []].
Qed.

(* the statement of this file, from its two halves *)
Lemma err_iff_unsupported {A} (ok : bool) (msg : string) (c : EOU A) :
  (ok = true -> ~ is_err c) ->
  (is_err (if negb ok then raise_error msg else c) <-> ok = false).
Proof. destruct ok; cbn; intuition discriminate. Qed.

Section Failure.
  Context {Pa : Params}.

  (** ** Values of a base type, and the lanes of a vector *)

  Definition base_typed (t : dtyp_base) (b : dvalue_base) : Prop :=
    dvalue_base_has_dtyp_base b t = true.

  Lemma has_dtyp_base_inv v t :
    dvalue_has_dtyp v (DTYPE_Base t) -> exists b, v = DVALUE_Base b /\ base_typed t b.
  Proof.
    intros H. inversion H; subst; eexists; (split; [reflexivity |]); first [assumption | reflexivity].
  Qed.

  (* A value of a vector type has its lanes, by [vector_elts], and they
     are base values of the type of a lane. *)
  Lemma vector_lanes_typed v sz t :
    dvalue_has_dtyp v (DTYPE_Array true sz (DTYPE_Base t)) ->
    exists bs, vector_elts sz v = Some (List.map DVALUE_Base bs) /\ Forall (base_typed t) bs.
  Proof.
    intros H. inversion H as [| | | vf xs sz' dt' _ _ HF _]; subst; cbn.
    - exists (repeat DVALUE_Poison (N.to_nat sz)). split.
      + now rewrite map_repeat.
      + apply Forall_forall. intros b Hb. apply repeat_spec in Hb. subst. reflexivity.
    - clear H. induction HF as [| x xs Hx _ IH].
      + exists []. split; [reflexivity | constructor].
      + destruct IH as (bs & E & F). apply has_dtyp_base_inv in Hx as (b & -> & Hb).
        exists (b :: bs). inversion E. split; [reflexivity | constructor; assumption].
  Qed.

  Lemma map_monad_to_base bs :
    map_monad dvalue_to_dvalue_base (List.map DVALUE_Base bs) = ret bs.
  Proof. induction bs as [| b bs IH]; cbn; [reflexivity | now rewrite IH]. Qed.

  Lemma Forall_combine_typed {C} t (g : dvalue_base -> dvalue_base -> EOU C) l1 l2 :
    (forall a b, base_typed t a -> base_typed t b -> ~ is_err (g a b)) ->
    Forall (base_typed t) l1 -> Forall (base_typed t) l2 ->
    Forall (fun p => ~ is_err (g (fst p) (snd p))) (List.combine l1 l2).
  Proof.
    intros Hg H1; revert l2. induction H1; intros l2 H2; cbn; [constructor |].
    destruct H2; constructor; auto.
  Qed.

  (* The shape the binary operations share: at a vector type the base
     operation runs on the lanes, and at another type on the two base
     values.  [base] proves that the base operation does not fail on two
     values of the type [t] of a lane. *)
  Ltac binop_not_err S base :=
    match goal with
    | T1 : dvalue_has_dtyp _ ?dt, T2 : dvalue_has_dtyp _ ?dt |- _ =>
        let b1 := fresh "b" in let b2 := fresh "b" in let N := fresh "N" in
        destruct dt as [t | ? ? | [|] sz [t | ? ? | ? ? ?]]; cbn [lane_dtyp] in S; try discriminate S;
        [ apply has_dtyp_base_inv in T1 as (b1 & -> & ?);
          apply has_dtyp_base_inv in T2 as (b2 & -> & ?);
          apply not_err_fmap; base
        | apply vector_lanes_typed in T1 as (b1 & -> & ?);
          apply vector_lanes_typed in T2 as (b2 & -> & ?);
          destruct (N.eqb (N.length _) _); [| intros []];
          rewrite !map_monad_to_base; cbn;
          match goal with
          | |- ~ is_err match vec_loop ?f ?l with _ => _ end =>
              assert (N : ~ is_err (vec_loop f l))
                by (apply not_err_vec_loop, (Forall_combine_typed (t := t)); auto;
                    intros; base);
              destruct (vec_loop f l); auto; intros []
          end ]
    end.

  (** ** Floating point *)

  Definition fp_base (t : dtyp_base) : bool :=
    match t with
    | DTYPE_FP (FP_float | FP_double) => true
    | _ => false
    end.

  Lemma eval_fop_base_not_err fop t a b :
    fp_base t = true -> fop <> FRem -> base_typed t a -> base_typed t b ->
    ~ is_err (eval_fop_base fop a b).
  Proof.
    unfold base_typed. intros Ht Hf Ha Hb.
    destruct t as [| | | | [] | | | | | |]; try discriminate;
      destruct a; try discriminate; destruct b; try discriminate; cbn;
      destruct fop; cbn; try contradiction; intros [].
  Qed.

  Lemma eval_fop_err fop dt v1 v2 :
    dvalue_has_dtyp v1 dt -> dvalue_has_dtyp v2 dt ->
    (is_err (eval_fop fop dt v1 v2) <-> fop_supported fop dt = false).
  Proof.
    intros T1 T2. unfold eval_fop. apply err_iff_unsupported. intros S.
    assert (Hf : fop <> FRem) by (intros ->; discriminate).
    assert (S' : fp_supported dt = true) by (destruct fop; auto; discriminate).
    clear S. unfold fp_supported in S'.
    binop_not_err S' ltac:(eapply eval_fop_base_not_err; eauto).
  Qed.

  Lemma eval_fcmp_base_not_err c t a b :
    fp_base t = true -> base_typed t a -> base_typed t b ->
    ~ is_err (eval_fcmp_base c a b).
  Proof.
    unfold base_typed. intros Ht Ha Hb.
    destruct t as [| | | | [] | | | | | |]; try discriminate;
      destruct a; try discriminate; destruct b; try discriminate; cbn; intros [].
  Qed.

  Lemma eval_fcmp_err c dt v1 v2 :
    dvalue_has_dtyp v1 dt -> dvalue_has_dtyp v2 dt ->
    (is_err (eval_fcmp c dt v1 v2) <-> fp_supported dt = false).
  Proof.
    intros T1 T2. unfold eval_fcmp. apply err_iff_unsupported. intros S.
    unfold fp_supported in S.
    binop_not_err S ltac:(eapply eval_fcmp_base_not_err; eauto).
  Qed.

  Lemma eval_fneg_base_not_err t a :
    fp_base t = true -> base_typed t a -> ~ is_err (eval_fneg_base a).
  Proof.
    unfold base_typed. intros Ht Ha.
    destruct t as [| | | | [] | | | | | |]; try discriminate;
      destruct a; try discriminate; cbn; intros [].
  Qed.

  Lemma eval_fneg_err dt v :
    dvalue_has_dtyp v dt ->
    (is_err (eval_fneg dt v) <-> fp_supported dt = false).
  Proof.
    intros T. unfold eval_fneg. apply err_iff_unsupported. intros S.
    unfold fp_supported in S.
    destruct dt as [t | ? ? | [|] sz [t | ? ? | ? ? ?]]; cbn in S; try discriminate S.
    - apply has_dtyp_base_inv in T as (b & -> & Hb).
      apply not_err_fmap. eapply eval_fneg_base_not_err; eauto.
    - destruct (vector_lanes_typed T) as (bs & E & F).
      inversion T; subst; cbn in E.
      + apply not_err_fmap. intros [].
      + injection E as ->. rewrite map_monad_to_base. cbn.
        assert (N : ~ is_err (map_monad eval_fneg_base bs)).
        { apply not_err_map_monad. eapply Forall_impl; [| exact F].
          intros a Ha. eapply eval_fneg_base_not_err; eauto. }
        destruct (map_monad eval_fneg_base bs); auto; intros [].
  Qed.

  (** ** Integers *)

  Lemma iptr_madd_not_err (x y : iptr) : ~ is_err (madd x y).
  Proof. apply (VMemInt_iptr_not_err x y). Qed.
  Lemma iptr_msub_not_err (x y : iptr) : ~ is_err (msub x y).
  Proof. apply (VMemInt_iptr_not_err x y). Qed.
  Lemma iptr_mmul_not_err (x y : iptr) : ~ is_err (mmul x y).
  Proof. apply (VMemInt_iptr_not_err x y). Qed.
  Lemma iptr_mshl_not_err (x y : iptr) : ~ is_err (mshl x y).
  Proof. apply (VMemInt_iptr_not_err x y). Qed.
  Lemma iptr_mnegative_not_err (x : iptr) : ~ is_err (mnegative x).
  Proof. apply (VMemInt_iptr_not_err x x). Qed.

  Ltac not_err_go :=
    repeat first
      [ solve [intros []]
      | match goal with H : _ = DTYPE_Iptr |- _ => cbn in H; discriminate H end
      | apply iptr_madd_not_err | apply iptr_msub_not_err | apply iptr_mmul_not_err
      | apply iptr_mshl_not_err | apply iptr_mnegative_not_err
      | apply not_err_fmap
      | apply not_err_bind; [| intros ? _]
      | break_match_goal
      | progress cbn ].

  (* at a fixed width every operation is defined *)
  Lemma eval_int_op_bit_not_err {sz} iop (x y : @bit_int sz) : ~ is_err (eval_int_op iop x y).
  Proof. unfold eval_int_op. destruct iop; not_err_go. Qed.

  (* at [iptr], those that read no sign *)
  Definition iop_reads_sign (iop : ibinop) : bool :=
    match iop with
    | SDiv _ | SRem | AShr _ => true
    | _ => false
    end.

  Lemma eval_int_op_iptr_not_err iop (x y : iptr) :
    iop_reads_sign iop = false -> ~ is_err (eval_int_op iop x y).
  Proof. intros H. unfold eval_int_op. destruct iop; try discriminate; not_err_go. Qed.

  Lemma eval_iop_integer_base_same sz iop (x y : @bit_int sz) :
    ~ is_err (eval_iop_integer_base iop (DVALUE_I sz x) (DVALUE_I sz y)).
  Proof.
    unfold eval_iop_integer_base. destruct (Pos.eq_dec sz sz) as [e | n]; [| contradiction].
    rewrite (Eqdep_dec.UIP_dec Pos.eq_dec e eq_refl). cbn. apply eval_int_op_bit_not_err.
  Qed.

  Definition iop_base (iop : ibinop) (t : dtyp_base) : bool :=
    match t with
    | DTYPE_I _ => true
    | DTYPE_Iptr =>
        match iop with
        | SDiv _ | SRem | AShr _ => false
        | _ => true
        end
    | _ => false
    end.

  Lemma eval_iop_integer_base_not_err iop t a b :
    iop_base iop t = true -> base_typed t a -> base_typed t b ->
    ~ is_err (eval_iop_integer_base iop a b).
  Proof.
    unfold base_typed. intros Ht Ha Hb.
    destruct t; try discriminate;
      destruct a; try discriminate; destruct b; try discriminate; cbn in Ha, Hb.
    - apply Pos.eqb_eq in Ha, Hb. subst. apply eval_iop_integer_base_same.
    - cbn. not_err_go.
    - cbn. not_err_go.
    - cbn. not_err_go.
    - cbn. apply eval_int_op_iptr_not_err. now destruct iop.
    - cbn. not_err_go.
    - cbn. not_err_go.
    - cbn. not_err_go.
  Qed.

  Lemma eval_iop_err iop dt v1 v2 :
    dvalue_has_dtyp v1 dt -> dvalue_has_dtyp v2 dt ->
    (is_err (eval_iop iop dt v1 v2) <-> iop_supported iop dt = false).
  Proof.
    intros T1 T2. unfold eval_iop. apply err_iff_unsupported. intros S.
    unfold iop_supported in S.
    binop_not_err S ltac:(eapply eval_iop_integer_base_not_err; eauto).
  Qed.

  (** ** Comparison *)

  Lemma eval_int_icmp_bit_not_err {sz} s c (x y : @bit_int sz) : ~ is_err (eval_int_icmp s c x y).
  Proof. unfold eval_int_icmp. destruct c; not_err_go. Qed.

  Definition icmp_reads_sign (c : icmp) : bool :=
    match c with
    | Sgt | Sge | Slt | Sle => true
    | _ => false
    end.

  Lemma eval_int_icmp_iptr_not_err s c (x y : iptr) :
    icmp_reads_sign c = false -> ~ is_err (eval_int_icmp s c x y).
  Proof. intros H. unfold eval_int_icmp. destruct c; try discriminate; not_err_go. Qed.

  Lemma eval_icmp_int_base_same sz s c (x y : @bit_int sz) :
    ~ is_err (eval_icmp_int_base s c (DVALUE_I sz x) (DVALUE_I sz y)).
  Proof.
    unfold eval_icmp_int_base. destruct (Pos.eq_dec sz sz) as [e | n]; [| contradiction].
    rewrite (Eqdep_dec.UIP_dec Pos.eq_dec e eq_refl). cbn. apply eval_int_icmp_bit_not_err.
  Qed.

  Definition icmp_base (c : icmp) (t : dtyp_base) : bool :=
    match t with
    | DTYPE_I _ => true
    | DTYPE_Iptr =>
        match c with
        | Sgt | Sge | Slt | Sle => false
        | _ => true
        end
    | DTYPE_Pointer => negb (N.eqb (bit_sizeof_dtyp (DTYPE_Base DTYPE_Pointer)) 0)
    | _ => false
    end.

  Lemma eval_icmp_base_not_err s c t a b :
    icmp_base c t = true -> base_typed t a -> base_typed t b ->
    ~ is_err (eval_icmp_base s c a b).
  Proof.
    unfold base_typed. intros Ht Ha Hb.
    destruct t; try discriminate;
      destruct a; try discriminate; destruct b; try discriminate; cbn in Ha, Hb.
    - apply Pos.eqb_eq in Ha, Hb. subst. apply eval_icmp_int_base_same.
    - cbn. not_err_go.
    - cbn. not_err_go.
    - cbn. not_err_go.
    - cbn. apply eval_int_icmp_iptr_not_err. now destruct c.
    - cbn. not_err_go.
    - cbn. not_err_go.
    - cbn. not_err_go.
    - (* two pointers: by their addresses, which are integers of one width *)
      unfold eval_icmp_base, ptr_to_addr. cbn in Ht.
      destruct (bit_sizeof_dtyp (DTYPE_Base DTYPE_Pointer)) as [| w]; [discriminate Ht |].
      cbn. apply eval_icmp_int_base_same.
    - cbn. not_err_go.
    - cbn. not_err_go.
    - cbn. not_err_go.
  Qed.

  Lemma eval_icmp_err s c dt v1 v2 :
    dvalue_has_dtyp v1 dt -> dvalue_has_dtyp v2 dt ->
    (is_err (eval_icmp s c dt v1 v2) <-> icmp_supported c dt = false).
  Proof.
    intros T1 T2. unfold eval_icmp. apply err_iff_unsupported. intros S.
    unfold icmp_supported in S.
    binop_not_err S ltac:(eapply eval_icmp_base_not_err; eauto).
  Qed.

  (** ** Select *)

  Lemma eval_select_base_dvalue_not_err c v1 v2 :
    base_typed (DTYPE_I 1) c -> ~ is_err (eval_select_base_dvalue c v1 v2).
  Proof.
    unfold base_typed. destruct c; try discriminate; cbn; intros Hc.
    - destruct sz; try discriminate Hc. cbn. not_err_go.
    - intros [].
  Qed.

  (* a value of a vector type has lanes, whatever their type *)
  Lemma vector_elts_typed v sz t :
    dvalue_has_dtyp v (DTYPE_Array true sz t) -> exists l, vector_elts sz v = Some l.
  Proof. intros H. inversion H; subst; cbn; eauto. Qed.

  Lemma Forall_combine_fst {A B} (P : A -> Prop) (l1 : list A) (l2 : list B) :
    Forall P l1 -> Forall (fun p => P (fst p)) (List.combine l1 l2).
  Proof.
    intros H; revert l2. induction H; intros l2; cbn; [constructor |].
    destruct l2; constructor; auto.
  Qed.

  Lemma eval_select_err ct dt1 dt2 c v1 v2 :
    dvalue_has_dtyp c ct -> dvalue_has_dtyp v1 dt1 -> dvalue_has_dtyp v2 dt2 ->
    (is_err (eval_select ct c dt1 dt2 v1 v2) <-> select_supported ct dt1 dt2 = false).
  Proof.
    intros Tc T1 T2. unfold eval_select.
    destruct (select_supported ct dt1 dt2) eqn:S; cbn; [| tauto].
    split; [| discriminate]. intros E. exfalso. revert E.
    unfold select_supported in S. apply andb_prop in S as [EQ S].
    apply dtyp_eqb_eq in EQ. subst dt2.
    destruct ct as [[[| |] | | | | | | | | | |] | ? ? | [|] n [[[| |] | | | | | | | | | |] | ? ? | ? ? ?]];
      try discriminate S.
    - (* an [i1] *)
      apply has_dtyp_base_inv in Tc as (b & -> & Hb).
      destruct b; try discriminate Hb; [| intros []].
      apply eval_select_base_dvalue_not_err. exact Hb.
    - (* a vector of [i1], with the lanes of the arms *)
      destruct dt1 as [| | [|] m t]; try discriminate S.
      apply andb_prop in S as [S VO]. apply N.eqb_eq in S. subst m.
      apply vector_lanes_typed in Tc as (cs & -> & Hcs).
      apply vector_elts_typed in T1 as (e1 & ->).
      apply vector_elts_typed in T2 as (e2 & ->).
      rewrite map_monad_to_base. cbn.
      match goal with
      | |- is_err match vec_loop ?f ?l with _ => _ end -> False =>
          assert (N : ~ is_err (vec_loop f l));
          [| destruct (vec_loop f l); auto; intros []]
      end.
      apply not_err_vec_loop.
      eapply Forall_impl;
        [| eapply (Forall_combine_fst (P := base_typed (DTYPE_I 1))); exact Hcs].
      intros [c0 [x y]] H. cbn. apply eval_select_base_dvalue_not_err, H.
  Qed.

  (** ** Conversions *)

  Lemma convert_pure_base_not_err conv t1 t2 x :
    conv_supported_base conv t1 t2 = true -> base_typed t1 x ->
    ~ is_err (convert_pure_base conv t1 x t2).
  Proof.
    unfold base_typed. intros S Hx.
    destruct conv, t1 as [| | | | [] | | | | | |], t2 as [| | | | [] | | | | | |];
      try discriminate S;
      destruct x; try discriminate Hx; cbn in S, Hx |- *;
      try (apply Pos.eqb_eq in Hx; subst; rewrite ?Pos.eqb_refl, ?S; cbn);
      not_err_go; discriminate S.
  Qed.

  Lemma convert_pure_err conv t1 t2 v :
    dvalue_has_dtyp v t1 ->
    (is_err (convert_pure conv t1 v t2) <-> conv_supported conv t1 t2 = false).
  Proof.
    intros T. unfold convert_pure. apply err_iff_unsupported. intros S.
    unfold conv_supported in S.
    destruct t1 as [a | ? ? | [|] sz t1].
    - destruct t2 as [b | |]; try discriminate S. cbn in S |- *.
      apply has_dtyp_base_inv in T as (x & -> & Hx).
      apply not_err_fmap, convert_pure_base_not_err; assumption.
    - discriminate S.
    - destruct (get_vector_conversion_type _ t2) as [[a b] |] eqn:G; [| discriminate S].
      assert (t1 = DTYPE_Base a) as ->.
      { cbn in G. destruct t1; try discriminate G. destruct t2 as [| | [|] ? []]; try discriminate G.
        destruct (N.eqb _ _); inversion G. reflexivity. }
      apply vector_lanes_typed in T as (xs & -> & Hxs).
      rewrite map_monad_to_base. cbn.
      match goal with
      | |- ~ is_err match map_monad ?f ?l with _ => _ end =>
          assert (N : ~ is_err (map_monad f l));
          [| destruct (map_monad f l); auto; intros []]
      end.
      apply not_err_map_monad. eapply Forall_impl; [| exact Hxs].
      intros x Hx. apply convert_pure_base_not_err; assumption.
    - discriminate S.
  Qed.
End Failure.
