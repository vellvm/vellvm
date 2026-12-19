(** * The operations give values of their result types

    An operation on operands of the type the instruction names returns,
    where it returns, a value of the type of its result.  The lemmas
    are about one run: nothing is related.

    With the monotonicity of the operations they give what the
    denotation needs.  A local is recorded with the type of its
    definition and a value read from it is tested against that type, so
    the target's result has to be of the type wherever the source's is;
    and "refines a value of the type" does not give it, since poison is
    of every type. *)

From Stdlib Require Import List ZArith String Lia Bool.

From ExtLib Require Import Structures.Monads Structures.Functor.

From Vellvm Require Import
  Utils
  Syntax
  Params
  EOU
  Integers
  VellvmIntegers
  DynamicValues
  Operations
  Denotation.

From Vellvm.Theory Require Import
  EOURel ValueRefinement OperationFailure OperationMonotone AggregateMonotone MemoryBytesFacts.

Import ListNotations.
Import MonadNotation.
Open Scope monad_scope.

(** ** What a computation returns *)

Lemma rets_impl {A} (P Q : A -> Prop) (c : EOU A) :
  (forall a, P a -> Q a) -> rets P c -> rets Q c.
Proof. unfold rets; auto. Qed.

Lemma rets_bind_strong {A B} (P : A -> Prop) (Q : B -> Prop) (c : EOU A) (k : A -> EOU B) :
  rets P c -> (forall a, P a -> rets Q (k a)) -> rets Q (x <- c;; k x).
Proof.
  unfold rets. intros Hc Hk b E. destruct c; cbn in E; try discriminate E.
  eapply Hk; eauto.
Qed.

Lemma rets_fmap_strong {A B} (P : A -> Prop) (Q : B -> Prop) (f : A -> B) (c : EOU A) :
  rets P c -> (forall a, P a -> Q (f a)) -> rets Q (f <$> c).
Proof.
  unfold rets. intros Hc Hf b E. destruct c; cbn in E; try discriminate E.
  inversion E; subst. auto.
Qed.

Lemma rets_err {A} (P : A -> Prop) s : rets P (raise_error s).
Proof. intros a E; discriminate E. Qed.

Lemma rets_ub {A} (P : A -> Prop) s : rets P (raise_ub s).
Proof. intros a E; discriminate E. Qed.

Lemma rets_vec_loop {A B C} (P : C -> Prop) (f : A -> B -> EOU C) l :
  Forall (fun p => rets P (f (fst p) (snd p))) l ->
  rets (fun r => Forall P r /\ length r = length l) (vec_loop f l).
Proof.
  unfold vec_loop. induction 1 as [| [a b] l Hp _ IH]; cbn.
  - apply rets_ret. split; [constructor | reflexivity].
  - eapply rets_bind_strong; [exact IH |]. intros acc [F L].
    eapply rets_bind_strong; [exact Hp |]. intros c Hc.
    apply rets_ret. split; [constructor; assumption | cbn; now rewrite L].
Qed.

Lemma rets_map_monad {A B} (P : B -> Prop) (f : A -> EOU B) l :
  Forall (fun a => rets P (f a)) l ->
  rets (fun r => Forall P r /\ length r = length l) (map_monad f l).
Proof.
  induction 1 as [| a l Ha _ IH]; cbn.
  - apply rets_ret. split; [constructor | reflexivity].
  - eapply rets_bind_strong; [exact Ha |]. intros b Hb.
    eapply rets_bind_strong; [exact IH |]. intros bs [F L].
    apply rets_ret. split; [constructor; assumption | cbn; now rewrite L].
Qed.

Section Typed.
  Context {Pa : Params}.

  (** ** Values of a base type, and vectors of them *)

  (* A base value of the type [t]: what [dvalue_has_dtyp] asks of it. *)
  Definition base_ok (t : dtyp_base) (b : dvalue_base) : Prop :=
    base_typed t b /\ dvalue_base_canonical b = true.

  Lemma base_ok_has t b : base_ok t b -> dvalue_has_dtyp (DVALUE_Base b) (DTYPE_Base t).
  Proof. intros [H C]. now constructor. Qed.

  Lemma has_base_ok v t :
    dvalue_has_dtyp v (DTYPE_Base t) -> exists b, v = DVALUE_Base b /\ base_ok t b.
  Proof.
    intros H. inversion H; subst; eexists; (split; [reflexivity |]); split;
      first [assumption | reflexivity].
  Qed.

  Lemma base_ok_poison t : base_ok t DVALUE_Poison.
  Proof. split; reflexivity. Qed.

  (* the lanes of a value of a vector type *)
  Lemma has_lanes v sz t :
    dvalue_has_dtyp v (DTYPE_Array true sz (DTYPE_Base t)) ->
    exists bs, vector_elts sz v = Some (List.map DVALUE_Base bs)
          /\ Forall (base_ok t) bs /\ length bs = N.to_nat sz.
  Proof.
    intros H. inversion H as [| | | vf xs sz' dt' _ _ HF HL]; subst; cbn.
    - exists (repeat DVALUE_Poison (N.to_nat sz)). split; [now rewrite map_repeat |].
      split; [| apply repeat_length].
      apply Forall_forall. intros b Hb. apply repeat_spec in Hb. subst. apply base_ok_poison.
    - clear H. revert sz HL. induction HF as [| x xs Hx _ IH]; intros sz HL.
      + exists []. repeat split; [constructor | exact HL].
      + destruct (IH (N.of_nat (length xs))) as (bs & E & F & L); [now rewrite Nnat.Nat2N.id |].
        apply has_base_ok in Hx as (b & -> & Hb).
        exists (b :: bs). inversion E. repeat split; [constructor; assumption |].
        cbn in *. rewrite <- HL. f_equal. rewrite L. now rewrite Nnat.Nat2N.id.
  Qed.

  (* an aggregate built in canonical form from values of the type *)
  Lemma canonicalize_array_typed vf sz t vs :
    NO_VOID t -> Forall (fun v => dvalue_has_dtyp v t) vs -> length vs = N.to_nat sz ->
    dvalue_has_dtyp (canonicalize_agg (DTYPE_Array vf sz t) vs) (DTYPE_Array vf sz t).
  Proof.
    intros NV F L. unfold canonicalize_agg.
    destruct (agg_is_poison (DTYPE_Array vf sz t) vs) eqn:E.
    - apply DVALUE_Poison_typ_agg. unfold agg_is_poison in E.
      apply andb_true_iff in E as [E _]. now apply negb_true_iff in E.
    - now constructor.
  Qed.

  Lemma canonicalize_lanes_typed sz t bs :
    NO_VOID_base t -> Forall (base_ok t) bs -> length bs = N.to_nat sz ->
    dvalue_has_dtyp (canonicalize_agg (DTYPE_Array true sz (DTYPE_Base t)) (List.map DVALUE_Base bs))
      (DTYPE_Array true sz (DTYPE_Base t)).
  Proof.
    intros NV F L. apply canonicalize_array_typed; [exact NV | | now rewrite length_map].
    apply Forall_map. eapply Forall_impl; [| exact F]. apply base_ok_has.
  Qed.

  (* a base operation that gives values of the type [rt] on values of the
     type [t], on the lanes of two vectors *)
  Lemma lanes_binop_typed (f : dvalue_base -> dvalue_base -> EOU dvalue_base) t rt sz xs ys :
    NO_VOID_base rt ->
    (forall a b, base_ok t a -> base_ok t b -> rets (base_ok rt) (f a b)) ->
    Forall (base_ok t) xs -> Forall (base_ok t) ys ->
    length xs = N.to_nat sz -> length ys = N.to_nat sz ->
    rets (fun r => dvalue_has_dtyp r (DTYPE_Array true sz (DTYPE_Base rt)))
      (ans <- vec_loop f (List.combine xs ys);;
       ret (canonicalize_agg (DTYPE_Array true sz (DTYPE_Base rt)) (List.map DVALUE_Base ans))).
  Proof.
    intros NV Hf FX FY LX LY.
    eapply rets_bind_strong.
    - apply (rets_vec_loop (P := base_ok rt)).
      clear LX LY. revert ys FY. induction FX; intros ys FY; cbn; [constructor |].
      destruct FY; constructor; auto.
    - intros r [F L]. apply rets_ret. apply canonicalize_lanes_typed; auto.
      rewrite L, length_combine. lia.
  Qed.

  (* The shape the binary operations share (compare [binop_mono] in
     OperationMonotone.v).  [S] says that the operation is supported, and
     [base] proves that the base operation gives values of the type of a
     lane of the result. *)
  Ltac binop_typed S base :=
    match goal with
    | H1 : dvalue_has_dtyp _ ?dt, H2 : dvalue_has_dtyp _ ?dt |- _ =>
        let L1 := fresh "L" in let L2 := fresh "L" in
        destruct dt as [t | ? ? | [|] sz [t | ? ? | ? ? ?]]; cbn [lane_dtyp] in S; try discriminate S;
        cbn [cmp_dtyp];
        [ apply has_base_ok in H1 as (? & -> & ?);
          apply has_base_ok in H2 as (? & -> & ?);
          eapply rets_fmap_strong; [base | intros; now apply base_ok_has]
        | apply has_lanes in H1 as (? & -> & ? & L1);
          apply has_lanes in H2 as (? & -> & ? & L2);
          cbv beta iota zeta;
          destruct (N.eqb (N.length _) _); [| apply rets_ub];
          rewrite !map_monad_to_base;
          refine (lanes_binop_typed _ _ _ _ _ _ L1 L2);
          first [ exact I | eassumption | solve [destruct t; try discriminate S; exact I]
                | intros; base ] ]
    end.

  (* a result that is a number of the type, or poison *)
  Ltac ok_go :=
    repeat first
      [ apply rets_err | apply rets_ub
      | solve [unfold rets; intros ? E; discriminate E]
      | solve [apply rets_ret; unfold base_ok, base_typed; split; cbn; auto using Pos.eqb_refl]
      | solve [unfold base_ok, base_typed; split; cbn; auto using Pos.eqb_refl]
      | apply rets_fmap; intros
      | apply rets_bind; intros
      | break_match_goal
      | progress cbn ].

  (** ** Floating point *)

  Lemma eval_fop_base_typed fop t a b :
    fp_base t = true -> base_ok t a -> base_ok t b -> rets (base_ok t) (eval_fop_base fop a b).
  Proof.
    intros Ht [Ta _] [Tb _]. unfold base_typed in *.
    destruct t as [| | | | [] | | | | | |]; try discriminate Ht;
      destruct a; try discriminate Ta; destruct b; try discriminate Tb;
      destruct fop; ok_go.
  Qed.

  Lemma eval_fop_typed fop dt v1 v2 :
    dvalue_has_dtyp v1 dt -> dvalue_has_dtyp v2 dt ->
    rets (fun r => dvalue_has_dtyp r dt) (eval_fop fop dt v1 v2).
  Proof.
    intros H1 H2. unfold eval_fop.
    destruct (fop_supported fop dt) eqn:S; cbn [negb]; [| apply rets_err].
    assert (S' : fp_supported dt = true) by (destruct fop; auto; discriminate).
    clear S. unfold fp_supported in S'.
    binop_typed S' ltac:(eapply eval_fop_base_typed; eauto).
  Qed.

  Lemma eval_fcmp_base_typed c a b : rets (base_ok (DTYPE_I 1)) (eval_fcmp_base c a b).
  Proof.
    unfold eval_fcmp_base, float_cmp, double_cmp. destruct a, b; ok_go.
  Qed.

  Lemma eval_fcmp_typed c dt v1 v2 :
    dvalue_has_dtyp v1 dt -> dvalue_has_dtyp v2 dt ->
    rets (fun r => dvalue_has_dtyp r (cmp_dtyp dt)) (eval_fcmp c dt v1 v2).
  Proof.
    intros H1 H2. unfold eval_fcmp.
    destruct (fp_supported dt) eqn:S; cbn [negb]; [| apply rets_err].
    unfold fp_supported in S.
    binop_typed S ltac:(apply eval_fcmp_base_typed).
  Qed.

  Lemma eval_fneg_base_typed t a :
    fp_base t = true -> base_ok t a -> rets (base_ok t) (eval_fneg_base a).
  Proof.
    intros Ht [Ta _]. unfold base_typed in *.
    destruct t as [| | | | [] | | | | | |]; try discriminate Ht;
      destruct a; try discriminate Ta; ok_go.
  Qed.

  Lemma eval_fneg_typed dt v :
    dvalue_has_dtyp v dt -> rets (fun r => dvalue_has_dtyp r dt) (eval_fneg dt v).
  Proof.
    intros H. unfold eval_fneg.
    destruct (fp_supported dt) eqn:S; cbn [negb]; [| apply rets_err].
    unfold fp_supported in S.
    destruct dt as [t | ? ? | [|] sz [t | ? ? | ? ? ?]]; cbn [lane_dtyp] in S; try discriminate S.
    - apply has_base_ok in H as (b & -> & Hb).
      eapply rets_fmap_strong; [eapply eval_fneg_base_typed; eauto | intros; now apply base_ok_has].
    - pose proof H as H0. apply has_lanes in H as (bs & E & F & L).
      inversion H0; subst; cbn in E.
      + (* poison at the vector type *)
        cbn. apply rets_ret. apply DVALUE_Poison_typ_agg. assumption.
      + inversion E; subst. rewrite map_monad_to_base. cbn.
        eapply rets_bind_strong.
        * apply (rets_map_monad (P := base_ok t)).
          eapply Forall_impl; [| exact F]. intros; eapply eval_fneg_base_typed; eauto.
        * intros r [Fr Lr]. apply rets_ret. apply canonicalize_lanes_typed; auto; congruence.
  Qed.

  (** ** Integers *)

  Lemma eval_int_op_bit_typed {sz} iop (x y : @bit_int sz) :
    rets (base_ok (DTYPE_I sz)) (eval_int_op iop x y).
  Proof. unfold eval_int_op. destruct iop; ok_go. Qed.

  Lemma eval_int_op_iptr_typed iop (x y : iptr) :
    rets (base_ok DTYPE_Iptr) (eval_int_op iop x y).
  Proof. unfold eval_int_op. destruct iop; ok_go. Qed.

  Lemma eval_iop_integer_base_typed iop t a b :
    iop_base iop t = true -> base_ok t a -> base_ok t b ->
    rets (base_ok t) (eval_iop_integer_base iop a b).
  Proof.
    intros Ht [Ha _] [Hb _]. unfold base_typed in Ha, Hb.
    destruct t; try discriminate Ht;
      destruct a; try discriminate Ha; destruct b; try discriminate Hb;
      cbn in Ha, Hb;
      try (apply Pos.eqb_eq in Ha; subst); try (apply Pos.eqb_eq in Hb; subst);
      rewrite ?eval_iop_integer_base_I;
      first [ apply eval_int_op_bit_typed | apply eval_int_op_iptr_typed | ok_go ].
  Qed.

  Lemma eval_iop_typed iop dt v1 v2 :
    dvalue_has_dtyp v1 dt -> dvalue_has_dtyp v2 dt ->
    rets (fun r => dvalue_has_dtyp r dt) (eval_iop iop dt v1 v2).
  Proof.
    intros H1 H2. unfold eval_iop.
    destruct (iop_supported iop dt) eqn:S; cbn [negb]; [| apply rets_err].
    unfold iop_supported in S.
    binop_typed S ltac:(eapply eval_iop_integer_base_typed; eauto).
  Qed.

  (** ** Comparison *)

  Lemma eval_int_icmp_typed {Int} `{VMI : VMemInt Int} s c (x y : Int) :
    rets (base_ok (DTYPE_I 1)) (eval_int_icmp s c x y).
  Proof. unfold eval_int_icmp. destruct c; ok_go. Qed.

  Lemma eval_icmp_int_base_typed s c a b :
    rets (base_ok (DTYPE_I 1)) (eval_icmp_int_base s c a b).
  Proof.
    unfold eval_icmp_int_base. destruct a, b; try solve [ok_go].
    destruct (Pos.eq_dec _ _); [subst; apply eval_int_icmp_typed | apply rets_err].
  Qed.

  Lemma eval_icmp_base_typed s c a b : rets (base_ok (DTYPE_I 1)) (eval_icmp_base s c a b).
  Proof.
    unfold eval_icmp_base.
    destruct a, b; try apply eval_icmp_int_base_typed.
    apply rets_bind; intros; apply rets_bind; intros; apply eval_icmp_int_base_typed.
  Qed.

  Lemma eval_icmp_typed s c dt v1 v2 :
    dvalue_has_dtyp v1 dt -> dvalue_has_dtyp v2 dt ->
    rets (fun r => dvalue_has_dtyp r (cmp_dtyp dt)) (eval_icmp s c dt v1 v2).
  Proof.
    intros H1 H2. unfold eval_icmp.
    destruct (icmp_supported c dt) eqn:S; cbn [negb]; [| apply rets_err].
    unfold icmp_supported in S.
    binop_typed S ltac:(apply eval_icmp_base_typed).
  Qed.

  (** ** Vectors of any element type

      [select] and the element operations take vectors whose lanes need
      not be of a base type as far as [dvalue_has_dtyp] says.  Where
      they make a poison lane, or poison at the vector type, the type
      has to have poison: a vector type has lanes, of a type that is
      not empty.  The types of LLVM are so (a vector has one lane at
      least, of a primitive type), and the support tests of these
      operations ask for it ([vector_dtyp_ok]). *)
  Definition vector_wf (dt : dtyp) : Prop :=
    match dt with
    | DTYPE_Array true sz t => sz <> 0%N /\ NO_VOID t /\ dtyp_is_empty t = false
    | _ => True
    end.

  (* what the support tests of these operations ask of a vector type *)
  Lemma vector_dtyp_ok_wf dt : vector_dtyp_ok dt = true -> vector_wf dt.
  Proof.
    destruct dt as [| | [|] sz [t | |]]; try discriminate; cbn. intros H.
    apply andb_true_iff in H as [Z NV]. apply negb_true_iff, N.eqb_neq in Z.
    destruct (NO_VOID_base_dec t); [auto | discriminate].
  Qed.

  Lemma has_poison t : dtyp_is_empty t = false -> dvalue_has_dtyp (DVALUE_Base DVALUE_Poison) t.
  Proof. apply DVALUE_Poison_typ_agg. Qed.

  Lemma vector_wf_nonempty sz t :
    vector_wf (DTYPE_Array true sz t) -> dtyp_is_empty (DTYPE_Array true sz t) = false.
  Proof.
    intros (Z & _ & E). cbn. rewrite E. now apply N.eqb_neq in Z as ->.
  Qed.

  Lemma has_elts v sz t :
    dtyp_is_empty t = false ->
    dvalue_has_dtyp v (DTYPE_Array true sz t) ->
    exists l, vector_elts sz v = Some l
         /\ Forall (fun x => dvalue_has_dtyp x t) l /\ length l = N.to_nat sz.
  Proof.
    intros E H. inversion H as [| | | vf xs sz' dt' _ _ HF HL]; subst; cbn.
    - eexists. split; [reflexivity |]. split; [| apply repeat_length].
      apply Forall_forall. intros b Hb. apply repeat_spec in Hb. subst. now apply has_poison.
    - eauto.
  Qed.

  Lemma Forall_combine {A B} (P : A -> Prop) (Q : B -> Prop) l1 l2 :
    Forall P l1 -> Forall Q l2 -> Forall (fun p => P (fst p) /\ Q (snd p)) (List.combine l1 l2).
  Proof.
    intros H1; revert l2. induction H1; intros l2 H2; cbn; [constructor |].
    destruct H2; constructor; auto.
  Qed.

  (** ** Select *)

  (* The value of an empty type stands for its poison. *)
  Lemma poison_of_dtyp_typed dt v : dvalue_has_dtyp v dt -> dvalue_has_dtyp (poison_of_dtyp dt) dt.
  Proof.
    intros H. unfold poison_of_dtyp. destruct (dtyp_is_empty dt) eqn:E.
    - now rewrite <- (empty_dtyp_unique H E).
    - now apply has_poison.
  Qed.

  Lemma eval_select_base_dvalue_typed t c x y :
    dtyp_is_empty t = false -> dvalue_has_dtyp x t -> dvalue_has_dtyp y t ->
    rets (fun r => dvalue_has_dtyp r t) (eval_select_base_dvalue c x y).
  Proof.
    intros E Hx Hy. unfold eval_select_base_dvalue.
    repeat first [ apply rets_err | apply rets_ret; solve [auto using has_poison]
                 | break_match_goal ].
  Qed.

  Lemma eval_select_typed ct dt1 dt2 c v1 v2 :
    dvalue_has_dtyp c ct -> dvalue_has_dtyp v1 dt1 -> dvalue_has_dtyp v2 dt2 ->
    rets (fun r => dvalue_has_dtyp r dt1) (eval_select ct c dt1 dt2 v1 v2).
  Proof.
    intros Hc H1 H2. unfold eval_select.
    destruct (select_supported ct dt1 dt2) eqn:S; [| apply rets_err].
    unfold select_supported in S. apply andb_true_iff in S as [E S].
    apply dtyp_eqb_eq in E. subst dt2.
    destruct ct as [[] | ? ? | [|] n [[] | ? ? | ? ? ?]]; try discriminate S.
    - (* a condition of type [i1] *)
      apply has_base_ok in Hc as (b & -> & Hb).
      destruct b; try (apply rets_ret; eapply poison_of_dtyp_typed; eassumption);
        unfold eval_select_base_dvalue;
        repeat first [ apply rets_err | apply rets_ret; assumption | break_match_goal ].
    - (* a vector of them *)
      destruct sz; try discriminate S.
      destruct dt1 as [| | [|] m t]; try discriminate S.
      apply andb_prop in S as [S VO]. apply N.eqb_eq in S. subst m.
      destruct (vector_dtyp_ok_wf _ VO) as (_ & NV & E).
      apply has_lanes in Hc as (cs & -> & _ & Lc).
      destruct (has_elts E H1) as (l1 & -> & F1 & L1).
      destruct (has_elts E H2) as (l2 & -> & F2 & L2).
      rewrite map_monad_to_base. cbn.
      eapply rets_fmap_strong.
      + apply (rets_vec_loop (P := fun r => dvalue_has_dtyp r t)).
        eapply Forall_impl; [| apply (Forall_combine (P := fun _ => True)
                                        (Q := fun p => dvalue_has_dtyp (fst p) t
                                                       /\ dvalue_has_dtyp (snd p) t))].
        * intros [c0 [x y]] (_ & Hx & Hy). cbn in *. now apply eval_select_base_dvalue_typed.
        * apply Forall_forall; auto.
        * now apply (Forall_combine (P := fun x => dvalue_has_dtyp x t)
                       (Q := fun x => dvalue_has_dtyp x t)).
      + intros r [Fr Lr]. apply canonicalize_array_typed; auto.
        rewrite Lr, !length_combine. lia.
  Qed.

  (** ** Conversions *)

  Lemma convert_pure_base_typed conv t1 t2 x :
    conv_supported_base conv t1 t2 = true -> base_typed t1 x ->
    rets (base_ok t2) (convert_pure_base conv t1 x t2).
  Proof.
    unfold base_typed. intros S Hx.
    destruct conv, t1 as [| | | | [] | | | | | |], t2 as [| | | | [] | | | | | |];
      try discriminate S;
      destruct x; try discriminate Hx; cbn in S, Hx |- *;
      try (apply Pos.eqb_eq in Hx; subst; rewrite ?Pos.eqb_refl, ?S; cbn);
      ok_go.
  Qed.

  Lemma convert_pure_typed conv t1 t2 v :
    dvalue_has_dtyp v t1 ->
    rets (fun r => dvalue_has_dtyp r t2) (convert_pure conv t1 v t2).
  Proof.
    intros H. unfold convert_pure.
    destruct (conv_supported conv t1 t2) eqn:S; cbn [negb]; [| apply rets_err].
    unfold conv_supported in S.
    destruct t1 as [a | ? ? | [|] sz t1].
    - destruct t2 as [b | |]; try discriminate S. cbn in S |- *.
      apply has_base_ok in H as (x & -> & [Hx _]).
      eapply rets_fmap_strong; [now apply convert_pure_base_typed | intros; now apply base_ok_has].
    - discriminate S.
    - destruct (get_vector_conversion_type _ t2) as [[a b] |] eqn:G; [| discriminate S].
      assert (t1 = DTYPE_Base a /\ t2 = DTYPE_Array true sz (DTYPE_Base b)) as (-> & ->).
      { cbn in G. destruct t1; try discriminate G. destruct t2 as [| | [|] n []]; try discriminate G.
        destruct (N.eqb sz n) eqn:En; inversion G. apply N.eqb_eq in En. subst. auto. }
      apply has_lanes in H as (xs & -> & F & L).
      rewrite map_monad_to_base. cbn.
      eapply rets_bind_strong.
      + apply (rets_map_monad (P := base_ok b)).
        eapply Forall_impl; [| exact F]. intros x [Hx _]. now apply convert_pure_base_typed.
      + intros r [Fr Lr]. apply rets_ret. apply canonicalize_lanes_typed; auto; [| congruence].
        clear - S. destruct conv, a as [| | | | [] | | | | | |], b as [| | | | [] | | | | | |];
          try discriminate S; exact I.
    - discriminate S.
  Qed.

  (** ** The elements of a vector *)

  Lemma extract_element_typed vt it v i :
    dvalue_has_dtyp v vt ->
    rets (fun r => dvalue_has_dtyp r (lane_dtyp vt)) (extract_element vt it v i).
  Proof.
    intros H. unfold extract_element.
    destruct (vector_index_supported vt it) eqn:S; cbn [negb]; [| apply rets_err].
    unfold vector_index_supported in S. apply andb_true_iff in S as [VO _].
    pose proof (vector_dtyp_ok_wf _ VO) as W.
    destruct vt as [| | [|] sz t]; try discriminate VO. cbn [lane_dtyp]. destruct W as (_ & _ & E).
    inversion H as [| | | vf xs sz0 dt0 _ _ F _]; subst.
    - apply rets_ret. now apply has_poison.
    - destruct xs as [| x xs]; [apply rets_ret; now apply has_poison |].
      destruct (vector_index i) as [k |].
      + rewrite split_acc_eq. pose proof (split_spec k (x :: xs)) as SP.
        destruct (split [] k (x :: xs)) as [[[pre e] post] |]; apply rets_ret;
          [| now apply has_poison].
        destruct SP as [Ex _]. rewrite Ex in F. apply Forall_app in F as [_ F]. now inversion F.
      + destruct i as [[] | |]; first [apply rets_err | apply rets_ret; now apply has_poison].
  Qed.

  Lemma insert_element_typed vt it v e i :
    dvalue_has_dtyp v vt -> dvalue_has_dtyp e (lane_dtyp vt) ->
    rets (fun r => dvalue_has_dtyp r vt) (insert_element vt it v e i).
  Proof.
    intros H He. unfold insert_element.
    destruct (vector_index_supported vt it) eqn:S; cbn [negb]; [| apply rets_err].
    unfold vector_index_supported in S. apply andb_true_iff in S as [VO _].
    pose proof (vector_dtyp_ok_wf _ VO) as W.
    destruct vt as [| | [|] sz t]; try discriminate VO. cbn [lane_dtyp] in He.
    pose proof (vector_wf_nonempty W) as NE. destruct W as (_ & NV & E).
    destruct (has_elts E H) as (l & El & F & L).
    assert (G : rets (fun r => dvalue_has_dtyp r (DTYPE_Array true sz t))
                  (match vector_index i with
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
                   end)).
    { destruct (vector_index i) as [k |].
      - rewrite split_acc_eq. pose proof (split_spec k l) as SP.
        destruct (split [] k l) as [[[pre x] post] |]; apply rets_ret; [| now apply has_poison].
        destruct SP as [-> _]. apply Forall_app in F as [Fp Fq]. inversion Fq; subst.
        apply canonicalize_array_typed; auto.
        + apply Forall_app. split; [assumption | constructor; assumption].
        + rewrite <- L, !length_app. reflexivity.
      - destruct i as [[] | |]; first [apply rets_err | apply rets_ret; now apply has_poison]. }
    inversion H; subst; cbn in El; inversion El; subst; exact G.
  Qed.

  Lemma shuffle_vector_typed vt vt2 n mt v1 v2 m :
    dvalue_has_dtyp v1 vt -> dvalue_has_dtyp v2 vt2 -> dvalue_has_dtyp m (DTYPE_Array true n mt) ->
    rets (fun r => dvalue_has_dtyp r (DTYPE_Array true n (lane_dtyp vt)))
      (shuffle_vector vt vt2 (DTYPE_Array true n mt) v1 v2 m).
  Proof.
    intros H1 H2 Hm. unfold shuffle_vector.
    destruct (shuffle_supported vt vt2 _) eqn:S; cbn [negb]; [| apply rets_err].
    unfold shuffle_supported in S. apply andb_true_iff in S as [E S].
    apply andb_true_iff in E as [E VO].
    apply dtyp_eqb_eq in E. subst vt2. pose proof (vector_dtyp_ok_wf _ VO) as W.
    destruct vt as [| | [|] sz t]; try discriminate VO. cbn [lane_dtyp].
    destruct W as (_ & NV & E).
    destruct (has_elts E H1) as (l1 & -> & F1 & L1).
    destruct (has_elts E H2) as (l2 & -> & F2 & L2).
    inversion Hm as [| t0 NEm | | vf idxs sz0 dt0 _ _ _ L]; subst.
    - (* the mask is poison *)
      apply rets_ret, has_poison. cbn in NEm |- *.
      apply orb_false_iff in NEm as [-> _]. exact E.
    - apply rets_ret.
      replace (N.of_nat (length idxs)) with n by (rewrite L; symmetry; apply Nnat.N2Nat.id).
      apply canonicalize_array_typed; auto; [| now rewrite length_map].
      apply Forall_map, Forall_forall. intros x _.
      destruct (vector_index x) as [k |]; [| now apply has_poison].
      destruct (nth_error (l1 ++ l2) (Z.to_nat k)) eqn:N; [| now apply has_poison].
      apply nth_error_In, in_app_or in N. rewrite Forall_forall in F1, F2. destruct N; auto.
  Qed.

  (** ** The fields of an aggregate

      Where the aggregate is poison the walk goes on with
      [poison_of_dtyp] of the field, which is a value of the field's
      type when the type has no [void] in it. *)

  Lemma poison_of_dtyp_has dt : NO_VOID dt -> dvalue_has_dtyp (poison_of_dtyp dt) dt.
  Proof.
    intros NV. unfold poison_of_dtyp. destruct (dtyp_is_empty dt) eqn:E;
      [now apply empty_dvalue_has_dtyp | now apply has_poison].
  Qed.

  Lemma canonicalize_struct_typed p ts vs :
    Forall2 dvalue_has_dtyp vs ts ->
    dvalue_has_dtyp (canonicalize_agg (DTYPE_Struct p ts) vs) (DTYPE_Struct p ts).
  Proof.
    intros F. unfold canonicalize_agg.
    destruct (agg_is_poison (DTYPE_Struct p ts) vs) eqn:E.
    - apply DVALUE_Poison_typ_agg. unfold agg_is_poison in E.
      apply andb_true_iff in E as [E _]. now apply negb_true_iff in E.
    - now constructor.
  Qed.

  Lemma split_nth {A} i (l : list A) p x q :
    split [] i l = Some (p, x, q) -> nth_error l (Z.to_nat i) = Some x.
  Proof.
    intros E. pose proof (split_spec i l) as H. rewrite E in H. destruct H as [-> L].
    rewrite nth_error_app2 by lia. replace (Z.to_nat i - length p)%nat with 0%nat by lia.
    reflexivity.
  Qed.

  Lemma poison_fields_typed ts :
    (forall t, In t ts -> NO_VOID t) -> Forall2 dvalue_has_dtyp (List.map poison_of_dtyp ts) ts.
  Proof.
    induction ts as [| t ts IH]; intros H; cbn; constructor.
    - apply poison_of_dtyp_has, H. now left.
    - apply IH. intros; apply H. now right.
  Qed.

  Lemma repeatN_length {X} n (x : X) : length (repeatN n x) = N.to_nat n.
  Proof.
    induction n using N.peano_ind; [reflexivity |].
    rewrite repeatN_succ, Nnat.N2Nat.inj_succ. cbn. now rewrite IHn.
  Qed.

  Lemma repeatN_Forall {X} (P : X -> Prop) n x : P x -> Forall P (repeatN n x).
  Proof.
    intros H. induction n using N.peano_ind; [constructor |].
    rewrite repeatN_succ. now constructor.
  Qed.

  Lemma extract_value_typed idxs : forall dt v rt,
      NO_VOID dt -> field_dtyp dt idxs = Some rt -> dvalue_has_dtyp v dt ->
      rets (fun r => dvalue_has_dtyp r rt) (extract_value dt v idxs).
  Proof.
    induction idxs as [| i tl IH]; intros dt v rt NV FT H; cbn -[poison_of_dtyp] in FT |- *.
    - inversion FT; subst. now apply rets_ret.
    - destruct dt as [t | p ts | [|] sz t]; try apply rets_err.
      + (* a struct type *)
        destruct (split [] i ts) as [[[pre_t sub_t] post_t] |] eqn:ST;
          cbn -[poison_of_dtyp]; [| apply rets_ub].
        rewrite (split_nth _ _ ST) in FT.
        assert (NVs : NO_VOID sub_t).
        { eapply NO_VOID_Struct_fields; [exact NV |].
          pose proof (split_spec i ts) as SP. rewrite ST in SP. destruct SP as [-> _].
          apply in_elt. }
        inversion H as [| | p0 fs dts _ F |]; subst.
        * apply IH; auto. now apply poison_of_dtyp_has.
        * pose proof (Forall2_split i F) as SP. rewrite ST in SP.
          destruct (split [] i fs) as [[[pre sub] post] |]; [| contradiction].
          destruct SP as (_ & Hs & _). cbn -[poison_of_dtyp]. now apply IH.
      + (* an array type *)
        inversion H as [| | | vf xs sz0 dt0 NV0 _ F L]; subst.
        * destruct (split_indices i sz) as [[a b] |]; cbn -[poison_of_dtyp]; [| apply rets_ub].
          apply IH; auto. now apply poison_of_dtyp_has.
        * pose proof (split_spec i xs) as SP.
          destruct (split [] i xs) as [[[pre sub] post] |]; cbn -[poison_of_dtyp]; [| apply rets_ub].
          destruct SP as [-> _]. apply Forall_app in F as [_ F]. inversion F; subst. now apply IH.
  Qed.

  Lemma insert_value_typed idxs : forall dt v e et,
      NO_VOID dt -> field_dtyp dt idxs = Some et ->
      dvalue_has_dtyp v dt -> dvalue_has_dtyp e et ->
      rets (fun r => dvalue_has_dtyp r dt) (insert_value dt v e idxs).
  Proof.
    induction idxs as [| i tl IH]; intros dt v e et NV FT H He; cbn -[poison_of_dtyp] in FT |- *.
    - inversion FT; subst. now apply rets_ret.
    - destruct dt as [t | p ts | [|] sz t]; try apply rets_err.
      + (* a struct type *)
        destruct (split [] i ts) as [[[pre_t sub_t] post_t] |] eqn:ST;
          cbn -[poison_of_dtyp]; [| apply rets_ub].
        rewrite (split_nth _ _ ST) in FT.
        pose proof (split_spec i ts) as SPt. rewrite ST in SPt. destruct SPt as [Ets _].
        pose proof (NO_VOID_Struct_fields _ _ NV) as NVf.
        assert (NVs : NO_VOID sub_t) by (apply NVf; rewrite Ets; apply in_elt).
        inversion H as [| | p0 fs dts _ F |]; subst v.
        * eapply rets_bind_strong;
            [apply (IH sub_t _ e et); auto; now apply poison_of_dtyp_has |].
          intros m Hm. apply rets_ret, canonicalize_struct_typed. rewrite Ets.
          apply Forall2_app; [| constructor; [exact Hm |]]; apply poison_fields_typed;
            intros; apply NVf; rewrite Ets; apply in_or_app; cbn; auto.
        * subst. pose proof (Forall2_split i F) as SP. rewrite ST in SP.
          destruct (split [] i fs) as [[[pre sub] post] |]; [| contradiction].
          destruct SP as (Fp & Hs & Fq). cbn -[poison_of_dtyp].
          eapply rets_bind_strong; [apply (IH sub_t sub e et); auto |].
          intros m Hm. apply rets_ret, canonicalize_struct_typed.
          apply Forall2_app; [exact Fp | constructor; assumption].
      + (* an array type *)
        inversion H as [| | | vf xs sz0 dt0 NV0 _ F L]; subst.
        * destruct (split_indices i sz) as [[a b] |] eqn:SI; cbn -[poison_of_dtyp]; [| apply rets_ub].
          eapply rets_bind_strong; [apply (IH t _ e et); auto; now apply poison_of_dtyp_has |].
          intros m Hm. apply rets_ret, canonicalize_array_typed; auto.
          -- apply Forall_app. split; [| constructor; [exact Hm |]];
               apply repeatN_Forall; now apply poison_of_dtyp_has.
          -- apply split_indices_spec in SI as (Hi & -> & ->).
             rewrite !length_app. cbn [length app]. rewrite !repeatN_length. lia.
        * pose proof (split_spec i xs) as SP.
          destruct (split [] i xs) as [[[pre sub] post] |]; cbn -[poison_of_dtyp]; [| apply rets_ub].
          destruct SP as [-> _]. apply Forall_app in F as [Fp Fq]. inversion Fq; subst.
          eapply rets_bind_strong; [apply (IH t sub e et); auto |].
          intros m Hm. apply rets_ret, canonicalize_array_typed; auto.
          -- apply Forall_app. split; [assumption | constructor; assumption].
          -- rewrite <- L, !length_app. reflexivity.
  Qed.

  (* the two walks as the instructions run them *)
  Lemma eval_extract_value_typed idxs dt v rt :
    field_dtyp dt idxs = Some rt -> dvalue_has_dtyp v dt ->
    rets (fun r => dvalue_has_dtyp r rt) (eval_extract_value dt v idxs).
  Proof.
    intros FT H. unfold eval_extract_value, agg_supported.
    destruct (NO_VOID_dec dt); cbn [negb]; [| apply rets_err].
    now apply extract_value_typed.
  Qed.

  Lemma eval_insert_value_typed idxs dt v e et :
    field_dtyp dt idxs = Some et -> dvalue_has_dtyp v dt -> dvalue_has_dtyp e et ->
    rets (fun r => dvalue_has_dtyp r dt) (eval_insert_value dt v e idxs).
  Proof.
    intros FT H He. unfold eval_insert_value, agg_supported.
    destruct (NO_VOID_dec dt); cbn [negb]; [| apply rets_err].
    now apply insert_value_typed with (et := et).
  Qed.

  (** ** The address of an element *)

  Lemma eval_gep_typed flags t pt v its vs :
    rets (fun r => dvalue_has_dtyp r (DTYPE_Base DTYPE_Pointer)) (eval_gep flags t pt v its vs).
  Proof.
    unfold eval_gep. destruct (gep_supported pt its); cbn [negb]; [| apply rets_err].
    assert (P : dvalue_has_dtyp (DVALUE_Base DVALUE_Poison) (DTYPE_Base DTYPE_Pointer))
      by (now apply has_poison).
    destruct v as [[] | |]; try apply rets_err; unfold catch_pois.
    - match goal with |- context [handle_gep_ptr ?f ?t ?a ?vs] =>
                         destruct (handle_gep_ptr f t a vs) as [| | | [x |]] end; cbn;
        first [apply rets_err | apply rets_ub | intros ? E; discriminate E | apply rets_ret];
        [repeat constructor | exact P].
    - destruct (gep_steps t vs) as [| | | [x |]]; cbn;
        first [apply rets_err | apply rets_ub | intros ? E; discriminate E | apply rets_ret];
        exact P.
  Qed.
End Typed.
