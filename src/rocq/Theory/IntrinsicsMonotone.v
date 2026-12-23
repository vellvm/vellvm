(** * The handler of the intrinsics is monotone

    The pass of the intrinsics ([interp_intrinsics]) on related trees:
    the intrinsics that have a semantics outside the memory model,
    after [Theory/I2F/I2FIntrinsics.v], which does the same across the
    two models.

    An intrinsic is defined at the types of its signature and fails at
    the others before it looks at an argument ([at_sig]).  At its
    signature it does not fail, and a poison argument makes the result
    poison: that is what each signature is shown to say of its
    intrinsic ([sig_sound], [base_sound]), in the first section, which
    says nothing of a world.

    The rest is at the simulation indexed by a world.  Where the two
    sides compute the same value, the value holds no pointer: a number,
    poison, or the placeholder of [void].  The pass leaves the other
    events in the tree, each with an answer in a later world
    ([ans_top_totalK], from [ref_totalK]). *)

From Stdlib Require Import
  Program.Equality List String ZArith Lia Bool.

From CTree Require Import
  CTree Eq Eq.WSim Interp.Fold Interp.Recursion Interp.WSimInterp Interp.WSimTranslate
  Interp.WSimRec.

From ITree Require Import
  Basics.Basics Basics.HeterogeneousRelations.

From Vellvm Require Import
  Theory.EOURel Utils.Tactics Utils Syntax Params EOU Semantics.DynamicValues
  Semantics.LLVMEvents Semantics.Handlers Semantics.IntrinsicsDefinitions Semantics.Denotation
  Semantics.InterpretationStack Theory.Refinement.InterpRefinement Theory.ValueRefinement
  Theory.DenotationRelations Theory.DenotationRules Theory.ExpMonotone Semantics.Operations
  Theory.FreezeFacts Theory.WSimK.WSimK Theory.WSimK.WSimKInterp Theory.World
  Theory.FreezeMonotone Theory.InstrMonotone.

Import ListNotations.

Section Intrinsics.
  Context {Pa : Params}.

  Variable RP : ptr -> ptr -> Prop.
  Hypothesis RP_refl : forall p, RP p p.

  Abbreviation vref := (vref RP).
  Abbreviation targs := (targs RP).

  Lemma targs_fst a' a : targs a' a -> List.map fst a' = List.map fst a.
  Proof. induction 1 as [| x y l l' [E _] _ IH]; cbn; congruence. Qed.

  Lemma targs_snd a' a : targs a' a -> Forall2 vref (List.map snd a') (List.map snd a).
  Proof.
    induction 1 as [| x y l l' [_ V] _ IH]; cbn; constructor; auto. exact (vat_vref V).
  Qed.

  Lemma targs_typed' a' a :
    targs a' a -> Forall (fun x => dvalue_has_dtyp (snd x) (fst x)) a'.
  Proof. induction 1 as [| x y l l' [_ (_ & T & _)] _ IH]; constructor; auto. Qed.

  Lemma targs_typed a' a :
    targs a' a -> Forall (fun x => dvalue_has_dtyp (snd x) (fst x)) a.
  Proof.
    induction 1 as [| x y l l' [E (_ & _ & T)] _ IH]; constructor; auto. now rewrite <- E.
  Qed.

  (** ** The functions on base values

      Each of them is undefined or fails where an argument is poison, a
      pointer or a byte value, and the other base values are refined by
      themselves only.  So the two sides compute the same, or the
      source is cut. *)

  Definition cut {X} (c : EOU X) : Prop :=
    match c with raise_error _ | raise_ub _ => True | _ => False end.

  Lemma eou_rel_cut {X Y} (RR : X -> Y -> Prop) (c' : EOU X) (c : EOU Y) :
    cut c -> eou_rel RR c' c.
  Proof. destruct c; cbn; intros []; constructor. Qed.

  Definition base_fn_rigid (f : pure_base_function) : Prop :=
    forall bs, forallb base_rigid bs = false -> cut (f bs).

  Lemma to_base_spec (vs : list dvalue) :
    (exists s, map_monad dvalue_to_dvalue_base vs = raise_error s)
    \/ (exists bs, map_monad dvalue_to_dvalue_base vs = raise_ret bs
                   /\ vs = List.map DVALUE_Base bs).
  Proof.
    induction vs as [| v vs IH]; cbn; [right; exists []; auto |].
    destruct v; cbn; eauto.
    destruct IH as [[s ->] | (bs & -> & ->)]; cbn; eauto.
  Qed.

  Lemma rigid_same vs' bs :
    Forall2 vref vs' (List.map DVALUE_Base bs) -> forallb base_rigid bs = true ->
    vs' = List.map DVALUE_Base bs.
  Proof.
    revert vs'. induction bs as [| b bs IH]; cbn; intros vs' F R; inversion F; subst; [reflexivity |].
    apply andb_prop in R as [Rb Rbs]. f_equal; [| now apply IH].
    eapply dvalue_refine_rigid; eassumption.
  Qed.

  Lemma llvm_throw_rigid : base_fn_rigid llvm_vellvm_internal_throw.
  Proof. intros [| b bs] R; cbn in *; [discriminate | exact I]. Qed.

  Lemma llvm_assume_rigid : base_fn_rigid llvm_assume.
  Proof.
    intros bs R. unfold llvm_assume.
    destruct bs as [| b [| b0 bs]]; cbn in R; try discriminate; destruct b; cbn in *;
      try discriminate; repeat break_match_goal; exact I.
  Qed.

  (** ** The integer intrinsics *)

  (* where the source's argument has no poison, the target's is the same *)
  Lemma dvalue_to_ival_mono v' v :
    vref v' v ->
    match dvalue_to_ival v with
    | Some IV_Poison | None => True
    | Some i => dvalue_to_ival v' = Some i
    end.
  Proof.
    intros H. destruct v as [b | p fs | a elts].
    - destruct b; cbn; auto.
      now rewrite (dvalue_refine_rigid (b := DVALUE_I sz x) H eq_refl).
    - exact I.
    - destruct a; [| exact I].
      apply dvalue_refine_not_poison in H; [| reflexivity].
      destruct H as (elts' & -> & F). cbn.
      match goal with |- context [fold_right ?g _ elts] => set (stp := g) end.
      induction F as [| x' x l' l Hx _ IH]; cbn [fold_right]; [reflexivity |].
      destruct (fold_right stp (Some (IV_Vector [])) l) as [[] |];
        try rewrite IH; unfold stp; destruct x as [[] | |]; cbn; try exact I;
        rewrite (dvalue_refine_rigid (b := DVALUE_I _ _) Hx eq_refl); reflexivity.
  Qed.

  Lemma dvalues_to_ivals_mono vs' vs ivs :
    Forall2 vref vs' vs ->
    dvalues_to_ivals vs = Some ivs -> existsb is_iv_poison ivs = false ->
    dvalues_to_ivals vs' = Some ivs.
  Proof.
    intros F. revert ivs. induction F as [| v' v l' l Hv _ IH]; intros ivs; cbn; [auto |].
    pose proof (dvalue_to_ival_mono Hv) as M.
    destruct (dvalue_to_ival v) as [i |]; [| discriminate].
    destruct (dvalues_to_ivals l) as [js |]; [| discriminate].
    intros [= <-]; cbn. intros P. apply orb_false_elim in P as [Pi Pis].
    rewrite (IH js eq_refl Pis).
    destruct i; cbn in Pi; try discriminate; now rewrite M.
  Qed.

  (** What a signature has to say of its intrinsic: at these types
      poison is a value of the result type, the arguments are read, and
      where none is poison the intrinsic answers with a value of the
      result type. *)
  Definition sig_sound (sg : intrinsic_sig) (f : int_intrinsic) : Prop :=
    forall t (args : list (dtyp * dvalue)),
      sg t (List.map fst args) = true ->
      Forall (fun x => dvalue_has_dtyp (snd x) (fst x)) args ->
      dtyp_is_empty t = false
      /\ exists ivs, dvalues_to_ivals (List.map snd args) = Some ivs
           /\ (existsb is_iv_poison ivs = false ->
               exists r, f t ivs = Some r /\ dvalue_has_dtyp (ires_to_dvalue r) t).

  (** The same for a function on base values, at floating-point
      types: the arguments are base values, the function answers with
      a value of the result type, and with poison where an argument is
      poison. *)
  Definition base_sound (sg : intrinsic_sig) (f : pure_base_function) : Prop :=
    forall t (args : list (dtyp * dvalue)),
      sg t (List.map fst args) = true ->
      Forall (fun x => dvalue_has_dtyp (snd x) (fst x)) args ->
      exists bs r,
        map_monad dvalue_to_dvalue_base (List.map snd args) = raise_ret bs
        /\ f bs = raise_ret (inr r)
        /\ dvalue_has_dtyp (DVALUE_Base r) t
        /\ (forallb base_rigid bs = false -> r = DVALUE_Poison).

  Lemma to_base_map bs :
    map_monad dvalue_to_dvalue_base (List.map DVALUE_Base bs) = raise_ret bs.
  Proof. induction bs as [| b bs IH]; cbn; [reflexivity | now rewrite IH]. Qed.

  (** ** The signatures are sound *)

  Definition tI (sz : positive) : dtyp := DTYPE_Base (DTYPE_I sz).

  Definition ires_ok (t : dtyp) (r : ires) : Prop := dvalue_has_dtyp (ires_to_dvalue r) t.

  Lemma ires_ok_int sz z : ires_ok (tI sz) (IR_Int sz z).
  Proof. constructor; cbn; [apply Pos.eqb_refl | reflexivity]. Qed.

  Lemma ires_ok_poison t : dtyp_is_empty t = false -> ires_ok t IR_Poison.
  Proof. intros H. now constructor. Qed.

  Lemma ires_ok_overflow sz z o :
    ires_ok (DTYPE_Struct false [tI sz; tI 1]) (IR_Overflow sz z o).
  Proof.
    apply dvalue_is_canonical_sound. cbn. rewrite Pos.eqb_refl. now destruct o.
  Qed.

  Lemma sig_int_inv t sz : sig_int t = Some sz -> t = tI sz.
  Proof. destruct t as [[] | |]; cbn; intros [= <-]; reflexivity. Qed.

  Lemma typed_int_shape v sz :
    dvalue_has_dtyp v (tI sz) ->
    v = DVALUE_Base DVALUE_Poison \/ exists x, v = DVALUE_Base (DVALUE_I sz x).
  Proof.
    intros T. inversion T as [dv t Hb _ | | |]; subst; [| now left].
    destruct dv; cbn in Hb; try discriminate; [| now left].
    apply Pos.eqb_eq in Hb; subst. right. eexists; reflexivity.
  Qed.

  (* an argument at an integer type is read *)
  Lemma typed_int_ival v sz :
    dvalue_has_dtyp v (tI sz) ->
    dvalue_to_ival v = Some IV_Poison \/ exists u, dvalue_to_ival v = Some (IV_Int sz u).
  Proof.
    intros T. destruct (typed_int_shape T) as [-> | [x ->]]; [now left |].
    right. eexists; reflexivity.
  Qed.

  (* so is one at a vector of integers *)
  Lemma typed_vec_ival v k sz :
    dvalue_has_dtyp v (DTYPE_Array true k (tI sz)) ->
    dvalue_to_ival v = Some IV_Poison
    \/ exists l, dvalue_to_ival v = Some (IV_Vector l)
                 /\ length l = N.to_nat k /\ Forall (fun x => fst x = sz) l.
  Proof.
    intros T. inversion T as [| | | a xs k' dt _ _ FA LEN]; subst; [now left |].
    cbn. rewrite <- LEN. clear T LEN.
    match goal with |- context [fold_right ?g _ xs] => set (stp := g) end.
    induction FA as [| x xs Hx _ IH]; cbn [fold_right]; [right; exists []; auto |].
    destruct (typed_int_shape Hx) as [-> | [u ->]]; subst stp.
    - destruct IH as [-> | (l & -> & _)]; cbn; now left.
    - destruct IH as [-> | (l & -> & L & FL)]; cbn; [now left |].
      right. eexists; split; [reflexivity |]. cbn. split; [now rewrite L | now constructor].
  Qed.

  Ltac sig_inv :=
    repeat match goal with
      | H : context [sig_int ?t] |- _ =>
          let E := fresh "E" in
          destruct (sig_int t) eqn:E; [apply sig_int_inv in E; subst t | discriminate]
      | H : (_ && _)%bool = true |- _ => apply andb_prop in H as [? ?]
      | H : Pos.eqb _ _ = true |- _ => apply Pos.eqb_eq in H; subst
      end.

  Ltac typed_args :=
    repeat match goal with
      | H : Forall _ (_ :: _) |- _ => inversion H; clear H; subst
      | H : Forall _ [] |- _ => clear H
      end; cbn [fst snd] in *.

  Ltac read_ints :=
    repeat match goal with
      | H : dvalue_has_dtyp ?v (tI _) |- _ =>
          let u := fresh "u" in
          destruct (typed_int_ival H) as [-> | [u ->]]; clear H
      end.

  (* the arguments are a list of the length the signature asks for,
     each at an integer type *)
  Ltac arity args :=
    do 4 (try (destruct args as [| [? ?] args]; cbn in *; try discriminate;
               try match goal with
                 | H : context [sig_int ?t] |- _ =>
                     is_var t;
                     let E := fresh "E" in
                     destruct (sig_int t) eqn:E;
                     [apply sig_int_inv in E; subst t | discriminate]
                 end; cbn in *;
               (* a width that the signature fixes *)
               try match goal with
                 | H : context [match ?p with xH => _ | _ => _ end] |- _ =>
                     is_var p; destruct p; cbn in *; try discriminate
                 end)).

  Lemma binary_sound g :
    (forall sz a b, ires_ok (tI sz) (g sz a b)) -> sig_sound sig_binary (int_binary g).
  Proof.
    intros G t args SG T. unfold sig_binary in SG.
    destruct (sig_int t) eqn:E; [apply sig_int_inv in E; subst t | discriminate].
    arity args. sig_inv. typed_args. split; [reflexivity |].
    cbn [List.map snd dvalues_to_ivals]. read_ints; eexists; (split; [reflexivity |]);
      cbn; intros P; try discriminate.
    rewrite Pos.eqb_refl. eexists; split; [reflexivity | apply G].
  Qed.

  Lemma overflow_sound g :
    (forall sz a b, ires_ok (DTYPE_Struct false [tI sz; tI 1]) (g sz a b)) ->
    sig_sound sig_overflow (int_binary g).
  Proof.
    intros G t args SG T. unfold sig_overflow in SG.
    destruct t as [| p fs |]; try discriminate. destruct p; try discriminate.
    destruct fs as [| f1 [| f2 [| f3 fs]]]; try discriminate;
      destruct f1 as [[] | |]; try discriminate; destruct f2 as [[] | |]; try discriminate.
    match goal with
    | H : context [match ?p with xH => _ | _ => _ end] |- _ => is_var p; destruct p; try discriminate
    end.
    all: try match goal with
           | H : match ?p with _ => _ end = true |- _ => is_var p; destruct p; discriminate
           end.
    arity args. sig_inv. typed_args. split; [reflexivity |].
    cbn [List.map snd dvalues_to_ivals]. read_ints; eexists; (split; [reflexivity |]);
      cbn; intros P; try discriminate.
    rewrite Pos.eqb_refl. eexists; split; [reflexivity | apply G].
  Qed.

  Lemma flagged_sound g :
    (forall sz a b, ires_ok (tI sz) (g sz a b)) -> sig_sound sig_flagged (int_flagged g).
  Proof.
    intros G t args SG T. unfold sig_flagged in SG.
    destruct (sig_int t) eqn:E; [apply sig_int_inv in E; subst t | discriminate].
    arity args. sig_inv.
    sig_inv. typed_args. split; [reflexivity |].
    cbn [List.map snd dvalues_to_ivals]. read_ints; eexists; (split; [reflexivity |]);
      cbn; intros P; try discriminate.
    eexists; split; [reflexivity | apply G].
  Qed.

  Lemma unary_sound g : sig_sound sig_unary (int_unary g).
  Proof.
    intros t args SG T. unfold sig_unary in SG.
    destruct (sig_int t) eqn:E; [apply sig_int_inv in E; subst t | discriminate].
    arity args. sig_inv. typed_args. split; [reflexivity |].
    cbn [List.map snd dvalues_to_ivals]. read_ints; eexists; (split; [reflexivity |]);
      cbn; intros P; try discriminate.
    eexists; split; [reflexivity | apply ires_ok_int].
  Qed.

  Lemma funnel_sound g : sig_sound sig_funnel (funnel_shift g).
  Proof.
    intros t args SG T. unfold sig_funnel in SG.
    destruct (sig_int t) eqn:E; [apply sig_int_inv in E; subst t | discriminate].
    arity args. sig_inv. typed_args. split; [reflexivity |].
    cbn [List.map snd dvalues_to_ivals]. read_ints; eexists; (split; [reflexivity |]);
      cbn; intros P; try discriminate.
    rewrite Pos.eqb_refl. cbn. eexists; split; [reflexivity | apply ires_ok_int].
  Qed.

  Lemma three_way_sound g : sig_sound sig_three_way (three_way g).
  Proof.
    intros t args SG T. unfold sig_three_way in SG.
    destruct (sig_int t) eqn:E; [apply sig_int_inv in E; subst t | discriminate].
    arity args. sig_inv. typed_args. split; [reflexivity |].
    cbn [List.map snd dvalues_to_ivals]. read_ints; eexists; (split; [reflexivity |]);
      cbn; intros P; try discriminate.
    rewrite Pos.eqb_refl. eexists; split; [reflexivity | apply ires_ok_int].
  Qed.

  Lemma reduce_sound g : sig_sound sig_reduce (vector_reduce g).
  Proof.
    intros t args SG T. unfold sig_reduce in SG.
    destruct (sig_int t) eqn:E; [apply sig_int_inv in E; subst t | discriminate].
    destruct args as [| [t1 v1] rest]; cbn in SG; try discriminate.
    destruct t1 as [| | [] k [[] | |]]; try discriminate.
    destruct rest; try discriminate.
    apply andb_prop in SG as [SZ K]. apply Pos.eqb_eq in SZ; subst.
    apply negb_true_iff, N.eqb_neq in K.
    typed_args. split; [reflexivity |]. cbn [List.map snd dvalues_to_ivals].
    match goal with H : dvalue_has_dtyp _ _ |- _ =>
      destruct (typed_vec_ival (sz := sz) H) as [-> | (l & -> & L & FL)] end;
      eexists; (split; [reflexivity |]); cbn; intros P; try discriminate.
    destruct l as [| [s a] l]; [cbn in L; lia |].
    inversion FL; subst. cbn. eexists; split; [reflexivity | apply ires_ok_int].
  Qed.

  Ltac int_sound :=
    first [ apply unary_sound | apply funnel_sound | apply three_way_sound | apply reduce_sound
          | apply binary_sound; intros; repeat break_match_goal;
            first [apply ires_ok_int | now apply ires_ok_poison]
          | apply overflow_sound; intros; apply ires_ok_overflow
          | apply flagged_sound; intros; cbv zeta; repeat break_match_goal;
            first [apply ires_ok_int | now apply ires_ok_poison] ].

  (* every integer intrinsic of the table, with the signature it has
     there *)
  Definition family_sound (fam : intrinsic_family) : Prop :=
    match fam with
    | Intr_int sg f => sig_sound sg f
    | _ => True
    end.

  Lemma intrinsic_table_sound : Forall (fun x => family_sound (snd x)) intrinsic_table.
  Proof.
    unfold intrinsic_table. repeat (apply Forall_cons; [| ]). all: try apply Forall_nil.
    all: cbn [snd family_sound]. all: first [exact I | int_sound].
  Qed.

  Lemma lookup_intrinsic_sound name fam :
    lookup_intrinsic name = Some fam -> family_sound fam.
  Proof.
    unfold lookup_intrinsic. destruct (strip_prefix "llvm." name) as [name' |].
    - destruct (find _ intrinsic_table) as [[[n o] fam'] |] eqn:FD; cbn; [| discriminate].
      intros [= <-]. apply find_some in FD as [IN _].
      exact (proj1 (Forall_forall _ _) intrinsic_table_sound _ IN).
    - repeat break_match_goal; intros [= <-]; exact I.
  Qed.

  (** ** The floating-point intrinsics *)

  Lemma typed_fp_shape v t k :
    sig_fp t = Some k -> dvalue_has_dtyp v t ->
    v = DVALUE_Base DVALUE_Poison
    \/ (if k then exists d, v = DVALUE_Base (DVALUE_Double d)
              else exists d, v = DVALUE_Base (DVALUE_Float d)).
  Proof.
    intros K T. destruct t as [[| | | | [] | | | | | |] | |]; cbn in K; try discriminate;
      injection K as <-; (inversion T as [dv t Hb _ | | |]; subst; [| now left]);
      destruct dv; cbn in Hb; try discriminate; first [now left | right; eexists; reflexivity].
  Qed.

  Lemma sig_fp_typed t k (b : dvalue_base) :
    sig_fp t = Some k ->
    (b = DVALUE_Poison
     \/ (if k then exists d, b = DVALUE_Double d else exists d, b = DVALUE_Float d)) ->
    dvalue_has_dtyp (DVALUE_Base b) t.
  Proof.
    intros K H. destruct t as [[| | | | [] | | | | | |] | |]; cbn in K; try discriminate;
      injection K as <-; destruct H as [-> | [d ->]]; now constructor.
  Qed.

  Ltac fp_args SG args :=
    do 3 (try (destruct args as [| [? ?] args]; cbn in SG; try discriminate;
               try match type of SG with
                 | context [sig_fp ?t] =>
                     is_var t; let K := fresh "K" in
                     destruct (sig_fp t) eqn:K; [| discriminate]
                 end; cbn in SG)).

  Ltac fp_shapes :=
    repeat match goal with
      | H : (_ && _)%bool = true |- _ => apply andb_prop in H as [? ?]
      | H : Bool.eqb _ _ = true |- _ => apply Bool.eqb_prop in H; subst
      | K : sig_fp ?t = Some ?k, T : dvalue_has_dtyp ?v ?t |- _ =>
          let S := fresh "S" in
          destruct (typed_fp_shape K T) as [-> | S]; clear T;
          [| try (is_var k; destruct k); cbn in S; destruct S as [? ->]]
      end.

  Ltac fp_done K :=
    do 2 eexists; split; [reflexivity |]; cbn; split; [reflexivity |];
    split; [apply (sig_fp_typed _ K); first [now left | right; eexists; reflexivity]
           | cbn; intros; first [reflexivity | discriminate]].

  Lemma llvm_fabs_sound : base_sound sig_fp_unary llvm_fabs.
  Proof.
    intros t args SG T. unfold sig_fp_unary in SG.
    destruct (sig_fp t) as [k |] eqn:K; [| discriminate].
    fp_args SG args. typed_args. fp_shapes; fp_done K.
  Qed.

  Lemma llvm_maxnum_sound : base_sound sig_fp_binary llvm_maxnum.
  Proof.
    intros t args SG T. unfold sig_fp_binary in SG.
    destruct (sig_fp t) as [k |] eqn:K; [| discriminate].
    fp_args SG args. typed_args. fp_shapes; fp_done K.
  Qed.

  Lemma llvm_minimum_sound : base_sound sig_fp_binary llvm_minimum.
  Proof.
    intros t args SG T. unfold sig_fp_binary in SG.
    destruct (sig_fp t) as [k |] eqn:K; [| discriminate].
    fp_args SG args. typed_args. fp_shapes; fp_done K.
  Qed.

End Intrinsics.

(* a computation related to itself, where its results are *)
Lemma eou_rel_same {X} (RR : X -> X -> Prop) (c : EOU X) :
  (forall x, c = raise_ret x -> RR x x) -> eou_rel RR c c.
Proof. intros H. destruct c; constructor. now apply H. Qed.

From Vellvm Require Import Theory.RefTotal.
Section IntrinsicsK.
  Context {Pa : Params}.
  Variable K : world.
  Context {KL : world_laws K}.


  Abbreviation mtop := (mono_topK K).
  Abbreviation np := dvalue_no_provenance.
  Abbreviation Ev := (@MCFGEtop Pa).
  Abbreviation Br := (@DrawB Pa).

  (** ** A result that holds no pointer is related to itself *)

  Definition np_res (x : dvalue + dvalue) : Prop :=
    match x with inl e => np e = true | inr v => np v = true end.

  Lemma ret_to_np t (x : dvalue + dvalue) w : np_res x -> ret_to (RP K w) t x x.
  Proof.
    destruct x as [e | v]; cbn; intros H; [now apply np_vref |].
    split; [now apply np_vref | auto].
  Qed.

  Lemma ires_np r : np (ires_to_dvalue r) = true.
  Proof. destruct r; reflexivity. Qed.

  (** ** The functions on base values *)

  Lemma pure_base_to_pure_monoK (f : pure_base_function) t args' args w :
    base_fn_rigid f ->
    (forall bs r, f bs = raise_ret r ->
             match r with inl b | inr b => dvalue_base_no_provenance b = true end) ->
    Forall2 (vref (RP K w)) args' args ->
    eou_rel (ret_to (RP K w) t) (pure_base_to_pure f args') (pure_base_to_pure f args).
  Proof.
    intros Hf NP F. unfold pure_base_to_pure.
    destruct (to_base_spec args) as [[s ->] | (bs & EQ & ->)]; [constructor |].
    destruct (forallb base_rigid bs) eqn:R.
    - rewrite (rigid_same _ F R). apply eou_rel_same. intros x. rewrite to_base_map. cbn.
      destruct (f bs) as [| | | r] eqn:E; cbn; try discriminate.
      pose proof (NP _ _ E) as HN.
      destruct r as [b | b]; cbn; intros [= <-]; apply ret_to_np; exact HN.
    - apply eou_rel_cut. rewrite EQ. cbn.
      specialize (Hf bs R). destruct (f bs); cbn in *; auto; contradiction.
  Qed.

  Lemma llvm_throw_np bs r :
    llvm_vellvm_internal_throw bs = raise_ret r ->
    match r with inl b | inr b => dvalue_base_no_provenance b = true end.
  Proof. destruct bs; cbn; [intros [= <-]; reflexivity | discriminate]. Qed.

  Lemma llvm_assume_np bs r :
    llvm_assume bs = raise_ret r ->
    match r with inl b | inr b => dvalue_base_no_provenance b = true end.
  Proof.
    unfold llvm_assume. repeat break_match_goal; cbn; try discriminate.
    intros [= <-]. reflexivity.
  Qed.

  (** ** The integer intrinsics *)

  Lemma at_sig_monoK sg (f : pure_function) t args' args w :
    targs (RP K w) args' args ->
    (sg t (List.map fst args) = true ->
     eou_rel (ret_to (RP K w) t) (f (List.map snd args')) (f (List.map snd args))) ->
    eou_rel (ret_to (RP K w) t)
      (at_sig sg t (List.map fst args') f (List.map snd args'))
      (at_sig sg t (List.map fst args) f (List.map snd args)).
  Proof.
    intros A H. unfold at_sig. rewrite (targs_fst A).
    destruct (sg t (List.map fst args)); [auto | constructor].
  Qed.

  Lemma llvm_int_intrinsic_monoK sg f t args' args w :
    sig_sound sg f ->
    targs (RP K w) args' args ->
    sg t (List.map fst args) = true ->
    eou_rel (ret_to (RP K w) t)
      (llvm_int_intrinsic f t (List.map snd args')) (llvm_int_intrinsic f t (List.map snd args)).
  Proof.
    intros S A SG.
    destruct (S t args SG (targs_typed A)) as (NE & ivs & EQ & R).
    rewrite <- (targs_fst A) in SG.
    destruct (S t args' SG (targs_typed' A)) as (_ & ivs' & EQ' & R').
    assert (TP : dvalue_has_dtyp (DVALUE_Base DVALUE_Poison) t) by now constructor.
    unfold llvm_int_intrinsic. rewrite EQ.
    destruct (existsb is_iv_poison ivs) eqn:P.
    - (* the source answers poison *)
      rewrite EQ'. destruct (existsb is_iv_poison ivs') eqn:P'.
      + constructor. apply ret_to_np. reflexivity.
      + destruct (R' eq_refl) as (r & -> & T). constructor. cbn. apply vat_ref_to.
        repeat split; auto. constructor.
    - (* no poison in the source: the same arguments *)
      rewrite (dvalues_to_ivals_mono (targs_snd A) EQ P), P.
      apply eou_rel_same. intros x.
      destruct (f t ivs); cbn; [| discriminate].
      intros [= <-]. apply ret_to_np. apply ires_np.
  Qed.

  (** ** The floating-point intrinsics: a result at a floating-point
      type holds no pointer *)

  Lemma pure_base_sound_monoK sg f t args' args w :
    base_sound sg f ->
    (forall t tys, sg t tys = true -> exists k, sig_fp t = Some k) ->
    targs (RP K w) args' args ->
    sg t (List.map fst args) = true ->
    eou_rel (ret_to (RP K w) t)
      (pure_base_to_pure f (List.map snd args')) (pure_base_to_pure f (List.map snd args)).
  Proof.
    intros S FP A SG. pose proof (targs_snd A) as F.
    destruct (FP _ _ SG) as [k HK].
    destruct (S t args SG (targs_typed A)) as (bs & r & EQ & FR & T & P).
    rewrite <- (targs_fst A) in SG.
    destruct (S t args' SG (targs_typed' A)) as (bs' & r' & EQ' & FR' & T' & _).
    unfold pure_base_to_pure. rewrite EQ, EQ'. cbn.
    destruct (forallb base_rigid bs) eqn:R.
    - destruct (to_base_spec (List.map snd args)) as [[s E] | (bs0 & E & EM)];
        rewrite E in EQ; [discriminate | injection EQ as ->].
      rewrite EM in F. rewrite (rigid_same _ F R), to_base_map in EQ'.
      injection EQ' as ->. rewrite FR. constructor. apply ret_to_np. cbn.
      destruct (typed_fp_shape HK T) as [[= ->] | S']; [reflexivity |].
      destruct k; destruct S' as [d [= ->]]; reflexivity.
    - specialize (P eq_refl); subst r. rewrite FR, FR'. constructor. cbn. apply vat_ref_to.
      repeat split; auto. constructor.
  Qed.

  Lemma sig_fp_unary_fp t tys : sig_fp_unary t tys = true -> exists k, sig_fp t = Some k.
  Proof. unfold sig_fp_unary. destruct (sig_fp t); [eauto | discriminate]. Qed.

  Lemma sig_fp_binary_fp t tys : sig_fp_binary t tys = true -> exists k, sig_fp t = Some k.
  Proof. unfold sig_fp_binary. destruct (sig_fp t); [eauto | discriminate]. Qed.

  (** ** [va_start], [va_copy], [va_end] *)

  Lemma top_loadK dt a' a w :
    vref (RP K w) a' a ->
    mtop (ref_toK K dt) w (load (E := Ev) (B := Br) dt a') (load (E := Ev) (B := Br) dt a).
  Proof.
    intros H. unfold load, CTree.trigger. tevent. intros x. apply (ref_total' (K := K)).
  Qed.

  Lemma top_storeK dt a' a v' v w :
    vref (RP K w) a' a -> vat (RP K w) dt v' v ->
    mtop (fun _ => unit_rel) w
      (store (E := Ev) (B := Br) dt a' v') (store (E := Ev) (B := Br) dt a v).
  Proof.
    intros H H'. destruct H' as (HR & HT' & HT). unfold store, CTree.trigger. tevent.
    - repeat split; auto.
    - intros x. apply (unit_total (KL := KL)).
  Qed.

  Lemma top_ubK {X Y} (RR : K -> rel X Y) (t : MCFGtop X) s w :
    mtop RR w t (raiseUB (E := Ev) (B := Br) s).
  Proof. unfold raiseUB, trigger_cast'. apply wsimK_ub_vis. exact I. Qed.

  Lemma ret_noneK t w :
    mtop (ret_toK K t) w (Ret (inr (DVALUE_Base DVALUE_None)) : MCFGtop (dvalue + dvalue))
                         (Ret (inr (DVALUE_Base DVALUE_None))).
  Proof. tret. apply ret_to_np. reflexivity. Qed.

  Lemma llvm_va_start_monoK t args' args va' va w :
    Forall2 (vref (RP K w)) args' args -> optp (RP K w) va' va ->
    mtop (ret_toK K t) w
      (llvm_va_start (E := Ev) (B := Br) args' va') (llvm_va_start (E := Ev) (B := Br) args va).
  Proof.
    intros F Hva. unfold llvm_va_start.
    destruct F as [| a' a l' l Ha F]; [apply mono_topK_fail |].
    destruct F; [| apply mono_topK_fail].
    destruct va' as [p' |], va as [p |]; cbn in Hva; try contradiction; [| apply mono_topK_fail].
    assert (ST : mtop (ret_toK K t) w
              (store (E := Ev) (B := Br) DTYPE_Pointer a' (DVALUE_Base (DVALUE_Pointer p'));;
               Ret (inr (DVALUE_Base DVALUE_None)))
              (store (E := Ev) (B := Br) DTYPE_Pointer a (DVALUE_Base (DVALUE_Pointer p));;
               Ret (inr (DVALUE_Base DVALUE_None)))).
    { tbind.
      - apply top_storeK; [exact Ha |].
        repeat split; [now repeat constructor | now constructor | now constructor].
      - intros ? ? ? _ _. apply ret_noneK. }
    destruct a as [[] | |]; try apply top_ubK;
      (destruct a' as [[] | |]; try exact ST;
       pose proof (dvalue_refine_is_poison Ha eq_refl); discriminate).
  Qed.

  Lemma llvm_va_copy_monoK t args' args va' va w :
    Forall2 (vref (RP K w)) args' args ->
    mtop (ret_toK K t) w
      (llvm_va_copy (E := Ev) (B := Br) args' va') (llvm_va_copy (E := Ev) (B := Br) args va).
  Proof.
    intros F. unfold llvm_va_copy.
    destruct F as [| d' d l' l Hd F]; [apply mono_topK_fail |].
    destruct F as [| s' s l1' l1 Hs F]; [apply mono_topK_fail |].
    destruct F; [| apply mono_topK_fail].
    tbind; [apply top_loadK; exact Hs |]. tnext v' v Hv.
    tbind.
    { tlift (fun w => vat (RP K w) (DTYPE_Base DTYPE_Pointer)).
      apply assert_typed_testK. exact Hv. }
    tnext u' u Hu.
    tbind; [now apply top_storeK |].
    intros ? ? ? _ _. apply ret_noneK.
  Qed.

  Lemma llvm_va_end_monoK t args' args va' va w :
    mtop (ret_toK K t) w
      (llvm_va_end (E := Ev) (B := Br) args' va') (llvm_va_end (E := Ev) (B := Br) args va).
  Proof. unfold llvm_va_end. apply ret_noneK. Qed.

  (** ** The handler *)

  Lemma family_monoK t fam f args' args va' va w :
    family_sound fam ->
    intrinsic_semantics (E := Ev) (B := Br) t (List.map fst args') fam = Some f ->
    targs (RP K w) args' args -> optp (RP K w) va' va ->
    exists g,
      intrinsic_semantics (E := Ev) (B := Br) t (List.map fst args) fam = Some g
      /\ mtop (ret_toK K t) w (f (List.map snd args') va') (g (List.map snd args) va).
  Proof.
    intros FS EQ A Hva. pose proof (targs_snd A) as S.
    destruct fam; cbn in EQ |- *; try discriminate; injection EQ as <-;
      eexists; (split; [reflexivity |]);
      try (unfold pure_base_to_semantic, pure_to_semantic; apply mono_topK_lift).
    - apply at_sig_monoK; [exact A | intros SG].
      eapply llvm_int_intrinsic_monoK; [exact FS | exact A | exact SG].
    - apply at_sig_monoK; [exact A | intros SG].
      eapply pure_base_sound_monoK;
        [apply llvm_fabs_sound | apply sig_fp_unary_fp | exact A | exact SG].
    - apply at_sig_monoK; [exact A | intros SG].
      eapply pure_base_sound_monoK;
        [apply llvm_maxnum_sound | apply sig_fp_binary_fp | exact A | exact SG].
    - apply at_sig_monoK; [exact A | intros SG].
      eapply pure_base_sound_monoK;
        [apply llvm_minimum_sound | apply sig_fp_binary_fp | exact A | exact SG].
    - apply pure_base_to_pure_monoK; [apply llvm_throw_rigid | apply llvm_throw_np | exact S].
    - apply pure_base_to_pure_monoK; [apply llvm_assume_rigid | apply llvm_assume_np | exact S].
    - now apply llvm_va_start_monoK.
    - apply llvm_va_end_monoK.
    - now apply llvm_va_copy_monoK.
  Qed.

  (** ** The pass *)

  Ltac split_top e :=
    destruct e as [e | [e | [e | [[e | e] | [e | [e | [e | [e | e]]]]]]]].

  (* every answer to the target is related to one to the source, in a
     later world *)
  Lemma ans_top_totalK A B (e : Ev A) (f : Ev B) w :
    askK K w e f -> forall x, exists y w', ext K w w' /\ ansK K w' e f x y.
  Proof.
    unfold askK, ansK.
    intros H. split_top e; split_top f; cbn in H; try contradiction;
      destruct e, f; cbn in H |- *; try contradiction; intros x;
      first [ destruct x; fail
            | apply (ref_total' (K := K))
            | apply (ret_to_total (K := K))
            | apply (optv_total (K := K))
            | apply (vref_total (K := K))
            | apply (unit_total (KL := KL))
            | apply (gref_totalK (KL := KL)), (ref_totalK (K := K))
            | idtac ].
    - destruct x as [u v0].
      destruct (ref_total' (K := K) w t0 v0) as (y & w' & EX & HR).
      exists (u, y), w'. cbn. destruct H as (_ & -> & _). auto.
    - destruct t; [apply (ref_total' (K := K)) | apply (vref_total (K := K))].
    - exists x, w. split; [apply (ext_refl KL) | reflexivity].
  Qed.

  (* an event that the pass leaves in the tree *)
  Lemma pass_monoK A B (e : Ev A) (f : Ev B) w :
    askK K w e f ->
    mtop (fun w' => ansK K w' e f) w (CTree.trigger (B := Br) e) (CTree.trigger (B := Br) f).
  Proof.
    intros H. unfold CTree.trigger. apply mono_topK_vis.
    - exact H.
    - exact (ans_top_totalK _ _ _ H).
    - intros w' x y _ Hxy. tret. exact Hxy.
  Qed.

  Theorem handle_intrinsics_monoK A B (e : IntrinsicE A) (f : IntrinsicE B) w :
    ask_Intrinsic (RP K w) e f ->
    mtop (fun w' => ans_Intrinsic (RP K w') e f) w
      (handle_intrinsics (E := Ev) (B := Br) e) (handle_intrinsics (E := Ev) (B := Br) f).
  Proof.
    intros H. destruct e as [t fn args' va'], f as [t0 fn0 args va].
    cbn in H. destruct H as (-> & -> & A & Hva).
    cbn -[named_intrinsic_semantics]. unfold named_intrinsic_semantics.
    destruct (lookup_intrinsic fn0) as [fam |] eqn:LK.
    - pose proof (lookup_intrinsic_sound _ LK) as FS.
      destruct (intrinsic_semantics t0 (List.map fst args') fam) as [h |] eqn:SEM.
      + destruct (@family_monoK _ _ _ _ _ _ _ _ FS SEM A Hva) as (g & EG & M).
        match goal with
        | |- context [match ?x with Some _ => _ | None => _ end] =>
            destruct x as [g' |] eqn:SEM'
        end.
        * injection EG as ->. exact M.
        * discriminate EG.
      + assert (N : intrinsic_semantics (E := Ev) (B := Br) t0 (List.map fst args) fam = None)
          by (destruct fam; cbn in SEM |- *; (discriminate || reflexivity)).
        rewrite N. cbn.
        apply (pass_monoK (inr1 (inl1 (Intrinsic t0 fn0 args' va')))
                          (inr1 (inl1 (Intrinsic t0 fn0 args va)))).
        unfold askK. cbn. auto.
    - cbn.
      apply (pass_monoK (inr1 (inl1 (Intrinsic t0 fn0 args' va')))
                        (inr1 (inl1 (Intrinsic t0 fn0 args va)))).
      unfold askK. cbn. auto.
  Qed.

  Theorem intrinsics_handlers_monoK A B (e : Ev A) (f : Ev B) w :
    askK K w e f ->
    mtop (fun w' => ansK K w' e f) w (interp_intrinsics_h Br e) (interp_intrinsics_h Br f).
  Proof.
    intros H. pose proof (pass_monoK _ _ _ H) as PASS.
    destruct e as [e | [e | e]]; destruct f as [f | [f | f]];
      cbn in H; try contradiction; try exact PASS.
    exact (handle_intrinsics_monoK e f w H).
  Qed.

  (** The pass: trees related before it are related after it, at the
      same world, and still with [Logic.eq] for the order of worlds,
      since the states are yet to be interpreted. *)
  Theorem interp_intrinsics_monoK {X Y} (RR : K -> rel X Y) w (t : MCFGtop X) (s : MCFGtop Y) :
    mtop RR w t s ->
    mtop RR w (interp_intrinsics t) (interp_intrinsics s).
  Proof.
    unfold mono_topK, interp_intrinsics. intros SIM.
    eapply (@wsimK_interp _ _ _ _ _ _ _ _ _ _ _ _ _ Logic.eq)
      with (L1 := KL_top K RR) (oom1 := @oom_top Pa) (ub1 := @ub_top Pa);
      [.. | exact SIM].
    - intros ?; reflexivity.
    - intros ? ? ? -> ->; reflexivity.
    - auto.
    - intros w1 Z Z' e f HA.
      change (mtop (fun w' x y => ext K w1 w' /\ ansK K w' e f x y) w1
                (interp_intrinsics_h Br e) (interp_intrinsics_h Br f)).
      tweaken; [| exact (intrinsics_handlers_monoK e f w1 HA)].
      intros w' x y EX HXY. split; [exact EX | exact HXY].
    - intros Z e O. split_top e; try contradiction.
      apply ooms_vis; [exact I | auto].
    - intros Z e U. split_top e; try contradiction.
      all: apply reaches_ub_vis; exact I.
  Qed.

End IntrinsicsK.
