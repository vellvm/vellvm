(** * The handler of the intrinsics is monotone: the signatures

    What the proof that the pass of the intrinsics is monotone
    (Theory/IntrinsicsMonotoneK.v) uses that says nothing of a world.
    An intrinsic is defined at the types of its signature and fails at
    the others before it looks at an argument ([at_sig]).  At its
    signature it does not fail, and a poison argument makes the result
    poison: that is what each signature is shown to say of its
    intrinsic ([sig_sound], [base_sound]). *)

From Stdlib Require Import Program.Equality List String ZArith Lia Bool.

From CTree Require Import
  CTree Eq Eq.WSim Interp.Fold Interp.Recursion Interp.WSimInterp Interp.WSimTranslate Interp.WSimRec.

From ITree Require Import Basics.Basics.

From Vellvm Require Import
  Theory.EOURel Utils.Tactics
  Utils Syntax Params EOU
  Semantics.DynamicValues Semantics.LLVMEvents Semantics.Handlers
  Semantics.IntrinsicsDefinitions
  Semantics.Denotation Semantics.InterpretationStack
  Theory.Refinement.InterpRefinement
  Theory.ValueRefinement Theory.DenotationRelations Theory.DenotationRules
  Theory.ExpMonotone.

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
