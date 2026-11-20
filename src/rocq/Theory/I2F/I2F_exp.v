From Equations Require Import Equations.

From Stdlib Require Import Lia Logic.ProofIrrelevance.

From ExtLib Require Import Structures.Monads.

From ITree Require Import
  ITree Eq HeterogeneousRelations.
From Vellvm Require Import
  Utils
  Syntax
  Semantics
  VellvmIntegers
  Integers
  Interfaces.IPtr
  Interfaces.Params
  Implementations.Pointer
  Implementations.Provenance
  Implementations.IPtrInfinite
  Implementations.IPtrFinite
  Implementations.Memory
  Implementations.ParamsV.

From Vellvm Require Import
  Utils.rutt_cutoff
  Theory.MemoryBytesFacts
  Theory.I2F.Refinement.


Ltac rstep :=
  first [apply ruttc_trigger; eauto 10; try easy |
          apply ruttc_trigger_cast |
          apply ruttc_ret; eauto 10 
    ].
Tactic Notation "rbind" uconstr(x) := eapply ruttc_bind with (RR := x).
Tactic Notation "erbind" := eapply ruttc_bind.
Hint Resolve ruttc_ret ruttc_trigger : core.
Hint Unfold I2F_refine_MCFG : core.
Hint Unfold I2F_refine : core.
Hint Unfold I2F_Addr: core.
Hint Unfold I2F_Iptr : core.
Hint Transparent dvp : core.
Ltac cbnn := cbn; unfold resum, ReSum_id, id_, Id_IFun.
Tactic Notation "cbnn" "in" ident(h) :=
  cbn in h; unfold resum, ReSum_id, id_, Id_IFun in h.

(** [refine_dvalue_base_map] is [refine_dvalue_base_map_gen]
      (Refinement.v) at the MCFG signature. *)
Lemma refine_dvalue_base_map t1 t2 :
  I2F_refine_MCFG I2F_dvalue_base t1 t2 ->
  I2F_refine_MCFG I2F_dvalue (ITree.map DVALUE_Base t1) (ITree.map DVALUE_Base t2).
Proof. apply refine_dvalue_base_map_gen. Qed.

Hint Resolve refine_dvalue_base_map : core.

(** * Unfolding [freeze]

    [freeze] is a [Definition] whose body is one outer [fix] over the
    [dvalue] with two inner loops over the fields / elements. Reasoning
    about it by [cbn] would splice the whole outer [fix] into every goal
    (and leave the recursive calls unfolded, so no induction hypothesis
    applies). Instead we name the two inner loops here --- [freeze_fields]
    and [freeze_elts], phrased in terms of [freeze] itself --- and give
    the unfolding equations, each of which holds by conversion. All of
    [freeze]/[freeze_base]'s arguments are supplied explicitly: with a
    [Params] that is a section *variable*, resolution of the [-<]
    instances in this file's import environment diverges.

    [reflexivity] diverges on these goals for the same reason, so each
    proof hands the conversion check the right-hand side directly. *)
Section FreezeUnfold.
  Variable Pa : Params.
  Variable E : Type -> Type.
  Variables (HD : @DrawE Pa -< E) (HF : FailureE -< E) (HO : OOME -< E) (HU : UBE -< E).

  Local Abbreviation FRZ := (@freeze Pa E HD HF HO HU).
  Local Abbreviation FRZB := (@freeze_base Pa E HD HF HO HU).
  Local Abbreviation RAISE := (@raise E _ HF).
  Local Abbreviation MISMATCH := "freeze_fields: mismatched field types and values".

  (** The [DVALUE_Struct] loop: walks the values and the field types in
      lockstep, accumulating in reverse. *)
  Definition freeze_fields : list dvalue -> list dtyp -> list dvalue -> itree E (list dvalue) :=
    fix loop (dvs : list dvalue) (dts : list dtyp) (acc : list dvalue) : itree E (list dvalue) :=
      match dts, dvs with
      | [], [] => ret (rev_append acc [])
      | t::ts, v::vs => v <- FRZ t v ;; loop vs ts (v :: acc)
      | _, _ => RAISE MISMATCH
      end.

  (** The [DVALUE_Array] loop: same, at a single element type. *)
  Definition freeze_elts (t : dtyp) : list dvalue -> list dvalue -> itree E (list dvalue) :=
    fix loop (dvs : list dvalue) (acc : list dvalue) : itree E (list dvalue) :=
      match dvs with
      | [] => ret (rev_append acc [])
      | v::vs => v <- FRZ t v ;; loop vs (v :: acc)
      end.

  Lemma freeze_Base_eq : forall (dt:dtyp) (v : @dvalue_base Pa),
      FRZ dt (DVALUE_Base v) = FRZB dt v.
  Proof. intros dt v; exact (@eq_refl _ (FRZB dt v)). Qed.

  Lemma freeze_Struct_eq : forall (b:bool) (fields : list (@dvalue Pa)) (dt:dtyp),
      FRZ dt (DVALUE_Struct b fields) =
        match dt with
        | DTYPE_Struct p dts => val <- freeze_fields fields dts [] ;; ret (DVALUE_Struct p val)
        | _ => RAISE "freeze: type mismatch non-struct type"
        end.
  Proof.
    intros b fields dt.
    exact (@eq_refl _ (match dt with
        | DTYPE_Struct p dts => val <- freeze_fields fields dts [] ;; ret (DVALUE_Struct p val)
        | _ => RAISE "freeze: type mismatch non-struct type" end)).
  Qed.

  Lemma freeze_Array_eq : forall (b:bool) (elts : list (@dvalue Pa)) (dt:dtyp),
      FRZ dt (DVALUE_Array b elts) =
        match dt with
        | DTYPE_Array v sz t => val <- freeze_elts t elts [] ;; ret (DVALUE_Array v val)
        | _ => RAISE "freeze: type mismatch non-array type"
        end.
  Proof.
    intros b elts dt.
    exact (@eq_refl _ (match dt with
        | DTYPE_Array v sz t => val <- freeze_elts t elts [] ;; ret (DVALUE_Array v val)
        | _ => RAISE "freeze: type mismatch non-array type" end)).
  Qed.

  Lemma freeze_fields_nil : forall acc, freeze_fields [] [] acc = ret (rev_append acc []).
  Proof. intros acc; exact (@eq_refl _ (ret (rev_append acc []))). Qed.

  Lemma freeze_fields_nil_cons : forall t ts acc, freeze_fields [] (t::ts) acc = RAISE MISMATCH.
  Proof. intros; exact (@eq_refl _ (RAISE MISMATCH)). Qed.

  Lemma freeze_fields_cons_nil : forall v vs acc, freeze_fields (v::vs) [] acc = RAISE MISMATCH.
  Proof. intros; exact (@eq_refl _ (RAISE MISMATCH)). Qed.

  Lemma freeze_fields_cons : forall v vs t ts acc,
      freeze_fields (v::vs) (t::ts) acc = x <- FRZ t v ;; freeze_fields vs ts (x :: acc).
  Proof. intros; exact (@eq_refl _ (x <- FRZ t v ;; freeze_fields vs ts (x :: acc))). Qed.

  Lemma freeze_elts_nil : forall t acc, freeze_elts t [] acc = ret (rev_append acc []).
  Proof. intros t acc; exact (@eq_refl _ (ret (rev_append acc []))). Qed.

  Lemma freeze_elts_cons : forall t v vs acc,
      freeze_elts t (v::vs) acc = x <- FRZ t v ;; freeze_elts t vs (x :: acc).
  Proof. intros; exact (@eq_refl _ (x <- FRZ t v ;; freeze_elts t vs (x :: acc))). Qed.

End FreezeUnfold.

Arguments freeze_fields {Pa E HD HF HO HU}.
Arguments freeze_elts {Pa E HD HF HO HU}.


(** ** Per-bit freeze of a byte value

    [freeze_base] freezes a [BYTE_Mixed] bit by bit ([freeze_mixed_bits]);
    the replacement bits come from one [draw] at an integer type.  Related
    bit lists have the same shape bit for bit, so every test
    [freeze_mixed_bits] makes comes out the same on both sides. *)
Lemma I2F_freeze_bits z : forall bits bits' i,
    Forall2 I2F_memory_bit bits bits' ->
    Forall2 I2F_memory_bit (freeze_bits z i bits) (freeze_bits z i bits').
Proof.
  intros bits bits' i F; revert i.
  induction F as [| b b' bs bs' Hb F IH]; intros i; cbn [freeze_bits]; [constructor |].
  inversion Hb; subst; constructor; auto; constructor; auto.
Qed.

Lemma I2F_existsb_poison_bits bits bits' :
  Forall2 I2F_memory_bit bits bits' ->
  existsb is_poison_bit bits = existsb is_poison_bit bits'.
Proof.
  intros F; induction F as [| b b' bs bs' Hb F IH]; cbn; auto.
  inversion Hb; subst; cbn; auto.
Qed.

Lemma I2F_forallb_int_bits bits bits' :
  Forall2 I2F_memory_bit bits bits' ->
  forallb is_int_bit bits = forallb is_int_bit bits'.
Proof.
  intros F; induction F as [| b b' bs bs' Hb F IH]; cbn; auto.
  inversion Hb; subst; cbn; auto.
Qed.

Lemma I2F_int_bits_to_Z bits bits' :
  Forall2 I2F_memory_bit bits bits' ->
  int_bits_to_Z bits = int_bits_to_Z bits'.
Proof.
  intros F; induction F as [| b b' bs bs' Hb F IH]; cbn; auto.
  inversion Hb; subst; cbn; now rewrite IH.
Qed.

(* related draws at an integer type supply the same replacement bits *)
Lemma I2F_draw_Z (r1 : @dvalue PInf) (r2 : @dvalue PFin) :
  I2F_dvalue r1 r2 ->
  match r1 with DVALUE_Base (DVALUE_I _ i) => unsigned i | _ => 0%Z end
  = match r2 with DVALUE_Base (DVALUE_I _ i) => unsigned i | _ => 0%Z end.
Proof.
  intros HR; inversion HR as [b1 b2 HB | |]; subst; try reflexivity.
  inversion HB; subst; reflexivity.
Qed.

Lemma I2F_freeze_mixed_bits sz z1 z2 bits bits' :
  z1 = z2 ->
  Forall2 I2F_memory_bit bits bits' ->
  I2F_dvalue_bv (@freeze_mixed_bits PInf sz z1 bits) (@freeze_mixed_bits PFin sz z2 bits').
Proof.
  intros <- F; unfold freeze_mixed_bits.
  pose proof (I2F_freeze_bits z1 0 F) as F'.
  rewrite (I2F_forallb_int_bits F'), (I2F_int_bits_to_Z F').
  destruct (forallb is_int_bit (freeze_bits z1 0 bits')); constructor; auto.
Qed.

(* keep [freeze_mixed_bits] folded under [cbn] so [I2F_freeze_mixed_bits] applies *)
#[local] Arguments freeze_mixed_bits : simpl never.

(** Generic [freeze]/[freeze_base], parameterized over the single event
      they trigger: [draw]. The MCFG and CFG instances then differ only in
      the [draw]-refinement fed in ([I2F_draw_MCFG] / [I2F_draw_CFG]). *)
Lemma I2F_freeze_base_gen {E1 E2}
  `{@DrawE PInf -< E1} `{FailureE -< E1} `{OOME -< E1} `{UBE -< E1}
  `{@DrawE PFin -< E2} `{FailureE -< E2} `{OOME -< E2} `{UBE -< E2}
  {Rcutl : pred1 E1} {Rcutr : pred1 E2}
  {REv : prerel E1 E2} {RAns : postrel E1 E2}
  (Hdraw : forall dt, ruttc Rcutl Rcutr REv RAns I2F_dvalue (draw dt) (draw dt))
  (dt:dtyp) (a : @dvalue_base PInf) (b : @dvalue_base PFin) :
  I2F_dvalue_base a b ->
  ruttc Rcutl Rcutr REv RAns I2F_dvalue (freeze_base dt a) (freeze_base dt b).
Proof.
  intros HDV; destruct HDV as [| | | | | | | sz bv bv' HBV]; cbn;
    try solve [ apply ruttc_ret; auto
              | apply refine_dvalue_base_map_gen; apply ruttc_ret; auto
              | apply Hdraw ].
  (* [DVALUE_B]: only a [BYTE_Mixed] with poison bits draws *)
  destruct HBV as [i | p p' n HA | bits bits' F];
    try solve [ apply refine_dvalue_base_map_gen; apply ruttc_ret;
                repeat constructor; auto ].
  rewrite (I2F_existsb_poison_bits F).
  destruct (existsb is_poison_bit bits');
    [| apply refine_dvalue_base_map_gen; apply ruttc_ret; repeat constructor; auto ].
  rbind I2F_dvalue; [apply Hdraw |].
  intros r1 r2 HR; apply ruttc_ret.
  do 2 constructor.
  apply I2F_freeze_mixed_bits; [now apply I2F_draw_Z | exact F].
Qed.

(** The [FailureE] branches of [freeze]: a value/type shape mismatch
    raises on *both* sides at once (the two [dvalue]s are [I2F_dvalue]-
    related, hence of the same shape and length, and the [dtyp] is
    shared), so all we need of [REv] is that it relates [Throw] to
    [Throw] --- the same side condition [I2F_refine_lift_gen] asks for,
    discharged by [I2FE_MCFG_Throw] / [I2FE_CFG_Throw]. This is the extra
    constraint [freeze] now imposes that [freeze_base] does not: the old
    [map_monad]-based [freeze] could not fail. *)
Lemma I2F_raise_gen {E1 E2}
  `{FailureE -< E1} `{FailureE -< E2}
  {Rcutl : pred1 E1} {Rcutr : pred1 E2}
  {REv : prerel E1 E2} {RAns : postrel E1 E2}
  (HThrow : forall u1 u2 : unit,
      REv void void (subevent _ (Throw u1)) (subevent _ (Throw u2)))
  {A1 A2} (RR : A1 -> A2 -> Prop) (s1 s2 : string) :
  ruttc Rcutl Rcutr REv RAns RR (raise s1) (raise s2).
Proof. apply ruttc_trigger_cast, HThrow. Qed.

(** The two inner loops, each by induction on the [Forall2] carrying the
    induction hypothesis of [I2F_freeze_gen], generalized over the
    accumulators. In [freeze_fields] the field types are consumed in
    lockstep with the values, so the three mismatch branches
    ([] / t::ts, v::vs / [], and the [dtyp] guard) fire simultaneously on
    both sides. *)
Lemma I2F_freeze_fields_gen {E1 E2}
  `{@DrawE PInf -< E1} `{FailureE -< E1} `{OOME -< E1} `{UBE -< E1}
  `{@DrawE PFin -< E2} `{FailureE -< E2} `{OOME -< E2} `{UBE -< E2}
  {Rcutl : pred1 E1} {Rcutr : pred1 E2}
  {REv : prerel E1 E2} {RAns : postrel E1 E2}
  (HThrow : forall u1 u2 : unit,
      REv void void (subevent _ (Throw u1)) (subevent _ (Throw u2))) :
  forall s1 s2,
    Forall2 (fun (a : @dvalue PInf) (b : @dvalue PFin) =>
               forall dt, ruttc Rcutl Rcutr REv RAns I2F_dvalue (freeze dt a) (freeze dt b))
      s1 s2 ->
    forall dts acc1 acc2,
      Forall2 I2F_dvalue acc1 acc2 ->
      ruttc Rcutl Rcutr REv RAns (Forall2 I2F_dvalue)
        (freeze_fields s1 dts acc1) (freeze_fields s2 dts acc2).
Proof.
  intros s1 s2 HF; induction HF as [| v1 v2 vs1 vs2 Hv HF IH];
    intros [| t ts] acc1 acc2 HACC.
  - rewrite 2 freeze_fields_nil; apply ruttc_ret; now apply Forall2_rev_append.
  - rewrite 2 freeze_fields_nil_cons; now apply I2F_raise_gen.
  - rewrite 2 freeze_fields_cons_nil; now apply I2F_raise_gen.
  - rewrite 2 freeze_fields_cons.
    rbind I2F_dvalue; [apply Hv |].
    intros r1 r2 HR; apply IH; now constructor.
Qed.

Lemma I2F_freeze_elts_gen {E1 E2}
  `{@DrawE PInf -< E1} `{FailureE -< E1} `{OOME -< E1} `{UBE -< E1}
  `{@DrawE PFin -< E2} `{FailureE -< E2} `{OOME -< E2} `{UBE -< E2}
  {Rcutl : pred1 E1} {Rcutr : pred1 E2}
  {REv : prerel E1 E2} {RAns : postrel E1 E2} :
  forall t s1 s2,
    Forall2 (fun (a : @dvalue PInf) (b : @dvalue PFin) =>
               forall dt, ruttc Rcutl Rcutr REv RAns I2F_dvalue (freeze dt a) (freeze dt b))
      s1 s2 ->
    forall acc1 acc2,
      Forall2 I2F_dvalue acc1 acc2 ->
      ruttc Rcutl Rcutr REv RAns (Forall2 I2F_dvalue)
        (freeze_elts t s1 acc1) (freeze_elts t s2 acc2).
Proof.
  intros t s1 s2 HF; induction HF as [| v1 v2 vs1 vs2 Hv HF IH];
    intros acc1 acc2 HACC.
  - rewrite 2 freeze_elts_nil; apply ruttc_ret; now apply Forall2_rev_append.
  - rewrite 2 freeze_elts_cons.
    rbind I2F_dvalue; [apply Hv |].
    intros r1 r2 HR; apply IH; now constructor.
Qed.

(** The aggregate flag of the result ([DVALUE_Struct p] / [DVALUE_Array v])
    is read off the *type*, which is shared, so the two sides agree on it
    without any appeal to the relation between the input values. *)
Lemma I2F_freeze_gen {E1 E2}
  `{@DrawE PInf -< E1} `{FailureE -< E1} `{OOME -< E1} `{UBE -< E1}
  `{@DrawE PFin -< E2} `{FailureE -< E2} `{OOME -< E2} `{UBE -< E2}
  {Rcutl : pred1 E1} {Rcutr : pred1 E2}
  {REv : prerel E1 E2} {RAns : postrel E1 E2}
  (Hdraw : forall dt, ruttc Rcutl Rcutr REv RAns I2F_dvalue (draw dt) (draw dt))
  (HThrow : forall u1 u2 : unit,
      REv void void (subevent _ (Throw u1)) (subevent _ (Throw u2)))
  (dt:dtyp) (a : @dvalue PInf) (b : @dvalue PFin) :
  I2F_dvalue a b ->
  ruttc Rcutl Rcutr REv RAns I2F_dvalue (freeze dt a) (freeze dt b).
Proof.
  intros HDV; revert dt.
  induction HDV as [b1 b2 HB | p s1 s2 HF IH | v s1 s2 HF IH]; intros dt.
  - rewrite 2 freeze_Base_eq; now apply (I2F_freeze_base_gen Hdraw).
  - rewrite 2 freeze_Struct_eq.
    destruct dt; try now apply I2F_raise_gen.
    rbind (Forall2 I2F_dvalue).
    + now apply I2F_freeze_fields_gen.
    + intros ?? HR; apply ruttc_ret; now constructor.
  - rewrite 2 freeze_Array_eq.
    destruct dt; try now apply I2F_raise_gen.
    rbind (Forall2 I2F_dvalue).
    + now apply I2F_freeze_elts_gen.
    + intros ?? HR; apply ruttc_ret; now constructor.
Qed.

(** [draw] refined by itself at the MCFG signature --- the sole
      event-triggering step of [freeze]/[freeze_base]. *)
Lemma I2F_draw_MCFG : forall dt,
    I2F_refine_MCFG I2F_dvalue (draw dt) (draw dt).
Proof. intros; unfold I2F_refine_MCFG, draw; rstep. Qed.

Lemma I2F_freeze_base dt a b :
  I2F_dvalue_base a b ->
  I2F_refine (freeze_base dt a) (freeze_base dt b).
Proof. intros H; unfold I2F_refine, I2F_refine_MCFG; now apply (I2F_freeze_base_gen I2F_draw_MCFG). Qed.

Lemma I2F_freeze dt a b :
  I2F_dvalue a b ->
  I2F_refine (freeze dt a) (freeze dt b).
Proof.
  intros H; unfold I2F_refine, I2F_refine_MCFG;
    now apply (I2F_freeze_gen I2F_draw_MCFG I2FE_MCFG_Throw).
Qed.

(** The pure content of the [EXP_Integer] case, and the one place where
      the 14-way case analysis on [dtyp] happens. *)
Lemma I2F_denote_int_syntax_as_int : forall τ x,
    I2F_EOU I2F_dvalue
      (@denote_int_syntax_as_int PInf τ x)
      (@denote_int_syntax_as_int PFin τ x).
Proof with (cbn; repeat constructor).
  intros; destruct τ as [dt| |]...
  destruct dt...
  (* [DTYPE_Iptr]: the finite side either OOMs ([I2F_EOU_oom]) or
       returns [repr x] with [x] in range, so that [unsigned (repr x) = x]. *)
  unfold from_Z_bits.
  destruct ((denote_int_syntax x <=? @Integers.max_unsigned 64)%Z
            && (denote_int_syntax x >=? 0)%Z) eqn:EQ...
  apply andb_prop in EQ as [LE GE].
  apply Z.leb_le in LE; apply Z.geb_le in GE...
  red; rewrite Integers.unsigned_repr; [reflexivity | lia].
Qed.

(** The pure content of the [EXP_Float] case. The float parsing is
      parameter-independent: both sides run the very same computation. *)
Lemma I2F_denote_float_syntax_as_float : forall τ x,
    I2F_EOU I2F_dvalue
      (@denote_float_syntax_as_float PInf τ x)
      (@denote_float_syntax_as_float PFin τ x).
Proof.
  intros; destruct τ; cbn; try (repeat constructor).
  repeat (break_match_goal; cbn); repeat constructor.
Qed.

#[local] Hint Resolve Forall2_repeat : core.
(** The pure content of the [EXP_Zero_initializer] case, by induction on
      [dtyp]. The only value-dependent leaves are [DTYPE_Iptr] (the zero
      intptr on both sides) and [DTYPE_Pointer] ([null] on both sides),
      including under vectors; the aggregate cases go through the
      compatibility of [I2F_EOU] with [bind] and [map_monad]. *)
Lemma I2F_default_dvalue_of_dtyp : forall τ,
    I2F_EOU I2F_dvalue
      (@default_dvalue_of_dtyp PInf τ)
      (@default_dvalue_of_dtyp PFin τ).
Proof.
  induction τ; cbn.
  - (* DTYPE_Base: scalar leaves, all diagonal up to [zero_iptr]/[null];
         [DTYPE_B] relates the repeated zero bits pointwise *)
    destruct t; cbn;
      try (unfold default_dvalue_of_dtyp_i);
      try (destruct fp; cbn); auto 8.
    do 4 constructor.
  - (* DTYPE_Struct *)
    eapply I2F_EOU_bind; [apply I2F_EOU_map_monad; auto|].
    intros; do 2 constructor; auto.
  - (* DTYPE_Array *)
    eapply I2F_EOU_bind; [eassumption|].
    intros; rewrite !repeat_acc_eq; do 2 constructor.
    apply Forall2_repeat; auto.
Qed.

  (** * Arithmetic bridge: [IPZ] vs [IP64Bit] under [I2F_Iptr]

      [I2F_Iptr x x'] pins [x = unsigned x'], so after substitution both
      sides of the integer operations compute on [unsigned x'],
      [unsigned y']. The lemmas below characterize the [unsigned] value of
      the finite operations on their success paths; the failure paths are
      absorbed by the [I2F_EOU] cuts (OOM on the right, UB on the left) or
      synchronize as equal booleans. *)

Section ArithBridge.
  Context {sz : positive}.

  Lemma unsigned_add_bounded : forall (x y : @bit_int sz),
      (unsigned x + unsigned y < @Integers.modulus sz)%Z ->
      unsigned (Integers.add x y) = (unsigned x + unsigned y)%Z.
  Proof.
    intros x y B.
    pose proof (Integers.unsigned_range x); pose proof (Integers.unsigned_range y).
    unfold Integers.add.
    rewrite Integers.unsigned_repr_eq.
    apply Zmod_small; lia.
  Qed.

  Lemma unsigned_sub_bounded : forall (x y : @bit_int sz),
      (unsigned y <= unsigned x)%Z ->
      unsigned (Integers.sub x y) = (unsigned x - unsigned y)%Z.
  Proof.
    intros x y B.
    pose proof (Integers.unsigned_range x); pose proof (Integers.unsigned_range y).
    unfold Integers.sub.
    rewrite Integers.unsigned_repr_eq.
    apply Zmod_small; lia.
  Qed.

  Lemma unsigned_divu : forall (x y : @bit_int sz),
      unsigned y <> 0%Z ->
      unsigned (Integers.divu x y) = (unsigned x / unsigned y)%Z.
  Proof.
    intros x y NZ.
    pose proof (Integers.unsigned_range x); pose proof (Integers.unsigned_range y).
    unfold Integers.divu.
    rewrite Integers.unsigned_repr; auto.
    unfold Integers.max_unsigned.
    assert (0 <= unsigned x / unsigned y <= unsigned x)%Z; [| lia].
    split.
    - apply Z.div_pos; lia.
    - apply Z.div_le_upper_bound; nia.
  Qed.

  Lemma unsigned_modu : forall (x y : @bit_int sz),
      unsigned y <> 0%Z ->
      unsigned (Integers.modu x y) = (unsigned x mod unsigned y)%Z.
  Proof.
    intros x y NZ.
    pose proof (Integers.unsigned_range x); pose proof (Integers.unsigned_range y).
    unfold Integers.modu.
    rewrite Integers.unsigned_repr; auto.
    pose proof (Z.mod_pos_bound (unsigned x) (unsigned y) ltac:(lia)).
    unfold Integers.max_unsigned; lia.
  Qed.

  Lemma unsigned_shru : forall (x y : @bit_int sz),
      unsigned (Integers.shru x y) = Z.shiftr (unsigned x) (unsigned y).
  Proof.
    intros x y.
    pose proof (Integers.unsigned_range x); pose proof (Integers.unsigned_range y).
    unfold Integers.shru.
    rewrite Integers.unsigned_repr; auto.
    rewrite Z.shiftr_div_pow2 by lia.
    assert (0 < 2 ^ unsigned y)%Z by (apply Z.pow_pos_nonneg; lia).
    unfold Integers.max_unsigned.
    assert (0 <= unsigned x / 2 ^ unsigned y <= unsigned x)%Z; [| lia].
    split.
    - apply Z.div_pos; lia.
    - apply Z.div_le_upper_bound; nia.
  Qed.

  (* Bitwise operations: the exact result already fits in [sz] bits. *)

  Lemma unsigned_testbit_above : forall (x : @bit_int sz) i,
      (Z.pos sz <= i)%Z -> Z.testbit (unsigned x) i = false.
  Proof.
    intros x i LE.
    apply Ztestbit_above with (n := Pos.to_nat sz).
    - pose proof (Integers.unsigned_range x) as R.
      unfold Integers.modulus in R.
      now rewrite <- two_power_pos_nat, <- two_power_pos_memo_eq.
    - rewrite positive_nat_Z; lia.
  Qed.

  Lemma max_unsigned_ones : @Integers.max_unsigned sz = Z.ones (Z.pos sz).
  Proof.
    unfold Integers.max_unsigned.
    rewrite Integers.modulus_power, Z.ones_equiv, two_p_equiv.
    unfold Integers.zwordsize; lia.
  Qed.

  Lemma Z_bits_range : forall z,
      (0 <= z)%Z ->
      (forall i, (Z.pos sz <= i)%Z -> Z.testbit z i = false) ->
      (0 <= z <= @Integers.max_unsigned sz)%Z.
  Proof.
    intros z NN ABOVE; split; auto.
    apply Ztestbit_le.
    - pose proof (@Integers.modulus_pos sz).
      unfold Integers.max_unsigned; lia.
    - intros i POS TB.
      rewrite max_unsigned_ones.
      destruct (Z.ltb_spec i (Z.pos sz)) as [LT | GE].
      + apply Z.ones_spec_low; lia.
      + rewrite ABOVE in TB; [discriminate | lia].
  Qed.

  Lemma unsigned_and_land : forall (x y : @bit_int sz),
      unsigned (Integers.and x y) = Z.land (unsigned x) (unsigned y).
  Proof.
    intros x y.
    pose proof (Integers.unsigned_range x); pose proof (Integers.unsigned_range y).
    unfold Integers.and.
    rewrite Integers.unsigned_repr; auto.
    apply Z_bits_range.
    - apply Z.land_nonneg; lia.
    - intros i LE.
      rewrite Z.land_spec, !unsigned_testbit_above; auto.
  Qed.

  Lemma unsigned_or_lor : forall (x y : @bit_int sz),
      unsigned (Integers.or x y) = Z.lor (unsigned x) (unsigned y).
  Proof.
    intros x y.
    pose proof (Integers.unsigned_range x); pose proof (Integers.unsigned_range y).
    unfold Integers.or.
    rewrite Integers.unsigned_repr; auto.
    apply Z_bits_range.
    - apply Z.lor_nonneg; lia.
    - intros i LE.
      rewrite Z.lor_spec, !unsigned_testbit_above; auto.
  Qed.

  Lemma unsigned_xor_lxor : forall (x y : @bit_int sz),
      unsigned (Integers.xor x y) = Z.lxor (unsigned x) (unsigned y).
  Proof.
    intros x y.
    pose proof (Integers.unsigned_range x); pose proof (Integers.unsigned_range y).
    unfold Integers.xor.
    rewrite Integers.unsigned_repr; auto.
    apply Z_bits_range.
    - apply Z.lxor_nonneg; lia.
    - intros i LE.
      rewrite Z.lxor_spec, !unsigned_testbit_above; auto.
  Qed.

  Lemma eq_unsigned_eqb : forall (x y : @bit_int sz),
      Integers.eq x y = (unsigned x =? unsigned y)%Z.
  Proof.
    intros; unfold Integers.eq.
    destruct (zeq _ _) as [e | n]; symmetry.
    - now apply Z.eqb_eq.
    - now apply Z.eqb_neq.
  Qed.

  (* The always-[zero] overflow-flag functions of the intptr instances
       make the poison guards vacuous. *)
  Lemma eq_zero_one_false : @Integers.eq sz Integers.zero Integers.one = false.
  Proof.
    rewrite eq_unsigned_eqb, Integers.unsigned_zero, Integers.unsigned_one.
    reflexivity.
  Qed.

  (* The success path of the finite [madd]. *)
  Lemma unsigned_add_no_carry : forall (x y : @bit_int sz),
      Integers.eq (Integers.add_carry x y Integers.zero) Integers.one = false ->
      unsigned (Integers.add x y) = (unsigned x + unsigned y)%Z.
  Proof.
    intros x y NC.
    unfold Integers.add_carry in NC.
    rewrite Integers.unsigned_zero, Z.add_0_r in NC.
    revert NC; destruct (zlt _ _) as [LT | GE]; intros NC.
    - apply unsigned_add_bounded; auto.
    - now rewrite Integers.eq_true in NC.
  Qed.

  (* Comparison bridges: the finite unsigned comparisons coincide with
       [mcmpu_Z] on the [unsigned] values. *)
  Lemma ltu_unsigned_ltb : forall (x y : @bit_int sz),
      Integers.ltu x y = (unsigned x <? unsigned y)%Z.
  Proof.
    intros; unfold Integers.ltu.
    destruct (zlt _ _) as [l | g]; symmetry.
    - now apply Z.ltb_lt.
    - apply Z.ltb_ge; lia.
  Qed.

  Lemma cmpu_unsigned : forall c (x y : @bit_int sz),
      Integers.cmpu c x y = mcmpu_Z c (unsigned x) (unsigned y).
  Proof.
    intros []; intros; cbv [Integers.cmpu mcmpu_Z];
      rewrite ?eq_unsigned_eqb, ?ltu_unsigned_ltb; auto.
    - now rewrite Z.leb_antisym.
    - now rewrite Z.gtb_ltb.
    - now rewrite Z.geb_leb, Z.leb_antisym.
  Qed.

End ArithBridge.

(* Keep the overflow bounds abstract in goals rather than computed to
     20-digit literals, and keep [unsigned (repr z)] from reducing to
     [Z_mod_modulus z], so that explicit [destruct ... eqn:] and the
     [ArithBridge] lemmas apply syntactically. *)
#[local] Arguments Integers.max_unsigned : simpl never.
#[local] Arguments Integers.repr : simpl never.
#[local] Arguments msamesign_Z : simpl never.

(** Layer 1: [eval_int_op] at the intptr instantiations, where the two
      sides genuinely differ. The instances are pinned explicitly: at the
      concrete parameters, [iptr IP64Bit] is definitionally [bit_int 64]
      and inference would otherwise pick [ToDvalue_Int] rather than the
      [ToDvalue_iptr] used (at abstract [Params]) by [eval_iop_integer_h]. *)
Lemma I2F_eval_int_op_iptr : forall iop (x y : @iptr IPZ) (x' y' : @iptr IP64Bit),
    I2F_Iptr x x' -> I2F_Iptr y y' ->
    I2F_EOU I2F_dvalue_base
      (@eval_int_op PInf (@iptr IPZ) (@VMemInt_iptr IPZ) (@ToDvalue_iptr PInf) iop x y)
      (@eval_int_op PFin (@iptr IP64Bit) (@VMemInt_iptr IP64Bit) (@ToDvalue_iptr PFin) iop x' y').
Proof.
  intros * EQ1 EQ2; red in EQ1, EQ2; subst.
  destruct iop; cbn.
  - (* Add: the finite side OOMs on carry, else values agree *)
    destruct nuw, nsw; cbn; rewrite ?eq_zero_one_false; cbn;
      (destruct (Integers.eq (Integers.add_carry x' y' Integers.zero) Integers.one) eqn:NC;
       cbn; auto;
       do 2 constructor; red; rewrite unsigned_add_no_carry; auto).
  - (* Sub: the finite side OOMs on underflow *)
    destruct nuw, nsw; cbn; rewrite ?eq_zero_one_false; cbn;
      (destruct ((unsigned y' >? unsigned x')%Z) eqn:B; cbn; auto;
       rewrite Z.gtb_ltb, Z.ltb_ge in B;
       do 2 constructor; red; rewrite unsigned_sub_bounded; auto).
  - (* Mul: the finite side OOMs on overflow; the left side carries a
         vacuous [z >? z] guard. *)
    rewrite Z_gtb_irrefl; cbn.
    destruct ((unsigned x' * unsigned y' >? @Integers.max_unsigned 64)%Z) eqn:B; cbn; auto.
    rewrite Z.gtb_ltb, Z.ltb_ge in B.
    assert (RANGE : (0 <= unsigned x' * unsigned y' <= @Integers.max_unsigned 64)%Z).
    { pose proof (Integers.unsigned_range x'); pose proof (Integers.unsigned_range y'); nia. }
    rewrite Integers.unsigned_repr; auto.
    rewrite Z_gtb_irrefl; cbn.
    do 2 constructor; red; rewrite Integers.unsigned_repr; auto.
  - (* Shl: same shape as Mul *)
    rewrite Z_gtb_irrefl; cbn.
    destruct ((Z.shiftl (unsigned x') (unsigned y') >? @Integers.max_unsigned 64)%Z) eqn:B;
      cbn; auto.
    rewrite Z.gtb_ltb, Z.ltb_ge in B.
    assert (RANGE : (0 <= Z.shiftl (unsigned x') (unsigned y') <= @Integers.max_unsigned 64)%Z).
    { pose proof (Integers.unsigned_range x'); split; auto.
      apply Z.shiftl_nonneg; lia. }
    rewrite Integers.unsigned_repr; auto.
    rewrite Z_gtb_irrefl; cbn.
    do 2 constructor; red; rewrite Integers.unsigned_repr; auto.
  - (* UDiv: division by zero raises UB on both sides (left cut) *)
    destruct ((unsigned y' =? 0)%Z) eqn:Z0; cbn; auto.
    apply Z.eqb_neq in Z0.
    destruct exact; cbn.
    + destruct ((unsigned x' mod unsigned y' =? 0)%Z) eqn:EX; cbn; eauto.
      do 2 constructor; red; rewrite unsigned_divu; auto.
    + do 2 constructor; red; rewrite unsigned_divu; auto.
  - (* SDiv: unsupported at iptr type on both sides *)
    repeat constructor.
  - (* LShr *)
    rewrite Bool.andb_false_r; cbn.
    destruct exact; cbn.
    + destruct ((unsigned x' mod 2 ^ unsigned y' =? 0)%Z) eqn:EX; cbn; eauto.
      do 2 constructor; red; now rewrite unsigned_shru.
    + do 2 constructor; red; now rewrite unsigned_shru.
  - (* AShr: unsupported at iptr type on both sides *)
    repeat constructor.
  - (* URem *)
    destruct ((unsigned y' =? 0)%Z) eqn:Z0; cbn; auto.
    apply Z.eqb_neq in Z0.
    do 2 constructor; red; rewrite unsigned_modu; auto.
  - (* SRem: unsupported at iptr type on both sides *)
    repeat constructor.
  - (* And *)
    do 2 constructor; red; now rewrite unsigned_and_land.
  - (* Or *)
    destruct disjoint; cbn.
    + rewrite eq_unsigned_eqb, unsigned_or_lor, unsigned_xor_lxor.
      destruct ((Z.lor (unsigned x') (unsigned y') =? Z.lxor (unsigned x') (unsigned y'))%Z) eqn:D;
        cbn.
      * do 2 constructor; red; now rewrite unsigned_or_lor.
      * repeat constructor.
    + do 2 constructor; red; now rewrite unsigned_or_lor.
  - (* Xor *)
    do 2 constructor; red; now rewrite unsigned_xor_lxor.
Qed.

(** Layer 2: on [bit_int sz] arguments both sides run the very same
      computation; only the [dvalue] wrapper differs. *)
Lemma I2F_eval_int_op_bit_int : forall (sz : positive) iop (x y : @bit_int sz),
    I2F_EOU I2F_dvalue_base
      (@eval_int_op PInf _ _ _ iop x y)
      (@eval_int_op PFin _ _ _ iop x y).
Proof.
  intros; destruct iop; cbn.
  all:repeat break_goal_fast; eauto; fail.
Qed.

(** Layer 3: the scalar dispatcher. Inverting the two value relations
      keeps the case analysis synchronized; the remaining cases dispatch
      to layers 1 and 2, or share their guards (including the SDiv-on-
      poison check, whose scrutinee agrees on related values). *)
Lemma I2F_eval_iop_integer_base : forall iop v1 v2 v1' v2',
    I2F_dvalue_base v1 v1' ->
    I2F_dvalue_base v2 v2' ->
    I2F_EOU I2F_dvalue_base
      (@eval_iop_integer_base PInf iop v1 v2)
      (@eval_iop_integer_base PFin iop v1' v2').
Proof.
  intros * H1 H2.
  induction H1; induction H2; cbn; eauto.
  all: try (repeat break_goal_fast; eauto; fail).
  - repeat break_goal_fast; eauto.
    subst; cbn; apply I2F_eval_int_op_bit_int.
  - apply I2F_eval_int_op_iptr; eauto.
  - (* Poison rows: the guards are shared, up to [I2F_Iptr] on the payload
       (one goal each for SDiv and SRem, which check for a -1 divisor) *)
    destruct iop; cbn; eauto.
    all: try (match goal with H : I2F_Iptr _ _ |- _ => red in H; subst end).
    all: repeat break_goal_fast; eauto.
Qed.

(* Destruct the (variable) vector flags blocking the [eval_*] wrapper
     dispatches; the mismatched flavours are diagonal errors. *)
Ltac i2f_vec_flags :=
  repeat match goal with
    | |- context [if ?v then _ else _] => is_var v; destruct v; cbn
    end.

(** The partial coercion to base values relates related values. *)
Lemma I2F_dvalue_to_dvalue_base : forall v v',
    I2F_dvalue v v' ->
    I2F_EOU I2F_dvalue_base
      (@dvalue_to_dvalue_base PInf v) (@dvalue_to_dvalue_base PFin v').
Proof.
  intros * H; inversion H; subst; cbn; repeat constructor; eauto.
Qed.

Lemma Forall2_map_Base : forall l1 l2,
    Forall2 I2F_dvalue_base l1 l2 ->
    Forall2 I2F_dvalue (map (@DVALUE_Base PInf) l1) (map (@DVALUE_Base PFin) l2).
Proof.
  intros l1 l2 F; induction F; cbn; constructor; auto.
Qed.

(** [dvalue_is_poison] is a shallow test, so related values answer it
    identically; lifting that through [forallb] is what lets the reader's
    [canonicalize_agg] step commute with refinement. *)
Lemma I2F_dvalue_is_poison : forall v1 v2,
    I2F_dvalue v1 v2 ->
    @dvalue_is_poison PInf v1 = @dvalue_is_poison PFin v2.
Proof.
  intros * H; destruct H; [destruct H |..]; auto.
Qed.

Lemma I2F_forallb_is_poison : forall l1 l2,
    Forall2 I2F_dvalue l1 l2 ->
    forallb (@dvalue_is_poison PInf) l1 = forallb (@dvalue_is_poison PFin) l2.
Proof.
  induction 1 as [| x y xs ys Hxy H IH]; cbn; auto.
  now rewrite (I2F_dvalue_is_poison Hxy), IH.
Qed.

(** Canonical forms are type directed (DynamicValues.v, "Canonical forms of
    dvalues"), and a [dtyp] is shared between the two instantiations: so
    related fields are poison together, the one value of an empty type is
    related to itself, and both sides canonicalise the same way. *)
Lemma I2F_fields_all_poison : forall dts l1 l2,
    Forall2 I2F_dvalue l1 l2 ->
    @fields_all_poison PInf dts l1 = @fields_all_poison PFin dts l2.
Proof.
  intros dts l1 l2 F; revert dts.
  induction F as [| x y xs ys Hxy F IH]; intros [| t ts]; cbn; auto.
  now rewrite (I2F_dvalue_is_poison Hxy), IH.
Qed.

Lemma I2F_agg_is_poison : forall dt l1 l2,
    Forall2 I2F_dvalue l1 l2 ->
    @agg_is_poison PInf dt l1 = @agg_is_poison PFin dt l2.
Proof.
  intros dt l1 l2 F; unfold agg_is_poison.
  destruct dt; [reflexivity | |].
  - now rewrite (I2F_fields_all_poison _ F).
  - now rewrite (I2F_forallb_is_poison F).
Qed.

Lemma I2F_canonicalize_agg :
  forall dt l1 l2,
    Forall2 I2F_dvalue l1 l2 ->
    I2F_dvalue (@canonicalize_agg PInf dt l1) (@canonicalize_agg PFin dt l2).
Proof.
  intros dt l1 l2 HF; unfold canonicalize_agg.
  rewrite (I2F_agg_is_poison dt HF).
  destruct (@agg_is_poison PFin dt l2); [repeat constructor |].
  destruct dt; repeat constructor; auto.
Qed.

Lemma I2F_empty_dvalue_of_dtyp : forall dt,
    I2F_dvalue (@empty_dvalue_of_dtyp PInf dt) (@empty_dvalue_of_dtyp PFin dt).
Proof.
  induction dt as [db | pk dts IH | vv sz t IHt] using dtyp_ind; cbn [empty_dvalue_of_dtyp].
  - repeat constructor.
  - constructor.
    induction dts as [| d ds IHds]; cbn [List.map]; constructor.
    + apply IH; now left.
    + apply IHds; intros u Hu; apply IH; now right.
  - constructor.
    induction (N.to_nat sz); cbn [repeat]; constructor; auto.
Qed.

Lemma I2F_poison_of_dtyp : forall dt,
    I2F_dvalue (@poison_of_dtyp PInf dt) (@poison_of_dtyp PFin dt).
Proof.
  intros dt; unfold poison_of_dtyp.
  destruct (dtyp_is_empty dt); [apply I2F_empty_dvalue_of_dtyp | repeat constructor].
Qed.

(* The [eval_*] wrappers share their vector plumbing: coerce both
     element lists to base values, run the base dispatcher pointwise,
     and rewrap. *)
Ltac i2f_vec_wrap base_lemma :=
  i2f_vec_flags;
  try (repeat constructor);
  repeat match goal with
    | F : Forall2 I2F_dvalue _ _ |- _ =>
        rewrite (Forall2_length_N F); revert F
    end;
  intros F1 F2;
  break_match_goal; cbn; auto;
  (eapply I2F_EOU_bind;
   [eapply I2F_EOU_map_monad2;
    [eauto | intros; apply I2F_dvalue_to_dvalue_base; auto]|]);
  intros ? ? ?;
    (eapply I2F_EOU_bind;
     [eapply I2F_EOU_map_monad2;
      [eauto | intros; apply I2F_dvalue_to_dvalue_base; auto]|]);
  intros ? ? ?;
    (eapply I2F_EOU_bind;
     [ eapply I2F_EOU_vec_loop; [eapply Forall2_combine; eauto|];
       intros; apply base_lemma; auto
     | intros; constructor; apply I2F_canonicalize_agg;
       apply Forall2_map_Base; auto ]).

(* [vector_elts] normalizes a vector operand (a concrete array, or the
   scalar poison encoding padded to the type's length) to its element
   list; related dvalues normalize to related lists, or both fail. *)
Lemma I2F_vector_elts : forall sz v1 v2,
    I2F_dvalue v1 v2 ->
    match vector_elts sz v1, vector_elts sz v2 with
    | Some elts1, Some elts2 => Forall2 I2F_dvalue elts1 elts2
    | None, None => True
    | _, _ => False
    end.
Proof.
  intros sz v1 v2 H; inversion H; subst; cbn.
  - match goal with
    | HB : I2F_dvalue_base _ _ |- _ => inversion HB; subst; cbn; auto
    end.
  - auto.
  - match goal with v : bool |- _ => destruct v end; cbn; auto.
Qed.

(* The scalar half of the [eval_*] operations: below a non-vector type
   only two base values compute, by the scalar dispatcher [base_lemma]. *)
Ltac i2f_scalar_case base_lemma H1 H2 :=
  inversion H1; subst; inversion H2; subst; cbn; try (repeat constructor);
  eapply I2F_EOU_bind; [apply base_lemma; auto | intros; repeat constructor; auto].

(* The vector half: at a vector type [vector_elts] expands both operands
   (a concrete array, or the scalar poison) to related lane lists, or
   fails on both sides. *)
Ltac i2f_vector_case base_lemma sz H1 H2 :=
  let V1 := fresh "V" in
  let V2 := fresh "V" in
  pose proof (I2F_vector_elts sz H1) as V1;
  pose proof (I2F_vector_elts sz H2) as V2;
  destruct (vector_elts sz _) as [?|], (vector_elts sz _) as [?|] in V1 |- *;
    try contradiction;
  destruct (vector_elts sz _) as [?|], (vector_elts sz _) as [?|] in V2 |- *;
    try contradiction;
  try (repeat constructor; fail);
  i2f_vec_wrap base_lemma.

(** Layer 4: [eval_iop] adds the pointwise vector case on top of the
      scalar dispatcher. *)
Lemma I2F_eval_iop a1 a2 b1 b2 iop dt :
  I2F_dvalue a1 b1 ->
  I2F_dvalue a2 b2 ->
  I2F_EOU I2F_dvalue (eval_iop iop dt a1 a2) (eval_iop iop dt b1 b2).
Proof.
  intros H1 H2.
  destruct dt as [ ? | ? ? | [|] sz t ]; unfold eval_iop.
  3: i2f_vector_case I2F_eval_iop_integer_base sz H1 H2.
  all: i2f_scalar_case I2F_eval_iop_integer_base H1 H2.
Qed.

(* The float operations are parameter-independent: related inputs have
     synchronized shapes and identical payloads, so every leaf is
     diagonal. *)
Lemma I2F_eval_fneg_base : forall v v',
    I2F_dvalue_base v v' ->
    I2F_EOU I2F_dvalue_base (@eval_fneg_base PInf v) (@eval_fneg_base PFin v').
Proof.
  intros * H; inversion H; subst; cbn; repeat constructor.
Qed.

Lemma I2F_eval_fneg dt a b :
  I2F_dvalue a b ->
  I2F_EOU I2F_dvalue (eval_fneg dt a) (eval_fneg dt b).
Proof.
  intros H.
  inversion H; subst; cbn; eauto.
  - (* Base *)
    eapply I2F_EOU_bind; [apply I2F_eval_fneg_base; auto| eauto].
  - (* Array: only the vector flavour computes *)
    match goal with v : bool |- _ => destruct v end; cbn; eauto.
    eapply I2F_EOU_bind;
      [eapply I2F_EOU_map_monad2;
       [eauto | intros; apply I2F_dvalue_to_dvalue_base; auto]|].
    intros;
    eapply I2F_EOU_bind;
      [eapply I2F_EOU_map_monad2;
       [eauto | intros; apply I2F_eval_fneg_base; auto]|].
    intros; constructor; apply I2F_canonicalize_agg;
      apply Forall2_map_Base; auto.
Qed.

(* The infinite side's same-sign test is always true on unsigned values;
     the finite side's is constantly true. *)
Lemma msamesign_Z_nonneg : forall x y : Z,
    (0 <= x)%Z -> (0 <= y)%Z -> msamesign_Z x y = true.
Proof.
  intros x y HX HY; unfold msamesign_Z.
  apply Z.geb_le in HX; apply Z.geb_le in HY.
  now rewrite HX, HY.
Qed.

(** [eval_int_icmp] at the intptr instantiations. The signed comparisons
      are unsupported at iptr type on both sides; the unsigned ones agree
      through the comparison bridges; the same-sign poison guard is vacuous
      on both sides (unsigned values are nonnegative on the left, and the
      finite [msamesign] is constantly [true]). *)
Lemma I2F_eval_int_icmp_iptr : forall samesign icmp (x y : @iptr IPZ) (x' y' : @iptr IP64Bit),
    I2F_Iptr x x' -> I2F_Iptr y y' ->
    I2F_EOU I2F_dvalue_base
      (@eval_int_icmp PInf _ (@VMemInt_iptr IPZ) samesign icmp x y)
      (@eval_int_icmp PFin _ (@VMemInt_iptr IP64Bit) samesign icmp x' y').
Proof.
  intros * EQ1 EQ2; red in EQ1, EQ2; subst.
  pose proof (Integers.unsigned_range x'); pose proof (Integers.unsigned_range y').
  destruct icmp; cbn; repeat constructor;
    rewrite ?eq_unsigned_eqb, ?ltu_unsigned_ltb, ?Z.gtb_ltb, ?Z.geb_leb, ?Z.leb_antisym;
    rewrite msamesign_Z_nonneg by lia;
    cbn; rewrite ?Bool.andb_false_r; cbn;
    break_match_goal; repeat constructor.
Qed.

(** The integer comparison dispatcher. *)
Lemma I2F_eval_icmp_int_base : forall samesign icmp v1 v2 v1' v2',
    I2F_dvalue_base v1 v1' ->
    I2F_dvalue_base v2 v2' ->
    I2F_EOU I2F_dvalue_base
      (@eval_icmp_int_base PInf samesign icmp v1 v2)
      (@eval_icmp_int_base PFin samesign icmp v1' v2').
Proof.
  intros * H1 H2.
  induction H1; induction H2; cbn; eauto.
  (* Iptr × Iptr *)
  all: try solve [apply I2F_eval_int_icmp_iptr; eauto].
  (* The remaining synchronized row, [I × I] (after eliminating the
       bitwidth transport), runs the same computation on both sides;
       close by symbolic execution of the shared tests. *)
  all: try (match goal with
         | |- context [Pos.eq_dec ?a ?b] =>
             destruct (Pos.eq_dec a b) as [e | n]; [destruct e|]
         end);
    cbv [eq_rec_r eq_rec eq_rect Logic.eq_sym];
    destruct icmp; cbn; eauto;
    repeat (break_goal_fast; cbn); repeat constructor.
Qed.

(** [ptr_to_addr]: related pointers have the same address, which both
      sides reduce to the same fixed-width integer. *)
Lemma I2F_ptr_to_addr : forall a a',
    I2F_Addr a a' ->
    I2F_EOU I2F_dvalue_base (@ptr_to_addr PInf a) (@ptr_to_addr PFin a').
Proof.
  intros [z p] [i p'] [HI ->]; red in HI; subst.
  cbn; repeat constructor.
Qed.

(** The scalar comparison dispatcher: pointers are compared as their
      addresses, everything else directly. *)
Lemma I2F_eval_icmp_base : forall samesign icmp v1 v2 v1' v2',
    I2F_dvalue_base v1 v1' ->
    I2F_dvalue_base v2 v2' ->
    I2F_EOU I2F_dvalue_base
      (@eval_icmp_base PInf samesign icmp v1 v2)
      (@eval_icmp_base PFin samesign icmp v1' v2').
Proof.
  intros * H1 H2.
  pose proof (I2F_eval_icmp_int_base samesign icmp H1 H2) as INT.
  destruct H1; destruct H2; try exact INT.
  unfold eval_icmp_base.
  eapply I2F_EOU_bind; [apply I2F_ptr_to_addr; auto | intros].
  eapply I2F_EOU_bind; [apply I2F_ptr_to_addr; auto | intros].
  apply I2F_eval_icmp_int_base; auto.
Qed.

Lemma I2F_eval_icmp a1 a2 b1 b2 samesign cmp dt :
  I2F_dvalue a1 b1 ->
  I2F_dvalue a2 b2 ->
  I2F_EOU I2F_dvalue (eval_icmp samesign cmp dt a1 a2)
    (eval_icmp samesign cmp dt b1 b2).
Proof.
  intros H1 H2.
  destruct dt as [ ? | ? ? | [|] sz t ]; unfold eval_icmp.
  3: i2f_vector_case I2F_eval_icmp_base sz H1 H2.
  all: i2f_scalar_case I2F_eval_icmp_base H1 H2.
Qed.

Lemma I2F_eval_fop_base : forall c v1 v2 v1' v2',
    I2F_dvalue_base v1 v1' ->
    I2F_dvalue_base v2 v2' ->
    I2F_EOU I2F_dvalue_base
      (@eval_fop_base PInf c v1 v2)
      (@eval_fop_base PFin c v1' v2').
Proof.
  intros * H1 H2.
  induction H1; induction H2; cbn; eauto;
    destruct c; cbn; try (break_goal_fast; cbn); eauto.
Qed.

Lemma I2F_eval_fop a1 a2 b1 b2 fop dt :
  I2F_dvalue a1 b1 ->
  I2F_dvalue a2 b2 ->
  I2F_EOU I2F_dvalue (eval_fop fop dt a1 a2) (eval_fop fop dt b1 b2).
Proof.
  intros H1 H2.
  destruct dt as [ ? | ? ? | [|] sz t ]; unfold eval_fop.
  3: i2f_vector_case I2F_eval_fop_base sz H1 H2.
  all: i2f_scalar_case I2F_eval_fop_base H1 H2.
Qed.

Lemma I2F_eval_fcmp_base : forall c v1 v2 v1' v2',
    I2F_dvalue_base v1 v1' ->
    I2F_dvalue_base v2 v2' ->
    I2F_EOU I2F_dvalue_base
      (@eval_fcmp_base PInf c v1 v2)
      (@eval_fcmp_base PFin c v1' v2').
Proof.
  intros * H1 H2.
  induction H1; induction H2; cbn; eauto;
    unfold float_cmp, double_cmp; destruct c; cbn;
    repeat (break_goal_fast; cbn); eauto.
Qed.

Lemma I2F_eval_fcmp a1 a2 b1 b2 cmp dt :
  I2F_dvalue a1 b1 ->
  I2F_dvalue a2 b2 ->
  I2F_EOU I2F_dvalue (eval_fcmp cmp dt a1 a2)
    (eval_fcmp cmp dt b1 b2).
Proof.
  intros H1 H2.
  destruct dt as [ ? | ? ? | [|] sz t ]; unfold eval_fcmp.
  3: i2f_vector_case I2F_eval_fcmp_base sz H1 H2.
  all: i2f_scalar_case I2F_eval_fcmp_base H1 H2.
Qed.

(** * Bitcast: relating the byte-serialization round-trip.

*)

(** The semantic relation on lazy memory bytes: equal byte values. *)
Definition I2F_memory_byte (b : @memory_byte PInf) (b' : @memory_byte PFin) : Prop :=
  I2F_dvalue_bv b b'.

(* [EOUP]'s monad instance is local to [MemoryBytes.v]; re-register it
     so that [map_monad] at [EOUP] can be spoken about here. *)
#[local] Existing Instance EOUP_Monad.


#[local] Arguments absorb_pois : simpl never.

Lemma I2F_absorb_pois {A1 A2} (RR : A1 -> A2 -> Prop) (c1 : EOUP A1) (c2 : EOUP A2)
  (k1 : A1 -> EOU (@dvalue_base PInf)) (k2 : A2 -> EOU (@dvalue_base PFin)) :
  I2F_EOUP RR c1 c2 ->
  (forall a1 a2, RR a1 a2 -> I2F_EOU I2F_dvalue_base (k1 a1) (k2 a2)) ->
  I2F_EOU I2F_dvalue_base (@absorb_pois PInf A1 c1 k1) (@absorb_pois PFin A2 c2 k2).
Proof.
  intros HC K; unfold absorb_pois.
  eapply I2F_EOUP_EOU in HC.
  eapply I2F_EOU_bind with (RA := (MaybePoisonRel RR)); auto.
  intros a1 a2 H. inversion H; subst; [apply K;auto | repeat constructor].
Qed.


(* [break_match_goal], but refusing to destruct [EOU]-typed scrutinees
     opaquely: on those the two sides must be reduced in lockstep, either
     because the scrutinees are the same term or through a dedicated
     lemma. Failing the outer candidate lets the goal-matching backtrack
     to the inner (boolean, type) tests. *)
Ltac break_match_goal_safe :=
  match goal with
  | |- context [match ?X with _ => _ end] =>
      lazymatch type of X with
      | EOU _ => fail
      | _ => destruct X eqn:?
      end
  end.

(* Close an in-range [from_Z_bits] success branch: extract the bounds
     from the guard, then relate [z] with [repr z] through
     [unsigned_repr], wrapped either as an intptr value or as an
     address. *)
Ltac i2f_in_range_case :=
  match goal with
  | B : ((_ <=? _)%Z && (_ >=? _)%Z)%bool = true |- _ =>
      apply andb_prop in B as [LE GE];
      apply Z.leb_le in LE; apply Z.geb_le in GE
  end.

Lemma I2F_memory_bit_to_bit mb1 mb2 :
    I2F_memory_bit mb1 mb2 ->
    I2F_EOUP Logic.eq (memory_bit_to_bit mb1) (memory_bit_to_bit mb2).
Proof.
  intros H.
  inversion H; subst.
  - destruct p. destruct p'. simpl in H0. destruct H0; subst.
    inversion H0. subst.
    cbn. constructor. reflexivity.
  - cbn. constructor.
  - cbn.  constructor. reflexivity.
Qed.


Lemma I2F_memory_bits_to_Z bits1 bits2 :
    Forall2 I2F_memory_bit bits1 bits2 ->
    I2F_EOUP Logic.eq (memory_bits_to_Z bits1) (memory_bits_to_Z bits2).
Proof.
  intros H.
  unfold memory_bits_to_Z.
  eapply I2F_EOUP_bind with (RA:=Forall2 Logic.eq).
  eapply I2F_EOUP_map_monad2 with (RA:=I2F_memory_bit); auto.
  intros. apply I2F_memory_bit_to_bit; auto.
  intros.
  constructor. 
  apply Forall2_eq in H0. subst.
  reflexivity.
Qed.  
  
Lemma I2F_memory_byte_to_Z mb1 mb2 :
    I2F_memory_byte mb1 mb2 ->
    I2F_EOUP Logic.eq (memory_byte_to_Z mb1) (memory_byte_to_Z mb2).
Proof.
  intros H.
  inversion H; subst.
  - constructor. reflexivity.
  - cbn in *.
    destruct p. destruct p'.  simpl in H0. intuition. subst.
    inversion H1. subst.
    constructor. cbn. reflexivity.
  - cbn.
    eapply I2F_EOUP_bind with (RA:=Forall2 Logic.eq).
    eapply I2F_EOUP_map_monad2 with (RA:=I2F_memory_bit); auto.
    intros. eapply I2F_memory_bit_to_bit. assumption.
    intros. 
    apply Forall2_eq in H1. subst.
    constructor.
    reflexivity.
Qed.  

(** ** Bit-level plumbing *)
Lemma I2F_memory_byte_to_memory_bits mb mb' :
  I2F_memory_byte mb mb' ->
  Forall2 I2F_memory_bit (memory_byte_to_memory_bits mb) (memory_byte_to_memory_bits mb').
Proof.
  intros H; red in H; inversion H; subst.
  - (* BYTE__I *)
    apply Forall2_rev_append; [| constructor].
    apply Forall2_rev_loop_acc; [intros; constructor; auto | constructor].
  - (* BYTE_Pointer *)
    apply Forall2_rev_append; [| constructor].
    apply Forall2_rev_loop_acc; [intros; constructor; auto | constructor].
  - (* BYTE_Mixed *)
    assumption.
Qed.

(* [concat_bytes_Z_mixed] now recurses with a positional shift rather than an
   accumulator, so the induction follows the list directly: the last byte
   contributes its low bits (the same integer on both sides for a [BYTE_I],
   related bits otherwise), and every earlier byte contributes through two
   binds. *)
Lemma I2F_concat_bytes_Z_mixed extra_bits : forall dbs dbs',
    Forall2 I2F_memory_byte dbs dbs' ->
    I2F_EOUP Logic.eq (concat_bytes_Z_mixed extra_bits dbs)
                      (concat_bytes_Z_mixed extra_bits dbs').
Proof.
  induction dbs as [| x l IH]; intros dbs' H;
    inversion H as [| ? y ? l' Hxy Hl]; subst.
  - cbn; constructor; reflexivity.
  - destruct l as [| d r].
    + (* the last byte *)
      inversion Hl; subst.
      pose proof (I2F_memory_byte_to_memory_bits Hxy) as HB.
      red in Hxy; destruct Hxy; cbn [concat_bytes_Z_mixed];
        [ cbn; constructor; reflexivity | .. ];
        apply I2F_memory_bits_to_Z, Forall2_take; exact HB.
    + (* an earlier byte *)
      inversion Hl as [| ? e ? r' Hde Hr]; subst.
      rewrite 2 concat_bytes_Z_mixed_cons2.
      eapply I2F_EOUP_bind with (RA := Logic.eq);
        [apply I2F_memory_byte_to_Z; assumption |].
      intros z1 z2 <-.
      eapply I2F_EOUP_bind with (RA := Logic.eq); [apply IH; assumption |].
      intros r1 r2 <-.
      constructor; reflexivity.
Qed.

Lemma I2F_memory_bytes_to_int (bit_sz : positive) dbs dbs' :
    Forall2 I2F_memory_byte dbs dbs' ->
    I2F_EOUP Logic.eq (memory_bytes_to_int bit_sz dbs) (memory_bytes_to_int bit_sz dbs'). 
Proof.
  intros H.
  unfold memory_bytes_to_int.
  destruct (negb (N.pos bit_sz mod 8 =? 0)%N).
  - eapply I2F_concat_bytes_Z_mixed. assumption.
  - eapply I2F_EOUP_bind with (RA:=Forall2 Logic.eq).
    eapply I2F_EOUP_map_monad2 with (RA:=I2F_memory_byte); auto.
    apply I2F_memory_byte_to_Z.
    intros.
    apply Forall2_eq in H0. subst.
    constructor. reflexivity.
Qed.    

Lemma in_bounds_case k (x : Z)
  (LE: x <= @max_unsigned k)
  (GE : 0 <= x) :
  x = @unsigned k (repr x).
Proof.
  rewrite unsigned_repr; auto.
Qed.


(*
Lemma I2F_EOUP_valid_pointer_bits p p' base offset bits bits' 
  (H : I2F_Addr p p')
  (HM : 


  Fixpoint valid_pointer_bits p base offset bits : EOUP bool :=
    match bits with
    | [] => ret (N.eqb offset 8)
    | (Bit_ptr q j) :: rest  =>
        if eq_dec_ptr p q then
          if N.eqb j (base + offset) then
            valid_pointer_bits p base (1+offset) rest 
          else
            ret false
        else
          ret false
    | _ => ret Pois
    end.
  
  Definition valid_pointer_byte (p:ptr) (idx:N) (mb:memory_byte) : EOUP bool :=
    match mb with
    | BYTE_Pointer q i =>
        if eq_dec_ptr p q then ret (N.eqb idx i) else ret false 
    | BYTE_Mixed bits =>
        valid_pointer_bits p (idx * 8) 0 bits 
    | BYTE_I _ => ret false
    end.
 *)

(* NOTE: we use proof irrelevance here *)
Lemma unsigned_inj : forall sz x y, (@unsigned sz) x = unsigned y -> x = y.
Proof.
  intros.
  unfold unsigned in H.
  unfold intval in H.
  destruct x. destruct y.
  subst.
  specialize (proof_irrelevance _ intrange intrange0) as H.
  rewrite H.
  reflexivity.
Qed.  
  
(* TODO: this is a pretty ugly proof. *)
Lemma I2F_EOUP_valid_pointer_bits p p' base offset bits bits'  
  (HP: I2F_Addr p p')
  (HB: Forall2 I2F_memory_bit bits bits') :
  I2F_EOUP Logic.eq (@valid_pointer_bits PInf p base offset bits) (@valid_pointer_bits PFin p' base offset bits').
Proof.
  revert base offset.
  induction HB.
  - constructor. reflexivity.
  - intros. inversion H; subst. 
    + unfold valid_pointer_bits.
      repeat break_match_goal_safe; subst; try constructor; auto.
      * unfold I2F_Addr in H0.
        destruct p0. destruct p'0.
        intuition. subst.
        
        inversion H. subst.
        destruct p'.
        inversion HP. subst.
        inversion H0. subst.
        unfold I2F_Iptr in *.
        apply unsigned_inj in H1.
        subst.
        contradiction.
      * unfold I2F_Addr in H0.
        destruct p0. destruct p'0.
        intuition. subst.
        inversion H. subst.
        destruct p.
        inversion HP. subst.
        inversion H0. subst.
        unfold I2F_Iptr in *.
        subst.
        contradiction.
    + repeat constructor.
    + repeat constructor.
Qed.      
        
      
Lemma I2F_EOUP_valid_pointer_byte p p' idx byte byte'  
  (HP: I2F_Addr p p')
  (HB: I2F_memory_byte byte byte') :
  I2F_EOUP Logic.eq (@valid_pointer_byte PInf p idx byte) (@valid_pointer_byte PFin p' idx byte').
Proof.
  inversion HB.
  - repeat constructor.
  - subst.
    unfold valid_pointer_byte.
    repeat break_match_goal_safe; subst; try constructor; auto.
    + unfold I2F_Addr in HP.
      destruct p0.
      destruct p'.
      destruct p'0.
      unfold I2F_Addr in H.
      intuition. subst.
      
      unfold I2F_Iptr in *.
      subst.
      apply unsigned_inj in H2. subst.
      contradiction.
    + unfold I2F_Addr in HP.
      destruct p0.
      destruct p'0.
      destruct p.
      unfold I2F_Addr in H.
      intuition. subst.
      unfold I2F_Iptr in *.
      subst.
      contradiction.
  - cbn.
    eapply I2F_EOUP_valid_pointer_bits; auto.
Qed.    
  
                                  
Lemma I2F_EOUP_valid_pointer_bytes p p' idx bytes bytes' 
  (HP: I2F_Addr p p')
  (HB: Forall2 I2F_memory_byte bytes bytes') :
  I2F_EOUP Logic.eq (@valid_pointer_bytes PInf p idx bytes) (@valid_pointer_bytes PFin p' idx bytes').
Proof.
  revert idx.
  induction HB; intros.
  - repeat constructor.
  - eapply I2F_EOUP_bind with (RA:=Logic.eq).
    apply I2F_EOUP_valid_pointer_byte; auto.
    intros. subst.
    destruct a2; auto.
    repeat constructor.
Qed.    

Lemma I2F_from_Z : forall z, I2F_EOU I2F_Iptr (@from_Z IPZ z) (@from_Z IP64Bit z).
Proof.
  intros z; cbn; unfold from_Z_bits.
  destruct ((z <=? @Integers.max_unsigned 64) && (z >=? 0))%Z eqn:RANGE.
  - constructor.
    red.
    apply andb_prop in RANGE as [LE GE].
    apply Z.leb_le in LE; apply Z.geb_le in GE.
    symmetry; apply Integers.unsigned_repr.
    unfold Integers.max_unsigned in *; lia.
  - constructor.
Qed.

Lemma I2F_int_to_ptr : forall z pr,
    I2F_EOU I2F_Addr (@int_to_ptr _ _ (@PIV IPZ) z pr) (@int_to_ptr _ _ (@PIV IP64Bit) z pr).
Proof.
  intros z pr.
  eapply I2F_EOU_bind; [apply I2F_from_Z |].
  intros a1 a2 Ha; constructor; auto.
Qed.

(** A byte list that is not one whole pointer reads back as its address,
    with no provenance: the address is the same on both sides, and only the
    finite [int_to_ptr] can run out of range (an [OOM] on the right). *)
Lemma I2F_EOUP_fmap_NoPois {A1 A2} (RR : A1 -> A2 -> Prop) (m1 : EOU A1) (m2 : EOU A2) :
  I2F_EOU RR m1 m2 -> I2F_EOUP RR (NoPois <$> m1) (NoPois <$> m2).
Proof. intros []; cbn; constructor; auto. Qed.

Lemma I2F_EOUP_memory_bytes_to_address_ptr dbs dbs'
  (F : Forall2 I2F_memory_byte dbs dbs') :
  I2F_EOUP I2F_Addr (memory_bytes_to_address_ptr dbs) (memory_bytes_to_address_ptr dbs').
Proof.
  unfold memory_bytes_to_address_ptr.
  eapply I2F_EOUP_bind with (RA := Forall2 Logic.eq).
  - apply I2F_EOUP_map_monad2 with (RA:=I2F_memory_byte); auto.
    apply I2F_memory_byte_to_Z.
  - intros zs1 zs2 HZ; apply Forall2_eq in HZ; subst.
    apply I2F_EOUP_fmap_NoPois, I2F_int_to_ptr.
Qed.

Lemma I2F_EOUP_memory_bytes_to_pointer dbs dbs'
  (F : Forall2 I2F_memory_byte dbs dbs') :
  I2F_EOUP I2F_Addr (memory_bytes_to_pointer dbs) (memory_bytes_to_pointer dbs').
Proof.
  pose proof (I2F_EOUP_memory_bytes_to_address_ptr F) as HA.
  unfold memory_bytes_to_pointer.
  inversion F as [| b b' bs bs' HB FT]; subst; [exact HA |].
  red in HB; inversion HB as [x | q q' n HQ | bits bits' FB]; subst; try exact HA.
  - eapply I2F_EOUP_bind with (RA:=Logic.eq).
    apply I2F_EOUP_valid_pointer_bytes; auto.
    intros; subst.
    destruct a2; [constructor; auto | exact HA].
  - inversion FB as [| c c' cs cs' HC FC]; subst; try exact HA.
    inversion HC as [q q' j HQ | |]; subst; try exact HA.
    eapply I2F_EOUP_bind with (RA:=Logic.eq).
    apply I2F_EOUP_valid_pointer_bytes; auto.
    intros; subst.
    destruct a2; [constructor; auto | exact HA].
Qed.      
      

(** * Deserialization at the byte type [DTYPE_B]

    [memory_bytes_to_dvalue_base] at [DTYPE_B] goes through
    [all_poison_bytes] and [memory_bytes_to_byte_value]; the latter is
    the one place in deserialization that *inspects* the result of
    [memory_bytes_to_int] / [memory_bytes_to_pointer] and falls through
    to the next representation rather than propagating it. The three
    groups of lemmas below supply, in order: the bit-level [Forall2]
    plumbing, the agreement of the poison test, and the branch alignment
    that the fall-through needs. *)



Lemma I2F_get_bits_of_memory_byte_list dbs dbs' :
  Forall2 I2F_memory_byte dbs dbs' ->
  forall bit_sz acc acc',
    Forall2 I2F_memory_bit acc acc' ->
    Forall2 I2F_memory_bit
      (get_bits_of_memory_byte_list bit_sz dbs acc)
      (get_bits_of_memory_byte_list bit_sz dbs' acc').
Proof.
  intros F; induction F as [| b b' bs bs' HB F IH]; intros bit_sz acc acc' HA; cbn.
  - break_match_goal.
    + auto. 
    + apply Forall2_rev_loop_acc; intros; auto.
  - assert (HBITS : Forall2 I2F_memory_bit
                      (memory_byte_to_memory_bits b) (memory_byte_to_memory_bits b'))
      by (apply I2F_memory_byte_to_memory_bits; auto).
    break_match_goal.
    + apply Forall2_rev_append; auto; now apply Forall2_take.
    + apply IH; now apply Forall2_rev_append.
Qed.

(** ** The poison test agrees on related byte lists

    [all_poison_bytes] guards the [DVALUE_Poison] short-circuit, so the
    two sides must take the same branch of the [if]. *)
Lemma I2F_is_poison_bit b b' :
  I2F_memory_bit b b' -> is_poison_bit b = is_poison_bit b'.
Proof. intros H; inversion H; subst; reflexivity. Qed.

Lemma I2F_all_poison_bits bits bits' :
  Forall2 I2F_memory_bit bits bits' -> all_poison_bits bits = all_poison_bits bits'.
Proof.
  intros F; unfold all_poison_bits; induction F; cbn; auto.
  erewrite I2F_is_poison_bit by eauto; now rewrite IHF.
Qed.

Lemma I2F_is_all_poison_byte mb mb' :
  I2F_memory_byte mb mb' -> is_all_poison_byte mb = is_all_poison_byte mb'.
Proof.
  intros H; red in H; inversion H; subst; cbn [is_all_poison_byte]; auto.
  now apply I2F_all_poison_bits.
Qed.

(* Related byte lists split at the same place, and the two suffixes stay
   related.  [all_poison_bytes] is now a projection of this. *)
Lemma I2F_poison_split dbs dbs' :
  Forall2 I2F_memory_byte dbs dbs' ->
  fst (poison_split dbs) = fst (poison_split dbs')
  /\ Forall2 I2F_memory_byte (snd (poison_split dbs)) (snd (poison_split dbs')).
Proof.
  intros F; induction F as [| b b' bs bs' HB F IH]; [split; cbn; auto |].
  cbn [poison_split].
  erewrite I2F_is_all_poison_byte by eauto.
  destruct (is_all_poison_byte b') eqn:E.
  - destruct IH as [E1 F1].
    destruct (poison_split bs) as [k1 t1], (poison_split bs') as [k2 t2].
    cbn in E1, F1 |- *; split; [now rewrite E1 | assumption].
  - split; cbn; auto.
Qed.

Lemma I2F_all_poison_bytes dbs dbs' :
  Forall2 I2F_memory_byte dbs dbs' -> all_poison_bytes dbs = all_poison_bytes dbs'.
Proof.
  intros F; unfold all_poison_bytes.
  destruct (I2F_poison_split F) as [_ FS].
  destruct FS; reflexivity.
Qed.

(** ** Branch alignment

    [I2F_EOUP]'s cuts (UB on the left, OOM on the right) let the two
    sides diverge, which is fine wherever the computation is used
    monadically --- but [memory_bytes_to_byte_value] pattern-matches on
    [memory_bytes_to_int] / [memory_bytes_to_pointer] and silently falls
    through on anything that is not a [NoPois] return, so a cut on one
    side would send the two sides down different branches. Neither
    computation can actually be UB or OOM ([no_cut] below), which
    collapses [I2F_EOUP] to the three lockstep shapes. *)

Definition no_cut {A} (c : @EOU A) : Prop :=
  match c with
  | raise_ub _ => False
  | raise_oom _ => False
  | _ => True
  end.

Lemma no_cut_ret {A} (a : A) : no_cut (raise_ret a).
Proof. exact I. Qed.

Lemma no_cut_bind_EOUP {A B} (c : EOUP A) (k : A -> EOUP B) :
  no_cut c -> (forall a, no_cut (k a)) -> no_cut (bind (m := EOUP) c k).
Proof. destruct c as [s|s|s|[a|]]; cbn; auto; contradiction. Qed.

Lemma no_cut_map_monad_EOUP {A B} (f : A -> EOUP B) :
  (forall a, no_cut (f a)) -> forall l, no_cut (map_monad (m := EOUP) f l).
Proof.
  intros Hf l; induction l as [| a l IH]; [exact I |].
  cbn [map_monad].
  apply no_cut_bind_EOUP; auto; intros b.
  apply no_cut_bind_EOUP; auto; intros bs; exact I.
Qed.

Section NoCut.
  Context {Pa : Params}.

  Lemma no_cut_memory_bit_to_bit mb : no_cut (memory_bit_to_bit mb).
  Proof. destruct mb; exact I. Qed.

  Lemma no_cut_memory_bits_to_Z bits : no_cut (memory_bits_to_Z bits).
  Proof.
    unfold memory_bits_to_Z.
    apply no_cut_bind_EOUP; [| intros; exact I].
    apply no_cut_map_monad_EOUP, no_cut_memory_bit_to_bit.
  Qed.

  Lemma no_cut_memory_byte_to_Z mb : no_cut (memory_byte_to_Z mb).
  Proof. destruct mb; try exact I; apply no_cut_memory_bits_to_Z. Qed.

  (* One unfolding step; [cbn] would reduce two levels deep. *)
  Lemma no_cut_concat_bytes_Z_mixed extra : forall dbs,
      no_cut (concat_bytes_Z_mixed extra dbs).
  Proof.
    induction dbs as [| b rest IH]; [exact I |].
    destruct rest as [| d rest'].
    - destruct b; cbn [concat_bytes_Z_mixed];
        first [exact I | apply no_cut_memory_bits_to_Z].
    - rewrite concat_bytes_Z_mixed_cons2.
      apply no_cut_bind_EOUP; [apply no_cut_memory_byte_to_Z | intros].
      apply no_cut_bind_EOUP; [apply IH | intros; exact I].
  Qed.

  Lemma no_cut_memory_bytes_to_int sz dbs : no_cut (memory_bytes_to_int sz dbs).
  Proof.
    unfold memory_bytes_to_int; break_match_goal.
    - apply no_cut_concat_bytes_Z_mixed.
    - apply no_cut_bind_EOUP; [| intros; exact I].
      apply no_cut_map_monad_EOUP, no_cut_memory_byte_to_Z.
  Qed.

  Lemma no_cut_valid_pointer_bits p base : forall bits offset,
      no_cut (valid_pointer_bits p base offset bits).
  Proof.
    induction bits as [| b bits IH]; intros offset; [exact I |].
    destruct b; try exact I.
    cbn; repeat break_match_goal; try exact I; apply IH.
  Qed.

  Lemma no_cut_valid_pointer_byte p idx mb : no_cut (valid_pointer_byte p idx mb).
  Proof.
    destruct mb as [q i | x | bits]; cbn.
    - break_match_goal; exact I.
    - exact I.
    - apply no_cut_valid_pointer_bits.
  Qed.

  Lemma no_cut_valid_pointer_bytes p : forall bytes idx,
      no_cut (valid_pointer_bytes p idx bytes).
  Proof.
    induction bytes as [| b bs IH]; intros idx; [exact I |].
    cbn [valid_pointer_bytes].
    apply no_cut_bind_EOUP; [apply no_cut_valid_pointer_byte |].
    intros []; [apply IH | exact I].
  Qed.

End NoCut.

(** ** Putting it together *)

Lemma I2F_EOUP_no_cut_inv {A1 A2} (RR : A1 -> A2 -> Prop) c1 c2 :
  I2F_EOUP RR c1 c2 -> no_cut c1 -> no_cut c2 ->
  (exists a1 a2, c1 = raise_ret (NoPois a1) /\ c2 = raise_ret (NoPois a2) /\ RR a1 a2)
  \/ (c1 = raise_ret (@Pois A1) /\ c2 = raise_ret (@Pois A2))
  \/ (exists s1 s2, c1 = raise_error s1 /\ c2 = raise_error s2).
Proof. intros [] N1 N2; eauto 10; contradiction. Qed.

Lemma I2F_mixed_fallback sz dbs dbs' :
  Forall2 I2F_memory_byte dbs dbs' ->
  I2F_dvalue_bv
    (@BYTE_Mixed PInf sz (rev_append (get_bits_of_memory_byte_list (N.pos sz) dbs []) []))
    (@BYTE_Mixed PFin sz (rev_append (get_bits_of_memory_byte_list (N.pos sz) dbs' []) [])).
Proof.
  intros F; constructor.
  apply Forall2_rev_append; [| constructor].
  apply I2F_get_bits_of_memory_byte_list; auto.
Qed.

(** The reader's pointer-bit test, which guards its [BYTE_I] branch,
    agrees on related byte lists. *)
Lemma I2F_is_ptr_bit b b' :
  I2F_memory_bit b b' -> is_ptr_bit b = is_ptr_bit b'.
Proof. intros H; inversion H; subst; reflexivity. Qed.

Lemma I2F_existsb_ptr_bits sz dbs dbs' :
  Forall2 I2F_memory_byte dbs dbs' ->
  existsb is_ptr_bit
    (rev_append (@get_bits_of_memory_byte_list PInf (N.pos sz) dbs []) [])
  = existsb is_ptr_bit
      (rev_append (@get_bits_of_memory_byte_list PFin (N.pos sz) dbs' []) []).
Proof.
  intros F.
  assert (HB : Forall2 I2F_memory_bit
                 (rev_append (@get_bits_of_memory_byte_list PInf (N.pos sz) dbs []) [])
                 (rev_append (@get_bits_of_memory_byte_list PFin (N.pos sz) dbs' []) [])).
  { apply Forall2_rev_append; [| constructor].
    apply I2F_get_bits_of_memory_byte_list; auto. }
  induction HB; cbn; auto.
  erewrite I2F_is_ptr_bit by eauto; now rewrite IHHB.
Qed.

(** The reader's pointer-slice recognition transports across refinement:
    related bytes answer [pointer_byte_at] identically, so the two sides find
    the same slice (at the same byte index) or neither does. *)
Lemma I2F_pointer_byte_at p p' idx mb mb'
  (HP : I2F_Addr p p')
  (HB : I2F_memory_byte mb mb') :
  @pointer_byte_at PInf p idx mb = @pointer_byte_at PFin p' idx mb'.
Proof.
  unfold pointer_byte_at.
  pose proof (I2F_EOUP_valid_pointer_byte p p' idx HP HB) as H.
  apply I2F_EOUP_no_cut_inv in H;
    [| apply (@no_cut_valid_pointer_byte PInf)
     | apply (@no_cut_valid_pointer_byte PFin) ].
  destruct H as [(b1 & b2 & -> & -> & <-) | [(-> & ->) | (s1 & s2 & -> & ->)]];
    reflexivity.
Qed.

Lemma I2F_pointer_slice_from p p' dbs dbs'
  (HP : I2F_Addr p p')
  (F : Forall2 I2F_memory_byte dbs dbs') :
  forall idx, @pointer_slice_from PInf p idx dbs = @pointer_slice_from PFin p' idx dbs'.
Proof.
  induction F as [| x y xs ys Hxy F IH]; intros idx; cbn; [reflexivity |].
  now rewrite (I2F_pointer_byte_at _ _ idx HP Hxy), IH.
Qed.

Lemma I2F_memory_bytes_to_pointer_slice dbs dbs'
  (F : Forall2 I2F_memory_byte dbs dbs') :
  match @memory_bytes_to_pointer_slice PInf dbs,
        @memory_bytes_to_pointer_slice PFin dbs' with
  | None, None => True
  | Some (p, k), Some (p', k') => I2F_Addr p p' /\ k = k'
  | _, _ => False
  end.
Proof.
  unfold memory_bytes_to_pointer_slice.
  destruct F as [| x y xs ys Hxy F]; [exact I |].
  destruct Hxy as [i | p p' n HA | bits bits' HBits]; cbv beta iota; [exact I | |].
  - (* packed [BYTE_Pointer] head *)
    assert (FC : Forall2 I2F_memory_byte
                   (@BYTE_Pointer PInf 8 p n :: xs) (@BYTE_Pointer PFin 8 p' n :: ys)).
    { constructor; [constructor; assumption | assumption]. }
    pose proof (I2F_pointer_slice_from _ _ HA FC n) as EQ.
    (* [rewrite EQ] does not fire: the two sides differ only in the hidden
       [Params] argument, convertible but not syntactically equal.  Taking the
       terms out of the goal sidesteps that. *)
    match goal with
    | |- context [if ?b1 then Some (p, n) else None] =>
        match goal with
        | |- context [if ?b2 then Some (p', n) else None] =>
            replace b1 with b2 by (symmetry; exact EQ);
            destruct b2; cbv beta iota; [split; auto | exact I]
        end
    end.
  - (* expanded [BYTE_Mixed] head: only a leading [Bit_ptr] starts a slice *)
    destruct HBits as [| b b' bs bs' Hb HBs]; cbv beta iota; [exact I |].
    destruct Hb as [q q' j HA | | ]; cbv beta iota; [| exact I | exact I].
    assert (FC : Forall2 I2F_memory_byte
                   (@BYTE_Mixed PInf 8 (@Bit_ptr PInf q j :: bs) :: xs)
                   (@BYTE_Mixed PFin 8 (@Bit_ptr PFin q' j :: bs') :: ys)).
    { constructor; [| assumption].
      constructor.
      constructor; [constructor; assumption | assumption]. }
    pose proof (I2F_pointer_slice_from _ _ HA FC (j / 8)%N) as EQ.
    match goal with
    | |- context [if ?b1 then Some (q, (j / 8)%N) else None] =>
        match goal with
        | |- context [if ?b2 then Some (q', (j / 8)%N) else None] =>
            replace b1 with b2 by (symmetry; exact EQ);
            destruct b2; cbv beta iota; [split; auto | exact I]
        end
    end.
Qed.

(* The bit-level reading: related bytes agree on whether a pointer or
   poison bit sends it to [BYTE_Mixed]; otherwise both read the same
   integer. *)
Lemma I2F_memory_bytes_to_bits_value sz dbs dbs' :
  Forall2 I2F_memory_byte dbs dbs' ->
  I2F_dvalue_bv
    (@memory_bytes_to_bits_value PInf sz dbs)
    (@memory_bytes_to_bits_value PFin sz dbs').
Proof.
  intros F.
  assert (HB : Forall2 I2F_memory_bit
                 (rev_append (@get_bits_of_memory_byte_list PInf (N.pos sz) dbs []) [])
                 (rev_append (@get_bits_of_memory_byte_list PFin (N.pos sz) dbs' []) [])).
  { apply Forall2_rev_append; [| constructor].
    apply I2F_get_bits_of_memory_byte_list; auto. }
  unfold memory_bytes_to_bits_value; cbv zeta.
  match goal with
  | |- I2F_dvalue_bv (if ?b1 then _ else _) (if ?b2 then _ else _) =>
      replace b2 with b1
        by (rewrite (I2F_existsb_ptr_bits sz F), (I2F_existsb_poison_bits HB);
            reflexivity);
      destruct b1; [constructor; exact HB |]
  end.
  pose proof (I2F_memory_bytes_to_int sz F) as HI.
  apply I2F_EOUP_no_cut_inv in HI;
    [| apply (@no_cut_memory_bytes_to_int PInf)
     | apply (@no_cut_memory_bytes_to_int PFin) ].
  destruct HI as [(x1 & x2 & -> & -> & <-) | [(-> & ->) | (s1 & s2 & -> & ->)]];
    [constructor | rewrite (I2F_int_bits_to_Z HB); constructor ..].
Qed.

Lemma I2F_memory_bytes_to_byte_value sz dbs dbs' :
  Forall2 I2F_memory_byte dbs dbs' ->
  I2F_EOU I2F_dvalue_bv
    (@memory_bytes_to_byte_value PInf sz dbs)
    (@memory_bytes_to_byte_value PFin sz dbs').
Proof.
  intros F.
  unfold memory_bytes_to_byte_value.
  pose proof (I2F_memory_bytes_to_pointer_slice F) as HS.
  destruct (@memory_bytes_to_pointer_slice PInf dbs) as [[p1 k1] |] eqn:E1;
    destruct (@memory_bytes_to_pointer_slice PFin dbs') as [[p2 k2] |] eqn:E2;
    try contradiction.
  - (* both a pointer slice, at the same index: the alignment test agrees *)
    destruct HS as [HA ->].
    destruct (pointer_chunk_aligned sz k2); constructor;
      [now constructor | now apply I2F_memory_bytes_to_bits_value].
  - (* neither: both read the bits *)
    constructor; now apply I2F_memory_bytes_to_bits_value.
Qed.

(** Deserialization at base types: every arm funnels through the shared
      [EOUP] stream of [memory_byte_value]s (equal by [I2F_mbyte]);
      [DTYPE_Iptr] and [DTYPE_Pointer] then run the finite in-range
      analysis. *)
Lemma I2F_dvalue_bv_all_poison sz (bv : @dvalue_bv PInf sz) (bv' : @dvalue_bv PFin sz) :
  I2F_dvalue_bv bv bv' -> dvalue_bv_all_poison bv = dvalue_bv_all_poison bv'.
Proof.
  intros H; inversion H as [| | bits bits' F]; subst; cbn [dvalue_bv_all_poison]; auto.
  clear H; induction F; cbn; auto.
  erewrite I2F_is_poison_bit by eauto; now rewrite IHF.
Qed.

Lemma I2F_memory_bytes_to_dvalue_base : forall t dbs dbs',
    Forall2 I2F_memory_byte dbs dbs' ->
    I2F_EOU I2F_dvalue_base
      (@memory_bytes_to_dvalue_base PInf dbs t)
      (@memory_bytes_to_dvalue_base PFin dbs' t).
Proof.
  intros t dbs dbs' F; destruct t; cbn; auto.
  - (* DTYPE_I *)
    eapply I2F_absorb_pois; eauto.
    apply I2F_memory_bytes_to_int; auto.
    intros; subst; repeat constructor.
  - (* DTYPE_Iptr *)
    eapply I2F_absorb_pois; eauto.
    apply I2F_EOUP_map_monad2 with (RA:=I2F_memory_byte); auto.
    apply I2F_memory_byte_to_Z; auto.
    intros.
    unfold from_Z_bits.
      repeat (break_match_goal_safe; cbn); auto.
      apply Forall2_eq in H. subst.
      repeat constructor.
      unfold I2F_Iptr.
      i2f_in_range_case.
      erewrite <- in_bounds_case; auto.
  - (* DTYPE_Pointer *)
    eapply I2F_absorb_pois; eauto.
    apply I2F_EOUP_memory_bytes_to_pointer; auto.
  - (* DTYPE_FP *)
    destruct fp; cbn; auto.
    eapply I2F_absorb_pois; eauto.
    apply I2F_EOUP_map_monad2 with (RA:=I2F_memory_byte); auto.
    apply I2F_memory_byte_to_Z.
    intros.
    apply Forall2_eq in H. subst.
    repeat constructor.
    eapply I2F_absorb_pois; eauto.
    apply I2F_EOUP_map_monad2 with (RA:=I2F_memory_byte); auto.
    apply I2F_memory_byte_to_Z.
    intros.
    apply Forall2_eq in H. subst.
    repeat constructor.
  - (* DTYPE_B *)
    erewrite I2F_all_poison_bytes by eauto.
    break_match_goal; [repeat constructor |].
    pose proof (I2F_memory_bytes_to_byte_value sz F) as HB.
    destruct HB as [a1 a2 HA | s1 s2 | s m | m s]; cbn; try constructor.
    (* related byte values are all poison together *)
    rewrite (I2F_dvalue_bv_all_poison HA).
    destruct (dvalue_bv_all_poison a2); constructor; [constructor | now constructor].
Qed.

(* The two models share their [Sizeof] instance, but its uses appear
     behind distinct [Params] projections; align them syntactically. *)
Lemma I2F_store_size_dtyp : forall t,
    @store_size_dtyp (@SIZE PInf) t = @store_size_dtyp (@SIZE PFin) t.
Proof. reflexivity. Qed.

Lemma I2F_dtyp_alignment : forall t,
    @dtyp_alignment (@SIZE PInf) t = @dtyp_alignment (@SIZE PFin) t.
Proof. reflexivity. Qed.

Lemma I2F_alloc_size_dtyp : forall t,
    @alloc_size_dtyp (@SIZE PInf) t = @alloc_size_dtyp (@SIZE PFin) t.
Proof. reflexivity. Qed.

Lemma I2F_max_alignment : forall ts,
    @max_preferred_dtyp_alignment (@SIZE PInf) ts
    = @max_preferred_dtyp_alignment (@SIZE PFin) ts.
Proof. reflexivity. Qed.

(** Deserialization: related byte lists deserialize to related values;
      aggregates recurse through the [Forall2] list combinators. *)

(** Related values are equally well defined: poison and poison bits sit at
    the same places on both sides. *)
Lemma I2F_dvalue_well_defined : forall v1 v2,
    I2F_dvalue v1 v2 ->
    @dvalue_well_defined PInf v1 = @dvalue_well_defined PFin v2.
Proof.
  intros v1 v2 H; induction H as [b b' Hb | p s1 s2 _ IH | v s1 s2 _ IH] using I2F_dvalue_ind; cbn.
  - destruct Hb; cbn; auto.
    match goal with HB : I2F_dvalue_bv _ _ |- _ => destruct HB as [| | bits bits' Hbits] end;
      cbn; auto.
    f_equal; induction Hbits as [| x y xs ys Hxy _ IHb]; cbn; auto.
    destruct Hxy; cbn; auto.
  - induction IH; cbn; congruence.
  - induction IH; cbn; congruence.
Qed.



(** The packed-vector branch of the reader: related bits decode to related
    elements.  [memory_bits_to_Z] only answers with a value or poison
    ([memory_bits_to_Z_total]), which rules out the one-sided [ub] / [oom]
    cases of [I2F_EOUP]. *)
Lemma I2F_packed_bits_to_dvalue tb m : forall bits bits',
    Forall2 I2F_memory_bit bits bits' ->
    I2F_dvalue (@packed_bits_to_dvalue PInf tb m bits) (@packed_bits_to_dvalue PFin tb m bits').
Proof.
  intros bits bits' F; unfold packed_bits_to_dvalue.
  destruct tb;
    try (pose proof (I2F_memory_bits_to_Z F) as HZ;
         destruct (@memory_bits_to_Z_total PInf bits) as [E1 | [z1 E1]];
         destruct (@memory_bits_to_Z_total PFin bits') as [E2 | [z2 E2]];
         rewrite E1, E2 in *; inversion HZ; subst; repeat constructor; fail).
  (* [DTYPE_B].  The two sides' tests differ only in their hidden [Params],
     so take them from the goal and [replace] (see the notes on
     [I2F_store_size_dtyp] and friends). *)
  pose proof (I2F_all_poison_bits F) as HP; unfold all_poison_bits in HP.
  match goal with
  | |- I2F_dvalue (if ?c1 then _ else if ?d1 then _ else _)
                  (if ?c2 then _ else if ?d2 then _ else _) =>
      replace c1 with c2 by (symmetry; exact HP);
      replace d1 with d2 by (symmetry; exact (I2F_forallb_int_bits F));
      destruct c2; [repeat constructor |]; destruct d2
  end.
  - match goal with
    | |- context [@int_bits_to_Z PInf ?a] =>
        replace (@int_bits_to_Z PInf a) with (@int_bits_to_Z PFin bits')
          by (symmetry; exact (I2F_int_bits_to_Z F))
    end.
    repeat constructor.
  - do 3 constructor; exact F.
Qed.

Lemma I2F_packed_bits_to_elts tb m : forall n bits bits',
    Forall2 I2F_memory_bit bits bits' ->
    Forall2 I2F_dvalue (@packed_bits_to_elts PInf tb m n bits)
      (@packed_bits_to_elts PFin tb m n bits').
Proof.
  induction n as [| n IH]; intros bits bits' F; cbn [packed_bits_to_elts]; constructor.
  - apply I2F_packed_bits_to_dvalue, Forall2_take, F.
  - apply IH, Forall2_drop, F.
Qed.

Lemma I2F_packed_vector_elts tb m sz dbs dbs' :
    Forall2 I2F_memory_byte dbs dbs' ->
    Forall2 I2F_dvalue (@packed_vector_elts PInf tb m sz dbs)
      (@packed_vector_elts PFin tb m sz dbs').
Proof.
  intros F; unfold packed_vector_elts.
  apply I2F_packed_bits_to_elts.
  apply Forall2_rev_append; [| constructor].
  apply I2F_get_bits_of_memory_byte_list; [exact F | constructor].
Qed.

(* Poison at a type ([poison_of_dtyp]) on both sides, or a goal that
   constructors close. *)
Ltac i2f_poison :=
  first [ constructor; apply I2F_poison_of_dtyp | repeat constructor ].

Lemma I2F_memory_bytes_to_dvalue : forall t dbs dbs',
    Forall2 I2F_memory_byte dbs dbs' ->
    I2F_EOU I2F_dvalue
      (@memory_bytes_to_dvalue PInf dbs t)
      (@memory_bytes_to_dvalue PFin dbs' t).
Proof.
  intros t; induction t using dtyp_ind; intros dbs dbs' F.
  - (* DTYPE_Base *)
    cbn -[poison_of_dtyp canonicalize_agg].
    eapply I2F_EOU_bind;
      [apply I2F_memory_bytes_to_dvalue_base, Forall2_take; auto|].
    intros; do 2 constructor; auto.
  - (* DTYPE_Struct.  Both sides split at the same index
       ([I2F_poison_split]), so they agree on the all-poison fast path; after
       that the field loop runs in lockstep.
       [destruct p] comes first because it makes the [if p then None else
       Some ...] padding selector reduce, discarding the
       [max_preferred_dtyp_alignment fields] payload.  Without that, [goL]
       below mentions [fields] and the induction on [fields] stops
       [fold goL] from matching.  The two flavours then have identical
       scripts. *)
    destruct p; cbn -[poison_of_dtyp canonicalize_agg].
    + (* packed *)
      destruct (I2F_poison_split F) as [EN FS].
      destruct (poison_split dbs) as [np1 r1].
      destruct (poison_split dbs') as [np2 r2].
      cbn in EN, FS; subst np2.
      destruct FS as [| x y xs ys Hxy FS]; cbn -[poison_of_dtyp canonicalize_agg].
      * (* every byte poison: both canonicalise to [DVALUE_Poison] *)
        i2f_poison.
      * match goal with
        | |- context [?L 0%N fields dbs] => set (goL := L)
        end.
        match goal with
        | |- context [?R 0%N fields dbs'] => set (goR := R)
        end.
        assert (GO : forall offset us vs,
                   Forall2 I2F_memory_byte us vs ->
                   I2F_EOU (Forall2 I2F_dvalue)
                     (goL offset fields us) (goR offset fields vs)).
        { clear F.
          match goal with
          | IHu : forall u, In u fields -> _ |- _ => revert IHu
          end.
          induction fields as [| u fs IHf]; intros IH offset us vs FV.
          - unfold goL, goR; cbn -[poison_of_dtyp canonicalize_agg]; i2f_poison.
          - unfold goL, goR; cbn -[poison_of_dtyp canonicalize_agg]; fold goL; fold goR.
            eapply I2F_EOU_bind with (RA := I2F_dvalue).
            { (* the skip test is the same term on both sides once [cbn] has
                 reduced the [Sizeof] projections, so one [destruct] serves *)
              match goal with
              | |- I2F_EOU _ (if ?c then _ else _) _ => destruct c
              end.
              - (* field lies entirely below the first non-poison byte *)
                i2f_poison.
              - apply IH; [now left | apply Forall2_take, Forall2_drop; auto]. }
            intros f1 f2 Hf.
            eapply I2F_EOU_bind with (RA := Forall2 I2F_dvalue);
              [ apply IHf;
                [ intros u0 IN; apply IH; now right
                | apply Forall2_drop, Forall2_drop; auto ]
              |].
            intros s1 s2 Hs.
            do 2 constructor; auto.
        }
        specialize (GO 0%N dbs dbs' F).
        revert GO; generalize (goL 0%N fields dbs) (goR 0%N fields dbs');
          intros m1 m2 GO; destruct GO; cbn -[poison_of_dtyp canonicalize_agg];
          first [ constructor; apply I2F_canonicalize_agg; auto
                | repeat constructor ].
    + (* unpacked *)
      destruct (I2F_poison_split F) as [EN FS].
      destruct (poison_split dbs) as [np1 r1].
      destruct (poison_split dbs') as [np2 r2].
      cbn in EN, FS; subst np2.
      destruct FS as [| x y xs ys Hxy FS]; cbn -[poison_of_dtyp canonicalize_agg].
      * (* every byte poison: both canonicalise to [DVALUE_Poison] *)
        i2f_poison.
      * match goal with
        | |- context [?L 0%N fields dbs] => set (goL := L)
        end.
        match goal with
        | |- context [?R 0%N fields dbs'] => set (goR := R)
        end.
        assert (GO : forall offset us vs,
                   Forall2 I2F_memory_byte us vs ->
                   I2F_EOU (Forall2 I2F_dvalue)
                     (goL offset fields us) (goR offset fields vs)).
        { clear F.
          match goal with
          | IHu : forall u, In u fields -> _ |- _ => revert IHu
          end.
          induction fields as [| u fs IHf]; intros IH offset us vs FV.
          - unfold goL, goR; cbn -[poison_of_dtyp canonicalize_agg]; i2f_poison.
          - unfold goL, goR; cbn -[poison_of_dtyp canonicalize_agg]; fold goL; fold goR.
            eapply I2F_EOU_bind with (RA := I2F_dvalue).
            { (* the skip test is the same term on both sides once [cbn] has
                 reduced the [Sizeof] projections, so one [destruct] serves *)
              match goal with
              | |- I2F_EOU _ (if ?c then _ else _) _ => destruct c
              end.
              - (* field lies entirely below the first non-poison byte *)
                i2f_poison.
              - apply IH; [now left | apply Forall2_take, Forall2_drop; auto]. }
            intros f1 f2 Hf.
            eapply I2F_EOU_bind with (RA := Forall2 I2F_dvalue);
              [ apply IHf;
                [ intros u0 IN; apply IH; now right
                | apply Forall2_drop, Forall2_drop; auto ]
              |].
            intros s1 s2 Hs.
            do 2 constructor; auto.
        }
        specialize (GO 0%N dbs dbs' F).
        revert GO; generalize (goL 0%N fields dbs) (goR 0%N fields dbs');
          intros m1 m2 GO; destruct GO; cbn -[poison_of_dtyp canonicalize_agg];
          first [ constructor; apply I2F_canonicalize_agg; auto
                | repeat constructor ].
  - (* DTYPE_Array / vector.  Same shape as the struct case; [destruct v]
       first so that the [stride] selector reduces. *)
    destruct v.
    + (* vector: bit-packed when the elements are sub-byte, otherwise
         contiguous elements.  [read_array_unfold] keeps [packed_vector_type]
         folded (it mentions no [Params]), so one case split serves both
         sides. *)
      rewrite (@read_array_unfold PInf true sz t dbs), (@read_array_unfold PFin true sz t dbs').
      destruct (I2F_poison_split F) as [EN FS].
      destruct (poison_split dbs) as [np1 r1].
      destruct (poison_split dbs') as [np2 r2].
      cbn in EN, FS; subst np2.
      destruct FS as [| x y xs ys Hxy FS]; cbv beta iota zeta.
      * i2f_poison.
      * destruct (packed_vector_type (DTYPE_Array true sz t)) as [[tb m] |] eqn:EP.
        { constructor; apply I2F_canonicalize_agg, I2F_packed_vector_elts, F. }
        cbn -[poison_of_dtyp canonicalize_agg].
        match goal with
        | |- context [?L (N.to_nat sz) 0%N dbs] => set (goL := L)
        end.
        match goal with
        | |- context [?R (N.to_nat sz) 0%N dbs'] => set (goR := R)
        end.
        assert (GO : forall n offset us vs,
                   Forall2 I2F_memory_byte us vs ->
                   I2F_EOU (Forall2 I2F_dvalue) (goL n offset us) (goR n offset vs)).
        { intros n; induction n as [| n IHn]; intros offset us vs FV.
          - unfold goL, goR; cbn -[poison_of_dtyp canonicalize_agg]; i2f_poison.
          - unfold goL, goR; cbn -[poison_of_dtyp canonicalize_agg]; fold goL; fold goR.
            eapply I2F_EOU_bind with (RA := I2F_dvalue).
            { match goal with
              | |- I2F_EOU _ (if ?c then _ else _) _ => destruct c
              end.
              - (* element lies entirely below the first non-poison byte *)
                i2f_poison.
              - apply IHt; now apply Forall2_take. }
            intros e1 e2 He.
            eapply I2F_EOU_bind with (RA := Forall2 I2F_dvalue);
              [ apply IHn; now apply Forall2_drop |].
            intros w1 w2 Hw; do 2 constructor; auto. }
        specialize (GO (N.to_nat sz) 0%N dbs dbs' F).
        revert GO; generalize (goL (N.to_nat sz) 0%N dbs) (goR (N.to_nat sz) 0%N dbs');
          intros m1 m2 GO; destruct GO; cbn -[poison_of_dtyp canonicalize_agg];
          first [ constructor; apply I2F_canonicalize_agg; auto
                | repeat constructor ].
    + (* array: elements at their alloc size *)
      cbn -[poison_of_dtyp canonicalize_agg].
      destruct (I2F_poison_split F) as [EN FS].
      destruct (poison_split dbs) as [np1 r1].
      destruct (poison_split dbs') as [np2 r2].
      cbn in EN, FS; subst np2.
      destruct FS as [| x y xs ys Hxy FS]; cbn -[poison_of_dtyp canonicalize_agg].
      * i2f_poison.
      * match goal with
        | |- context [?L (N.to_nat sz) 0%N dbs] => set (goL := L)
        end.
        match goal with
        | |- context [?R (N.to_nat sz) 0%N dbs'] => set (goR := R)
        end.
        assert (GO : forall n offset us vs,
                   Forall2 I2F_memory_byte us vs ->
                   I2F_EOU (Forall2 I2F_dvalue) (goL n offset us) (goR n offset vs)).
        { intros n; induction n as [| n IHn]; intros offset us vs FV.
          - unfold goL, goR; cbn -[poison_of_dtyp canonicalize_agg]; i2f_poison.
          - unfold goL, goR; cbn -[poison_of_dtyp canonicalize_agg]; fold goL; fold goR.
            eapply I2F_EOU_bind with (RA := I2F_dvalue).
            { match goal with
              | |- I2F_EOU _ (if ?c then _ else _) _ => destruct c
              end.
              - (* element lies entirely below the first non-poison byte *)
                i2f_poison.
              - apply IHt; now apply Forall2_take. }
            intros e1 e2 He.
            eapply I2F_EOU_bind with (RA := Forall2 I2F_dvalue);
              [ apply IHn; now apply Forall2_drop |].
            intros w1 w2 Hw; do 2 constructor; auto. }
        specialize (GO (N.to_nat sz) 0%N dbs dbs' F).
        revert GO; generalize (goL (N.to_nat sz) 0%N dbs) (goR (N.to_nat sz) 0%N dbs');
          intros m1 m2 GO; destruct GO; cbn -[poison_of_dtyp canonicalize_agg];
          first [ constructor; apply I2F_canonicalize_agg; auto
                | repeat constructor ].
Qed.


Lemma I2F_memory_byte_of_dvalue_bv (bit_sz : positive) bv bv' (idx : N) :
  I2F_dvalue_bv bv bv' ->
  I2F_memory_byte (@memory_byte_of_dvalue_bv PInf bit_sz bv idx) (@memory_byte_of_dvalue_bv PFin bit_sz bv' idx).
Proof.
  intros H.
  inversion H; subst.
  - unfold memory_byte_of_dvalue_bv.
    unfold extract_byte_vint.
    repeat constructor.
  - unfold memory_byte_of_dvalue_bv.
    constructor. assumption.
  - (* [BYTE_Mixed]: byte [idx] is now uniformly [take 8 (drop (8 * idx) _)],
       so there is no [idx = 0] special case to split on *)
    unfold memory_byte_of_dvalue_bv.
    constructor.
    apply Forall2_app.
    apply Forall2_take.
    apply Forall2_drop; auto.
    apply Forall2_length in H0.
    rewrite (length_take (drop _ bits) (drop (8 * idx) bits')); auto.
    destruct (negb (N.of_nat (Datatypes.length (take 8 (drop (8 * idx) bits'))) =? 8)%N).
    apply Forall2_repeat; auto. constructor.
    apply length_drop. auto.
Qed.


Lemma I2F_poison_memory_byte : I2F_memory_byte (@poison_memory_byte PInf) (@poison_memory_byte PFin).
Proof.
  constructor.
  apply Forall2_repeat.
  constructor.
Qed.  


(** * Serialization: [dvalue_to_memory_bytes]

    [acc_dvalue_to_memory_bytes_h] has the same shape as [freeze]: an
    outer [Fixpoint] over the [dvalue] with two anonymous inner loops
    (over a struct's fields and over an array's elements). As there, we
    name the loops and give their unfolding equations, all of which hold
    by conversion --- [cbn] would splice the outer fix into every goal
    and leave the recursive calls unfolded.

    Note that both loops close over [pad_to] (used in their base case)
    but not over the struct's own [pad], which the current definition
    computes and then never uses. *)
Section SerUnfold.
  Context {Pa : Params}.

  (* [pad] is [Some a] for an unpacked struct and [None] for a packed one;
     [tail_align] is the caller's extra request.  Mirrors
     [MemoryBytes.acc_dvalue_to_memory_bytes_h]. *)
  Definition accumulate_struct_bytes (tail_align : option N) (pad : option N)
    : list dvalue -> list dtyp -> N -> list memory_byte -> EOU (N * list memory_byte) :=
    fix loop fields types (offset : N) (acc : list memory_byte) : EOU (N * list memory_byte) :=
      match fields, types with
      | [], [] =>
          let '(offset, acc) := accumulate_padding offset pad acc in
          ret (accumulate_padding offset tail_align acc)
      | f::fs, dt::dts =>
          let a := preferred_alignment (dtyp_alignment dt) in
          let ssz := store_size_dtyp dt in
          let asz := alloc_size_dtyp dt in
          let '(offset, acc) :=
            accumulate_padding offset (if pad is Some _ then Some a else None) acc in
          (* the field is laid out from its own start; the parent adds its
             extent (see [MemoryBytes.acc_dvalue_to_memory_bytes_h]) *)
          '(coff, bs) <- acc_dvalue_to_memory_bytes_h dt f 0%N None acc ;;
          let '(offset'', bs') :=
            accumulate_padding_bytes (offset + coff)%N (asz - ssz) bs in
          loop fs dts offset'' bs'
      | _, _ => raise_error "type-mismatch: structs / fields have different lengths"
      end.

  Definition accumulate_array_bytes (tail_align : option N) (vector : bool) (elt_t : dtyp)
    : list dvalue -> N -> list memory_byte -> EOU (N * list memory_byte) :=
    let elt_pad :=
      if vector then 0%N else (alloc_size_dtyp elt_t - store_size_dtyp elt_t)%N in
    fix loop elts (offset : N) (acc : list memory_byte) : EOU (N * list memory_byte) :=
      match elts with
      | [] => ret (accumulate_padding offset tail_align acc)
      | e::es =>
          '(coff, bs) <- acc_dvalue_to_memory_bytes_h elt_t e 0%N None acc ;;
          let '(offset'', bs') :=
            accumulate_padding_bytes (offset + coff)%N elt_pad bs in
          loop es offset'' bs'
      end.

  Lemma ser_Base_eq : forall dtb dv offset tail_align acc,
      acc_dvalue_to_memory_bytes_h (DTYPE_Base dtb) (DVALUE_Base dv) offset tail_align acc =
        let '(offset', bs) := acc_memory_bytes_of_dvalue_base dtb dv offset acc in
        ret (accumulate_padding offset' tail_align bs).
  Proof. reflexivity. Qed.

  Lemma ser_Struct_eq : forall packed dts b fields offset tail_align acc,
      acc_dvalue_to_memory_bytes_h (DTYPE_Struct packed dts) (DVALUE_Struct b fields) offset tail_align acc =
        accumulate_struct_bytes tail_align
          (if packed then None else Some (max_preferred_dtyp_alignment dts))
          fields dts offset acc.
  Proof. reflexivity. Qed.

  Lemma ser_Array_eq : forall p sz elt_t b elts offset tail_align acc,
      acc_dvalue_to_memory_bytes_h (DTYPE_Array p sz elt_t) (DVALUE_Array b elts) offset tail_align acc =
        match packed_vector_type (DTYPE_Array p sz elt_t) with
        | Some (_, m) => packed_vector_bytes m (DTYPE_Array p sz elt_t) elts offset tail_align acc
        | None => accumulate_array_bytes tail_align p elt_t elts offset acc
        end.
  Proof. reflexivity. Qed.

  (* Poison at an aggregate type: the whole type's worth of poison bytes. *)
  Lemma ser_Struct_poison_eq : forall packed dts offset tail_align acc,
      acc_dvalue_to_memory_bytes_h (DTYPE_Struct packed dts) (DVALUE_Base DVALUE_Poison)
        offset tail_align acc =
        let '(offset', bs) :=
          accumulate_padding_bytes offset (store_size_dtyp (DTYPE_Struct packed dts)) acc in
        ret (accumulate_padding offset' tail_align bs).
  Proof. reflexivity. Qed.

  Lemma ser_Array_poison_eq : forall v sz elt_t offset tail_align acc,
      acc_dvalue_to_memory_bytes_h (DTYPE_Array v sz elt_t) (DVALUE_Base DVALUE_Poison)
        offset tail_align acc =
        let '(offset', bs) :=
          accumulate_padding_bytes offset (store_size_dtyp (DTYPE_Array v sz elt_t)) acc in
        ret (accumulate_padding offset' tail_align bs).
  Proof. reflexivity. Qed.

  Lemma acc_struct_nil : forall tail_align pad offset acc,
      accumulate_struct_bytes tail_align pad [] [] offset acc =
        let '(offset, acc) := accumulate_padding offset pad acc in
        ret (accumulate_padding offset tail_align acc).
  Proof. reflexivity. Qed.

  Lemma acc_struct_nil_cons : forall tail_align pad dt dts offset acc,
      accumulate_struct_bytes tail_align pad [] (dt::dts) offset acc =
        raise_error "type-mismatch: structs / fields have different lengths".
  Proof. reflexivity. Qed.

  Lemma acc_struct_cons_nil : forall tail_align pad f fs offset acc,
      accumulate_struct_bytes tail_align pad (f::fs) [] offset acc =
        raise_error "type-mismatch: structs / fields have different lengths".
  Proof. reflexivity. Qed.

  Lemma acc_struct_cons : forall tail_align pad f fs dt dts offset acc,
      accumulate_struct_bytes tail_align pad (f::fs) (dt::dts) offset acc =
        let a := preferred_alignment (dtyp_alignment dt) in
        let '(offset, acc) :=
          accumulate_padding offset (if pad is Some _ then Some a else None) acc in
        '(coff, bs) <- acc_dvalue_to_memory_bytes_h dt f 0%N None acc ;;
        let '(offset'', bs') :=
          accumulate_padding_bytes (offset + coff)%N
            (alloc_size_dtyp dt - store_size_dtyp dt) bs in
        accumulate_struct_bytes tail_align pad fs dts offset'' bs'.
  Proof. reflexivity. Qed.

  Lemma acc_array_nil : forall tail_align vector elt_t offset acc,
      accumulate_array_bytes tail_align vector elt_t [] offset acc =
        ret (accumulate_padding offset tail_align acc).
  Proof. reflexivity. Qed.

  Lemma acc_array_cons : forall tail_align vector elt_t e es offset acc,
      accumulate_array_bytes tail_align vector elt_t (e::es) offset acc =
        '(coff, bs) <- acc_dvalue_to_memory_bytes_h elt_t e 0%N None acc ;;
        let '(offset'', bs') :=
          accumulate_padding_bytes (offset + coff)%N
            (if vector then 0%N else (alloc_size_dtyp elt_t - store_size_dtyp elt_t)%N) bs in
        accumulate_array_bytes tail_align vector elt_t es offset'' bs'.
  Proof. reflexivity. Qed.

End SerUnfold.

(** ** Refinement

    [I2F_ser_state] is the invariant threaded through the accumulator
    loops: the two sides agree on the running byte offset (so they make
    the same padding decisions) and their accumulated byte lists are
    related. *)

Definition I2F_ser_state
  (x : N * list (@memory_byte PInf)) (y : N * list (@memory_byte PFin)) : Prop :=
  fst x = fst y /\ Forall2 I2F_memory_byte (snd x) (snd y).

Lemma I2F_accumulate_poison_bytes : forall n acc acc',
    Forall2 I2F_memory_byte acc acc' ->
    Forall2 I2F_memory_byte
      (@accumulate_poison_bytes PInf n acc) (@accumulate_poison_bytes PFin n acc').
Proof.
  intros n acc acc' HA; unfold accumulate_poison_bytes, accumulate_memory_bytes.
  apply Forall2_rev_loop_acc; auto.
  intros; apply I2F_poison_memory_byte.
Qed.

Lemma I2F_accumulate_padding_bytes : forall offset n acc acc',
    Forall2 I2F_memory_byte acc acc' ->
    I2F_ser_state (@accumulate_padding_bytes PInf offset n acc)
                  (@accumulate_padding_bytes PFin offset n acc').
Proof.
  intros offset n acc acc' HA; unfold accumulate_padding_bytes; split; cbn;
    [reflexivity | now apply I2F_accumulate_poison_bytes].
Qed.

Lemma I2F_accumulate_padding : forall offset opt_align acc acc',
    Forall2 I2F_memory_byte acc acc' ->
    I2F_ser_state (@accumulate_padding PInf offset opt_align acc)
                  (@accumulate_padding PFin offset opt_align acc').
Proof.
  intros offset [align |] acc acc' HA; cbn; split; cbn; auto.
  now apply I2F_accumulate_poison_bytes.
Qed.

Lemma I2F_acc_memory_bytes_of_dvalue_base : forall dtb dv dv',
    I2F_dvalue_base dv dv' ->
    forall offset acc acc',
      Forall2 I2F_memory_byte acc acc' ->
      I2F_ser_state (@acc_memory_bytes_of_dvalue_base PInf dtb dv offset acc)
                    (@acc_memory_bytes_of_dvalue_base PFin dtb dv' offset acc').
Proof.
  intros dtb dv dv' H offset acc acc' HA.
  unfold acc_memory_bytes_of_dvalue_base; split; cbn; [reflexivity |].
  apply Forall2_rev_loop_acc; auto.
  intros i; inversion H; subst.
  - (* Pointer *) now constructor.
  - (* I *) apply I2F_memory_byte_of_dvalue_bv; constructor.
  - (* Iptr *) red in H0; subst; cbn; constructor.
  - (* Double *) constructor.
  - (* Float *) constructor.
  - (* Poison *) apply I2F_poison_memory_byte.
  - (* None *) apply I2F_poison_memory_byte.
  - (* B *) now apply I2F_memory_byte_of_dvalue_bv.
Qed.

Local Abbreviation SER :=
  (fun (a : @dvalue PInf) (b : @dvalue PFin) =>
     forall dt offset pad_to acc acc',
       Forall2 I2F_memory_byte acc acc' ->
       I2F_EOU I2F_ser_state
         (@acc_dvalue_to_memory_bytes_h PInf dt a offset pad_to acc)
         (@acc_dvalue_to_memory_bytes_h PFin dt b offset pad_to acc')).

Lemma I2F_accumulate_struct_bytes : forall fields fields',
    Forall2 SER fields fields' ->
    forall dts tail_align pad offset acc acc',
      Forall2 I2F_memory_byte acc acc' ->
      I2F_EOU I2F_ser_state
        (@accumulate_struct_bytes PInf tail_align pad fields dts offset acc)
        (@accumulate_struct_bytes PFin tail_align pad fields' dts offset acc').
Proof.
  intros fields fields' HF; induction HF as [| f f' fs fs' Hf HF IH];
    intros [| dt dts] tail_align pad offset acc acc' HA.
  - rewrite 2 acc_struct_nil.
    (* the struct's own tail padding, then the caller's *)
    destruct (I2F_accumulate_padding offset pad HA) as [E F]; cbn in E, F.
    destruct (@accumulate_padding PInf offset pad acc) as [o1 b1].
    destruct (@accumulate_padding PFin offset pad acc') as [o2 b2].
    cbn in E, F; subst.
    constructor; now apply I2F_accumulate_padding.
  - rewrite 2 acc_struct_nil_cons; constructor.
  - rewrite 2 acc_struct_cons_nil; constructor.
  - rewrite 2 acc_struct_cons; cbn zeta.
    (* Leading padding to the field's alignment.  The alignment argument is
       read out of the goal rather than written: spelling [dtyp_alignment dt]
       here would leave its [Sizeof] unconstrained (the goal has [PInf] on one
       side and [PFin] on the other), and resolution diverges. *)
    (* The two sides' padding arguments are convertible but not syntactically
       equal ([@SIZE PInf] vs [@SIZE PFin]), so a single [?p] would bind only
       the left one and leave the right occurrence untouched.  Align them
       first. *)
    rewrite ?I2F_dtyp_alignment.
    match goal with
    | |- context [@accumulate_padding PInf offset ?p acc] =>
        destruct (I2F_accumulate_padding offset p HA) as [E F];
        destruct (@accumulate_padding PInf offset p acc) as [o1 b1];
        destruct (@accumulate_padding PFin offset p acc') as [o2 b2]
    end; cbn in E, F; subst.
    eapply I2F_EOU_bind; [now apply Hf |].
    intros [p1 c1] [p2 c2] [E2 F2]; cbn in E2, F2; subst.
    (* pad the field out to its alloc size -- same, the byte count comes from
       the goal *)
    rewrite ?I2F_alloc_size_dtyp, ?I2F_store_size_dtyp.
    match goal with
    | |- context [@accumulate_padding_bytes PInf ?o ?n c1] =>
        destruct (I2F_accumulate_padding_bytes o n F2) as [E3 F3];
        destruct (@accumulate_padding_bytes PInf o n c1) as [q1 d1];
        destruct (@accumulate_padding_bytes PFin o n c2) as [q2 d2]
    end; cbn in E3, F3; subst.
    now apply IH.
Qed.

Lemma I2F_accumulate_array_bytes : forall elts elts',
    Forall2 SER elts elts' ->
    forall vector elt_t tail_align offset acc acc',
      Forall2 I2F_memory_byte acc acc' ->
      I2F_EOU I2F_ser_state
        (@accumulate_array_bytes PInf tail_align vector elt_t elts offset acc)
        (@accumulate_array_bytes PFin tail_align vector elt_t elts' offset acc').
Proof.
  intros elts elts' HF; induction HF as [| e e' es es' He HF IH];
    intros vector elt_t tail_align offset acc acc' HA.
  - rewrite 2 acc_array_nil; constructor; now apply I2F_accumulate_padding.
  - rewrite 2 acc_array_cons.
    eapply I2F_EOU_bind; [now apply He |].
    intros [p1 c1] [p2 c2] [E2 F2]; cbn in E2, F2; subst.
    (* byte count taken from the goal, not written -- see the struct case *)
    rewrite ?I2F_alloc_size_dtyp, ?I2F_store_size_dtyp.
    match goal with
    | |- context [@accumulate_padding_bytes PInf ?o ?n c1] =>
        destruct (I2F_accumulate_padding_bytes o n F2) as [E3 F3];
        destruct (@accumulate_padding_bytes PInf o n c1) as [q1 d1];
        destruct (@accumulate_padding_bytes PFin o n c2) as [q2 d2]
    end; cbn in E3, F3; subst.
    now apply IH.
Qed.

(** The packed-vector branch of the serializer: related elements give
    related bits, and related bits pack into related bytes. *)
Lemma I2F_packed_elt_bits m e e' :
  I2F_dvalue e e' ->
  I2F_EOU (Forall2 I2F_memory_bit) (@packed_elt_bits PInf m e) (@packed_elt_bits PFin m e').
Proof.
  intros H; destruct H as [b b' HB | p s1 s2 HF | v s1 s2 HF];
    [| cbn; constructor | cbn; constructor].
  destruct HB as [p p' Ha | sz i | p p' Ha | d | f | | | sz bv bv' Hbv];
    cbn [packed_elt_bits]; try (constructor; fail).
  - (* an integer: its bits *)
    constructor; unfold memory_bits_from.
    apply Forall2_rev_append; [| constructor].
    apply Forall2_rev_loop_acc; [intros; constructor | constructor].
  - (* poison *)
    constructor; apply Forall2_repeat; constructor.
  - (* a byte value *)
    destruct Hbv as [i | p p' n Ha | bits bits' Hb]; cbn [dvalue_bv_to_memory_bits];
      apply I2F_EOU_ret; [| | exact Hb]; unfold memory_bits_from;
      (apply Forall2_rev_append; [| constructor]);
      (apply Forall2_rev_loop_acc; [| constructor]); intros; constructor; exact Ha.
Qed.

Lemma I2F_memory_byte_of_bits c c' :
  Forall2 I2F_memory_bit c c' ->
  I2F_memory_byte (@memory_byte_of_bits PInf c) (@memory_byte_of_bits PFin c').
Proof.
  intros F; unfold memory_byte_of_bits, I2F_memory_byte.
  match goal with
  | |- I2F_dvalue_bv (if ?c1 then _ else _) (if ?c2 then _ else _) =>
      replace c1 with c2 by (symmetry; exact (I2F_forallb_int_bits F)); destruct c2
  end.
  - match goal with
    | |- context [@int_bits_to_Z PInf ?a] =>
        replace (@int_bits_to_Z PInf a) with (@int_bits_to_Z PFin c')
          by (symmetry; exact (I2F_int_bits_to_Z F))
    end; constructor.
  - constructor; exact F.
Qed.

Lemma I2F_acc_bits_to_memory_bytes : forall n bits bits' acc acc',
  Forall2 I2F_memory_bit bits bits' -> Forall2 I2F_memory_byte acc acc' ->
  Forall2 I2F_memory_byte (@acc_bits_to_memory_bytes PInf n bits acc)
    (@acc_bits_to_memory_bytes PFin n bits' acc').
Proof.
  induction n as [| n IH]; intros bits bits' acc acc' F A;
    cbn [acc_bits_to_memory_bytes]; [exact A |].
  apply IH; [apply Forall2_drop, F |].
  constructor; [apply I2F_memory_byte_of_bits, Forall2_take, F | exact A].
Qed.

Lemma I2F_acc_packed_bits_to_memory_bytes nb bits bits' acc acc' :
  Forall2 I2F_memory_bit bits bits' -> Forall2 I2F_memory_byte acc acc' ->
  Forall2 I2F_memory_byte (@acc_packed_bits_to_memory_bytes PInf nb bits acc)
    (@acc_packed_bits_to_memory_bytes PFin nb bits' acc').
Proof.
  intros F A; unfold acc_packed_bits_to_memory_bytes.
  rewrite (Forall2_length F).
  apply I2F_acc_bits_to_memory_bytes; [| exact A].
  apply Forall2_app; [exact F | apply Forall2_repeat; constructor].
Qed.

Lemma I2F_packed_vector_bytes m dt elts elts' offset ta acc acc' :
  Forall2 I2F_dvalue elts elts' -> Forall2 I2F_memory_byte acc acc' ->
  I2F_EOU I2F_ser_state
    (@packed_vector_bytes PInf m dt elts offset ta acc)
    (@packed_vector_bytes PFin m dt elts' offset ta acc').
Proof.
  intros HE A; unfold packed_vector_bytes.
  eapply I2F_EOU_bind.
  { apply I2F_EOU_map_monad2 with (RA := I2F_dvalue); [exact HE |].
    intros a1 a2 Ha; apply I2F_packed_elt_bits, Ha. }
  intros b1 b2 Hb.
  rewrite ?I2F_store_size_dtyp.
  constructor; apply I2F_accumulate_padding.
  apply I2F_acc_packed_bits_to_memory_bytes; [apply Forall2_concat, Hb | exact A].
Qed.

Lemma I2F_acc_dvalue_to_memory_bytes_h : forall v v', I2F_dvalue v v' -> SER v v'.
Proof.
  intros v v' HDV; induction HDV as [b b' HB | p s1 s2 HF IH | vf s1 s2 HF IH];
    intros dt offset pad_to acc acc' HA;
    destruct dt as [dtb | p' dts | p' sz elt_t].
  - rewrite 2 ser_Base_eq.
    pose proof (I2F_acc_memory_bytes_of_dvalue_base dtb HB offset HA) as HB2.
    destruct (@acc_memory_bytes_of_dvalue_base PInf dtb b offset acc) as [o1 b1].
    destruct (@acc_memory_bytes_of_dvalue_base PFin dtb b' offset acc') as [o2 b2].
    destruct HB2 as [E F]; cbn in E, F; subst.
    constructor; now apply I2F_accumulate_padding.
  - (* base value at struct type: poison serializes to the struct's worth of
       poison bytes, every other base value is a diagonal error.  The poison
       script has to be tried *first*: a bare [constructor] would pick
       [I2F_EOU_ret] on that goal and leave a different one behind. *)
    inversion HB; subst;
      try (rewrite 2 ser_Struct_poison_eq, ?I2F_store_size_dtyp;
           unfold accumulate_padding_bytes; cbn zeta;
           constructor; apply I2F_accumulate_padding;
           now apply I2F_accumulate_poison_bytes);
      cbn; constructor.
  - (* base value at array type: likewise *)
    inversion HB; subst;
      try (rewrite 2 ser_Array_poison_eq, ?I2F_store_size_dtyp;
           unfold accumulate_padding_bytes; cbn zeta;
           constructor; apply I2F_accumulate_padding;
           now apply I2F_accumulate_poison_bytes);
      cbn; constructor.
  - cbn; constructor.
  - rewrite 2 ser_Struct_eq; now apply I2F_accumulate_struct_bytes.
  - cbn; constructor.
  - cbn; constructor.
  - cbn; constructor.
  - rewrite 2 ser_Array_eq.
    destruct (packed_vector_type (DTYPE_Array p' sz elt_t)) as [[tb m] |];
      [now apply I2F_packed_vector_bytes | now apply I2F_accumulate_array_bytes].
Qed.

Lemma I2F_memory_dvalue_to_memory_bytes : forall dt v v',
    I2F_dvalue v v' ->
    forall pad_to,
      I2F_EOU (Forall2 I2F_memory_byte) (@dvalue_to_memory_bytes PInf dt v pad_to ) (@dvalue_to_memory_bytes PFin dt v' pad_to).
Proof.
  intros dt v v' HDV pad_to; unfold dvalue_to_memory_bytes.
  eapply I2F_EOU_bind; [now apply I2F_acc_dvalue_to_memory_bytes_h |].
  intros [o1 b1] [o2 b2] [E F]; cbn in E, F; subst.
  constructor; apply Forall2_rev_append; auto; constructor.
Qed.


(** Bitcast round-trips a value through its byte representation. *)
Lemma I2F_bitcast_bytes : forall v v' t_from t_to,
    I2F_dvalue v v' ->
    I2F_EOU I2F_dvalue
      (dv <- (@dvalue_to_memory_bytes PInf t_from v None) ;;
       @memory_bytes_to_dvalue PInf dv t_to)
      (dv <- (@dvalue_to_memory_bytes PFin t_from v' None) ;;
       @memory_bytes_to_dvalue PFin dv t_to).
Proof.
  intros.
  eapply I2F_EOU_bind with (RA:=Forall2 I2F_memory_byte).
  apply I2F_memory_dvalue_to_memory_bytes; auto.
  apply I2F_memory_bytes_to_dvalue.
Qed.

(* Related base values have equal integer interpretations: the
     convertible shapes carry shared payloads ([DVALUE_I]) or
     [to_Z]-equal ones ([DVALUE_Iptr]); everything else is interpreted
     as [0]. *)
Lemma I2F_dvalue_base_int_unsigned : forall v v',
    I2F_dvalue_base v v' ->
    @dvalue_base_int_unsigned PInf v = @dvalue_base_int_unsigned PFin v'.
Proof.
  intros * H; inversion H; subst; cbn; auto.
Qed.

(** Scalar conversions, by a single destruct of the related conversion
      cases: [Conv_Pure] payloads are related outright, [Conv_ItoP] and
      [Conv_PtoI] go through equal integers ([dvalue_base_int_unsigned]
      and [ptr_to_int] agree on related values) followed by the finite
      [from_Z] in-range analysis, and the failure cases are diagonal. *)
Lemma I2F_convert_pure_base : forall conv t_from t_to v v',
    I2F_dvalue_base v v' ->
    I2F_EOU I2F_dvalue_base
      (@convert_pure_base PInf conv t_from v t_to)
      (@convert_pure_base PFin conv t_from v' t_to).
Proof.
  intros * R.
  unfold convert_pure_base.
  destruct conv; try congruence; cbn; auto.
  all: destruct t_from; auto.
  all: induction R; auto.
  all: destruct t_to; auto.
  all: repeat (break_fast; cbn); eauto.
Qed.

(* OLD Version - needed for impure casts: retaining here, but will be neede
   in the handlder.
 *)
(*
  destruct (@get_conv_case PInf conv t_from v t_to),
    (@get_conv_case PFin conv t_from v' t_to);
    intros CC; cbn in CC; try contradiction; auto.
  (* [Conv_Pure], [Conv_Oom] and [Conv_Illegal] are closed by [auto] *)
  - (* Conv_ItoP: equal integers into [int_to_ptr] *)
    rewrite (I2F_dvalue_base_int_unsigned CC); cbn.
    unfold from_Z_bits.
    repeat (break_match_goal_safe; cbn); auto.
    i2f_in_range_case.
  - (* Conv_PtoI: related pointers expose the same integer *)
    inversion CC; subst; cbn;
      repeat match goal with
        | HA : I2F_Addr ?a ?b |- _ =>
            destruct a, b; destruct HA as [HI ->]; red in HI; subst
        end;
      destruct t_to; cbn; try (repeat constructor);
      unfold from_Z_bits;
      repeat (break_match_goal_safe; cbn); auto;
      i2f_in_range_case.
*)

Lemma I2F_convert_pure cv t_from t_to a b :
  I2F_dvalue a b ->
  I2F_EOU I2F_dvalue (convert_pure cv t_from a t_to) (convert_pure cv t_from b t_to).
Proof.
  intros R.
  destruct t_from as [ ? | ? ? | [|] sz t ]; unfold convert_pure.
  3: { (* vector: [vector_elts] expands both sides to related lanes *)
    pose proof (I2F_vector_elts sz R) as V.
    destruct (get_vector_conversion_type _ t_to) as [[? ?]|]; [| repeat constructor].
    destruct (vector_elts sz a) as [?|], (vector_elts sz b) as [?|];
      try contradiction; [| repeat constructor].
    (eapply I2F_EOU_bind;
        [ eapply I2F_EOU_map_monad2;
          [ eauto | intros; apply I2F_dvalue_to_dvalue_base; eauto ] |]).
    intros ? ? ?.
    eapply I2F_EOU_bind;
      [ eapply I2F_EOU_map_monad2 with (RB := I2F_dvalue_base); eauto |].
    intros. apply I2F_convert_pure_base; auto.
    intros. constructor. apply I2F_canonicalize_agg;
      apply Forall2_map_Base; auto. }
  all: inversion R; subst; cbn -[get_base_conversion_type convert_pure_base];
    try (repeat constructor).
  all: match goal with
       | |- context [get_base_conversion_type ?f ?t] =>
           destruct (get_base_conversion_type f t) as [[? ?]|]
       end; cbn -[convert_pure_base]; try (repeat constructor).
  all: match goal with
       | H : I2F_dvalue_base ?x ?y |- context [convert_pure_base _ ?f ?x ?t] =>
           specialize (@I2F_convert_pure_base cv f t x y H) as HV;
           inversion HV; subst; auto
       end.
Qed.

Lemma I2F_convert ct t_from t_to a b :
  I2F_dvalue a b ->
  I2F_refine (convert ct t_from a t_to) (convert ct t_from b t_to).
Proof.
  intros R.
  destruct ct.
  - cbn.
    destruct (dtyp_eqb t_from t_to); auto.
    break_match_goal_safe.
    apply I2F_refine_lift.
    apply I2F_bitcast_bytes; auto.
    rstep. constructor.
  - cbn.
    apply I2F_refine_lift.
    apply I2F_convert_pure; auto.
  - cbn.
    rstep.
Qed.      


(** * eval_gep *)
(** GEP. The steps of the address computation ([gep_steps]) live in
      [EOUP (list (Z * Z))], a parameter-free type: on related indices the
      two sides are literally equal ([to_Z] agrees on related intptrs). *)
(* Bridges for the two [Sizeof]-dependent helpers [gep_steps_h] uses; as
   with [I2F_store_size_dtyp], the two sides differ only in their hidden
   [Params]. *)
Lemma I2F_gep_indexable : forall t,
    @gep_indexable PInf t = @gep_indexable PFin t.
Proof. reflexivity. Qed.

Lemma I2F_sequential_stride : forall v t,
    @sequential_stride PInf v t = @sequential_stride PFin v t.
Proof. reflexivity. Qed.

Lemma I2F_gep_struct_field : forall packed ts n,
    @gep_struct_field PInf packed ts n = @gep_struct_field PFin packed ts n.
Proof. reflexivity. Qed.

(* Related indices have the same value: integers are equal, and [to_Z]
   agrees on related intptrs. *)
Lemma I2F_gep_index : forall v v',
    I2F_dvalue v v' ->
    @gep_index PInf v = @gep_index PFin v'.
Proof.
  intros v v' HV; inversion HV; subst; try reflexivity.
  match goal with
  | HB : I2F_dvalue_base _ _ |- _ => inversion HB; subst; try reflexivity
  end.
  match goal with
  | HI : I2F_Iptr _ _ |- _ => red in HI; subst
  end; reflexivity.
Qed.

Lemma I2F_gep_index_trunc_ok : forall u v v',
    I2F_dvalue v v' ->
    @gep_index_trunc_ok PInf u v = @gep_index_trunc_ok PFin u v'.
Proof.
  intros u v v' HV; inversion HV; subst; try reflexivity.
  match goal with
  | HB : I2F_dvalue_base _ _ |- _ => inversion HB; subst; reflexivity
  end.
Qed.

Lemma I2F_gep_trunc_violated : forall flags vs vs',
    Forall2 I2F_dvalue vs vs' ->
    @gep_trunc_violated PInf flags vs = @gep_trunc_violated PFin flags vs'.
Proof.
  intros flags vs vs' F.
  assert (ALL : forall u, forallb (@gep_index_trunc_ok PInf u) vs
                          = forallb (@gep_index_trunc_ok PFin u) vs').
  { intros u; induction F; cbn [forallb]; [reflexivity |].
    erewrite I2F_gep_index_trunc_ok, IHF by eauto; reflexivity. }
  unfold gep_trunc_violated; rewrite !ALL; reflexivity.
Qed.

Lemma I2F_gep_steps_h : forall vs vs',
    Forall2 I2F_dvalue vs vs' ->
    forall t,
      @gep_steps_h PInf t vs = @gep_steps_h PFin t vs'.
Proof.
  intros vs vs' F; induction F as [| v v' vs vs' HV F IH]; intros t;
    cbn -[gep_indexable sequential_stride gep_index gep_struct_field]; auto.
  (* a GEP into a non-byte-addressable vector is UB on both sides *)
  rewrite I2F_gep_indexable; destruct (@gep_indexable PFin t); cbn [negb]; [| reflexivity].
  rewrite ?I2F_sequential_stride, ?I2F_gep_struct_field;
    erewrite I2F_gep_index by exact HV.
  (* the remaining case analysis is on the shape of the index and of [t],
     which related values share *)
  inversion HV as [b b' HB | |]; subst;
    [inversion HB; subst |..];
    destruct t; try reflexivity;
    repeat match goal with
      | |- context [match ?p with xH => _ | _ => _ end] => destruct p; try reflexivity
      end;
    repeat match goal with
      | |- context [@gep_struct_field ?P ?a ?b ?c] =>
          lazymatch P with PFin => fail | _ => idtac end;
          change (@gep_struct_field P a b c) with (@gep_struct_field PFin a b c)
      end;
    repeat match goal with
      | |- context [match ?o with Some _ => _ | None => _ end] => destruct o as [[? ?] |]; try reflexivity
      | |- context [match ?o with Some _ => _ | None => _ end] => destruct o; try reflexivity
      end;
    rewrite ?IH; reflexivity.
Qed.

Lemma I2F_gep_steps : forall t vs vs',
    Forall2 I2F_dvalue vs vs' ->
    @gep_steps PInf t vs = @gep_steps PFin t vs'.
Proof.
  intros t vs vs' F.
  destruct F as [|v v' vs vs' HV F]; cbn -[gep_index]; auto.
  erewrite I2F_gep_index by exact HV; erewrite I2F_gep_steps_h by exact F.
  inversion HV as [b b' HB | |]; subst; [inversion HB; subst |..]; reflexivity.
Qed.

(** Related pointers have the same address, so the flags are violated on
      both sides or on neither, and the resulting addresses are equal. *)
Lemma I2F_handle_gep_ptr : forall flags t a a' vs vs',
    I2F_Addr a a' ->
    Forall2 I2F_dvalue vs vs' ->
    I2F_EOUP I2F_Addr
      (@handle_gep_ptr PInf flags t a vs)
      (@handle_gep_ptr PFin flags t a' vs').
Proof.
  intros flags t [z pr] [i pr'] vs vs' [HI ->] F; red in HI; subst.
  unfold handle_gep_ptr.
  eapply I2F_EOUP_bind with (RA := Logic.eq).
  - erewrite I2F_gep_steps by eauto.
    destruct (@gep_steps PFin t vs') as [| | | [|]]; constructor; auto.
  - intros steps ? <-.
    match goal with
    | |- I2F_EOUP _ (if ?b1 then _ else _) (if ?b2 then _ else _) =>
        replace b1 with b2
          by (erewrite I2F_gep_trunc_violated by exact F; reflexivity);
        destruct b2; [constructor|]
    end.
    apply I2F_EOUP_fmap_NoPois, I2F_int_to_ptr.
Qed.

Lemma I2F_eval_gep flags t a1 a2 b1 b2 :
  I2F_dvalue a1 b1 ->
  Forall2 I2F_dvalue a2 b2 ->
  I2F_EOU I2F_dvalue (eval_gep flags t a1 a2) (eval_gep flags t b1 b2).
Proof.
  intros R F.
  inversion R; subst; cbn -[handle_gep_ptr]; try (repeat constructor).
  match goal with
  | HB : I2F_dvalue_base _ _ |- _ =>
      inversion HB; subst; cbn -[handle_gep_ptr]; try (repeat constructor)
  end.
  (* Pointer: [catch_pois] turns a poisoned result into a poison value *)
  match goal with
  | HA : I2F_Addr _ _ |- _ =>
      destruct (I2F_handle_gep_ptr flags t _ _ HA F); cbn; repeat constructor; auto
  end.
Qed.

(** * extract_element *)
(** Related aggregates split synchronously: either both indexings are out
      of bounds (the shared UB guard), or the parts are pointwise
      related. *)
(* Split the two related aggregates of the goal synchronously: the
     out-of-bounds UB is shared, the mixed cases are contradictory, and
     [tac] finishes the successful case from the pointwise relations. *)
Ltac i2f_split_case i tac :=
  match goal with
  | F : Forall2 I2F_dvalue ?u ?v |- _ =>
      let SP := fresh "SP" in
      pose proof (Forall2_split i F) as SP; revert SP;
      destruct (split [] i u) as [[[? ?] ?] |],
          (split [] i v) as [[[? ?] ?] |];
      intros SP; cbn; try contradiction; auto;
      destruct SP as (? & ? & ?); tac
  end.

(* Related values have equal integer interpretations as indices: the
     only convertible shape is [DVALUE_I], whose payload is shared. *)
Lemma I2F_vector_index : forall v v',
    I2F_dvalue v v' ->
    @vector_index PInf v = @vector_index PFin v'.
Proof.
  intros * H; inversion H; subst; cbn; auto.
  match goal with
  | HB : I2F_dvalue_base _ _ |- _ => inversion HB; subst; cbn; auto
  end.
Qed.

(* A non-integer index: poison (the one other shape the element
     operations accept, giving a poison result) or a diagonal error. *)
Ltac i2f_poison_index R :=
  inversion R; subst; cbn; try (repeat constructor);
  match goal with
  | HB : I2F_dvalue_base _ _ |- _ => inversion HB; subst; cbn; repeat constructor
  end.

Lemma I2F_extract_element a1 a2 b1 b2 :
  I2F_dvalue a1 b1 ->
  I2F_dvalue a2 b2 ->
  I2F_EOU I2F_dvalue (extract_element a1 a2) (extract_element b1 b2).
Proof.
  intros R1 R2.
  inversion R1; subst; cbn; try (repeat constructor).
  - (* Base. [extract_element] now dispatches on the value rather than on
       a vector type, so this case no longer vanishes: [DVALUE_Poison] is
       the one base value it accepts, every other shape being a diagonal
       error. *)
    match goal with
    | HB : I2F_dvalue_base _ _ |- _ => inversion HB; subst; cbn; repeat constructor
    end.
  - (* Vector *)
    match goal with v : bool |- _ => destruct v end; cbn;
      try (repeat constructor).
    (* The empty vector is its own arm of the match, so split the element
       lists --- by [destruct], not by inverting the [Forall2]: the whole
       [Forall2] has to survive for [i2f_split_case] to pick it up. The
       ragged combinations contradict it. *)
    destruct s1 as [| x xs], s2 as [| y ys]; cbn;
      try (repeat constructor);
      try (match goal with F : Forall2 I2F_dvalue _ _ |- _ => now inversion F end).
    rewrite (I2F_vector_index R2).
    destruct (vector_index b2) as [i |]; cbn; [| i2f_poison_index R2].
    rewrite !split_acc_eq.
    i2f_split_case i ltac:(auto).
Qed.

(** * insert_element *)
Lemma I2F_insert_element dt a1 a2 a3 b1 b2 b3 :
  I2F_dvalue a1 b1 ->
  I2F_dvalue a2 b2 ->
  I2F_dvalue a3 b3 ->
  I2F_EOU I2F_dvalue (insert_element dt a1 a2 a3) (insert_element dt b1 b2 b3).
Proof.
  intros R1 R2 R3.
  (* The vector type is now an explicit argument, so the dispatch on it
     comes first; every non-vector type is a diagonal error. *)
  destruct dt as [ ? | ? ? | [|] sz t ]; cbn; try (repeat constructor).
  inversion R1; subst; cbn; try (repeat constructor).
  - (* Base: poison at vector type stands for a vector of poisons, whose
       length comes from the type's [sz]. *)
    match goal with
    | HB : I2F_dvalue_base _ _ |- _ =>
        inversion HB; subst; cbn; try (repeat constructor)
    end.
    rewrite (I2F_vector_index R3).
    destruct (vector_index b3) as [i |]; cbn; [| i2f_poison_index R3].
    (* [i2f_split_case] splits the two lists against a [Forall2] it finds
       in the context; here the lists are implicit, so supply it. *)
    assert (F : Forall2 I2F_dvalue
                  (repeat (@DVALUE_Base PInf DVALUE_Poison) (N.to_nat sz))
                  (repeat (@DVALUE_Base PFin DVALUE_Poison) (N.to_nat sz)))
      by (apply Forall2_repeat; repeat constructor).
    rewrite !split_acc_eq.
    i2f_split_case i
      ltac:(constructor; apply I2F_canonicalize_agg;
             (apply Forall2_app; [auto | constructor; auto])).
  - (* Vector *)
    match goal with v : bool |- _ => destruct v end; cbn;
      try (repeat constructor).
    rewrite (I2F_vector_index R3).
    destruct (vector_index b3) as [i |]; cbn; [| i2f_poison_index R3].
    rewrite !split_acc_eq.
    i2f_split_case i
      ltac:(constructor; apply I2F_canonicalize_agg;
             (apply Forall2_app; [auto | constructor; auto])).
Qed.

(** * shufflevector *)


Lemma I2F_shuffle_vector dt a1 a2 a3 b1 b2 b3 :
  I2F_dvalue a1 b1 ->
  I2F_dvalue a2 b2 ->
  I2F_dvalue a3 b3 ->
  I2F_EOU I2F_dvalue (shuffle_vector dt a1 a2 a3) (shuffle_vector dt b1 b2 b3).
Proof.
  intros R1 R2 R3.
  destruct dt as [ ? | ? ? | [|] sz t ]; cbn; try (repeat constructor).
  pose proof (I2F_vector_elts sz R1) as V1.
  pose proof (I2F_vector_elts sz R2) as V2.
  destruct (vector_elts sz a1) as [elts1|], (vector_elts sz b1) as [elts1'|];
    try contradiction.
  all: destruct (vector_elts sz a2) as [elts2|], (vector_elts sz b2) as [elts2'|];
    try contradiction.
  all: inversion R3; subst; cbn; try (repeat constructor).
  all: try (match goal with
            | HB : I2F_dvalue_base _ _ |- _ => inversion HB; subst; cbn; repeat constructor
            end).
  all: match goal with v : bool |- _ => destruct v end; cbn; try (repeat constructor).
  (* the result type counts the mask's lanes: the same number on both sides *)
  match goal with
  | HF : Forall2 I2F_dvalue ?x _ |- context [Datatypes.length ?x] =>
      rewrite (Forall2_length HF)
  end.
  match goal with
  | |- I2F_dvalue (canonicalize_agg _ ?l1) (canonicalize_agg _ ?l2) =>
      assert (FL : Forall2 I2F_dvalue l1 l2);
      [| apply I2F_canonicalize_agg; exact FL]
  end.
  eapply Forall2_map_rel; eauto.
  intros idxv idxv' Ridx.
  rewrite (I2F_vector_index Ridx).
  destruct (vector_index idxv') as [i |]; [| repeat constructor].
  pose proof (Forall2_nth_error (Forall2_app V1 V2) (Z.to_nat i)) as N.
  destruct (nth_error (elts1 ++ elts2) (Z.to_nat i)) as [?v|],
      (nth_error (elts1' ++ elts2') (Z.to_nat i)) as [v'|];
    try contradiction; [assumption | repeat constructor].
Qed.

(** * extract_value *)
Lemma I2F_extract_value dt a b idxs :
  I2F_dvalue a b ->
  I2F_EOU I2F_dvalue (extract_value dt a (map denote_int_syntax idxs))
    (extract_value dt b (map denote_int_syntax idxs)).
Proof.
  revert dt a b.
  generalize (map denote_int_syntax idxs) as l; clear idxs.
  induction l as [| i l IH]; intros dt a b R; cbn -[poison_of_dtyp canonicalize_agg]; auto.
  destruct dt as [ dtb | p ts | [|] sz t ]; cbn -[poison_of_dtyp canonicalize_agg]; try (repeat constructor).
  - (* struct type *)
    destruct (split [] i ts) as [[[pre_t sub_t] post_t] |]; cbn -[poison_of_dtyp canonicalize_agg];
      try (repeat constructor).
    inversion R; subst; cbn -[poison_of_dtyp canonicalize_agg]; try (repeat constructor).
    + match goal with
      | HB : I2F_dvalue_base _ _ |- _ =>
          inversion HB; subst; cbn -[poison_of_dtyp canonicalize_agg]; try (repeat constructor)
      end.
      apply IH, I2F_poison_of_dtyp.
    + i2f_split_case i ltac:(apply IH; auto).
  - (* array type *)
    inversion R; subst; cbn -[poison_of_dtyp canonicalize_agg]; try (repeat constructor).
    + match goal with
      | HB : I2F_dvalue_base _ _ |- _ =>
          inversion HB; subst; cbn -[poison_of_dtyp canonicalize_agg]; try (repeat constructor)
      end.
      apply IH, I2F_poison_of_dtyp.
    + match goal with v : bool |- _ => destruct v end; cbn -[poison_of_dtyp canonicalize_agg];
        try (repeat constructor).
      i2f_split_case i ltac:(apply IH; auto).
Qed.
  
(** * insert_value *)

Lemma I2F_insert_value idxs :
  forall dt a1 a2 b1 b2,
    I2F_dvalue a1 b1 ->
    I2F_dvalue a2 b2 ->
    I2F_EOU I2F_dvalue (insert_value dt a1 a2 (map denote_int_syntax idxs))
      (insert_value dt b1 b2 (map denote_int_syntax idxs)).
Proof.
  generalize (map denote_int_syntax idxs) as l; clear idxs.
  induction l as [| i l IH]; intros dt a1 a2 b1 b2 R1 R2; cbn -[poison_of_dtyp canonicalize_agg]; auto.
  destruct dt as [ dtb | p ts | [|] sz t ]; cbn -[poison_of_dtyp canonicalize_agg]; try (repeat constructor).
  - (* struct type *)
    destruct (split [] i ts) as [[[pre_t sub_t] post_t] |]; cbn -[poison_of_dtyp canonicalize_agg];
      try (repeat constructor).
    inversion R1; subst; cbn -[poison_of_dtyp canonicalize_agg]; try (repeat constructor).
    + match goal with
      | HB : I2F_dvalue_base _ _ |- _ =>
          inversion HB; subst; cbn -[poison_of_dtyp canonicalize_agg]; try (repeat constructor)
      end.
      eapply I2F_EOU_bind; [apply IH; [apply I2F_poison_of_dtyp | auto] |].
      intros; constructor; apply I2F_canonicalize_agg.
      apply Forall2_app; [apply Forall2_map2; intros; apply I2F_poison_of_dtyp |].
      constructor; [auto | apply Forall2_map2; intros; apply I2F_poison_of_dtyp].
    + i2f_split_case i
        ltac:(eapply I2F_EOU_bind; [apply IH; auto|];
              intros; constructor; apply I2F_canonicalize_agg;
              apply Forall2_app; [auto | constructor; auto]).
  - (* array type *)
    inversion R1; subst; cbn -[poison_of_dtyp canonicalize_agg]; try (repeat constructor).
    + match goal with
      | HB : I2F_dvalue_base _ _ |- _ =>
          inversion HB; subst; cbn -[poison_of_dtyp canonicalize_agg]; try (repeat constructor)
      end.
      destruct (split_indices i sz) as [[pre post] |]; cbn -[poison_of_dtyp canonicalize_agg];
        try (repeat constructor).
      eapply I2F_EOU_bind; [apply IH; [apply I2F_poison_of_dtyp | auto] |].
      intros; constructor; apply I2F_canonicalize_agg.
      apply Forall2_app; [apply Forall2_repeatN; apply I2F_poison_of_dtyp |].
      constructor; [auto | apply Forall2_repeatN; apply I2F_poison_of_dtyp].
    + match goal with v : bool |- _ => destruct v end; cbn -[poison_of_dtyp canonicalize_agg];
        try (repeat constructor).
      i2f_split_case i
        ltac:(eapply I2F_EOU_bind; [apply IH; auto|];
              intros; constructor; apply I2F_canonicalize_agg;
              apply Forall2_app; [auto | constructor; auto]).
Qed.
  
(** * eval_select *)
(** The scalar select: the shared [i1] test picks a side; the poison
      condition computes the (equal) result type of the first operand. *)

Lemma I2F_eval_select_base_dvalue : forall c c' v1 v2 v1' v2',
    I2F_dvalue_base c c' ->
    I2F_dvalue v1 v1' ->
    I2F_dvalue v2 v2' ->
    I2F_EOU I2F_dvalue
      (@eval_select_base_dvalue PInf c v1 v2)
      (@eval_select_base_dvalue PFin c' v1' v2').
Proof.
  intros * RC R1 R2.
  inversion RC; subst; cbn; try (repeat constructor).
  - (* I sz: the width test then the shared i1 test *)
    repeat (break_goal_fast; cbn); auto.
Qed.

Lemma I2F_eval_select dt a1 a2 a3 b1 b2 b3 :
  I2F_dvalue a1 b1 ->
  I2F_dvalue a2 b2 ->
  I2F_dvalue a3 b3 ->
  I2F_EOU I2F_dvalue (eval_select a1 dt a2 a3) (eval_select b1 dt b2 b3).
Proof.
  intros R1 R2 R3.
  inversion R1; subst; cbn; try ((repeat constructor); eauto; fail).
  - (* Base condition: poison selects poison at the result type *)
    match goal with
    | HB : I2F_dvalue_base _ _ |- _ => pose proof HB as HB'; inversion HB; subst
    end;
      cbn -[poison_of_dtyp eval_select_base_dvalue];
      first [ constructor; apply I2F_poison_of_dtyp
            | now apply I2F_eval_select_base_dvalue ].
  - (* Vector of conditions *)
    match goal with v : bool |- _ => destruct v end; cbn;
      [| repeat constructor; eauto].
    destruct dt as [ ? | ? ? | [|] sz t ]; cbn; try (repeat constructor).
    eapply I2F_EOU_bind;
      [eapply I2F_EOU_map_monad2;
       [eauto | intros; apply I2F_dvalue_to_dvalue_base; auto]|].
    intros cs cs' FCS.
    inversion R2; subst; cbn; try (repeat constructor).
    + (* v1 base *)
      match goal with
      | HB : I2F_dvalue_base _ _ |- _ =>
          inversion HB; subst; cbn; try (repeat constructor)
      end.
      inversion R3; subst; cbn; try (repeat constructor).
      * match goal with
        | HB : I2F_dvalue_base _ _ |- _ =>
            inversion HB; subst; cbn; repeat constructor
        end.
      * match goal with v : bool |- _ => destruct v end; cbn;
          [| repeat constructor].
        eapply I2F_EOU_bind.
        { eapply I2F_EOU_vec_loop with (RB := prod_rel I2F_dvalue I2F_dvalue).
          - eapply Forall2_combine; [eassumption|].
            eapply Forall2_combine; [apply Forall2_repeat; auto | eassumption].
          - intros c p c' p' HC HP;
              destruct p as [x y], p' as [x' y'], HP as [HX HY]; cbn.
            apply I2F_eval_select_base_dvalue; auto. }
        intros; constructor; apply I2F_canonicalize_agg; auto.
    + (* v1 vector *)
      match goal with v : bool |- _ => destruct v end; cbn;
        [| repeat constructor].
      inversion R3; subst; cbn; try (repeat constructor).
      * match goal with
        | HB : I2F_dvalue_base _ _ |- _ =>
            inversion HB; subst; cbn; try (repeat constructor)
        end.
        eapply I2F_EOU_bind.
        { eapply I2F_EOU_vec_loop with (RB := prod_rel I2F_dvalue I2F_dvalue).
          - eapply Forall2_combine; [eassumption|].
            eapply Forall2_combine; [eassumption | apply Forall2_repeat; auto].
          - intros c p c' p' HC HP;
              destruct p as [x y], p' as [x' y'], HP as [HX HY]; cbn.
            apply I2F_eval_select_base_dvalue; auto. }
        intros; constructor; apply I2F_canonicalize_agg; auto.
      * match goal with v : bool |- _ => destruct v end; cbn;
          [| repeat constructor].
        eapply I2F_EOU_bind.
        { eapply I2F_EOU_vec_loop with (RB := prod_rel I2F_dvalue I2F_dvalue).
          - eapply Forall2_combine; [eassumption|].
            eapply Forall2_combine; eassumption.
          - intros c p c' p' HC HP;
              destruct p as [x y], p' as [x' y'], HP as [HX HY]; cbn.
            apply I2F_eval_select_base_dvalue; auto. }
        intros; constructor; apply I2F_canonicalize_agg; auto.
Qed.
    
Lemma I2F_denote_exp :
  forall (e : exp dtyp) τ, I2F_refine (@denote_exp PInf τ e) (@denote_exp PFin τ e).
Proof with try (rstep || cbnn; simp I2FE_Failure; reflexivity).
  induction e.
  - destruct id; intros; cbn...
  - intros [d|]; cbn...
    apply I2F_refine_lift, I2F_denote_int_syntax_as_int.
  - intros [d|]; cbn...
    apply I2F_refine_lift, I2F_denote_float_syntax_as_float.
  - destruct b; intros ?; cbn...
  - intros; cbn...
  - (* initializer *)
    intros [d|]; cbn...
    apply I2F_refine_lift, I2F_default_dvalue_of_dtyp.
  - cbn; intros.
    erbind.
    + apply ruttc_map_monad.
      intros [d e] HIN; now apply (H (d,e)).
    + intros * HF...
  - (* EXP_Undef: poison at the literal's type *)
    intros [d|]; cbn -[poison_of_dtyp]; [rstep; apply I2F_poison_of_dtyp | idtac]...
  - (* EXP_Poison *)
    intros [d|]; cbn -[poison_of_dtyp]; [rstep; apply I2F_poison_of_dtyp | idtac]...
  - (* EXP_Struct: the literal is canonicalised ([canonicalize_agg]), at a
       type read off its fields, the same on both sides *)
    cbn -[canonicalize_agg]; intros.
    erbind.
    + apply ruttc_map_monad.
      intros [d e] HIN; now apply (H (d,e)).
    + intros * HF; rstep; apply I2F_canonicalize_agg; auto.
  - (* EXP_Packed_struct: the [dtyp] guard is a pure, parameter-free
         computation, related to itself by reflexivity of [I2F_EOU] ---
         no case analysis on the type. *)
    cbn -[canonicalize_agg]; intros.
    erbind.
    + apply I2F_refine_lift, I2F_EOU_refl.
    + intros [] [] _.
      erbind.
      * apply ruttc_map_monad.
        intros [d e] HIN; now apply (H (d,e)).
      * intros * HF; rstep; apply I2F_canonicalize_agg; auto.
  - (* EXP_Array *)
    cbn -[canonicalize_agg]; intros.
    erbind.
    + apply ruttc_map_monad.
      intros [d e] HIN; now apply (H (d,e)).
    + intros * HF; rstep; apply I2F_canonicalize_agg; auto.
  - (* EXP_Vector *)
    cbn -[canonicalize_agg]; intros.
    erbind.
    + apply ruttc_map_monad.
      intros [d e] HIN; now apply (H (d,e)).
    + intros * HF; rstep; apply I2F_canonicalize_agg; auto.
  - cbn; intros.
    erbind; [apply IHe1 | intros].
    erbind; [apply IHe2 | intros].
    apply I2F_refine_lift, I2F_eval_iop...
  - destruct v; cbn; intros.
    erbind; [apply IHe | intros].
    apply I2F_refine_lift, I2F_eval_fneg...
  - cbn; intros.
    erbind; [apply IHe1 | intros].
    erbind; [apply IHe2 | intros].
    apply I2F_refine_lift, I2F_eval_icmp; eauto.
  - cbn; intros.
    erbind; [apply IHe1 | intros].
    erbind; [apply IHe2 | intros].
    apply I2F_refine_lift, I2F_eval_fop; eauto.
  - cbn; intros.
    erbind; [apply IHe1 | intros].
    erbind; [apply IHe2 | intros].
    apply I2F_refine_lift, I2F_eval_fcmp; eauto.
  - cbn; intros _.
    erbind; [apply IHe | intros].
    apply I2F_convert; eauto.
  - destruct ptrval; cbn; intros _.
    erbind; [apply IHe | intros].
    erbind.
    + apply ruttc_map_monad.
      intros [x y] HIN; now apply (H (x,y)).
    + intros; apply I2F_refine_lift, I2F_eval_gep; eauto.
  - destruct vec, idx; cbn; intros _.
    erbind; [apply IHe | intros].
    erbind; [apply IHe0 | intros].
    apply I2F_refine_lift, I2F_extract_element; eauto.
  - destruct vec, elt, idx; cbn; intros _.
    erbind; [apply IHe | intros].
    erbind; [erbind; [apply IHe0 | intros] | intros].
    apply I2F_refine_lift,I2F_dvalue_to_dvalue_base; auto.
    erbind; [apply IHe1 | intros].
    apply I2F_refine_lift, I2F_insert_element; auto.
  - destruct vec1,vec2,idxmask; cbn; intros _.
    erbind; [apply IHe | intros].
    erbind; [apply IHe0 | intros].
    erbind; [apply IHe1 | intros].
    apply I2F_refine_lift, I2F_shuffle_vector; auto.
  - destruct vec; cbn; intros _.
    erbind; [apply IHe | intros].
    apply I2F_refine_lift, I2F_extract_value; eauto.
  - destruct vec, elt; cbn; intros _.
    erbind; [apply IHe | intros].
    erbind; [apply IHe0 | intros].
    apply I2F_refine_lift, I2F_insert_value; eauto.
  - destruct cnd,v1,v2; cbn; intros _.
    erbind; [apply IHe | intros].
    erbind; [apply IHe0 | intros].
    erbind; [apply IHe1 | intros].
    apply I2F_refine_lift, I2F_eval_select; auto.
  - destruct v; cbn; intros _.
    erbind; [apply IHe | intros].
    apply I2F_freeze; auto.
  - cbn; intros _...
  - cbn; intros _; destruct m...
    all: try now rstep; constructor; eauto.
    destruct tv; cbn.
    eapply H; eauto.
  - (* EXP_Splat: the vector-type accessor is a pure, parameter-free
         computation, related to itself by reflexivity of [I2F_EOU] ---
         no case analysis on the type. *)
    destruct elt; cbn; intros.
    erbind.
    + apply I2F_refine_lift, I2F_EOU_refl.
    + intros [sz t'] ? <-; cbn -[canonicalize_agg].
      erbind; [apply IHe |].
      intros ? ? HR; rstep.
      apply I2F_canonicalize_agg; apply Forall2_repeat; auto.
  - (* EXP_BlockAddress: a global read, like [EXP_Ident] *)
    intros; cbn...
Qed.

Lemma I2F_denote_exp' :
  forall e τ,
    I2F_refine_CFG I2F_dvalue (@denote_exp' PInf τ e) (@denote_exp' PFin τ e).
Proof. 
  unfold denote_exp', withCall.
  intros.
  unfold I2F_refine_CFG.
  eapply ruttc_translate_inr'; cycle -1.
  apply I2F_denote_exp.
  all:clear.
  - exact I2F_cutUB_CFG.
  - exact I2F_cutOOM_CFG.
  (* [rutt_cutoff.inr_prerel] of the (computing) sum is definitionally
       its right component *)
  - intros A B; split; intros e1 e2 HR.
    + now destruct HR.
    + now constructor.
  - intros A B; split; intros [e1 a] [e2 b] HR.
    + now destruct HR.
    + now constructor.
Qed.

