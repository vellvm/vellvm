(** The handler of the intrinsics is monotone, at
    the simulation indexed by a world.

    The port of Theory/IntrinsicsMonotone.v.  What a signature says of
    its intrinsic ([sig_sound], [base_sound]) does not mention pointers,
    and is used as it is.  Where series V said "the two sides compute
    the same value, which is related to itself", the value is now seen
    to hold no pointer: a number, poison, or the placeholder of [void].
    The pass leaves the other events in the tree, each with an answer
    in a later world ([ans_top_totalK], from [ref_totalK]). *)

From Stdlib Require Import Program.Equality List String ZArith Lia Bool.
From CTree Require Import
  CTree Eq Eq.WSim Interp.Fold Interp.Recursion Interp.WSimInterp Interp.WSimTranslate
  Interp.WSimRec.
From ITree Require Import Basics.Basics Basics.HeterogeneousRelations.
From Vellvm Require Import
  Theory.EOURel Utils.Tactics
  Utils Syntax Params EOU
  Semantics.DynamicValues Semantics.LLVMEvents Semantics.Handlers
  Semantics.IntrinsicsDefinitions Semantics.Operations
  Semantics.Denotation Semantics.InterpretationStack
  Theory.Refinement.InterpRefinement
  Theory.ValueRefinement Theory.DenotationRelations Theory.DenotationRules
  Theory.ExpMonotone Theory.IntrinsicsMonotone Theory.FreezeFacts.

From Vellvm Require Import Theory.WSimK.WSimK Theory.WSimK.WSimKInterp.
From Vellvm Require Import Theory.World Theory.DenotationRelationsK Theory.DenotationRulesK Theory.FreezeMonotoneK Theory.ExpMonotoneK Theory.InstrMonotoneK.

Import ListNotations.

(* a computation related to itself, where its results are *)
Lemma eou_rel_same {X} (RR : X -> X -> Prop) (c : EOU X) :
  (forall x, c = raise_ret x -> RR x x) -> eou_rel RR c c.
Proof. intros H. destruct c; constructor. now apply H. Qed.

From Vellvm Require Import Theory.RefTotalK.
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
