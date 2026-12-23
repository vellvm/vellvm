(** The denotation of expressions is monotone, at
    the simulation indexed by a world.

    The port of Theory/ExpMonotone.v.  Its lemmas on values and on
    computations are used as they are, at the relation [RP K w] of one
    world.  Two things are new.  Where that file gave the answer of
    the target again as the answer of the source, the answer is now a
    value that the target's refines, in a later world; that there is
    one follows from the laws of the world ([ref_totalK],
    RefTotalK.v).  Where
    it said a literal is related to itself, the literal has no
    provenance. *)

From Stdlib Require Import Program.Equality List String ZArith Lia.

From CTree Require Import
  CTree Eq Eq.WSim Interp.Fold Interp.Recursion Interp.WSimInterp Interp.WSimRec.

From ITree Require Import Basics.Basics.

From Vellvm Require Import
  Theory.EOURel
  Utils Syntax Params EOU
  Semantics.DynamicValues Semantics.MemoryBytes Semantics.LLVMEvents Semantics.Handlers
  Semantics.Attributes Semantics.Operations Semantics.Denotation
  Semantics.InterpretationStack
  Theory.Refinement.InterpRefinement
  Theory.ValueRefinement Theory.OperationFailure Theory.OperationMonotone Theory.AggregateMonotone
  Theory.BytesMonotone Theory.FreezeFacts
  Theory.OperationTyped Theory.DenotationRelations Theory.DenotationRules Theory.ExpMonotone.

From Vellvm Require Import Theory.WSimK.WSimK.
From Vellvm Require Import Theory.World Theory.DenotationRelationsK Theory.DenotationRulesK Theory.FreezeMonotoneK.

Import ListNotations.

From Vellvm Require Import Theory.RefTotalK.
Section ExpK.
  Context {Pa : Params}.
  Variable K : world.
  Context {KL : world_laws K}.

  Abbreviation mono_top := (mono_topK K).
  Abbreviation resK := (resK K).
  Abbreviation np := dvalue_no_provenance.
  Abbreviation has := dvalue_has_dtyp.

  (* the answer of the source to an answer of the target, at a type *)
  Ltac total t :=
    let x := fresh "x" in
    let y := fresh "y" in
    let w' := fresh "w" in
    let EX := fresh "EX" in
    let S := fresh "S" in
    intros x;
    match goal with
    | |- exists _ _, ext _ ?w _ /\ _ =>
        destruct (ref_totalK (K := K) w t x) as (w' & y & EX & S); exists y, w'; split; [exact EX |]
    end.

  (** ** Literals *)

  #[local] Arguments assert_typed : simpl never.

  Lemma literal_monoK top w v' v :
    test_opt (RP K w) top v' v -> mono_top (resK top) w (literal top v') (literal top v).
  Proof. intros H. unfold literal. tlift (resK top). now apply assert_typed_mono. Qed.

  Lemma test_opt_np top (w : K) v : np v = true -> test_opt (RP K w) top v v.
  Proof.
    intros H. pose proof (np_vref w v H) as R.
    destruct top; [split; [exact R | auto] | exact R].
  Qed.

  Lemma op_monoK w rt (c' c : EOU dvalue) :
    eou_rel (vref (RP K w)) c' c ->
    rets (fun r => has r rt) c' -> rets (fun r => has r rt) c ->
    mono_top (fun w => vat (RP K w) rt) w (EOU_to_ctree c') (EOU_to_ctree c).
  Proof.
    intros H T' T. tlift (fun w => vat (RP K w) rt). exact (eou_rel_rets H T' T).
  Qed.

  (* a computation that returns values of a type, with no provenance,
     is related to itself *)
  Lemma self_np (w : K) t (c : EOU dvalue) :
    rets (fun r => has r t) c -> rets (fun r => np r = true) c ->
    eou_rel (vat (RP K w) t) c c.
  Proof.
    intros H N. destruct c; constructor.
    pose proof (H _ eq_refl). pose proof (N _ eq_refl). repeat split; auto. now apply np_vref.
  Qed.

  Lemma int_literal_np t x :
    rets (fun r => np r = true) (denote_int_syntax_as_int t x).
  Proof.
    unfold denote_int_syntax_as_int. destruct t as [[] | |]; try apply rets_err.
    - cbn. apply rets_ret. reflexivity.
    - unfold coerce_integer_to_int. intros r E.
      match type of E with context [bind ?c (fun i' => ret (DVALUE_Iptr i'))] => destruct c end;
        cbn in E; inversion E. subst. reflexivity.
    - cbn. apply rets_ret. reflexivity.
  Qed.

  Lemma float_literal_np t f :
    rets (fun r => np r = true) (denote_float_syntax_as_float t f).
  Proof.
    unfold denote_float_syntax_as_float.
    destruct t as [[| | | | [] | | | | | |] | |]; try apply rets_err.
    all: match goal with |- context [match ?c with _ => _ end] => destruct c end;
      [apply rets_ret; reflexivity | apply rets_err].
  Qed.

  (* poison at a type: poison, or the one value of an empty type *)
  Lemma empty_np : forall dt, np (empty_dvalue_of_dtyp dt) = true.
  Proof.
    induction dt as [t | p fields IH | vec sz t IH]; cbn; [reflexivity | |].
    - induction fields as [| f fs IHf]; cbn; [reflexivity |].
      rewrite (IH f (or_introl eq_refl)). cbn. apply IHf. intros; apply IH; now right.
    - induction (N.to_nat sz); cbn; [reflexivity |]. now rewrite IH.
  Qed.

  Lemma poison_np dt : np (poison_of_dtyp dt) = true.
  Proof. unfold poison_of_dtyp. destruct (dtyp_is_empty dt); [apply empty_np | reflexivity]. Qed.

  (** ** Conversions *)
  Lemma convert_monoK w ct t_from t_to v' v :
    vat (RP K w) t_from v' v ->
    mono_top (fun w => vat (RP K w) t_to) w
      (convert ct t_from v' t_to) (convert ct t_from v t_to).
  Proof.
    intros HV. destruct ct; cbn.
    - destruct (dtyp_eqb t_from t_to) eqn:Q.
      + apply dtyp_eqb_eq in Q. subst. tret. exact HV.
      + match goal with |- context [if ?c then _ else _] => destruct c end.
        * tlift (fun w => vat (RP K w) t_to).
          now apply (bitcast_mono (RP_addr KL w) (RP_nil KL w) (RP_bytes KL w)).
        * apply mono_topK_fail.
    - apply op_monoK.
      + now apply convert_pure_mono.
      + apply convert_pure_typed. eapply vat_has'; eauto.
      + apply convert_pure_typed. eapply vat_has; eauto.
    - eapply mono_topK_bind with (KL := KL) (SS := ref_toK K t_to).
      + unfold conv, CTree.trigger. tevent.
        total t_to. exact S.
      + tnext r' r H. tlift (fun w => vat (RP K w) t_to).
        now apply (assert_typed_mono _ (Some t_to)), ref_toK_test.
  Qed.

  Ltac rtype U := erewrite exp_dtyp_op by (first [exact U | reflexivity | eassumption]).
  Ltac no_type top E U :=
    destruct top as [? |];
    [cbn [used_at] in U; rewrite E in U; discriminate U
    | cbn [exp_dtyp]; rewrite E; cbn [res_at]].
  Ltac norm := unfold DenotationRulesK.resK in *; cbn [res_at exp_dtyp] in *.
  Ltac has' := eapply vat_has'; eassumption.
  Ltac has := eapply vat_has; eassumption.
  (* the operands of a list, each at its type *)
  Ltac tmap H :=
    apply (mono_topK_map_monad (K := K) fst);
    let w := fresh "w" in let d := fresh "d" in let e := fresh "e" in
    let HIN := fresh "HIN" in
    intros w [d e] _ HIN; apply (H (d, e) HIN (Some d)).

  Theorem denote_exp_monoK :
    forall (o : exp dtyp) top w,
      mono_top (resK (exp_dtyp top o)) w (denote_exp top o) (denote_exp top o).
  Proof.
    induction o; intros top w; cbn [denote_exp];
      (destruct (used_at top _) eqn:U; cbn [negb]; [| apply mono_topK_fail]).
    - (* an identifier *)
      replace (exp_dtyp top (EXP_Ident id)) with top by (now destruct top).
      unfold lookup_id. eapply mono_topK_bind with (KL := KL) (SS := ref_optK K top).
      + destruct id; unfold gread, lread, CTree.trigger; tevent.
        * intros x. apply (gref_totalK (KL := KL)), (ref_totalK (K := K)).
        * intros w1 x y _ H. apply grefK_opt; [destruct top; [exact U | exact I] | exact H].
        * destruct top as [t |]; [total t; exact S | total (DTYPE_Base DTYPE_Pointer); exact (proj1 S)].
      + tnext v' v H. tlift (resK top). now apply assert_typed_mono, ref_optK_test.
    - destruct top as [t |]; [| apply mono_topK_fail]. cbn [exp_dtyp].
      tlift (resK (Some t)). apply self_np; [apply int_literal_typed | apply int_literal_np].
    - destruct top as [t |]; [| apply mono_topK_fail]. cbn [exp_dtyp].
      tlift (resK (Some t)). apply self_np; [apply float_literal_typed | apply float_literal_np].
    - replace (exp_dtyp top (EXP_Bool b)) with top by (now destruct top).
      destruct b; apply literal_monoK, test_opt_np; reflexivity.
    - replace (exp_dtyp top EXP_Null) with top by (now destruct top).
      apply literal_monoK, test_opt_np. apply null_no_provenance.
    - destruct top as [t |]; [| apply mono_topK_fail]. cbn [exp_dtyp].
      eapply mono_topK_bind with (KL := KL)
        (SS := fun _ a b => a = b /\ default_dvalue_of_dtyp t = raise_ret b).
      { eapply mono_topK_lift. destruct (default_dvalue_of_dtyp t); constructor; auto. }
      intros w1 ? v _ [<- D]. apply (literal_monoK (top := Some t)), test_opt_np.
      eapply default_dvalue_no_provenance; eauto.
    - (* a string: not built in canonical form *)
      replace (exp_dtyp top (EXP_Cstring elts)) with top by (now destruct top).
      tbind; [tmap H |].
      tnext vs' vs (R & T' & T). apply literal_monoK.
      assert (RA : vref (RP K w0) (DVALUE_Array false vs') (DVALUE_Array false vs))
        by (now apply dvalue_refine_Array).
      destruct top as [t |]; [| exact RA]. split; [exact RA | intros HT].
      cbn [used_at] in U. apply lit_elts_at_inv in U as (t0 & -> & NV & F).
      destruct (has_all F T') as [A L].
      inversion HT as [| | | vf xs sz dt NV0 NP _ _]; subst.
      constructor; auto; [| rewrite L; now rewrite Nnat.Nat2N.id].
      unfold agg_is_poison in *.
      destruct (negb (dtyp_is_empty _)); cbn [andb] in *; [| reflexivity].
      destruct (forallb dvalue_is_poison vs') eqn:P'; [| reflexivity].
      now rewrite (elts_all_poison R P') in NP.
    - destruct top as [t |]; cbn [exp_dtyp op_dtyp res_at].
      + apply (literal_monoK (top := Some t)), test_opt_np, poison_np.
      + tret. constructor.
    - destruct top as [t |]; cbn [exp_dtyp op_dtyp res_at].
      + apply (literal_monoK (top := Some t)), test_opt_np, poison_np.
      + tret. constructor.
    - (* a struct *)
      replace (exp_dtyp top (EXP_Struct fields)) with top by (now destruct top).
      tbind; [tmap H |].
      tnext vs' vs (R & T' & T). apply literal_monoK.
      destruct top as [t |]; [| now apply canonicalize_struct_mono].
      cbn [used_at] in U. apply dtyp_eqb_eq in U. subst.
      split; [now apply canonicalize_struct_mono | intros _; now apply canonicalize_struct_typed].
    - (* a packed struct *)
      replace (exp_dtyp top (EXP_Packed_struct fields)) with top by (now destruct top).
      eapply mono_topK_bind with (KL := KL) (SS := fun _ _ _ => True).
      { eapply mono_topK_lift. destruct (assert_packed_struct_typ top); constructor; auto. }
      intros w1 [] [] _ _.
      tbind; [tmap H |].
      tnext vs' vs (R & T' & T). apply literal_monoK.
      destruct top as [t |]; [| now apply canonicalize_struct_mono].
      cbn [used_at] in U. apply dtyp_eqb_eq in U. subst.
      split; [now apply canonicalize_struct_mono | intros _; now apply canonicalize_struct_typed].
    - (* an array *)
      replace (exp_dtyp top (EXP_Array elts)) with top by (now destruct top).
      tbind; [tmap H |].
      tnext vs' vs (R & T' & T). apply literal_monoK.
      apply array_literal_ref; auto. destruct top; [exact U | exact I].
    - (* a vector *)
      replace (exp_dtyp top (EXP_Vector elts)) with top by (now destruct top).
      tbind; [tmap H |].
      tnext vs' vs (R & T' & T). apply literal_monoK.
      apply array_literal_ref; auto. destruct top; [exact U | exact I].
    - rtype U.
      tbind; [apply (IHo1 (Some t)) | tnext v1' v1 H1].
      tbind; [apply (IHo2 (Some t)) | tnext v2' v2 H2].
      norm; apply op_monoK; [now apply eval_iop_mono | apply eval_iop_typed; has' | apply eval_iop_typed; has].
    - destruct v as [dt op]. cbn [snd] in IHo. rtype U.
      tbind; [apply (IHo (Some dt)) | tnext v' v H].
      norm; apply op_monoK; [now apply eval_fneg_mono | apply eval_fneg_typed; has' | apply eval_fneg_typed; has].
    - rtype U.
      tbind; [apply (IHo1 (Some t)) | tnext v1' v1 H1].
      tbind; [apply (IHo2 (Some t)) | tnext v2' v2 H2].
      norm; apply op_monoK;
        [apply eval_icmp_mono; [exact (RP_addr KL _) | assumption | assumption]
        | apply eval_icmp_typed; has' | apply eval_icmp_typed; has].
    - rtype U.
      tbind; [apply (IHo1 (Some t)) | tnext v1' v1 H1].
      tbind; [apply (IHo2 (Some t)) | tnext v2' v2 H2].
      norm; apply op_monoK; [now apply eval_fop_mono | apply eval_fop_typed; has' | apply eval_fop_typed; has].
    - rtype U.
      tbind; [apply (IHo1 (Some t)) | tnext v1' v1 H1].
      tbind; [apply (IHo2 (Some t)) | tnext v2' v2 H2].
      norm; apply op_monoK; [now apply eval_fcmp_mono | apply eval_fcmp_typed; has' | apply eval_fcmp_typed; has].
    - rtype U.
      tbind; [apply (IHo (Some t_from)) | tnext v' v H].
      norm; now apply convert_monoK.
    - (* getelementptr *)
      destruct ptrval as [dt2 pv]. cbn [snd] in IHo. rtype U.
      tbind; [apply (IHo (Some dt2)) | tnext p' p Hp].
      tbind; [tmap H |].
      tnext vs' vs (R & T' & T). norm.
      pose proof (@eval_gep_mono _ _ (RP_addr KL _) (RP_int_to_ptr KL _) flags t dt2 p' p
                    (map fst idxs) vs' vs Hp R T' T) as G.
      eapply mono_topK_bind with (KL := KL)
        (SS := fun w r' r => vref (RP K w) r' r
                 /\ eval_gep flags t dt2 p' (map fst idxs) vs' = raise_ret r'
                 /\ eval_gep flags t dt2 p (map fst idxs) vs = raise_ret r);
        [eapply mono_topK_lift; exact (eou_rel_eqs G) |].
      tnext r' r (HR & E' & E).
      assert (Tr' : has r' (DTYPE_Base DTYPE_Pointer))
        by (now apply (eval_gep_typed flags t dt2 p' (map fst idxs) vs')).
      assert (Tr : has r (DTYPE_Base DTYPE_Pointer))
        by (now apply (eval_gep_typed flags t dt2 p (map fst idxs) vs)).
      destruct (gep_inbounds flags); [| tret; repeat split; assumption].
      eapply mono_topK_bind with (KL := KL) (SS := ref_toK K (DTYPE_Base DTYPE_Pointer)).
      + unfold in_bounds, CTree.trigger. tevent.
        * repeat split; auto. eapply eval_gep_same_or_poison; eauto.
        * total (DTYPE_Base DTYPE_Pointer). exact S.
      + tnext x' x Hx. tlift (fun w => vat (RP K w) (DTYPE_Base DTYPE_Pointer)).
        now apply (assert_typed_mono _ (Some (DTYPE_Base DTYPE_Pointer))), ref_toK_test.
    - destruct vec as [vt ve], idx as [it ie]. cbn [snd] in *. rtype U.
      tbind; [apply (IHo (Some vt)) | tnext v' v H].
      tbind; [apply (IHo0 (Some it)) | tnext i' i Hi].
      norm; apply op_monoK;
        [now apply extract_element_mono
        | apply extract_element_typed; has' | apply extract_element_typed; has].
    - destruct vec as [vt ve], elt as [et ee], idx as [it ie]. cbn [snd] in *.
      destruct (op_dtyp (OP_InsertElement (vt, ve) (et, ee) (it, ie))) as [rt |] eqn:E.
      + rtype U. cbn in E.
        destruct (dtyp_eqb (lane_dtyp vt) et) eqn:Q; inversion E; subst.
        apply dtyp_eqb_eq in Q. subst.
        tbind; [apply (IHo (Some rt)) | tnext v' v H].
        tbind; [apply (IHo0 (Some (lane_dtyp rt))) | tnext x' x Hx].
        tbind; [apply (IHo1 (Some it)) | tnext i' i Hi].
        norm; apply op_monoK;
          [apply insert_element_mono; [assumption | eapply vat_vref; eassumption | assumption]
          | apply insert_element_typed; has' | apply insert_element_typed; has].
      + no_type top E U.
        tbind; [apply (IHo (Some vt)) | tnext v' v H].
        tbind; [apply (IHo0 (Some et)) | tnext x' x Hx].
        tbind; [apply (IHo1 (Some it)) | tnext i' i Hi].
        norm; tlift (fun w => dvalue_refine (RP K w)).
        apply insert_element_mono; [assumption | eapply vat_vref; eassumption | assumption].
    - destruct vec1 as [vt ve], vec2 as [vt2 ve2], idxmask as [mt me]. cbn [snd] in *.
      destruct (op_dtyp (OP_ShuffleVector (vt, ve) (vt2, ve2) (mt, me))) as [rt |] eqn:E.
      + rtype U. cbn in E. destruct mt as [| | [|] n mt]; inversion E; subst.
        tbind; [apply (IHo (Some vt)) | tnext v1' v1 H1].
        tbind; [apply (IHo0 (Some vt2)) | tnext v2' v2 H2].
        tbind; [apply (IHo1 (Some (DTYPE_Array true n mt))) | tnext m' m Hm].
        norm; apply op_monoK;
          [now apply shuffle_vector_mono
          | apply shuffle_vector_typed; has' | apply shuffle_vector_typed; has].
      + no_type top E U.
        tbind; [apply (IHo (Some vt)) | tnext v1' v1 H1].
        tbind; [apply (IHo0 (Some vt2)) | tnext v2' v2 H2].
        tbind; [apply (IHo1 (Some mt)) | tnext m' m Hm].
        norm; tlift (fun w => dvalue_refine (RP K w)). now apply shuffle_vector_mono.
    - destruct vec as [dt e]. cbn [snd] in *.
      destruct (op_dtyp (OP_ExtractValue (dt, e) idxs)) as [rt |] eqn:E.
      + rtype U. cbn in E.
        tbind; [apply (IHo (Some dt)) | tnext v' v H].
        norm; apply op_monoK;
          [now apply eval_extract_value_mono
          | apply eval_extract_value_typed; [exact E | has']
          | apply eval_extract_value_typed; [exact E | has]].
      + no_type top E U.
        tbind; [apply (IHo (Some dt)) | tnext v' v H].
        norm; tlift (fun w => dvalue_refine (RP K w)). now apply eval_extract_value_mono.
    - destruct vec as [dt e], elt as [et ee]. cbn [snd] in *.
      destruct (op_dtyp (OP_InsertValue (dt, e) (et, ee) idxs)) as [rt |] eqn:E.
      + rtype U. cbn in E.
        destruct (field_dtyp dt (map denote_int_syntax idxs)) as [ft |] eqn:F; [| discriminate E].
        destruct (dtyp_eqb ft et) eqn:Q; inversion E; subst. apply dtyp_eqb_eq in Q. subst.
        tbind; [apply (IHo (Some rt)) | tnext v' v H].
        tbind; [apply (IHo0 (Some et)) | tnext x' x Hx].
        norm; apply op_monoK;
          [apply eval_insert_value_mono; [assumption | eapply vat_vref; eassumption]
          | eapply eval_insert_value_typed; [exact F | has' | has']
          | eapply eval_insert_value_typed; [exact F | has | has]].
      + no_type top E U.
        tbind; [apply (IHo (Some dt)) | tnext v' v H].
        tbind; [apply (IHo0 (Some et)) | tnext x' x Hx].
        norm; tlift (fun w => dvalue_refine (RP K w)).
        apply eval_insert_value_mono; [assumption | eapply vat_vref; eassumption].
    - destruct cnd as [ct ce], v1 as [t1 e1], v2 as [t2 e2]. cbn [snd] in *. rtype U.
      tbind; [apply (IHo (Some ct)) | tnext c' c Hc].
      tbind; [apply (IHo0 (Some t1)) | tnext x' x Hx].
      tbind; [apply (IHo1 (Some t2)) | tnext y' y Hy].
      norm; apply op_monoK;
        [now apply eval_select_mono
        | apply eval_select_typed; has' | apply eval_select_typed; has].
    - destruct v as [dt e]. cbn [snd] in *. rtype U.
      tbind; [apply (IHo (Some dt)) | tnext v' v H].
      norm; now apply freeze_monoK.
    - apply mono_topK_fail.
    - (* metadata: the placeholder *)
      assert (R : forall w : K, resK (exp_dtyp top (EXP_Metadata m)) w NONE NONE).
      { intros w1. unfold DenotationRulesK.resK.
        destruct top as [t |]; cbn [exp_dtyp op_dtyp res_at]; [| now apply np_vref].
        cbn [used_at] in U. apply dtyp_eqb_eq in U. subst.
        repeat split; [now apply np_vref | apply has_NONE_metadata | apply has_NONE_metadata]. }
      destruct m; try (tret; apply R).
      destruct tv as [d e]. tbind; [apply (H d e eq_refl (Some d)) |].
      intros; tret; apply R.
    - (* splat *)
      destruct elt as [dt e]. cbn [snd] in *.
      replace (exp_dtyp top (EXP_Splat (dt, e))) with top by (now destruct top).
      destruct top as [[| | [|] sz t] |]; cbn [used_at] in U; try discriminate U.
      2: { eapply mono_topK_bind with (KL := KL) (SS := fun _ _ _ => False); [| intros ? ? ? ? []].
           apply (mono_topK_lift (K := K) (RR := fun _ _ _ => False)). apply ER_err. }
      apply andb_prop in U as [NV Q]. apply dtyp_eqb_eq in Q. subst.
      destruct (NO_VOID_dec t) as [NVt |]; [| discriminate NV].
      eapply mono_topK_bind with (KL := KL) (SS := fun _ a b => a = (sz, t) /\ b = (sz, t)).
      { eapply mono_topK_lift. cbn. constructor. auto. }
      intros w1 ? ? _ [-> ->].
      tbind; [apply (IHo (Some t)) | tnext v' v Hv]. norm.
      apply (literal_monoK (top := Some (DTYPE_Array true sz t))). split.
      + apply canonicalize_array_mono, Forall2_repeat. eapply vat_vref; eassumption.
      + intros _. apply canonicalize_array_typed; auto.
        * apply Forall_forall. intros x HIN. apply repeat_spec in HIN. subst. has'.
        * apply repeat_length.
    - (* the address of a block *)
      replace (exp_dtyp top (EXP_BlockAddress fn blk)) with top by (now destruct top).
      eapply mono_topK_bind with (KL := KL) (SS := ref_optK K top).
      + unfold gread, CTree.trigger; tevent.
        * intros x. apply (gref_totalK (KL := KL)), (ref_totalK (K := K)).
        * intros w1 x y _ H. apply grefK_opt; [destruct top; [exact U | exact I] | exact H].
      + tnext v' v H. tlift (resK top). now apply assert_typed_mono, ref_optK_test.
  Qed.

End ExpK.
