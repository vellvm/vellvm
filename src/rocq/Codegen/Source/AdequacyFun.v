(** * [Source/Adequacy.v], layer 3: functions.

    [fun_sim] is the function-level step that [ruttc_mrec] needs, with [vbody] the body of
    [denote_mcfg]'s [mrec]; [fun_sim_mod] discharges its side conditions for the definitions
    of a supported module. *)

From Stdlib Require Import ZArith List String Program.
From Coinduction Require Import all.
From ITree Require Import ITree Eq Events.State Events.StateFacts InterpFacts TranslateFacts
  HeterogeneousRelations.
From ExtLib Require Import Structures.Maps.
From Vellvm Require Import Utils Syntax Params EOU Semantics.LLVMEvents Semantics.DynamicValues
  Semantics.Attributes Semantics.Denotation Semantics.InterpretationStack Semantics.TopLevel
  Semantics.IntrinsicsDefinitions Interfaces.Memory Implementations.Memory Handlers
  Utils.rutt_cutoff Theory.I2F.Refinement Syntax.ScopeTheory.
From Vellvm.Codegen Require Import Sem.Events Lib.StateMrec Source.AdequacyLib Source.LMach
  Source.Supported Source.AdequacyDefs Source.AdequacyExp Source.AdequacyInstr
  Source.AdequacyBlock Source.AdequacyInit.
Import ListNotations ITreeNotations.
Local Open Scope itree_scope.

(** The body of [denote_mcfg]'s [mrec]. *)
Definition vbody {Pa : Params} (fundefs : IntMap function_denotation) : CallE ~> CFGtop :=
  fun T call =>
    match call with
    | Call dt cc fv args =>
        EOU_to_itree (check_callee fv);;
        match lookup_defn fv fundefs with
        | Some f_den => f_den cc dt args
        | None => inr <$> external_call dt fv args
        end
    end.

Lemma denote_mcfg_vbody {Pa : Params} fundefs dt f args :
  denote_mcfg fundefs dt f args = mrec (vbody fundefs) (Call dt CC_Ccc f args).
Proof. reflexivity. Qed.

Section Fun.
  Context {Pa : Params}.
  Existing Instance MemoryModelPrimitivesV.
  Context (g0 : global_env) (tbl : IntMap (definition dtyp (cfg dtyp))).
  Abbreviation fs := (fsim g0 tbl).
  Abbreviation LE := (CallL +' CgE).

  Lemma LBT_stack_push args m f stk g : exists fr,
    stack_vars fr = List.fold_right (fun '(x, dv) => Maps.add x dv) Maps.empty args /\
    LBT (trigger (StackPush args) : CFGtop unit) (m, ((f, stk), g)) ≈ Ret ((m, ((fr, f :: stk), g)), tt).
  Proof.
    eexists. split; cycle 1.
    - unfold trigger. erewrite LBT_vis_ev; [| reflexivity | reflexivity]. vh. cbn.
      repeat setoid_rewrite Eqit.bind_ret_l. cbn. rewrite translate_ret, Eqit.bind_ret_l.
      cbn. rewrite LBT_ret. reflexivity.
    - reflexivity.
  Qed.

  Lemma LBT_stack_pop m fr f stk g :
    LBT (trigger StackPop : CFGtop unit) (m, ((fr, f :: stk), g)) ≈ Ret ((m, ((f, stk), g)), tt).
  Proof.
    unfold trigger. erewrite LBT_vis_ev; [| reflexivity | reflexivity]. vh. cbn.
    repeat setoid_rewrite Eqit.bind_ret_l. cbn. rewrite translate_ret, Eqit.bind_ret_l.
    cbn. rewrite LBT_ret. reflexivity.
  Qed.

  Lemma fsim_call_return fa ra rng loc loc' dt args v s :
    fs (fun '(s', r) '(m', r') => s' = (m', snd s) /\ r = r' /\ exists w, r = inr w)
      (check_call_return fa ra rng loc dt args (inr v)) s
      (run_mem (check_call_return fa ra rng loc' dt args (inr v)) (fst s)).
  Proof.
    unfold check_call_return. mnorm. rewrite run_mem_bind.
    eapply fsim_bind; [apply msim_lift; intros ? Hx; eapply call_result_msg, Hx |].
    intros s' [] [m' []] [-> _]. cbv beta iota. rewrite run_mem_bind.
    eapply fsim_bind; [apply msim_apply_attrs |]. intros s'' w [m'' w'] [-> <-].
    rewrite run_mem_ret. apply fsim_ret. cbn. eauto.
  Qed.

  Lemma fsim_fun df cc t args s :
    fun_ok (ok_callee g0 tbl) df -> snd (snd s) = g0 ->
    fs (fun '(s1, r) '(v, m) => r = inr v /\ s1 = (m, snd s))
       (denote_function df cc t args) s (lm_fun g0 df cc t args (fst s)).
  Proof.
    intros Hok Hg. unfold denote_function, lm_fun.
    destruct (dc_param_attrs (df_prototype df)) as [ret_attrs args_attrs]. mnorm.
    eapply fsim_bind; [apply fsim_lift |]. intros ? [] ? [-> <-].
    eapply fsim_bind; [apply msim_args_attrs |]. intros ? args' [m1 args''] [-> <-].
    unfold push_call_frame. mnorm. rewrite !Eqit.bind_bind.
    eapply fsim_bind; [apply fsim_lift |]. intros ? [bs vs] ? [-> <-]. cbv beta iota.
    rewrite !Eqit.bind_bind.
    eapply fsim_bind; [apply fsim_mem |]. intros ? [] [m2 []] [-> _]. cbv beta iota.
    destruct s as [m [[f stk] g]]. cbn [snd fst] in *. subst g.
    destruct (LBT_stack_push (List.map (fun '(x, (_, v)) => (x, v)) bs) m2 f stk g0) as (fr & Hfr & Hpush).
    rewrite Eqit.bind_bind. eapply fsim_lstep; [unfold stack_push; apply Hpush |]. cbv beta.
    unfold alloca, store. rewrite Eqit.bind_bind.
    eapply fsim_bind; [apply fsim_mem |]. intros ? vp [m3 vp'] [-> <-]. cbv beta iota.
    rewrite Eqit.bind_bind.
    eapply fsim_bind; [apply fsim_mem |]. intros ? [] [m4 []] [-> _]. cbv beta iota.
    destruct vp as [[] | |]; cbv beta iota;
      try (eapply fsim_eutt_l; [apply cast_bind | apply fsim_raise]).
    rewrite Eqit.bind_ret_l. cbn [snd].
    match goal with |- context [{| l_env := ?e; l_mem := m4 |}] =>
      replace e with (stack_vars fr) by (rewrite Hfr; reflexivity) end.
    change {| l_env := stack_vars fr; l_mem := m4 |} with (ls_of (m4, ((fr, f :: stk), g0))).
    eapply fsim_bind; [apply bsim_cfg |].
    { intros id b Hf. rewrite ocfg_map_find_block in Hf. apply find_some in Hf as [Hf _].
      eapply Forall_forall in Hok; [exact Hok | exact Hf]. }
    { reflexivity. }
    intros s5 [x | rv] [ls5 rv'] H; [contradiction |]. destruct H as (-> & Hs & Hg5 & <-).
    destruct s5 as [m5 [[fr5 stk5] g5]]; cbn [fst snd] in Hs, Hg5; subst stk5 g5.
    unfold pop_call_frame, stack_pop, mem_pop. mnorm. rewrite Eqit.bind_bind.
    eapply fsim_lstep; [apply LBT_stack_pop |]. cbv beta.
    eapply fsim_bind; [apply fsim_mem |]. intros ? [] [m6 []] [-> _]. cbv beta iota.
    eapply fsim_eutt_l; [rewrite <- Eqit.bind_ret_r; reflexivity |].
    eapply fsim_bind; [apply fsim_call_return |]. intros ? r [m7 r'] (-> & <- & w & ->). cbv beta iota.
    apply fsim_ret. split; reflexivity.
  Qed.

  Lemma fun_sim fundefs :
    (forall fv, lookup_defn fv fundefs = option_map denote_function (lm_lookup fv tbl)) ->
    (forall fv df, lm_lookup fv tbl = Some df -> fun_ok (ok_callee g0 tbl) df) ->
    forall A B (d1 : DSE A) (d2 : CallL B), RCall g0 tbl d1 d2 ->
    ruttc CLb CRb (REb g0 tbl) RAb (fun a b => @RCall' _ A B d1 a d2 b)
      (match d1 in DS A0 return itree (DSE +' MCFGEbot) A0 with
       | DSCall c s => ITree.map (fun '(s1, a) => (a, to_sf s1)) (LBT (vbody fundefs c) s) end)
      (lm_call g0 tbl d2).
  Proof.
    intros Hlk Hok A B d1 d2 HR. destruct HR as [t cc fv args s Hg Hc]. cbn [vbody lm_call].
    unfold ITree.map. rewrite <- (Eqit.bind_ret_r (_ ;; _ : itree LE _)).
    eapply ruttc_bind with (RR := fun '(s1, r) '(v, sm) => r = inr v /\ s1 = (of_sstate sm, snd s));
      cycle 1.
    { intros [s1 r] [v sm] [-> ->]. step. constructor. cbn. split; [reflexivity |].
      exact (of_to_sf (of_sstate sm, snd s)). }
    change (fs (fun '(s1, r) '(v, sm) => r = inr v /\ s1 = (of_sstate sm, snd s))
      (EOU_to_itree (check_callee fv);; match lookup_defn fv fundefs with
        | Some f_den => f_den cc t args | None => inr <$> external_call t fv args end) s
      (EOU_to_itree (check_callee fv);; match lm_lookup fv tbl with
        | Some df => '(v, m) <- lm_fun g0 df cc t args (fst s);; Ret (v, to_sstate m)
        | None => raise "LMach: external call" end)).
    destruct (check_callee fv) as [| | | []] eqn:Hcc; cbn [EOU_to_itree];
      try (eapply fsim_eutt_l; [apply cast_bind |]);
      [apply fsim_raise | apply fsim_raiseOOM | apply fsim_raiseUB |].
    mnorm. rewrite !Eqit.bind_ret_l, Hlk.
    destruct (lm_lookup fv tbl) as [df |] eqn:Hl; [| now destruct (Hc tt Hcc)]. cbn [option_map].
    rewrite <- (Eqit.bind_ret_r (denote_function df cc t args)).
    eapply fsim_bind; [apply fsim_fun; [eapply Hok; eauto | exact Hg] |].
    intros s1 r [v m] [-> ->]. apply fsim_ret. cbn. now rewrite of_to_sstate.
  Qed.
End Fun.

(** [fun_sim] for the definitions of a supported module. *)
Lemma fun_sim_mod {Pa : Params} p g0 tbl fundefs : supported p = true ->
  (forall fv, lookup_defn fv fundefs = option_map denote_function (lm_lookup fv tbl)) ->
  (forall fv df, lm_lookup fv tbl = Some df -> In df (m_definitions p)) ->
  (forall fn, In fn (dnames p) -> forall v, RM.find fn g0 = Some v -> callee_ok tbl v) ->
  forall A B (d1 : DSE A) (d2 : CallL B), RCall g0 tbl d1 d2 ->
  ruttc CLb CRb (REb g0 tbl) RAb (fun a b => @RCall' _ A B d1 a d2 b)
    (match d1 in DS A0 return itree (DSE +' MCFGEbot) A0 with
     | DSCall c s => ITree.map (fun '(s1, a) => (a, to_sf s1)) (LBT (vbody fundefs c) s)
     end)
    (lm_call g0 tbl d2).
Proof.
  intros Hs Hlk Hin Hcok. apply fun_sim; [exact Hlk |].
  intros fv df Hl. eapply fun_ok_mono; [| apply (supported_fun_ok p); [exact Hs | eapply Hin; eauto]].
  intros fn Hfn v Hv. exact (Hcok fn Hfn v Hv).
Qed.
