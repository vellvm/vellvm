(** * The handlers are monotone

    The pass of the states and the model ([interp_mcfg]) on trees
    related by [mono_topK], after [Theory/I2F/I2FInterp.v], which does
    the same across the two models.  The
    states are related at a world ([fused_refK]); a handler runs from
    the world of its question and returns in a later one.  After the
    pass the proof may move the world, so the order of worlds is [ext].

    The source is the model.  The target is any instance of the fused
    pass ([fused_h], Semantics/InterpretationStack.v): a memory state
    [M'], a signature [F'] that holds the events left in the tree, and
    two handlers of the memory (section [Target]).  At the model's own
    instance this is the monotonicity of the model
    ([mono_interp_mcfgK]); at the implementation's it is the layer of
    C36 that does not look at the memory.

    Proved here, at any world and any target: the globals, the locals,
    the stack, the events the pass does not interpret, and the pass.
    Asked, as hypotheses of the section:

    - a relation on memories [SRK w], and that the handlers of the
      memory and of its intrinsics are monotone for it
      ([memory_monoK], [intrinsic_monoK]);
    - the relation on external calls after interpretation ([ask_call],
      [rcv_call]), and that the handler of the external calls is
      monotone for it ([fused_ext_monoK]): notes/series-x-design-log.md, entry 6;
    - of the target's signature, that it relates the events the pass
      does not interpret as the model does ([ask_inj]), cuts running
      out of memory ([oom_inj]) and has none of them angelic
      ([nang_inj]). *)

From Stdlib Require Import Program.Equality List String ZArith.
From ExtLib Require Import Structures.Maps.
From CTree Require Import
  CTree Eq Eq.WSim Interp.Fold Interp.Recursion Interp.WSimInterp Interp.WSimTranslate
  Interp.WSimRec.
From ITree Require Import Basics.Basics Basics.HeterogeneousRelations.
From Vellvm Require Import
  Utils Syntax Params EOU
  Interfaces.Memory Implementations.Memory
  Semantics.DynamicValues Semantics.LLVMEvents Semantics.Handlers
  Semantics.Denotation Semantics.InterpretationStack
  Theory.Refinement.InterpRefinement
  Theory.ValueRefinement
  Theory.DenotationRelations.

From Vellvm Require Import Theory.WSimK.WSimK Theory.WSimK.WSimKInterp Theory.WSimK.WSimKTranslate.
From Vellvm Require Import Theory.World Theory.DenotationRelations Theory.DenotationRules Theory.ExpMonotone Theory.InstrMonotone Theory.IntrinsicsMonotone.

Import ListNotations.

Existing Instance MemoryModelStateV.
Existing Instance MemoryModelPrimitivesV.

(* simplify the binds at the head of the two trees of a refinement *)
Ltac norm_tree :=
  repeat first [ etransitivity; [apply Equ.bind_bind |]
               | etransitivity; [apply Equ.bind_ret_l |]
               | etransitivity; [apply Equ.bind_vis |]
               | progress (cbn beta iota) ].

Ltac normK_l :=
  match goal with
  | |- wsimK _ _ _ _ _ _ _ (Active ?T) _ =>
      let EQ := fresh "EQ" in
      eassert (EQ : T ≅ _) by (norm_tree; reflexivity);
      eapply wsimK_Seq_l; [apply equ_Seq_active; symmetry; exact EQ |]; clear EQ
  end.

Ltac normK_r :=
  match goal with
  | |- wsimK _ _ _ _ _ _ _ _ (Active ?T) =>
      let EQ := fresh "EQ" in
      eassert (EQ : T ≅ _) by (norm_tree; reflexivity);
      eapply wsimK_Seq_r; [apply equ_Seq_active; symmetry; exact EQ |]; clear EQ
  end.

Lemma RM_Refine_mono {A B} (R R' : A -> B -> Prop) m m' :
  (forall a b, R a b -> R' a b) -> RM_Refine R m m' -> RM_Refine R' m m'.
Proof. intros HR [H1 H2]. split; [exact H1 | intros k e e' E E'; eapply HR, H2; eauto]. Qed.

From Vellvm Require Import Theory.RefTotal.
Section HandlersK.
  Context {Pa : Params} {Ob : ExtObs}.
  Variable K : world.
  Context {KL : world_laws K}.


  (** ** The events after interpretation

      What an external call is asked and answered once it carries an
      observation of the state is a parameter: see [fused_ext_monoK]. *)
  Variable ask_call : K -> forall [A B], ExternalCallE obs A -> ExternalCallE obs B -> Prop.
  Variable rcv_call :
    K -> forall [A B], ExternalCallE obs A -> ExternalCallE obs B -> A -> B -> K -> Prop.

  Definition ask_extK (w : K) : forall [A B], MCFGEbot obs A -> MCFGEbot obs B -> Prop :=
    sum_ask (ask_call w)
      (sum_ask (@ask_any OOME)
         (sum_ask (ask_Exc (RP K w))
            (sum_ask (@ask_any UBE) (@ask_any FailureE)))).

  Definition rcv_extK (w : K) [A B] (e : MCFGEbot obs A) (f : MCFGEbot obs B)
    (x : A) (y : B) (w' : K) : Prop :=
    sum_rcv (fun A B e f x y => rcv_call w e f x y w')
      (sum_rcv (@ans_none OOME OOME)
         (sum_rcv (@ans_none _ _)
            (sum_rcv (@ans_none UBE UBE) (@ans_none FailureE FailureE)))) e f x y.

  (** ** The states of the interpreter, at a world: all but the memory *)

  Definition tv_refK (w : K) (a b : option dtyp * dvalue) : Prop :=
    fst a = fst b /\ ref_opt (RP K w) (fst a) (snd a) (snd b).

  Definition env_refK (w : K) : local_env -> local_env -> Prop := RM_Refine (tv_refK w).

  Definition genv_refK (w : K) : global_env -> global_env -> Prop :=
    RM_Refine (gref (RP K w) (RG K w)).

  Record frame_refK (w : K) (f' f : stack_frame) : Prop :=
    { frk_vars : env_refK w f'.(stack_vars) f.(stack_vars);
      frk_exc : optv (RP K w) f'.(stack_exc) f.(stack_exc);
      frk_loc : f'.(stack_loc) = f.(stack_loc) }.

  (** ** The parts of a state that are not the memory go to a later world *)

  Lemma ref_to_later (w w' : K) t v' v :
    ext K w w' -> ref_to (RP K w) t v' v -> ref_to (RP K w') t v' v.
  Proof. intros EX [R T]. split; [eapply vref_later; eauto | exact T]. Qed.

  Lemma ref_opt_later (w w' : K) top v' v :
    ext K w w' -> ref_opt (RP K w) top v' v -> ref_opt (RP K w') top v' v.
  Proof. destruct top; cbn; [apply ref_to_later | intros; eapply vref_later; eauto]. Qed.

  Lemma frame_ref_later (w w' : K) f' f :
    ext K w w' -> frame_refK w f' f -> frame_refK w' f' f.
  Proof.
    intros EX [V E L]. constructor; [| | exact L].
    - eapply RM_Refine_mono; [| exact V]. intros a b [E1 H]. split; [exact E1 |].
      eapply ref_opt_later; eauto.
    - destruct (stack_exc f'), (stack_exc f); cbn in *; auto. eapply vref_later; eauto.
  Qed.

  Lemma env_ref_argsK w (args' args : list (raw_id * (dtyp * dvalue))) :
    Forall2 (fun a b => fst a = fst b /\ fst (snd a) = fst (snd b)
                        /\ ref_to (RP K w) (fst (snd a)) (snd (snd a)) (snd (snd b))) args' args ->
    env_refK w
      (List.fold_right (fun '(x, (t, dv)) => Maps.add x (Some t, dv)) Maps.empty args')
      (List.fold_right (fun '(x, (t, dv)) => Maps.add x (Some t, dv)) Maps.empty args).
  Proof.
    induction 1 as [| [x [t v]] [y [t' v0]] l l' (E & Et & Hv) _ IH]; cbn in *.
    - apply RM_Refine_empty.
    - subst. apply RM_Refine_add; auto. split; auto.
  Qed.

  (** ** The target: an instance of the fused pass *)
  Section Target.
  Context {M' : Type} (view' : M' -> state) (upd' : state -> M' -> M').
  Context {F' : Type -> Type} {inj' : MCFGEbot obs -< F'}.
  Variable hmem' : MemoryE ~> Monads.stateT M' (ctree F' ModelB).
  Variable hintr' : IntrinsicE ~> Monads.stateT M' (ctree F' ModelB).

  (* the events of the target against the model's, and its cuts *)
  Variable ask' : K -> forall [A B], F' A -> MCFGEmodel B -> Prop.
  Variable rcv' : K -> forall [A B], F' A -> MCFGEmodel B -> A -> B -> K -> Prop.
  Variable oom' : forall Z, F' Z -> Prop.
  Variable angt' : forall Z, F' Z -> Prop.

  Hypothesis ask_inj : forall w A B (e : MCFGEbot obs A) (f : MCFGEbot obs B),
      ask_extK w e f -> ask' w (inj' e) (inr1 f).
  Hypothesis oom_inj : forall Z (e : MCFGEbot obs Z), oom_ext e -> oom' (inj' e).
  Hypothesis nang_inj : forall Z (e : MCFGEbot obs Z), ~ angt' (inj' e).

  Definition L_tgtK {X Y} (RR : K -> rel X Y) : @klrel F' MCFGEmodel X Y K :=
    {| KRR := RR; KRask := ask'; KRrcv := rcv' |}.

  Definition mono_tgtK {X Y} (RR : K -> rel X Y) (w : K)
    (t : ctree F' ModelB X) (s : MCFGmodel Y) : Prop :=
    wsimK (ext K) (L_tgtK RR) oom' ub_bot angt' ang_bot w (Active t) (Active s).

  (* the memories: a parameter, and not asked to go to later worlds *)
  Variable SRK : K -> M' -> state -> Prop.

  Record fused_refK (w : K) (s' : Fused M') (s : FusedS) : Prop :=
    { fsk_mem : SRK w (fst s') (fst s);
      fsk_frame : frame_refK w (fst (fst (snd s'))) (fst (fst (snd s)));
      fsk_stack : Forall2 (frame_refK w) (snd (fst (snd s'))) (snd (fst (snd s)));
      fsk_genv : genv_refK w (snd (snd s')) (snd (snd s)) }.

  Definition res_refK {X Y} (RR : K -> rel X Y) : K -> rel (Fused M' * X) (Res Y) :=
    fun w a b => fused_refK w (fst a) (fst b) /\ RR w (snd a) (snd b).

  (* what a handler returns for a question asked at [w0]: in a later
     world, states related there and an answer related there *)
  Definition hres (w0 : K) {X Y} (RA : K -> rel X Y) : K -> rel (Fused M' * X) (Res Y) :=
    fun w a b => fused_refK w (fst a) (fst b) /\ ext K w0 w /\ RA w (snd a) (snd b).

  Definition st_refK (w0 : K) {X Y} (RA : K -> rel X Y) : K -> rel (M' * X) (state * Y) :=
    fun w a b => SRK w (fst a) (fst b) /\ ext K w0 w /\ RA w (snd a) (snd b).

  (** ** What is asked of the world *)

  Hypothesis memory_monoK : forall w A B (e : MemoryE A) (f : MemoryE B) m' m,
      ask_Memory (RP K w) (RG K w) e f -> SRK w m' m ->
      mono_tgtK (st_refK w (fun w' => ans_Memory (RP K w') (RG K w') e f)) w
        (hmem' e m')
        (handle_memory (E := MCFGEmodel) (B := ModelB) memM_angel f m).

  Hypothesis intrinsic_monoK : forall w A B (e : IntrinsicE A) (f : IntrinsicE B) m' m,
      ask_Intrinsic (RP K w) e f -> SRK w m' m ->
      mono_tgtK (st_refK w (fun w' => ans_Intrinsic (RP K w') e f)) w
        (hintr' e m')
        (handle_intrinsic (E := MCFGEmodel) (B := ModelB) memM_angel f m).

  Hypothesis fused_ext_monoK :
    forall w A B (e : ExternalCallE unit A) (f : ExternalCallE unit B) σ' σ,
      ask_ExternalCall (RP K w) Ro_top e f -> fused_refK w σ' σ ->
      mono_tgtK (hres w (fun w' => ans_ExternalCall (RP K w') e f)) w
        (fused_ext view' upd' e σ') (fused_ext (fun σ => σ) (fun σ _ => σ) f σ).

  (* a later world and a memory related there *)
  Lemma fused_ref_mem (w w' : K) m1' m1 m' m rest' rest :
    ext K w w' -> fused_refK w (m', rest') (m, rest) -> SRK w' m1' m1 ->
    fused_refK w' (m1', rest') (m1, rest).
  Proof.
    intros EX [_ F S G] HM; cbn in *. constructor; cbn.
    - exact HM.
    - eapply frame_ref_later; eauto.
    - eapply Forall2_impl; [| exact S]. intros; eapply frame_ref_later; eauto.
    - eapply RM_Refine_mono; [| exact G]. intros a b H. exact (@Later_gref _ K KL a b _ _ EX H).
  Qed.

  (** ** Rules *)

  Lemma mono_tgtK_ret {X Y} (RR : K -> rel X Y) w x y :
    RR w x y -> mono_tgtK RR w (Ret x) (Ret y).
  Proof. intros HR. apply wsimK_ret; [apply (ext_refl KL) | exact HR]. Qed.

  Lemma mono_tgtK_bind {X Y X' Y'} (SS : K -> rel X Y) (RR : K -> rel X' Y') w
    (t : ctree F' ModelB X) (s : MCFGmodel Y)
    (k : X -> ctree F' ModelB X') (k' : Y -> MCFGmodel Y') :
    mono_tgtK SS w t s -> (forall w' x y, SS w' x y -> mono_tgtK RR w' (k x) (k' y)) ->
    mono_tgtK RR w (CTree.bind t k) (CTree.bind s k').
  Proof.
    intros HT HK. eapply wsimK_bind with (SS := SS); [apply (ext_trans KL) | exact HK | exact HT].
  Qed.

  (* both sides fail *)
  Ltac raise_bothK :=
    apply wsimK_event;
    [apply (ext_refl KL) | apply ask_inj; cbn; auto; try exact I | apply nang_inj
    | intros [] | intros [] | intros []].

  Ltac retK := apply wsimK_ret; [apply (ext_refl KL) |].

  (** ** Globals *)

  Lemma fused_global_monoK A B (e : GlobalE A) (f : GlobalE B) w σ' σ :
    ask_Global (RP K w) (RG K w) e f -> fused_refK w σ' σ ->
    mono_tgtK (hres w (fun w' => ans_Global (RP K w') (RG K w') e f)) w
      (fused_global e σ') (fused_global f σ).
  Proof.
    intros H HS. destruct σ' as [m' [ls' g']], σ as [m [ls g]].
    destruct HS as [Hmem Hframe Hstack Hgenv]; cbn in Hmem, Hframe, Hstack, Hgenv.
    destruct e as [x dv | x]; destruct f as [x' dv' | x']; cbn in H; try contradiction.
    - destruct H as [-> Hdv].
      unfold fused_global, on_genv, handle_global_debug, handle_global,
        update_globals_ref, mono_tgtK. cbn.
      normK_l. normK_r. retK.
      split; [constructor; cbn; auto; apply RM_Refine_add; auto
             | split; [apply (ext_refl KL) | exact I]].
    - subst.
      unfold fused_global, on_genv, handle_global_debug, handle_global,
        update_globals_ref, mono_tgtK. cbn.
      pose proof (RM_Refine_lookup _ _ _ Hgenv x') as Hlk.
      unfold rid_lookup in Hlk. inversion Hlk as [| v' v Hv E1 E2]; normK_l; normK_r.
      + raise_bothK.
      + retK. split; [constructor; cbn; auto | split; [apply (ext_refl KL) | exact Hv]].
  Qed.

  (** ** Locals and the stack *)

  Lemma fused_local_monoK A B (e : LocalE A) (f : LocalE B) w σ' σ :
    ask_Local (RP K w) e f -> fused_refK w σ' σ ->
    mono_tgtK (hres w (fun w' => ans_Local (RP K w') e f)) w
      (fused_local e σ') (fused_local f σ).
  Proof.
    intros H HS. destruct σ' as [m' [[fr' stk'] g']], σ as [m [[fr stk] g]].
    destruct HS as [Hmem Hframe Hstack Hgenv]; cbn in Hmem, Hframe, Hstack, Hgenv.
    destruct Hframe as [Hvars Hexc Hloc].
    destruct e as [x t dv | x t]; destruct f as [x' t' dv' | x' t']; cbn in H; try contradiction.
    - destruct H as (-> & -> & Hdv).
      unfold fused_local, on_ls, handle_local_stack, handle_local_debug, handle_local,
        update_locals_ref, mono_tgtK. cbn.
      normK_l. normK_r. retK.
      split; [| split; [apply (ext_refl KL) | exact I]].
      constructor; cbn; auto. constructor; cbn; auto. apply RM_Refine_add; auto.
      split; auto.
    - destruct H as [-> ->].
      unfold fused_local, on_ls, handle_local_stack, handle_local_debug, handle_local,
        update_locals_ref, mono_tgtK. cbn.
      pose proof (RM_Refine_lookup _ _ _ Hvars x') as Hlk.
      unfold rid_lookup in Hlk.
      inversion Hlk as [| [t0 v'] [t0' v] [Et Hv] E1 E2]; normK_l; normK_r.
      + raise_bothK.
      + cbn in Et, Hv. subst t0.
        destruct t' as [t |]; [destruct t0' as [t0' |]; [destruct (dtyp_eqb t t0') eqn:Q |] |];
          normK_l; normK_r;
          first [ raise_bothK
                | retK; split;
                  [constructor; cbn; auto; constructor; cbn; auto
                  | split; [apply (ext_refl KL) |] ] ].
        * apply dtyp_eqb_eq in Q. subst. exact Hv.
        * destruct t0'; [exact (ref_to_vref Hv) | exact Hv].
  Qed.

  Lemma fused_stack_monoK A B (e : StackE A) (f : StackE B) w σ' σ :
    ask_Stack (RP K w) e f -> fused_refK w σ' σ ->
    mono_tgtK (hres w (fun w' => ans_Stack (RP K w') e f)) w
      (fused_stack e σ') (fused_stack f σ).
  Proof.
    intros H HS. destruct σ' as [m' [[fr' stk'] g']], σ as [m [[fr stk] g]].
    destruct HS as [Hmem Hframe Hstack Hgenv]; cbn in Hmem, Hframe, Hstack, Hgenv.
    destruct e as [args | | x |]; destruct f as [args' | | x' |]; cbn in H; try contradiction.
    - unfold fused_stack, on_ls, handle_stack, mono_tgtK. cbn.
      normK_l. normK_r. retK.
      split; [| split; [apply (ext_refl KL) | exact I]].
      constructor; cbn; auto.
      constructor; cbn; auto. apply env_ref_argsK. exact H.
    - unfold fused_stack, on_ls, handle_stack, mono_tgtK. cbn.
      destruct Hstack as [| fr1 fr2 stk1 stk2 Hfr Hstk]; normK_l; normK_r.
      + raise_bothK.
      + retK. split; [| split; [apply (ext_refl KL) | exact I]]. constructor; cbn; auto.
    - destruct Hframe as [Hvars Hexc Hloc].
      unfold fused_stack, on_ls, handle_stack, mono_tgtK. cbn.
      normK_l. normK_r. retK.
      split; [| split; [apply (ext_refl KL) | exact I]].
      constructor; cbn; auto. constructor; cbn; auto.
    - destruct Hframe as [Hvars Hexc Hloc].
      unfold fused_stack, on_ls, handle_stack, mono_tgtK. cbn.
      normK_l. normK_r. retK.
      split; [| split; [apply (ext_refl KL) | exact Hexc]].
      constructor; cbn; auto. constructor; cbn; auto.
  Qed.

  (** ** The events that the model does not interpret: none has an answer *)

  Lemma fused_trigger_monoK {X Y} (RR : K -> rel X Y) A B
    (e : MCFGEbot obs A) (f : MCFGEbot obs B) w
    (k : A -> ctree F' ModelB X) (k' : B -> MCFGmodel Y) :
    ask_extK w e f -> (A -> False) ->
    mono_tgtK RR w (CTree.bind (CTree.trigger (inj' e)) k)
      (CTree.bind (CTree.trigger (inr1 f : MCFGEmodel B)) k').
  Proof.
    clear memory_monoK intrinsic_monoK fused_ext_monoK. intros H NO. unfold CTree.trigger, mono_tgtK.
    eapply wsimK_Seq_l; [apply equ_Seq_active; symmetry; apply Equ.bind_vis |].
    eapply wsimK_Seq_r; [apply equ_Seq_active; symmetry; apply Equ.bind_vis |].
    apply wsimK_event;
      [apply (ext_refl KL) | now apply ask_inj | apply nang_inj | intros [] | |];
      intros x; destruct (NO x).
  Qed.

  (** ** Memory and the intrinsics that use it *)

  Lemma on_mem_monoK {X Y} (RA : K -> rel X Y) w
    (t : M' -> ctree F' ModelB (M' * X)) (s : state -> MCFGmodel (state * Y)) σ' σ :
    fused_refK w σ' σ ->
    mono_tgtK (st_refK w RA) w (t (fst σ')) (s (fst σ)) ->
    mono_tgtK (hres w RA) w (on_mem t σ') (on_mem s σ).
  Proof.
    intros HS HT. destruct σ' as [m' rest'], σ as [m rest].
    unfold on_mem. cbn in *.
    eapply mono_tgtK_bind; [exact HT |].
    intros w1 [m1' x] [m1 y] (Hm & EX & Hxy); cbn in Hm, Hxy.
    apply mono_tgtK_ret. split; [| split; [exact EX | exact Hxy]].
    eapply fused_ref_mem; eauto.
  Qed.

  (** ** The handlers of the states preserve the refinement *)

  Theorem state_handlers_monoK A B (e : MCFGEtop A) (f : MCFGEtop B) w σ' σ :
    askK K w e f -> fused_refK w σ' σ ->
    mono_tgtK (hres w (fun w' => ansK K w' e f)) w
      (fused_h view' upd' hmem' hintr' e σ') (interp_vellvm_h f σ).
  Proof.
    unfold askK, ansK. intros H HS.
    destruct e as [e | [e | [e | [[e | e] | [e | [e | [e | [e | e]]]]]]]];
      destruct f as [f | [f | [f | [[f | f] | [f | [f | [f | [f | f]]]]]]]];
      cbn in H; try contradiction.
    - eapply fused_ext_monoK; eassumption.
    - apply on_mem_monoK; [exact HS |]. apply intrinsic_monoK; [exact H | exact (fsk_mem HS)].
    - eapply fused_global_monoK; eassumption.
    - eapply fused_local_monoK; eassumption.
    - eapply fused_stack_monoK; eassumption.
    - apply on_mem_monoK; [exact HS |]. apply memory_monoK; [exact H | exact (fsk_mem HS)].
    - eapply (@fused_trigger_monoK _ _ _ _ _ (inr1 (inl1 e)) (inr1 (inl1 f))); [exact H |].
      destruct e. intros [].
    - eapply (@fused_trigger_monoK _ _ _ _ _ (inr1 (inr1 (inl1 e))) (inr1 (inr1 (inl1 f)))); [exact H |].
      destruct e. intros [].
    - eapply (@fused_trigger_monoK _ _ _ _ _ (inr1 (inr1 (inr1 (inl1 e)))) (inr1 (inr1 (inr1 (inl1 f))))); [exact H |].
      destruct e. intros [].
    - eapply (@fused_trigger_monoK _ _ _ _ _ (inr1 (inr1 (inr1 (inr1 e)))) (inr1 (inr1 (inr1 (inr1 f))))); [exact H |].
      destruct e. intros [].
  Qed.

  (** ** The pass of the states *)

  Theorem mono_fused_stateK {X Y} (RR : K -> rel X Y) w
    (t : MCFGtop X) (s : MCFGtop Y) σ' σ :
    mono_topK K RR w t s -> fused_refK w σ' σ ->
    mono_tgtK (res_refK RR) w
      (interp_state (fused_stepping_h view' upd' hmem' hintr') t σ')
      (interp_state stepping_h s σ).
  Proof.
    unfold mono_topK, mono_tgtK, fused_stepping_h, stepping_h. intros SIM HRs.
    eapply (@wsimK_interp_state _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (ext K) (ext_refl KL) (ext_trans KL)
              (KL_top K RR) (L_tgtK (res_refK RR)) (@oom_top Pa) (@ub_top Pa)
              oom' ub_bot angt' ang_bot fused_refK);
      [| | | | exact SIM | exact HRs].
    - intros w1 x y σ1 σ2 HR HS. split; auto.
    - intros w1 Z Z' e f σ1 σ2 HA HS. exact (state_handlers_monoK e f HA HS).
    - intros Z e σ1 O.
      destruct e as [e | [e | [e | [[e | e] | [e | [e | [e | [e | e]]]]]]]]; try contradiction.
      cbn. unfold fused_trigger.
      change (ooms oom' angt'
                (WBisim.bindS (Active (Vis (inj' (inr1 (inl1 e))) (fun x => Ret x) : ctree F' ModelB Z))
                   (fun r : Z => (Ret (σ1, r) : ctree F' ModelB (Fused M' * Z))))).
      apply ooms_bindS, ooms_vis; [apply oom_inj; exact I | apply nang_inj].
    - intros Z e σ1 U.
      destruct e as [e | [e | [e | [[e | e] | [e | [e | [e | [e | e]]]]]]]]; try contradiction.
      all: cbn; unfold fused_trigger.
      all: change (reaches_ub ub_bot ang_bot
                (WBisim.bindS (Active (Vis (subevent Z e) (fun x => Ret x) : ctree MCFGEmodel ModelB Z))
                   (fun r : Z => (Ret (σ1, r) : ctree MCFGEmodel ModelB (FusedS * Z))))).
      all: apply reaches_ub_bindS, reaches_ub_vis; exact I.
  Qed.

  (** ** The two passes *)

  Theorem mono_fusedK {X Y} (RR : K -> rel X Y) w
    (t : MCFGtop X) (s : MCFGtop Y) σ' σ :
    mono_topK K RR w t s -> fused_refK w σ' σ ->
    mono_tgtK (res_refK RR) w
      (interp_state (fused_stepping_h view' upd' hmem' hintr') (interp_intrinsics t) σ')
      (interp_mcfg s σ).
  Proof.
    intros SIM HRs. unfold interp_mcfg.
    apply mono_fused_stateK; [| exact HRs].
    apply interp_intrinsics_monoK; [exact KL | exact SIM].
  Qed.

  End Target.

  (** ** The model against itself *)

  (* the event of the angel is no question: it is angelic on both sides
     ([ang_bot]) *)
  Definition ask_botK (w : K) : forall [A B], MCFGEmodel A -> MCFGEmodel B -> Prop :=
    sum_ask (fun _ _ (_ : ProvE _) (_ : ProvE _) => False) (ask_extK w).

  Definition rcv_botK (w : K) [A B] (e : MCFGEmodel A) (f : MCFGEmodel B)
    (x : A) (y : B) (w' : K) : Prop :=
    sum_rcv (fun A B (_ : ProvE A) (_ : ProvE B) (_ : A) (_ : B) => False)
      (fun A B e f x y => rcv_extK w e f x y w') e f x y.

  Definition L_botK {X Y} (RR : K -> rel X Y) : @klrel MCFGEmodel MCFGEmodel X Y K :=
    L_tgtK ask_botK rcv_botK RR.

  Definition mono_botK {X Y} (RR : K -> rel X Y) (w : K)
    (t : MCFGmodel X) (s : MCFGmodel Y) : Prop :=
    mono_tgtK ask_botK rcv_botK oom_bot ang_bot RR w t s.

  Variable SRK : K -> state -> state -> Prop.

  Hypothesis memory_monoK : forall w A B (e : MemoryE A) (f : MemoryE B) m' m,
      ask_Memory (RP K w) (RG K w) e f -> SRK w m' m ->
      mono_botK (st_refK SRK w (fun w' => ans_Memory (RP K w') (RG K w') e f)) w
        (handle_memory (E := MCFGEmodel) (B := ModelB) memM_angel e m')
        (handle_memory (E := MCFGEmodel) (B := ModelB) memM_angel f m).

  Hypothesis intrinsic_monoK : forall w A B (e : IntrinsicE A) (f : IntrinsicE B) m' m,
      ask_Intrinsic (RP K w) e f -> SRK w m' m ->
      mono_botK (st_refK SRK w (fun w' => ans_Intrinsic (RP K w') e f)) w
        (handle_intrinsic (E := MCFGEmodel) (B := ModelB) memM_angel e m')
        (handle_intrinsic (E := MCFGEmodel) (B := ModelB) memM_angel f m).

  Hypothesis fused_ext_monoK :
    forall w A B (e : ExternalCallE unit A) (f : ExternalCallE unit B) σ' σ,
      ask_ExternalCall (RP K w) Ro_top e f -> fused_refK SRK w σ' σ ->
      mono_botK (hres SRK w (fun w' => ans_ExternalCall (RP K w') e f)) w
        (fused_ext (fun σ => σ) (fun σ _ => σ) e σ') (fused_ext (fun σ => σ) (fun σ _ => σ) f σ).

  Theorem mono_interp_mcfgK {X Y} (RR : K -> rel X Y) w
    (t : MCFGtop X) (s : MCFGtop Y) σ' σ :
    mono_topK K RR w t s -> fused_refK SRK w σ' σ ->
    mono_botK (res_refK SRK RR) w (interp_mcfg t σ') (interp_mcfg s σ).
  Proof.
    intros SIM HRs. unfold mono_botK.
    eapply (mono_fusedK (F' := MCFGEmodel) (fun σ => σ) (fun σ _ => σ)
              (fun T e => handle_memory memM_angel e) (fun T e => handle_intrinsic memM_angel e));
      try eassumption.
    - intros w0 A B e f H. exact H.
    - intros Z e O. exact O.
    - intros Z e [].
  Qed.

End HandlersK.
