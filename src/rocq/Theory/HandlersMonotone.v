(** * The handlers are monotone

    The pass of the states ([interp_state stepping_h_angel]) and the
    model with the angel ([interp_mcfg_angel]) on trees that are related
    by [mono_top]: two runs of one program from states of which the
    target's refines the source's.  It is the model with the angel,
    since [inttoptr] is monotone at the angel's reading of the choice
    only ([Theory/MemoryMonotone.v]).  After [Theory/I2F/I2FInterp.v],
    which does the same across the two models.

    An external call is asked on arguments that refine and on
    observations related by [Ro], and is answered the same on both
    sides (C26). *)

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
  Theory.ValueRefinement Theory.PointerRefinement
  Theory.DenotationRelations Theory.IntrinsicsMonotone
  Theory.MemRel.MemRel Theory.MemRel.MemRelModel
  Theory.MemoryMonotone Theory.MemIntrinsicsMonotone.

Import ListNotations.

Existing Instance MemoryModelStateV.
Existing Instance MemoryModelPrimitivesV.

(* simplify the binds at the head of the two trees of a refinement *)
Ltac norm_tree :=
  repeat first [ etransitivity; [apply Equ.bind_bind |]
               | etransitivity; [apply Equ.bind_ret_l |]
               | etransitivity; [apply Equ.bind_vis |]
               | progress (cbn beta iota) ].

Ltac norm_l :=
  match goal with
  | |- wsim _ _ _ _ _ (Active ?T) _ =>
      let EQ := fresh "EQ" in
      eassert (EQ : T ≅ _) by (norm_tree; reflexivity);
      eapply wsim_Seq_l; [apply equ_Seq_active; symmetry; exact EQ |]; clear EQ
  end.

Ltac norm_r :=
  match goal with
  | |- wsim _ _ _ _ _ _ (Active ?T) =>
      let EQ := fresh "EQ" in
      eassert (EQ : T ≅ _) by (norm_tree; reflexivity);
      eapply wsim_Seq_r; [apply equ_Seq_active; symmetry; exact EQ |]; clear EQ
  end.

(* both sides fail *)
Ltac raise_both :=
  apply wsim_event; cbn; auto; try exact I; intros [].

Section Handlers.
  Context {Pa : Params} {Ob : ExtObs}.

  Abbreviation RP := (@ptr_refine Pa).

  (** ** The events after interpretation *)

  (* C26: what an external call observes of the state is related by [Ro] *)
  Variable Ro : obs -> obs -> Prop.

  Definition ask_bot : forall [A B], MCFGEbot obs A -> MCFGEbot obs B -> Prop :=
    sum_ask (ask_ExternalCall RP Ro)
      (sum_ask (@ask_any OOME)
         (sum_ask (ask_Exc RP)
            (sum_ask (@ask_any UBE) (@ask_any FailureE)))).

  Definition ans_bot : forall [A B], MCFGEbot obs A -> MCFGEbot obs B -> A -> B -> Prop :=
    sum_rcv (ans_ExternalCall (O := obs))
      (sum_rcv (@ans_none OOME OOME)
         (sum_rcv (@ans_none _ _)
            (sum_rcv (@ans_none UBE UBE) (@ans_none FailureE FailureE)))).

  Definition L_bot {X Y} (RR : rel X Y) : lrel (MCFGEbot obs) (MCFGEbot obs) X Y :=
    {| RR := RR; Rask := ask_bot; Rrcv := ans_bot |}.

  Definition mono_bot {X Y} (RR : rel X Y) (t : MCFGbot X) (s : MCFGbot Y) : Prop :=
    wsim (L_bot RR) oom_bot ub_bot (@no_ang _) (@no_ang _) (Active t) (Active s).

  (* the event of the angel is no question: it is angelic on both sides *)
  Definition ask_angel : forall [A B], MCFGEangel A -> MCFGEangel B -> Prop :=
    sum_ask (fun _ _ (_ : ProvE _) (_ : ProvE _) => False) ask_bot.

  Definition ans_angel : forall [A B], MCFGEangel A -> MCFGEangel B -> A -> B -> Prop :=
    sum_rcv (fun A B (_ : ProvE A) (_ : ProvE B) (_ : A) (_ : B) => False) ans_bot.

  Definition L_angel {X Y} (RR : rel X Y) : lrel MCFGEangel MCFGEangel X Y :=
    {| RR := RR; Rask := ask_angel; Rrcv := ans_angel |}.

  Definition oom_angel : forall Z, MCFGEangel Z -> Prop :=
    fun Z e => match e with inl1 _ => False | inr1 e => oom_bot e end.

  Definition ub_angel : forall Z, MCFGEangel Z -> Prop :=
    fun Z e => match e with inl1 _ => False | inr1 e => ub_bot e end.

  Definition ang_prov : forall Z, MCFGEangel Z -> Prop :=
    fun Z e => match e with inl1 _ => True | inr1 _ => False end.

  Definition mono_angel {X Y} (RR : rel X Y) (t : MCFGangel X) (s : MCFGangel Y) : Prop :=
    wsim (L_angel RR) oom_angel ub_angel ang_prov ang_prov (Active t) (Active s).

  (** ** The states of the interpreter *)

  (* a local: at the type of its definition, if it has one *)
  Definition tv_ref (a b : option dtyp * dvalue) : Prop :=
    fst a = fst b /\ ref_opt RP (fst a) (snd a) (snd b).

  Definition env_ref : local_env -> local_env -> Prop := RM_Refine tv_ref.

  Definition genv_ref : global_env -> global_env -> Prop := RM_Refine (gref RP).

  Record frame_ref (f' f : stack_frame) : Prop :=
    { fr_vars : env_ref f'.(stack_vars) f.(stack_vars);
      fr_exc : optv RP f'.(stack_exc) f.(stack_exc);
      fr_loc : f'.(stack_loc) = f.(stack_loc) }.

  Record fused_ref (s' s : FusedS) : Prop :=
    { fs_mem : SR (fst s') (fst s);
      fs_frame : frame_ref (fst (fst (snd s'))) (fst (fst (snd s)));
      fs_stack : Forall2 frame_ref (snd (fst (snd s'))) (snd (fst (snd s)));
      fs_genv : genv_ref (snd (snd s')) (snd (snd s)) }.

  Definition res_ref {X Y} (RR : rel X Y) : rel (Res X) (Res Y) :=
    fun a b => fused_ref (fst a) (fst b) /\ RR (snd a) (snd b).

  (* what the observation is to satisfy: related states are observed as
     related, and putting one observation back keeps them related *)
  Class ObsOK : Prop := {
      obs_get_ref : forall σ' σ, fused_ref σ' σ -> Ro (obs_get σ') (obs_get σ);
      obs_put_ref : forall o σ' σ, fused_ref σ' σ -> fused_ref (obs_put o σ') (obs_put o σ)
    }.


  (** ** Rules *)

  Lemma mono_bot_ret {X Y} (RR : rel X Y) x y : RR x y -> mono_bot RR (Ret x) (Ret y).
  Proof. intros HR. apply wsim_ret. exact HR. Qed.

  Lemma mono_bot_bind {X Y X' Y'} (SS : rel X Y) (RR : rel X' Y')
    (t : MCFGbot X) (s : MCFGbot Y) (k : X -> MCFGbot X') (k' : Y -> MCFGbot Y') :
    mono_bot SS t s -> (forall x y, SS x y -> mono_bot RR (k x) (k' y)) ->
    mono_bot RR (CTree.bind t k) (CTree.bind s k').
  Proof. intros HT HK. eapply wsim_bind with (SS := SS); [exact HK | exact HT]. Qed.

  Lemma mono_angel_ret {X Y} (RR : rel X Y) x y : RR x y -> mono_angel RR (Ret x) (Ret y).
  Proof. intros HR. apply wsim_ret. exact HR. Qed.

  Lemma mono_angel_bind {X Y X' Y'} (SS : rel X Y) (RR : rel X' Y')
    (t : MCFGangel X) (s : MCFGangel Y) (k : X -> MCFGangel X') (k' : Y -> MCFGangel Y') :
    mono_angel SS t s -> (forall x y, SS x y -> mono_angel RR (k x) (k' y)) ->
    mono_angel RR (CTree.bind t k) (CTree.bind s k').
  Proof. intros HT HK. eapply wsim_bind with (SS := SS); [exact HK | exact HT]. Qed.

  (* a tree without the angel's event, among those with it *)
  Lemma mono_bot_angel {X Y} (RR : rel X Y) (t : MCFGbot X) (s : MCFGbot Y) :
    mono_bot RR t s -> mono_angel RR (translate inr1 t) (translate inr1 s).
  Proof.
    intros H. unfold mono_angel.
    eapply wsim_translate with (L1 := L_bot RR); [| | | | | | | exact H]; cbn; auto;
      try tauto; try reflexivity.
  Qed.

  Context {OK : ObsOK}.

  Lemma ref_vref t v' v : ref_to RP t v' v -> vref RP v' v.
  Proof. apply ref_to_vref. apply ptr_refine_refl. Qed.

  (** ** Globals *)

  Lemma fused_global_mono A B (e : GlobalE A) (f : GlobalE B) σ' σ :
    ask_Global RP e f -> fused_ref σ' σ ->
    mono_bot (res_ref (ans_Global RP e f)) (fused_global e σ') (fused_global f σ).
  Proof.
    intros H HS. destruct σ' as [m' [ls' g']], σ as [m [ls g]].
    destruct HS as [Hmem Hframe Hstack Hgenv]; cbn in Hmem, Hframe, Hstack, Hgenv.
    destruct e as [x dv | x]; destruct f as [x' dv' | x']; cbn in H; try contradiction.
    - destruct H as [-> Hdv].
      unfold fused_global, on_genv, handle_global_debug, handle_global,
        update_globals_ref, mono_bot. cbn.
      norm_l. norm_r. apply wsim_ret.
      split; [constructor; cbn; auto; apply RM_Refine_add; auto | exact I].
    - subst.
      unfold fused_global, on_genv, handle_global_debug, handle_global,
        update_globals_ref, mono_bot. cbn.
      pose proof (RM_Refine_lookup _ _ _ Hgenv x') as Hlk.
      unfold rid_lookup in Hlk. inversion Hlk as [| v' v Hv E1 E2]; norm_l; norm_r.
      + raise_both.
      + apply wsim_ret. split; [constructor; cbn; auto | exact Hv].
  Qed.

  (** ** Locals and the stack *)

  Lemma fused_local_mono A B (e : LocalE A) (f : LocalE B) σ' σ :
    ask_Local RP e f -> fused_ref σ' σ ->
    mono_bot (res_ref (ans_Local RP e f)) (fused_local e σ') (fused_local f σ).
  Proof.
    intros H HS. destruct σ' as [m' [[fr' stk'] g']], σ as [m [[fr stk] g]].
    destruct HS as [Hmem Hframe Hstack Hgenv]; cbn in Hmem, Hframe, Hstack, Hgenv.
    destruct Hframe as [Hvars Hexc Hloc].
    destruct e as [x t dv | x t]; destruct f as [x' t' dv' | x' t']; cbn in H; try contradiction.
    - destruct H as (-> & -> & Hdv).
      unfold fused_local, on_ls, handle_local_stack, handle_local_debug, handle_local,
        update_locals_ref, mono_bot. cbn.
      norm_l. norm_r. apply wsim_ret.
      split; [| exact I].
      constructor; cbn; auto. constructor; cbn; auto. apply RM_Refine_add; auto.
      split; auto.
    - destruct H as [-> ->].
      unfold fused_local, on_ls, handle_local_stack, handle_local_debug, handle_local,
        update_locals_ref, mono_bot. cbn.
      pose proof (RM_Refine_lookup _ _ _ Hvars x') as Hlk.
      unfold rid_lookup in Hlk.
      inversion Hlk as [| [t0 v'] [t0' v] [Et Hv] E1 E2]; norm_l; norm_r.
      + raise_both.
      + cbn in Et, Hv. subst t0.
        destruct t' as [t |]; [destruct t0' as [t0' |]; [destruct (dtyp_eqb t t0') eqn:Q |] |];
          norm_l; norm_r;
          first [ raise_both
                | apply wsim_ret; split;
                  [constructor; cbn; auto; constructor; cbn; auto |] ].
        * apply dtyp_eqb_eq in Q. subst. exact Hv.
        * destruct t0'; [exact (ref_vref Hv) | exact Hv].
  Qed.

  Lemma env_ref_args (args' args : list (raw_id * (dtyp * dvalue))) :
    Forall2 (fun a b => fst a = fst b /\ fst (snd a) = fst (snd b)
                        /\ ref_to RP (fst (snd a)) (snd (snd a)) (snd (snd b))) args' args ->
    env_ref
      (List.fold_right (fun '(x, (t, dv)) => Maps.add x (Some t, dv)) Maps.empty args')
      (List.fold_right (fun '(x, (t, dv)) => Maps.add x (Some t, dv)) Maps.empty args).
  Proof.
    induction 1 as [| [x [t v]] [y [t' w]] l l' (E & Et & Hv) _ IH]; cbn in *.
    - apply RM_Refine_empty.
    - subst. apply RM_Refine_add; auto. split; auto.
  Qed.

  Lemma fused_stack_mono A B (e : StackE A) (f : StackE B) σ' σ :
    ask_Stack RP e f -> fused_ref σ' σ ->
    mono_bot (res_ref (ans_Stack RP e f)) (fused_stack e σ') (fused_stack f σ).
  Proof.
    intros H HS. destruct σ' as [m' [[fr' stk'] g']], σ as [m [[fr stk] g]].
    destruct HS as [Hmem Hframe Hstack Hgenv]; cbn in Hmem, Hframe, Hstack, Hgenv.
    destruct e as [args | | x |]; destruct f as [args' | | x' |]; cbn in H; try contradiction.
    - unfold fused_stack, on_ls, handle_stack, mono_bot. cbn.
      norm_l. norm_r. apply wsim_ret.
      split; [| exact I].
      constructor; cbn; auto.
      constructor; cbn; auto. apply env_ref_args. exact H.
    - unfold fused_stack, on_ls, handle_stack, mono_bot. cbn.
      destruct Hstack as [| fr1 fr2 stk1 stk2 Hfr Hstk]; norm_l; norm_r.
      + raise_both.
      + apply wsim_ret. split; [| exact I]. constructor; cbn; auto.
    - destruct Hframe as [Hvars Hexc Hloc].
      unfold fused_stack, on_ls, handle_stack, mono_bot. cbn.
      norm_l. norm_r. apply wsim_ret.
      split; [| exact I].
      constructor; cbn; auto. constructor; cbn; auto.
    - destruct Hframe as [Hvars Hexc Hloc].
      unfold fused_stack, on_ls, handle_stack, mono_bot. cbn.
      norm_l. norm_r. apply wsim_ret.
      split; [| exact Hexc].
      constructor; cbn; auto. constructor; cbn; auto.
  Qed.

  (** ** The events that the model does not interpret *)

  Lemma fused_trigger_mono A B (e : MCFGEbot obs A) (f : MCFGEbot obs B) σ' σ :
    ask_bot e f -> fused_ref σ' σ ->
    (forall x, exists y, ans_bot e f x y) ->
    mono_bot (res_ref (ans_bot e f))
      (r <- CTree.trigger e;; Ret (σ', r)) (r <- CTree.trigger f;; Ret (σ, r)).
  Proof.
    intros H HS TOT.
    eapply mono_bot_bind with (SS := ans_bot e f).
    - unfold CTree.trigger, mono_bot. apply wsim_event; auto.
      intros x y Hxy. apply wsim_ret. exact Hxy.
    - intros x y Hxy. apply mono_bot_ret. split; auto.
  Qed.

  (** ** The external calls

      The two sides are answered with the same observation and the same
      value (C26). *)

  Lemma fused_ext_mono A B (e : ExternalCallE unit A) (f : ExternalCallE unit B) σ' σ :
    ask_ExternalCall RP Ro_top e f -> fused_ref σ' σ ->
    mono_bot (res_ref (ans_ExternalCall e f)) (fused_ext e σ') (fused_ext f σ).
  Proof.
    intros H HS. destruct e, f; cbn in H; try contradiction.
    - destruct H as (_ & <- & HF & HA). unfold fused_ext.
      eapply mono_bot_bind with (SS := Logic.eq).
      + unfold CTree.trigger, mono_bot. apply wsim_event.
        * cbn. split; [apply obs_get_ref; exact HS | auto].
        * intros [].
        * intros [].
        * intros x. exists x. reflexivity.
        * intros x y Hxy. apply wsim_ret. exact Hxy.
      + intros [o1 v1] ? <-. apply mono_bot_ret.
        split; cbn; [apply obs_put_ref; assumption | reflexivity].
    - subst. unfold fused_ext.
      eapply mono_bot_bind with (SS := fun _ _ : unit => True).
      + unfold CTree.trigger, mono_bot. apply wsim_event; cbn; auto.
        * intros _. exists tt. exact I.
        * intros x y Hxy. apply wsim_ret. exact Hxy.
      + intros x y Hxy. apply mono_bot_ret. split; cbn; auto.
    - subst. unfold fused_ext.
      eapply mono_bot_bind with (SS := fun _ _ : unit => True).
      + unfold CTree.trigger, mono_bot. apply wsim_event; cbn; auto.
        * intros _. exists tt. exact I.
        * intros x y Hxy. apply wsim_ret. exact Hxy.
      + intros x y Hxy. apply mono_bot_ret. split; cbn; auto.
  Qed.

  (** ** Memory and the intrinsics that use it

      Related computations of the memory monad give related trees of the
      model with the angel ([mem_rel_angel]). *)

  Definition st_ref {X Y} (RR : rel X Y) : rel (state * X) (state * Y) :=
    fun a b => SR (fst a) (fst b) /\ RR (snd a) (snd b).

  Lemma memM_angel_mono {X Y} (RR : rel X Y) (m' : memM X) (m : memM Y) σ' σ :
    mem_rel (A1 := ptr) (A2 := ptr) angel_sem angel_sem
      (fun σ' x' σ x => SR σ' σ /\ RR x' x) m' σ' m σ ->
    mono_angel (st_ref RR)
      (memM_angel (E := ProvE +' MCFGEbot obs) (B := ModelB) m' σ')
      (memM_angel (E := ProvE +' MCFGEbot obs) (B := ModelB) m σ).
  Proof.
    intros H. unfold mono_angel.
    eapply mem_rel_angel with (Φ := fun σ' x' σ x => SR σ' σ /\ RR x' x);
      [| | | | | | | exact H]; cbn; auto; try (intros; exact I); try (intros ? []).
  Qed.

  Lemma on_mem_angel_mono {X Y} (RR : rel X Y)
    (t : state -> MCFGangel (state * X)) (s : state -> MCFGangel (state * Y)) σ' σ :
    fused_ref σ' σ ->
    mono_angel (st_ref RR) (t (fst σ')) (s (fst σ)) ->
    mono_angel (res_ref RR) (on_mem_angel t σ') (on_mem_angel s σ).
  Proof.
    intros HS HT. destruct σ' as [m' [ls' g']], σ as [m [ls g]].
    destruct HS as [Hmem Hframe Hstack Hgenv]; cbn in Hmem, Hframe, Hstack, Hgenv.
    unfold on_mem_angel. cbn in *.
    eapply mono_angel_bind; [exact HT |].
    intros [m1' x] [m1 y] [Hm Hxy]; cbn in Hm, Hxy.
    apply mono_angel_ret. split; [constructor; cbn; auto | exact Hxy].
  Qed.

  Lemma memory_angel_mono A B (e : MemoryE A) (f : MemoryE B) σ' σ :
    ask_Memory RP e f -> fused_ref σ' σ ->
    mono_angel (res_ref (ans_Memory RP e f))
      (on_mem_angel (handle_memory (E := ProvE +' MCFGEbot obs) (B := ModelB) memM_angel e) σ')
      (on_mem_angel (handle_memory (E := ProvE +' MCFGEbot obs) (B := ModelB) memM_angel f) σ).
  Proof.
    intros H HS. apply on_mem_angel_mono; [exact HS |]. unfold handle_memory.
    apply memM_angel_mono. pose proof (fs_mem HS) as Hm.
    destruct e, f; cbn in H; try contradiction;
      repeat match goal with H : _ /\ _ |- _ => destruct H end; subst;
      try match goal with H : ref_to _ _ _ _ |- _ => destruct H as [H | H]; [| subst] end;
      (eapply mem_rel_mono;
       [| eapply handle_memoryM_mono; [solve [econstructor; eauto] | exact Hm]]);
      cbn; intros ? ? ? ? [? R]; (split; [assumption |]);
      first [exact I | exact R | left; exact R | right; exact R].
  Qed.

  Lemma intrinsic_angel_mono A B (e : IntrinsicE A) (f : IntrinsicE B) σ' σ :
    ask_Intrinsic RP e f -> fused_ref σ' σ ->
    mono_angel (res_ref (ans_Intrinsic RP e f))
      (on_mem_angel (handle_intrinsic (E := ProvE +' MCFGEbot obs) (B := ModelB) memM_angel e) σ')
      (on_mem_angel (handle_intrinsic (E := ProvE +' MCFGEbot obs) (B := ModelB) memM_angel f) σ).
  Proof.
    intros H HS. apply on_mem_angel_mono; [exact HS |]. unfold handle_intrinsic.
    apply memM_angel_mono.
    destruct e as [t n a va], f as [t0 n0 a0 va0]. cbn in H. destruct H as (-> & -> & HA & HV).
    apply handle_intrinsicM_mono; [exact HA | exact (fs_mem HS)].
  Qed.

  (** ** The handlers of the states preserve the refinement *)

  Theorem state_handlers_mono A B (e : MCFGEtop A) (f : MCFGEtop B) σ' σ :
    ask_top RP e f -> fused_ref σ' σ ->
    mono_angel (res_ref (ans_top RP e f))
      (interp_vellvm_h_angel e σ') (interp_vellvm_h_angel f σ).
  Proof.
    intros H HS.
    destruct e as [e | [e | [e | [[e | e] | [e | [e | [e | [e | e]]]]]]]];
      destruct f as [f | [f | [f | [[f | f] | [f | [f | [f | [f | f]]]]]]]];
      cbn in H; try contradiction.
    - apply mono_bot_angel. exact (fused_ext_mono e f H HS).
    - exact (intrinsic_angel_mono e f H HS).
    - apply mono_bot_angel. exact (fused_global_mono e f H HS).
    - apply mono_bot_angel. exact (fused_local_mono e f H HS).
    - apply mono_bot_angel. exact (fused_stack_mono e f H HS).
    - exact (memory_angel_mono e f H HS).
    - apply mono_bot_angel.
      refine (fused_trigger_mono (inr1 (inl1 e)) (inr1 (inl1 f)) H HS _). destruct e. intros [].
    - apply mono_bot_angel.
      refine (fused_trigger_mono (inr1 (inr1 (inl1 e))) (inr1 (inr1 (inl1 f))) H HS _).
      destruct e. intros [].
    - apply mono_bot_angel.
      refine (fused_trigger_mono (inr1 (inr1 (inr1 (inl1 e)))) (inr1 (inr1 (inr1 (inl1 f)))) H HS _).
      destruct e. intros [].
    - apply mono_bot_angel.
      refine (fused_trigger_mono (inr1 (inr1 (inr1 (inr1 e)))) (inr1 (inr1 (inr1 (inr1 f)))) H HS _).
      destruct e. intros [].
  Qed.

  (** ** The pass of the states *)

  (* an event that the model does not interpret, among those with the
     angel's *)
  Lemma translate_trigger {Z X} (e : MCFGEbot obs Z) (k : Z -> MCFGbot X) :
    translate (@inr1 ProvE _) (CTree.bind (CTree.trigger e) k)
      ≅ Vis (inr1 e : MCFGEangel Z) (fun x => translate (@inr1 ProvE _) (CTree.bind (Ret x) k)).
  Proof. unfold CTree.trigger. rewrite bind_vis, translate_vis. reflexivity. Qed.

  Theorem interp_state_angel_mono {X Y} (RR : rel X Y)
    (t : MCFGtop X) (s : MCFGtop Y) σ' σ :
    mono_top RP RR t s -> fused_ref σ' σ ->
    mono_angel (res_ref RR)
      (interp_state stepping_h_angel t σ') (interp_state stepping_h_angel s σ).
  Proof.
    unfold mono_top, mono_angel, stepping_h_angel. intros SIM HRs.
    eapply wsim_interp_state
      with (L1 := L_top RP RR) (oom1 := @oom_top Pa) (ub1 := @ub_top Pa) (Rs := fused_ref);
      [| | | | exact SIM | exact HRs].
    - intros x y σ1 σ2 HR HS. split; auto.
    - intros Z Z' e f σ1 σ2 HA HS. now apply state_handlers_mono.
    - intros Z e σ1 O.
      destruct e as [e | [e | [e | [[e | e] | [e | [e | [e | [e | e]]]]]]]]; try contradiction.
      cbn. unfold fused_trigger.
      eapply ooms_Seq; [apply equ_Seq_active; symmetry; apply translate_trigger |].
      apply ooms_vis; [exact I | auto].
    - intros Z e σ1 U.
      destruct e as [e | [e | [e | [[e | e] | [e | [e | [e | [e | e]]]]]]]]; try contradiction.
      all: cbn; unfold fused_trigger.
      all: eapply reaches_ub_Seq; [apply equ_Seq_active; symmetry; apply translate_trigger |].
      all: apply reaches_ub_vis; exact I.
  Qed.

  (** ** The model with the angel *)

  Theorem interp_mcfg_angel_mono {X Y} (RR : rel X Y)
    (t : MCFGtop X) (s : MCFGtop Y) σ' σ :
    mono_top RP RR t s -> fused_ref σ' σ ->
    mono_angel (res_ref RR) (interp_mcfg_angel t σ') (interp_mcfg_angel s σ).
  Proof.
    intros SIM HRs. unfold interp_mcfg_angel.
    apply interp_state_angel_mono; [| exact HRs].
    apply interp_intrinsics_mono; [apply ptr_refine_refl | exact SIM].
  Qed.

End Handlers.

(* an external call that sees nothing of the state *)
Lemma no_obs_ok {Pa : Params} : @ObsOK Pa no_obs (fun _ _ => True).
Proof. split; auto. Qed.
