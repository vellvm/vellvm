(** * Infinite to finite: the handlers

    - Related computations of the memory monad give related trees:
      [F2I_memM_model], in MemRel/MemRelI2F.v.
    - The relation on the states of the interpreter, and each family of
      events: globals, locals, the stack, the memory and its
      intrinsics.  Together: [F2I_state_handlers]. *)

From Stdlib Require Import Program.Equality List String ZArith.

From ExtLib Require Import Structures.Maps.

From CTree Require Import
  CTree
  Eq
  Eq.WSim
  Interp.Fold
  Interp.Recursion
  Interp.WSimInterp
  Interp.WSimRec.

From ITree Require Import
  Basics.Basics
  Basics.HeterogeneousRelations.

From Vellvm Require Import
  Utils
  Syntax
  Params
  Integers
  EOU
  Implementations.DataLayout
  Implementations.Provenance
  Implementations.Pointer
  Implementations.IPtrInfinite
  Implementations.IPtrFinite
  Implementations.Memory
  Implementations.ParamsV
  Interfaces.Memory
  Semantics.DynamicValues
  Semantics.LLVMEvents
  Semantics.Handlers
  Semantics.Denotation
  Semantics.InterpretationStack
  Theory.Refinement.InterpRefinement
  Theory.I2F.I2FRelations
  Theory.I2F.I2FBasics
  Theory.I2F.I2FValues
  Theory.I2F.I2FMemS
  Theory.I2F.I2FMemory
  Theory.MemRel.MemRelI2F
  Theory.WSimK.WSimK.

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
  unfold wsim_unit;
  match goal with
  | |- wsimK _ _ _ _ _ _ _ (Active ?T) _ =>
      let EQ := fresh "EQ" in
      eassert (EQ : T ≅ _) by (norm_tree; reflexivity);
      eapply wsimK_Seq_l; unit_ord; [apply equ_Seq_active; symmetry; exact EQ |]; clear EQ
  end.

Ltac norm_r :=
  unfold wsim_unit;
  match goal with
  | |- wsimK _ _ _ _ _ _ _ _ (Active ?T) =>
      let EQ := fresh "EQ" in
      eassert (EQ : T ≅ _) by (norm_tree; reflexivity);
      eapply wsimK_Seq_r; unit_ord; [apply equ_Seq_active; symmetry; exact EQ |]; clear EQ
  end.

(* both sides fail *)
Ltac raise_both :=
  apply wsimK_event; unit_ord; cbn; auto; try exact I; intros [].

Section I2F.
  Variable dl : data_layout.
  Context {OR : ObsRel dl}.

  Abbreviation PI := (PInf dl).
  Abbreviation PF := (PFin dl).
  Abbreviation ObF := (@obsF dl OR).
  Abbreviation ObI := (@obsI dl OR).

  (** ** Rules, at the signature of the model *)

  Lemma F2I_bot_ret {X Y} (RR : rel X Y) x y :
    RR x y -> F2I_bot (dl := dl) RR (Ret x) (Ret y).
  Proof. intros HR. apply wsimK_ret; unit_ord. exact HR. Qed.

  Lemma F2I_bot_bind {X Y X' Y'} (SS : rel X Y) (RR : rel X' Y')
    (t : @MCFGmodel PF ObF X) (s : @MCFGmodel PI ObI Y)
    (k : X -> @MCFGmodel PF ObF X') (k' : Y -> @MCFGmodel PI ObI Y') :
    F2I_bot (dl := dl) SS t s ->
    (forall x y, SS x y -> F2I_bot (dl := dl) RR (k x) (k' y)) ->
    F2I_bot (dl := dl) RR (CTree.bind t k) (CTree.bind s k').
  Proof.
    intros HT HK. unfold F2I_bot.
    unit_bind SS; [intros [] x y HS; now apply HK | exact HT].
  Qed.

  Lemma F2I_bot_raise {X Y} (RR : rel X Y) s s' :
    F2I_bot (dl := dl) RR
      (raise (E := @MCFGEmodel PF ObF) (B := @ModelB PF) FK_unclassified s)
      (raise (E := @MCFGEmodel PI ObI) (B := @ModelB PI) FK_unclassified s').
  Proof.
    unfold raise, trigger_cast'. apply wsimK_event; unit_ord; auto; try exact I; intros [].
  Qed.

  (** ** The states of the interpreter *)

  (* the locals: each with the type of its definition, if it has one *)
  Definition I2F_tv : option dtyp * @dvalue PF -> option dtyp * @dvalue PI -> Prop :=
    fun a b => fst a = fst b /\ @I2F_dvalue dl (snd a) (snd b).

  Definition I2F_env : @local_env PF -> @local_env PI -> Prop :=
    RM_Refine I2F_tv.

  Definition I2F_genv : @global_env PF -> @global_env PI -> Prop :=
    RM_Refine (@I2F_dvalue dl).

  Record I2F_stack_frame (f2 : @stack_frame PF) (f1 : @stack_frame PI) : Prop :=
    { i2f_sf_vars : I2F_env f2.(stack_vars) f1.(stack_vars);
      i2f_sf_exc  : opt_rel (@F2I_dvalue dl) f2.(stack_exc) f1.(stack_exc);
      i2f_sf_loc  : f1.(stack_loc) = f2.(stack_loc) }.

  Record I2F_FusedS (s2 : @FusedS PF) (s1 : @FusedS PI) : Prop :=
    { i2f_fs_mem : @I2F_State dl (fst s2) (fst s1);
      i2f_fs_frame : I2F_stack_frame (fst (fst (snd s2))) (fst (fst (snd s1)));
      i2f_fs_stack : Forall2 I2F_stack_frame (snd (fst (snd s2))) (snd (fst (snd s1)));
      i2f_fs_genv : I2F_genv (snd (snd s2)) (snd (snd s1)) }.

  (* the name the statements below use *)
  Definition F2I_FusedS : @FusedS PF -> @FusedS PI -> Prop := I2F_FusedS.

  Abbreviation RES RR := (@res_rel2 dl F2I_FusedS _ _ RR).

  (** What the observations of the two models are to satisfy: related
      states are observed as related, putting related observations back
      keeps the states related, and an observation of the finite model
      has a related one in the infinite model (an external call that
      answers in the first can answer in the second). *)
  Class ObsRelOK : Prop := {
      obs_rel_get : forall σ σ',
        F2I_FusedS σ σ' ->
        obs_rel (obs_get (ExtObs := ObF) σ) (obs_get (ExtObs := ObI) σ');
      obs_rel_put : forall o o' σ σ',
        obs_rel o o' -> F2I_FusedS σ σ' ->
        F2I_FusedS (obs_put (ExtObs := ObF) o σ) (obs_put (ExtObs := ObI) o' σ');
      obs_rel_total : forall o : @obs PF ObF, exists o' : @obs PI ObI, obs_rel o o'
    }.
  Context {ORK : ObsRelOK}.

  (** ** Globals *)
  Lemma F2I_fused_global A B (e : @GlobalE PF A) (f : @GlobalE PI B) σ σ' :
    @ask_Global dl _ _ e f -> F2I_FusedS σ σ' ->
    F2I_bot (dl := dl) (RES (@ans_Global dl _ _ e f))
      (fused_global (Ob := ObF) (F := @MCFGEmodel PF ObF) e σ)
      (fused_global (Ob := ObI) (F := @MCFGEmodel PI ObI) f σ').
  Proof.
    intros H HS. destruct σ as [m [ls g]], σ' as [m' [ls' g']].
    destruct HS as [Hmem Hframe Hstack Hgenv]; cbn in Hmem, Hframe, Hstack, Hgenv.
    destruct e as [x dv | x]; destruct f as [x' dv' | x']; cbn in H; try contradiction.
    - destruct H as [-> Hdv].
      unfold fused_global, on_genv, handle_global_debug, handle_global,
        update_globals_ref, F2I_bot. cbn.
      norm_l. norm_r. apply wsimK_ret; unit_ord.
      split; [constructor; cbn; auto; apply RM_Refine_add; auto | exact I].
    - subst.
      unfold fused_global, on_genv, handle_global_debug, handle_global,
        update_globals_ref, F2I_bot. cbn.
      pose proof (RM_Refine_lookup _ _ _ Hgenv x') as Hlk.
      unfold rid_lookup in Hlk. inversion Hlk as [| v' v Hv E1 E2]; norm_l; norm_r.
      + raise_both.
      + apply wsimK_ret; unit_ord. split; [constructor; cbn; auto | exact Hv].
  Qed.

  (** ** Locals and the stack *)

  Lemma F2I_fused_local A B (e : @LocalE PF A) (f : @LocalE PI B) σ σ' :
    @ask_Local dl _ _ e f -> F2I_FusedS σ σ' ->
    F2I_bot (dl := dl) (RES (@ans_Local dl _ _ e f))
      (fused_local (Ob := ObF) (F := @MCFGEmodel PF ObF) e σ)
      (fused_local (Ob := ObI) (F := @MCFGEmodel PI ObI) f σ').
  Proof.
    intros H HS. destruct σ as [m [[fr stk] g]], σ' as [m' [[fr' stk'] g']].
    destruct HS as [Hmem Hframe Hstack Hgenv]; cbn in Hmem, Hframe, Hstack, Hgenv.
    destruct Hframe as [Hvars Hexc Hloc].
    destruct e as [x t dv | x t]; destruct f as [x' t' dv' | x' t']; cbn in H; try contradiction.
    - destruct H as (-> & -> & Hdv).
      unfold fused_local, on_ls, handle_local_stack, handle_local_debug, handle_local,
        update_locals_ref, F2I_bot. cbn.
      norm_l. norm_r. apply wsimK_ret; unit_ord.
      split; [| exact I].
      constructor; cbn; auto. constructor; cbn; auto. apply RM_Refine_add; auto.
      split; auto.
    - destruct H as [-> ->].
      unfold fused_local, on_ls, handle_local_stack, handle_local_debug, handle_local,
        update_locals_ref, F2I_bot. cbn.
      pose proof (RM_Refine_lookup _ _ _ Hvars x') as Hlk.
      unfold rid_lookup in Hlk.
      inversion Hlk as [| [t0 v'] [t0' v] [Et Hv] E1 E2]; norm_l; norm_r.
      + raise_both.
      + cbn in Et, Hv. subst t0.
        destruct t' as [t |]; [destruct t0' as [t0' |]; [destruct (dtyp_eqb t t0') |] |];
          norm_l; norm_r;
          first [ raise_both
                | apply wsimK_ret; unit_ord; split; [| exact Hv];
                  constructor; cbn; auto; constructor; cbn; auto ].
  Qed.

  Lemma I2F_env_args (args1 : list (raw_id * (dtyp * @dvalue PF)))
    (args2 : list (raw_id * (dtyp * @dvalue PI))) :
    Forall2 (fun a b => fst a = fst b /\ fst (snd a) = fst (snd b)
                        /\ @F2I_dvalue dl (snd (snd a)) (snd (snd b))) args1 args2 ->
    I2F_env
      (List.fold_right (fun '(x, (t, dv)) => Maps.add x (Some t, dv)) Maps.empty args1)
      (List.fold_right (fun '(x, (t, dv)) => Maps.add x (Some t, dv)) Maps.empty args2).
  Proof.
    induction 1 as [| [x [t v]] [y [t' w]] l l' (E & Et & Hv) _ IH]; cbn in *.
    - apply RM_Refine_empty.
    - subst. apply RM_Refine_add; auto. split; auto.
  Qed.

  Lemma F2I_fused_stack A B (e : @StackE PF A) (f : @StackE PI B) σ σ' :
    @ask_Stack dl _ _ e f -> F2I_FusedS σ σ' ->
    F2I_bot (dl := dl) (RES (@ans_Stack dl _ _ e f))
      (fused_stack (Ob := ObF) (F := @MCFGEmodel PF ObF) e σ)
      (fused_stack (Ob := ObI) (F := @MCFGEmodel PI ObI) f σ').
  Proof.
    intros H HS. destruct σ as [m [[fr stk] g]], σ' as [m' [[fr' stk'] g']].
    destruct HS as [Hmem Hframe Hstack Hgenv]; cbn in Hmem, Hframe, Hstack, Hgenv.
    destruct e as [args | | x |]; destruct f as [args' | | x' |]; cbn in H; try contradiction.
    - unfold fused_stack, on_ls, handle_stack, F2I_bot. cbn.
      norm_l. norm_r. apply wsimK_ret; unit_ord.
      split; [| exact I].
      constructor; cbn; auto.
      constructor; cbn; auto. apply I2F_env_args. exact H.
    - unfold fused_stack, on_ls, handle_stack, F2I_bot. cbn.
      destruct Hstack as [| fr1 fr2 stk1 stk2 Hfr Hstk]; norm_l; norm_r.
      + raise_both.
      + apply wsimK_ret; unit_ord. split; [| exact I]. constructor; cbn; auto.
    - destruct Hframe as [Hvars Hexc Hloc].
      unfold fused_stack, on_ls, handle_stack, F2I_bot. cbn.
      norm_l. norm_r. apply wsimK_ret; unit_ord.
      split; [| exact I].
      constructor; cbn; auto. constructor; cbn; auto.
    - destruct Hframe as [Hvars Hexc Hloc].
      unfold fused_stack, on_ls, handle_stack, F2I_bot. cbn.
      norm_l. norm_r. apply wsimK_ret; unit_ord.
      split; [| exact Hexc].
      constructor; cbn; auto. constructor; cbn; auto.
  Qed.

  (** ** Memory and the intrinsics that use it *)

  Lemma F2I_on_mem {X Y} (RR : rel X Y)
    (t : @State PF -> @MCFGmodel PF ObF (@State PF * X))
    (s : @State PI -> @MCFGmodel PI ObI (@State PI * Y)) σ σ' :
    F2I_FusedS σ σ' ->
    F2I_bot (dl := dl) (st_rel RR) (t (fst σ)) (s (fst σ')) ->
    F2I_bot (dl := dl) (RES RR) (on_mem t σ) (on_mem s σ').
  Proof.
    intros HS HT. destruct σ as [m [ls g]], σ' as [m' [ls' g']].
    destruct HS as [Hmem Hframe Hstack Hgenv]; cbn in Hmem, Hframe, Hstack, Hgenv.
    unfold on_mem. cbn in *.
    eapply F2I_bot_bind; [exact HT |].
    intros [m1 x] [m1' y] [Hm Hxy]; cbn in Hm, Hxy.
    apply F2I_bot_ret. split; [constructor; cbn; auto | exact Hxy].
  Qed.

  Lemma F2I_fused_memory A B (e : @MemoryE PF A) (f : @MemoryE PI B) σ σ' :
    @ask_Memory dl _ _ e f -> F2I_FusedS σ σ' ->
    F2I_bot (dl := dl) (RES (@ans_Memory dl _ _ e f))
      (on_mem (handle_memory memM_angel e) σ) (on_mem (handle_memory memM_angel f) σ').
  Proof.
    intros H HS. unfold handle_memory.
    apply F2I_on_mem; [exact HS |].
    apply F2I_memM_model with (RR := @ans_Memory dl _ _ e f).
    - apply I2F_handle_memoryM. exact H.
    - apply (i2f_fs_mem HS).
  Qed.

  Lemma F2I_fused_intrinsic A B (e : @IntrinsicE PF A) (f : @IntrinsicE PI B) σ σ' :
    @ask_Intrinsic dl _ _ e f -> F2I_FusedS σ σ' ->
    F2I_bot (dl := dl) (RES (@ans_Intrinsic dl _ _ e f))
      (on_mem (handle_intrinsic memM_angel e) σ) (on_mem (handle_intrinsic memM_angel f) σ').
  Proof.
    intros H HS. unfold handle_intrinsic.
    apply F2I_on_mem; [exact HS |].
    apply F2I_memM_model with (RR := @ans_Intrinsic dl _ _ e f).
    - apply I2F_handle_intrinsicM. exact H.
    - apply (i2f_fs_mem HS).
  Qed.

  (** ** The events that the model does not interpret *)

  Lemma F2I_fused_trigger A B (e : @MCFGEbot PF (@obs PF ObF) A) (f : @MCFGEbot PI (@obs PI ObI) B) σ σ' :
    @ask_bot dl OR _ _ (inr1 e) (inr1 f) -> F2I_FusedS σ σ' ->
    (forall x, exists y, @ans_bot dl OR _ _ (inr1 e) (inr1 f) x y) ->
    F2I_bot (dl := dl) (RES (@ans_bot dl OR _ _ (inr1 e) (inr1 f)))
      (r <- CTree.trigger (inr1 e : @MCFGEmodel PF ObF A);; Ret (σ, r))
      (r <- CTree.trigger (inr1 f : @MCFGEmodel PI ObI B);; Ret (σ', r)).
  Proof.
    intros H HS TOT.
    eapply F2I_bot_bind with (SS := @ans_bot dl OR _ _ (inr1 e) (inr1 f)).
    - unfold CTree.trigger, F2I_bot. apply wsimK_event; unit_ord; auto.
      + intros x. destruct (TOT x) as [y Hy]. exists y, tt. exact Hy.
      + intros x y [] Hxy. apply wsimK_ret; unit_ord. exact Hxy.
    - intros x y Hxy. apply F2I_bot_ret. split; auto.
  Qed.

  Lemma pair_eta_let {S T} (p : S * T) : (let '(a, b) := p in (a, b)) = p.
  Proof. now destruct p. Qed.

  (** ** The external calls *)

  Lemma F2I_fused_ext A B (e : @ExternalCallE PF unit A) (f : @ExternalCallE PI unit B) σ σ' :
    ask_ExternalCall (dl := dl) Ro_top e f -> F2I_FusedS σ σ' ->
    F2I_bot (dl := dl) (RES (ans_ExternalCall (dl := dl) Ro_top e f))
      (fused_ext (Pa := PF) (Ob := ObF) (fun σ => σ) (fun σ _ => σ) e σ)
      (fused_ext (Pa := PI) (Ob := ObI) (fun σ => σ) (fun σ _ => σ) f σ').
  Proof.
    intros H HS. destruct σ as [m r], σ' as [m' r'].
    destruct e, f; cbn in H; try contradiction.
    - destruct H as (_ & <- & HF & HA). unfold fused_ext.
      eapply F2I_bot_bind
        with (SS := fun a b => obs_rel (fst a) (fst b) /\ F2I_dvalue (dl := dl) (snd a) (snd b)).
      + unfold CTree.trigger, F2I_bot. apply wsimK_event; unit_ord.
        * cbn. split; [apply obs_rel_get; exact HS | auto].
        * intros [].
        * intros [].
        * intros [o1 v1].
          destruct (obs_rel_total o1) as [o2 Ho].
          destruct (F2I_dvalue_total (dl := dl) v1) as [v2 Hv].
          exists (o2, v2), tt. cbn. auto.
        * intros x y [] Hxy. apply wsimK_ret; unit_ord. exact Hxy.
      + intros [o1 v1] [o2 v2] [Ho Hv]. cbn in Ho, Hv. apply F2I_bot_ret.
        split; cbn; [| split; [exact I | exact Hv]].
        unfold fused_put. cbn. rewrite !pair_eta_let. apply obs_rel_put; assumption.
    - subst. unfold fused_ext.
      eapply F2I_bot_bind with (SS := fun _ _ : unit => True).
      + unfold CTree.trigger, F2I_bot. apply wsimK_event; unit_ord; cbn; auto.
        * intros _. exists tt, tt. exact I.
        * intros x y [] Hxy. apply wsimK_ret; unit_ord. exact Hxy.
      + intros x y Hxy. apply F2I_bot_ret. split; cbn; auto.
    - subst. unfold fused_ext.
      eapply F2I_bot_bind with (SS := fun _ _ : unit => True).
      + unfold CTree.trigger, F2I_bot. apply wsimK_event; unit_ord; cbn; auto.
        * intros _. exists tt, tt. exact I.
        * intros x y [] Hxy. apply wsimK_ret; unit_ord. exact Hxy.
      + intros x y Hxy. apply F2I_bot_ret. split; cbn; auto.
  Qed.

  (** ** The handlers of the states preserve the refinement *)

  Theorem F2I_state_handlers_all : F2I_state_handlers (dl := dl) F2I_FusedS.
  Proof.
    intros A B e f σ σ' H HS.
    destruct e as [e | [e | [e | [[e | e] | [e | [e | [e | [e | e]]]]]]]];
      destruct f as [f | [f | [f | [[f | f] | [f | [f | [f | [f | f]]]]]]]];
      cbn in H; try contradiction.
    - exact (@F2I_fused_ext _ _ e f σ σ' H HS).
    - exact (@F2I_fused_intrinsic _ _ e f σ σ' H HS).
    - exact (@F2I_fused_global _ _ e f σ σ' H HS).
    - exact (@F2I_fused_local _ _ e f σ σ' H HS).
    - exact (@F2I_fused_stack _ _ e f σ σ' H HS).
    - exact (@F2I_fused_memory _ _ e f σ σ' H HS).
    - refine (@F2I_fused_trigger _ _ (inr1 (inl1 e)) (inr1 (inl1 f)) σ σ' H HS _).
      destruct e. intros [].
    - refine (@F2I_fused_trigger _ _ (inr1 (inr1 (inl1 e))) (inr1 (inr1 (inl1 f))) σ σ' H HS _).
      destruct e. intros [].
    - refine (@F2I_fused_trigger _ _ (inr1 (inr1 (inr1 (inl1 e)))) (inr1 (inr1 (inr1 (inl1 f)))) σ σ' H HS _).
      destruct e. intros [].
    - refine (@F2I_fused_trigger _ _ (inr1 (inr1 (inr1 (inr1 e)))) (inr1 (inr1 (inr1 (inr1 f)))) σ σ' H HS _).
      destruct e. intros [].
  Qed.

End I2F.

(** The observation of the reference interpreter ([no_obs]: the external
    calls see nothing of the state) satisfies these, in both models. *)
Definition no_obs_rel dl : ObsRel dl :=
  {| obsF := no_obs; obsI := no_obs; obs_rel := fun _ _ => True |}.

Lemma no_obs_ok dl : @ObsRelOK dl (no_obs_rel dl).
Proof.
  constructor; cbn; auto.
  intros []. exists tt. exact I.
Qed.
