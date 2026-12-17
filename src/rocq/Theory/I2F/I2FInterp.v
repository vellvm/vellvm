(** * Infinite to finite: the handlers

    - A computation of the memory monad becomes a tree, and its choices
      branches ([memM_model]).  Related computations give related
      trees: for a choice of the target, the source makes the same one,
      which is allowed there because the two memories have the same
      addresses, and every address is one of the infinite model.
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
  Theory.I2F.I2FMemory.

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
  Proof. intros HR. apply wsim_ret. exact HR. Qed.

  Lemma F2I_bot_bind {X Y X' Y'} (SS : rel X Y) (RR : rel X' Y')
    (t : @MCFGbot PF ObF X) (s : @MCFGbot PI ObI Y)
    (k : X -> @MCFGbot PF ObF X') (k' : Y -> @MCFGbot PI ObI Y') :
    F2I_bot (dl := dl) SS t s ->
    (forall x y, SS x y -> F2I_bot (dl := dl) RR (k x) (k' y)) ->
    F2I_bot (dl := dl) RR (CTree.bind t k) (CTree.bind s k').
  Proof.
    intros HT HK. unfold F2I_bot.
    eapply wsim_bind with (SS := SS); [exact HK | exact HT].
  Qed.

  Lemma F2I_bot_raise {X Y} (RR : rel X Y) s s' :
    F2I_bot (dl := dl) RR
      (raise (E := @MCFGEbot PF (@obs PF ObF)) (B := @ModelB PF) FK_unclassified s)
      (raise (E := @MCFGEbot PI (@obs PI ObI)) (B := @ModelB PI) FK_unclassified s').
  Proof.
    unfold raise, trigger_cast'. apply wsim_event; auto; try exact I; intros [].
  Qed.

  (** ** The memory monad, as trees *)

  (* the two memories have the same addresses *)
  Lemma I2F_key_ok {V W} (R : V -> W -> Prop) (m1 : IntMap V) (m2 : IntMap W) size align z :
    IM_Refine R m1 m2 -> key_ok m2 size align z -> key_ok m1 size align z.
  Proof.
    intros [DOM _] (P & A & F). repeat split; auto.
    intros i Hi IN. apply (F i Hi).
    apply IntMaps.IM.mem_2. apply DOM. apply IntMaps.IM.mem_1. exact IN.
  Qed.

  (* and their heaps have blocks at the same addresses *)
  Lemma I2F_addr_free σ1 σ2 size align z :
    @I2F_State dl σ1 σ2 ->
    @addr_free PF σ2 size align z -> @addr_free PI σ1 size align z.
  Proof.
    intros Hσ [KM KH]. split.
    - exact (I2F_key_ok (i2f_ms_memory (i2f_st_ms Hσ)) KM).
    - exact (I2F_key_ok (i2f_ms_heap (i2f_st_ms Hσ)) KH).
  Qed.

  (* every address is one of the infinite model *)
  Lemma addr_ok_inf z : @addr_ok PI z.
  Proof. eexists. reflexivity. Qed.

  Lemma I2F_place_ok k σ1 σ2 size align a :
    @I2F_State dl σ1 σ2 ->
    @place_ok PF k σ2 size align a -> @place_ok PI k σ1 size align a.
  Proof.
    intros Hσ. destruct a as [z |]; cbn; auto.
    intros [K _]. split; [exact (I2F_addr_free Hσ K) | split; apply addr_ok_inf].
  Qed.

  Definition st_rel {X1 X2} (RR : X1 -> X2 -> Prop) :
    rel (@State PF * X2) (@State PI * X1) :=
    fun a b => @I2F_State dl (fst b) (fst a) /\ RR (snd b) (snd a).

  (* a branch on both sides: the source takes the choice of the target *)
  Ltac br_both :=
    unfold F2I_bot;
    eapply wsim_Seq_l with (t := Active (Br _ _));
      [constructor; symmetry; apply bind_branch |];
    eapply wsim_Seq_r with (s := Active (Br _ _));
      [constructor; symmetry; apply bind_branch |];
    apply wsim_br_l.

  Lemma F2I_memM_model {X1 X2} (RR : X1 -> X2 -> Prop) m1 m2 :
    I2F_memS (@I2F_State dl) RR m1 m2 ->
    forall σ1 σ2, @I2F_State dl σ1 σ2 ->
      F2I_bot (dl := dl) (st_rel RR)
        (memM_model (Pa := PF) (E := @MCFGEbot PF (@obs PF ObF)) (B := @ModelB PF) m2 σ2)
        (memM_model (Pa := PI) (E := @MCFGEbot PI (@obs PI ObI)) (B := @ModelB PI) m1 σ1).
  Proof.
    induction 1 as [x1 x2 HR | s1 s2 | s m2 | m1 s | k1 k2 HK IH
                   | σa σb k1 k2 HS HK IH | c k1 k2 HK IH | c k1 k2 HK IH];
      intros σ1 σ2 Hσ; cbn.
    - apply F2I_bot_ret. split; auto.
    - apply F2I_bot_raise.
    - unfold raiseUB, trigger_cast'. apply wsim_ub_vis. exact I.
    - unfold raiseOOM, trigger_cast'. apply wsim_oom; [exact I | intros []].
    - apply IH; auto.
    - apply IH; auto.
    - pose proof (i2f_ms_memory (i2f_st_ms Hσ)) as Hmem.
      destruct c as [size align | pk size align |].
      + br_both. intros [z Hz].
        eapply wsim_br_r
          with (x := exist (choice_ok (Cnext_key size align) σ1) z (I2F_addr_free Hσ Hz)).
        apply IH; auto.
      + br_both. intros [a Ha].
        eapply wsim_br_r
          with (x := exist (choice_ok (Cplace pk size align) σ1) a
                       (I2F_place_ok _ _ _ _ Hσ Ha)).
        apply IH; auto.
      + br_both. intros [p Hp].
        assert (Hp' : provenance_lt (state_provenance σ1) p)
          by (rewrite (i2f_st_prov Hσ); exact Hp).
        eapply wsim_br_r with (x := exist (choice_ok Cfresh_prov σ1) p Hp').
        apply IH. destruct Hσ. constructor; cbn; auto.
    - destruct c; cbn. br_both. intros [p Hp].
        assert (Hp' : provenance_lt (state_provenance σ1) p)
          by (rewrite (i2f_st_prov Hσ); exact Hp).
        eapply wsim_br_r with (x := exist (choice_ok Cfresh_prov σ1) p Hp').
        apply IH. now apply I2F_with_prov_variable.
  Qed.

  (** ** The states of the interpreter *)

  Definition I2F_env : @local_env PI -> @local_env PF -> Prop :=
    RM_Refine (@I2F_dvalue dl).

  Record I2F_stack_frame (f1 : @stack_frame PI) (f2 : @stack_frame PF) : Prop :=
    { i2f_sf_vars : I2F_env f1.(stack_vars) f2.(stack_vars);
      i2f_sf_exc  : opt_rel (@F2I_dvalue dl) f2.(stack_exc) f1.(stack_exc);
      i2f_sf_loc  : f1.(stack_loc) = f2.(stack_loc) }.

  Record I2F_FusedS (s1 : @FusedS PI) (s2 : @FusedS PF) : Prop :=
    { i2f_fs_mem : @I2F_State dl (fst s1) (fst s2);
      i2f_fs_frame : I2F_stack_frame (fst (fst (snd s1))) (fst (fst (snd s2)));
      i2f_fs_stack : Forall2 I2F_stack_frame (snd (fst (snd s1))) (snd (fst (snd s2)));
      i2f_fs_genv : I2F_env (snd (snd s1)) (snd (snd s2)) }.

  (* the target first *)
  Definition F2I_FusedS : @FusedS PF -> @FusedS PI -> Prop :=
    fun σ σ' => I2F_FusedS σ' σ.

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
      (fused_global e σ) (fused_global f σ').
  Proof.
    intros H HS. destruct σ as [m [ls g]], σ' as [m' [ls' g']].
    destruct HS as [Hmem Hframe Hstack Hgenv]; cbn in Hmem, Hframe, Hstack, Hgenv.
    destruct e as [x dv | x]; destruct f as [x' dv' | x']; cbn in H; try contradiction.
    - destruct H as [-> Hdv].
      unfold fused_global, on_genv, handle_global_debug, handle_global,
        update_globals_ref, F2I_bot. cbn.
      norm_l. norm_r. apply wsim_ret.
      split; [constructor; cbn; auto; apply RM_Refine_add; auto | exact I].
    - subst.
      unfold fused_global, on_genv, handle_global_debug, handle_global,
        update_globals_ref, F2I_bot. cbn.
      pose proof (RM_Refine_lookup _ _ _ Hgenv x') as Hlk.
      unfold rid_lookup in Hlk. inversion Hlk as [| v' v Hv E1 E2]; norm_l; norm_r.
      + raise_both.
      + apply wsim_ret. split; [constructor; cbn; auto | exact Hv].
  Qed.

  (** ** Locals and the stack *)

  Lemma F2I_fused_local A B (e : @LocalE PF A) (f : @LocalE PI B) σ σ' :
    @ask_Local dl _ _ e f -> F2I_FusedS σ σ' ->
    F2I_bot (dl := dl) (RES (@ans_Local dl _ _ e f))
      (fused_local e σ) (fused_local f σ').
  Proof.
    intros H HS. destruct σ as [m [[fr stk] g]], σ' as [m' [[fr' stk'] g']].
    destruct HS as [Hmem Hframe Hstack Hgenv]; cbn in Hmem, Hframe, Hstack, Hgenv.
    destruct Hframe as [Hvars Hexc Hloc].
    destruct e as [x dv | x]; destruct f as [x' dv' | x']; cbn in H; try contradiction.
    - destruct H as [-> Hdv].
      unfold fused_local, on_ls, handle_local_stack, handle_local_debug, handle_local,
        update_locals_ref, F2I_bot. cbn.
      norm_l. norm_r. apply wsim_ret.
      split; [| exact I].
      constructor; cbn; auto. constructor; cbn; auto. apply RM_Refine_add; auto.
    - subst.
      unfold fused_local, on_ls, handle_local_stack, handle_local_debug, handle_local,
        update_locals_ref, F2I_bot. cbn.
      pose proof (RM_Refine_lookup _ _ _ Hvars x') as Hlk.
      unfold rid_lookup in Hlk. inversion Hlk as [| v' v Hv E1 E2]; norm_l; norm_r.
      + raise_both.
      + apply wsim_ret. split; [| exact Hv].
        constructor; cbn; auto. constructor; cbn; auto.
  Qed.

  Lemma I2F_env_args (args1 : list (raw_id * @dvalue PF)) (args2 : list (raw_id * @dvalue PI)) :
    Forall2 (fun a b => fst a = fst b /\ @F2I_dvalue dl (snd a) (snd b)) args1 args2 ->
    I2F_env
      (List.fold_right (fun '(x, dv) => Maps.add x dv) Maps.empty args2)
      (List.fold_right (fun '(x, dv) => Maps.add x dv) Maps.empty args1).
  Proof.
    induction 1 as [| [x v] [y w] l l' [E Hv] _ IH]; cbn in *.
    - apply RM_Refine_empty.
    - subst. apply RM_Refine_add; auto.
  Qed.

  Lemma F2I_fused_stack A B (e : @StackE PF A) (f : @StackE PI B) σ σ' :
    @ask_Stack dl _ _ e f -> F2I_FusedS σ σ' ->
    F2I_bot (dl := dl) (RES (@ans_Stack dl _ _ e f))
      (fused_stack e σ) (fused_stack f σ').
  Proof.
    intros H HS. destruct σ as [m [[fr stk] g]], σ' as [m' [[fr' stk'] g']].
    destruct HS as [Hmem Hframe Hstack Hgenv]; cbn in Hmem, Hframe, Hstack, Hgenv.
    destruct e as [args | | x |]; destruct f as [args' | | x' |]; cbn in H; try contradiction.
    - unfold fused_stack, on_ls, handle_stack, F2I_bot. cbn.
      norm_l. norm_r. apply wsim_ret.
      split; [| exact I].
      constructor; cbn; auto.
      constructor; cbn; auto. apply I2F_env_args. exact H.
    - unfold fused_stack, on_ls, handle_stack, F2I_bot. cbn.
      destruct Hstack as [| fr1 fr2 stk1 stk2 Hfr Hstk]; norm_l; norm_r.
      + raise_both.
      + apply wsim_ret. split; [| exact I]. constructor; cbn; auto.
    - destruct Hframe as [Hvars Hexc Hloc].
      unfold fused_stack, on_ls, handle_stack, F2I_bot. cbn.
      norm_l. norm_r. apply wsim_ret.
      split; [| exact I].
      constructor; cbn; auto. constructor; cbn; auto.
    - destruct Hframe as [Hvars Hexc Hloc].
      unfold fused_stack, on_ls, handle_stack, F2I_bot. cbn.
      norm_l. norm_r. apply wsim_ret.
      split; [| exact Hexc].
      constructor; cbn; auto. constructor; cbn; auto.
  Qed.

  (** ** Memory and the intrinsics that use it *)

  Lemma F2I_on_mem {X Y} (RR : rel X Y)
    (t : @State PF -> @MCFGbot PF ObF (@State PF * X))
    (s : @State PI -> @MCFGbot PI ObI (@State PI * Y)) σ σ' :
    F2I_FusedS σ σ' ->
    F2I_bot (dl := dl) (st_rel (fun a b => RR b a)) (t (fst σ)) (s (fst σ')) ->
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
      (fused_memory e σ) (fused_memory f σ').
  Proof.
    intros H HS. unfold fused_memory, handle_memory.
    apply F2I_on_mem; [exact HS |].
    apply F2I_memM_model with (RR := fun a b => @ans_Memory dl _ _ e f b a).
    - apply I2F_handle_memoryM. exact H.
    - apply (i2f_fs_mem HS).
  Qed.

  Lemma F2I_fused_intrinsic A B (e : @IntrinsicE PF A) (f : @IntrinsicE PI B) σ σ' :
    @ask_Intrinsic dl _ _ e f -> F2I_FusedS σ σ' ->
    F2I_bot (dl := dl) (RES (@ans_Intrinsic dl _ _ e f))
      (fused_intrinsic e σ) (fused_intrinsic f σ').
  Proof.
    intros H HS. unfold fused_intrinsic, handle_intrinsic.
    apply F2I_on_mem; [exact HS |].
    apply F2I_memM_model with (RR := fun a b => @ans_Intrinsic dl _ _ e f b a).
    - apply I2F_handle_intrinsicM. exact H.
    - apply (i2f_fs_mem HS).
  Qed.

  (** ** The events that the model does not interpret *)

  Lemma F2I_fused_trigger A B (e : @MCFGEbot PF (@obs PF ObF) A) (f : @MCFGEbot PI (@obs PI ObI) B) σ σ' :
    @ask_bot dl OR _ _ e f -> F2I_FusedS σ σ' ->
    (forall x, exists y, @ans_bot dl OR _ _ e f x y) ->
    F2I_bot (dl := dl) (RES (@ans_bot dl OR _ _ e f))
      (r <- CTree.trigger e;; Ret (σ, r)) (r <- CTree.trigger f;; Ret (σ', r)).
  Proof.
    intros H HS TOT.
    eapply F2I_bot_bind with (SS := @ans_bot dl OR _ _ e f).
    - unfold CTree.trigger, F2I_bot. apply wsim_event; auto.
      intros x y Hxy. apply wsim_ret. exact Hxy.
    - intros x y Hxy. apply F2I_bot_ret. split; auto.
  Qed.

  (** ** The external calls *)

  Lemma F2I_fused_ext A B (e : @ExternalCallE PF unit A) (f : @ExternalCallE PI unit B) σ σ' :
    ask_ExternalCall (dl := dl) Ro_top e f -> F2I_FusedS σ σ' ->
    F2I_bot (dl := dl) (RES (ans_ExternalCall (dl := dl) Ro_top e f))
      (fused_ext (Pa := PF) (Ob := ObF) e σ) (fused_ext (Pa := PI) (Ob := ObI) f σ').
  Proof.
    intros H HS. destruct e, f; cbn in H; try contradiction.
    - destruct H as (_ & <- & HF & HA). unfold fused_ext.
      eapply F2I_bot_bind
        with (SS := fun a b => obs_rel (fst a) (fst b) /\ F2I_dvalue (dl := dl) (snd a) (snd b)).
      + unfold CTree.trigger, F2I_bot. apply wsim_event.
        * cbn. split; [apply obs_rel_get; exact HS | auto].
        * intros [].
        * intros [].
        * intros [o1 v1].
          destruct (obs_rel_total o1) as [o2 Ho].
          destruct (F2I_dvalue_total (dl := dl) v1) as [v2 Hv].
          exists (o2, v2). cbn. auto.
        * intros x y Hxy. apply wsim_ret. exact Hxy.
      + intros [o1 v1] [o2 v2] [Ho Hv]. cbn in Ho, Hv. apply F2I_bot_ret.
        split; cbn; [apply obs_rel_put; assumption | split; [exact I | exact Hv]].
    - subst. unfold fused_ext.
      eapply F2I_bot_bind with (SS := fun _ _ : unit => True).
      + unfold CTree.trigger, F2I_bot. apply wsim_event; cbn; auto.
        * intros _. exists tt. exact I.
        * intros x y Hxy. apply wsim_ret. exact Hxy.
      + intros x y Hxy. apply F2I_bot_ret. split; cbn; auto.
    - subst. unfold fused_ext.
      eapply F2I_bot_bind with (SS := fun _ _ : unit => True).
      + unfold CTree.trigger, F2I_bot. apply wsim_event; cbn; auto.
        * intros _. exists tt. exact I.
        * intros x y Hxy. apply wsim_ret. exact Hxy.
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
