(** * Refinement of Vellvm trees, and interpretation

    The simulation indexed by a world (Theory/WSimK/) at the events of
    Vellvm, at the world [unit] ([wsim_unit]): undefined behaviour is
    [UBE], out of memory is [OOME].  At that world it is the refinement
    of the ctrees library ([CTree.Eq.WSim]; Theory/WSimK/WSimKForget.v).

    The first theorem is that the model is monotone: two related trees
    of the denotation ([MCFGtop]), interpreted from the same state, are
    related trees of the model ([MCFGbot]).  A refinement proved on the
    denotation of two programs is then a refinement of their models.

    Here the two trees are in one model (one [Params]), their events are
    related by equality, and no event is angelic. *)

From Stdlib Require Import Program.Equality.

From CTree Require Import
  CTree
  Eq
  Eq.WSim
  Interp.Fold
  Interp.FoldStateT
  Interp.Recursion
  Interp.WSimInterp
  Interp.WSimRec.

From ITree Require Import
  Basics.Basics.

Import Basics.Monads.

From Vellvm Require Import
  Utils
  Syntax
  Params
  Semantics.DynamicValues
  Semantics.LLVMEvents
  Semantics.Attributes
  Semantics.Handlers
  Semantics.Denotation
  Semantics.InterpretationStack
  Theory.WSimK.WSimK Theory.WSimK.WSimKInterp Theory.WSimK.WSimKRec
  Theory.WSimK.WSimKCatch Theory.WSimK.WSimKForget.

From CTree Require Import
  Interp.WSimCatch.

(** ** Facts that are not about LLVM IR (to move to the ctrees library) *)
Section Generic.
  Context {E : Type -> Type} {X : Type}.

  Lemma Lvrel_refl (SS : rel X X) :
    Reflexive SS -> Reflexive (build_rel (Lvrel (E := E) SS)).
  Proof.
    intros HR l. destruct l; constructor; auto; constructor.
  Qed.

  (* an answer is related to at most one answer *)
  Lemma Lvrel_fun (SS : rel X X) (l l1 l2 : @label E X) :
    is_rcv l -> Lvrel SS l l1 -> Lvrel SS l l2 -> l1 = l2.
  Proof.
    intros RCV H1 H2. destruct l; try contradiction.
    dependent destruction H1. dependent destruction H2.
    dependent destruction HR. dependent destruction HR0. reflexivity.
  Qed.

  Lemma wsim_Lvrel_refl {C} (SS : rel X X) (oom ub ang : forall Z, E Z -> Prop)
    (t : S E C X) :
    Reflexive SS ->
    wsim_unit (Lvrel SS) oom ub ang ang t t.
  Proof.
    intros HR. apply wsim_wsim_unit, wsim_refl.
    - apply Lvrel_fun.
    - now apply Lvrel_refl.
  Qed.

  (* the same, where the relation on results is one that an answer or a
     state gave *)
  Lemma wsim_Lvrel_refl_upd {C R0} (RR0 : rel R0 R0) (SS : unit -> rel X X)
    (oom ub ang : forall Z, E Z -> Prop) (t : S E C X) :
    (forall x, SS tt x x) ->
    wsimK eq (upd_klrel (unit_klrel (Lvrel (E := E) RR0)) SS) oom ub ang ang tt t t.
  Proof.
    intros HR.
    eapply wsimK_labels
      with (L1 := unit_klrel (Lvrel (E := E) (fun x y => SS tt x y)));
      [| | | apply wsim_Lvrel_refl; intros x; apply HR].
    - intros [] x y H. exact H.
    - intros [] A B e f H. exact H.
    - intros [] A B e f x y w'. split; intros H; exact H.
  Qed.

  (* an event of [oom], then anything *)
  Lemma ooms_vis {C Z} (oom ang : forall Z, E Z -> Prop)
    (e : E Z) (k : Z -> ctree E C X) :
    oom _ e -> ~ ang _ e -> ooms oom ang (Active (Vis e k)).
  Proof.
    intros O NA. apply ooms_step.
    - intros t' TR. apply trans_vis_inv' in TR as [_ abs]. discriminate abs.
    - intros l t' NT TR. apply trans_vis_inv' in TR as [_ ->]. now split.
  Qed.

  (* an event of [ub], then anything *)
  Lemma reaches_ub_vis {C Z} (ub ang : forall Z, E Z -> Prop)
    (e : E Z) (k : Z -> ctree E C X) :
    ub _ e -> reaches_ub ub ang (Active (Vis e k)).
  Proof.
    intros U. apply sr_done. eexists _, (Passive e k).
    split; [apply trans_ask | exact U].
  Qed.

  (* the relation on returned values may grow *)
  Lemma wsim_RR_mono {F C D Y} (L : lrel E F X Y) (RR1 RR2 : rel X Y)
    (oom : forall Z, E Z -> Prop) (ub : forall Z, F Z -> Prop)
    (angt : forall Z, E Z -> Prop) (angs : forall Z, F Z -> Prop)
    (t : ctree E C X) (s : ctree F D Y) :
    (forall x y, RR1 x y -> RR2 x y) ->
    wsim_unit (upd_rel L RR1) oom ub angt angs (Active t) (Active s) ->
    wsim_unit (upd_rel L RR2) oom ub angt angs (Active t) (Active s).
  Proof.
    intros SUB SIM. unfold wsim_unit in *.
    eapply wsimK_labels; [| | | exact SIM]; cbn; auto.
  Qed.

End Generic.

(** ** The cuts *)
Section withParams.
  Context {Pa : Params} {Ob : ExtObs}.

(** The cuts, before interpretation: out of memory, which cuts the
    target, and undefined behaviour and failure, which cut the source.
    Once the source can fail nothing more is asked of the target, as for
    undefined behaviour (decision 5 of notes/vellvm-refinement.md).
    Failure stays an event of its own, so the two are still told apart
    when they are observed. *)
Definition oom_top : forall Z, MCFGEtop Z -> Prop :=
  fun Z e =>
    match e with
    | inr1 (inr1 (inr1 (inr1 (inr1 (inl1 _))))) => True
    | _ => False
    end.

Definition ub_top : forall Z, MCFGEtop Z -> Prop :=
  fun Z e =>
    match e with
    | inr1 (inr1 (inr1 (inr1 (inr1 (inr1 (inr1 (inl1 _))))))) => True
    | inr1 (inr1 (inr1 (inr1 (inr1 (inr1 (inr1 (inr1 _))))))) => True
    | _ => False
    end.

(** ... and after, of what the fused pass leaves ... *)
Definition oom_ext : forall Z, (MCFGEbot obs) Z -> Prop :=
  fun Z e =>
    match e with
    | inr1 (inl1 _) => True
    | _ => False
    end.

Definition ub_ext : forall Z, (MCFGEbot obs) Z -> Prop :=
  fun Z e =>
    match e with
    | inr1 (inr1 (inr1 (inl1 _))) => True
    | inr1 (inr1 (inr1 (inr1 _))) => True
    | _ => False
    end.

(** ... and of the model, whose trees also have the angel of [inttoptr]:
    it is no cut, and it is angelic. *)
Definition oom_bot : forall Z, MCFGEmodel Z -> Prop :=
  fun Z e => match e with inl1 _ => False | inr1 e => oom_ext e end.

Definition ub_bot : forall Z, MCFGEmodel Z -> Prop :=
  fun Z e => match e with inl1 _ => False | inr1 e => ub_ext e end.

Definition ang_bot : forall Z, MCFGEmodel Z -> Prop :=
  fun Z e => match e with inl1 _ => True | inr1 _ => False end.

(** Refinement of trees of the denotation, with returned values related
    by [RR]... *)
Definition refine_top {R} (RR : rel R R) (t s : MCFGtop R) : Prop :=
  wsim_unit (Lvrel RR) oom_top ub_top (@no_ang MCFGEtop) (@no_ang MCFGEtop)
    (Active t) (Active s).

  (** ... and of trees of the model: the same final state, and returned
      values related by [RR]. *)
  Definition res_rel {R} (RR : rel R R) : rel (Res R) (Res R) :=
    fun a b => fst a = fst b /\ RR (snd a) (snd b).

  Definition refine_bot {R} (RR : rel (Res R) (Res R)) (t s : MCFGmodel (Res R)) : Prop :=
    wsim_unit (Lvrel RR) oom_bot ub_bot ang_bot ang_bot (Active t) (Active s).

  (** *** The pass of the intrinsics *)
  Lemma interp_intrinsics_mono {R} (RR : rel R R) (t s : MCFGtop R) :
    refine_top RR t s ->
    refine_top RR (interp_intrinsics t) (interp_intrinsics s).
  Proof.
    unfold refine_top, wsim_unit, interp_intrinsics. intros SIM.
    eapply wsimK_interp
      with (L1 := unit_klrel (Lvrel RR)) (oom1 := oom_top) (ub1 := ub_top);
      [| | | | | | exact SIM].
    - reflexivity.
    - intros ? ? ? -> ->. reflexivity.
    - auto.
    - intros [] Z Z' e f HA. cbn in HA. dependent destruction HA.
      apply wsim_Lvrel_refl_upd. intros x. constructor.
    - intros Z e O.
      destruct e as [e | [e | [e | [e | [e | [e | [e | [e | e]]]]]]]];
        try contradiction.
      apply ooms_vis; [exact I | auto].
    - intros Z e U.
      destruct e as [e | [e | [e | [e | [e | [e | [e | [e | e]]]]]]]];
        try contradiction.
      all: apply reaches_ub_vis; exact I.
  Qed.

  (** *** The pass of the states *)
  Lemma interp_state_mono {R} (RR : rel R R) (t s : MCFGtop R) σ :
    refine_top RR t s ->
    refine_bot (res_rel RR)
      (interp_state stepping_h t σ) (interp_state stepping_h s σ).
  Proof.
    unfold refine_top, refine_bot, wsim_unit, stepping_h. intros SIM.
    eapply wsimK_interp_state
      with (L1 := unit_klrel (Lvrel RR)) (oom1 := oom_top) (ub1 := ub_top)
           (Rs := fun _ => eq);
      [| | | | | | exact SIM | reflexivity].
    - reflexivity.
    - intros ? ? ? -> ->. reflexivity.
    - intros [] x y σ1 σ2 HR ->. split; auto.
    - intros [] Z Z' e f σ1 σ2 HA ->. cbn in HA. dependent destruction HA.
      apply wsim_Lvrel_refl_upd. intros [σ' x]. split; [reflexivity | constructor].
    - intros Z e σ1 O.
      destruct e as [e | [e | [e | [e | [e | [e | [e | [e | e]]]]]]]];
        try contradiction.
      cbn. unfold fused_trigger.
      change (ooms oom_bot ang_bot
                (WBisim.bindS (Active (Vis (subevent Z e) (fun x => Ret x) : ctree MCFGEmodel ModelB Z))
                   (fun r : Z => (Ret (σ1, r) : ctree MCFGEmodel ModelB (FusedS * Z))))).
      apply ooms_bindS, ooms_vis; [exact I | auto].
    - intros Z e σ1 U.
      destruct e as [e | [e | [e | [e | [e | [e | [e | [e | e]]]]]]]];
        try contradiction.
      all: cbn; unfold fused_trigger.
      all: change (reaches_ub ub_bot ang_bot
                (WBisim.bindS (Active (Vis (subevent Z e) (fun x => Ret x) : ctree MCFGEmodel ModelB Z))
                   (fun r : Z => (Ret (σ1, r) : ctree MCFGEmodel ModelB (FusedS * Z))))).
      all: apply reaches_ub_bindS, reaches_ub_vis; exact I.
  Qed.

  (** *** The model is monotone *)
  Theorem interp_mcfg_mono {R} (RR : rel R R) (t s : MCFGtop R) σ :
    refine_top RR t s ->
    refine_bot (res_rel RR) (interp_mcfg t σ) (interp_mcfg s σ).
  Proof.
    intros SIM. unfold interp_mcfg.
    apply interp_state_mono, interp_intrinsics_mono, SIM.
  Qed.

End withParams.

(** ** The denotation

    Before the knot of the calls is tied, a tree also asks [CallE]
    events; they are not cuts. *)
Section Denotation.
  Context {Pa : Params} {Ob : ExtObs}.

  Definition oom_cfg : forall Z, CFGEtop Z -> Prop :=
    fun Z e => match e with inl1 _ => False | inr1 e => oom_top e end.

  Definition ub_cfg : forall Z, CFGEtop Z -> Prop :=
    fun Z e => match e with inl1 _ => False | inr1 e => ub_top e end.

  Definition refine_cfg {R} (RR : rel R R) (t s : CFGtop R) : Prop :=
    wsim_unit (Lvrel RR) oom_cfg ub_cfg (@no_ang CFGEtop) (@no_ang CFGEtop)
      (Active t) (Active s).

  Lemma refine_cfg_refl {R} (RR : rel R R) (t : CFGtop R) :
    Reflexive RR -> refine_cfg RR t t.
  Proof. apply wsim_Lvrel_refl. Qed.

  (** *** Catching an unwind *)
  Definition exc_rel {A} (RR : rel A A) : rel (exc + A) (exc + A) :=
    fun a b =>
      match a, b with
      | inl x, inl y => x = y
      | inr x, inr y => RR x y
      | _, _ => False
      end.

  Lemma run_exc_mono {A} (RR : rel A A) (t s : CFGtop A) :
    refine_cfg RR t s -> refine_cfg (exc_rel RR) (run_exc t) (run_exc s).
  Proof.
    unfold refine_cfg, wsim_unit. intros SIM.
    change (run_exc t) with (catch_ev (fun X => @exc_of_event Pa X) t).
    change (run_exc s) with (catch_ev (fun X => @exc_of_event Pa X) s).
    apply (@wsimK_catch_ev _ _ _ _ _ _ _ _ _ eq (unit_klrel (Lvrel RR)) (fun _ => exc_rel RR));
      auto.
    - intros [] Z Z' e f HA. cbn in HA. dependent destruction HA.
      destruct (exc_of_event e); cbn; auto.
    - intros Z e O.
      destruct e as [e | [e | [e | [e | [e | [e | [e | [e | [e | e]]]]]]]]];
        try contradiction.
      reflexivity.
    - intros Z e U.
      destruct e as [e | [e | [e | [e | [e | [e | [e | [e | [e | e]]]]]]]]];
        try contradiction.
      all: reflexivity.
  Qed.

  (** *** The knot of the calls

      Two tables of functions that define the same functions, with
      related bodies, give related programs. *)
  Definition fd_refine (f g : function_denotation) : Prop :=
    forall cc dt args, refine_cfg eq (f cc dt args) (g cc dt args).

  Definition table_refine (fd1 fd2 : fn_table function_denotation) : Prop :=
    forall k,
      match fn_table_find k fd1, fn_table_find k fd2 with
      | Some f, Some g => fd_refine f g
      | None, None => True
      | _, _ => False
      end.

  (* the body of a call *)
  Definition call_body (fundefs : fn_table function_denotation) :
    forall T, CallE T -> CFGtop T :=
    fun T call =>
      match call with
      | Call dt cc fv args =>
          (EOU_to_ctree (check_callee fv) : CFGtop unit);;
          k <- callee fv;;
          match fn_table_find k fundefs with
          | Some f_den => f_den cc dt args
          | None => (fun x => inr (snd x)) <$> external_call tt dt fv args
          end
      end.

  Lemma call_body_mono fd1 fd2 T (c : CallE T) :
    table_refine fd1 fd2 ->
    refine_cfg eq (call_body fd1 c) (call_body fd2 c).
  Proof.
    intros TR. destruct c as [dt cc fv args]. unfold call_body, refine_cfg, wsim_unit.
    unit_bind eq; [| apply wsim_Lvrel_refl_upd; intros ?; reflexivity].
    intros [] [] ? <-.
    unit_bind eq; [| apply wsim_Lvrel_refl_upd; intros ?; reflexivity].
    intros [] k ? <-. specialize (TR k).
    destruct (fn_table_find k fd1), (fn_table_find k fd2); try contradiction.
    - apply TR.
    - apply wsim_Lvrel_refl. intros ?; reflexivity.
  Qed.

  Theorem denote_mcfg_mono fd1 fd2 dt fv args :
    table_refine fd1 fd2 ->
    refine_top eq (denote_mcfg fd1 dt fv args) (denote_mcfg fd2 dt fv args).
  Proof.
    intros TR. unfold refine_top, wsim_unit.
    change (denote_mcfg fd1 dt fv args)
      with (interp_mrecS (call_body fd1) (call_body fd1 (Call dt CC_Ccc fv args))).
    change (denote_mcfg fd2 dt fv args)
      with (interp_mrecS (call_body fd2) (call_body fd2 (Call dt CC_Ccc fv args))).
    eapply wsimK_interp_mrecS
      with (L1 := unit_klrel (Lvrel eq)) (oom1 := oom_cfg) (ub1 := ub_cfg); unit_ord.
    - auto.
    - intros [] Z Z' d f HA. cbn in HA. dependent destruction HA. now exists d.
    - intros [] Z Z' e f HA. cbn in HA. dependent destruction HA. exists e. split; constructor.
    - intros [] Z Z' e f x y []. cbn. split; intros H; dependent destruction H; constructor.
    - intros [] Z Z' d d' HA. cbn in HA. dependent destruction HA.
      eapply wsimK_labels; [| | | apply call_body_mono; exact TR].
      + intros [] x y <-. constructor.
      + intros [] A B e f H. exact H.
      + intros [] A B e f x y w'. split; intros H; exact H.
    - intros Z d [].
    - intros Z e O. exact O.
    - intros Z d [].
    - intros Z e U. exact U.
    - now apply call_body_mono.
  Qed.

  (** *** Functions

      Two definitions with the same prototype and parameters, whose
      bodies are related, are related functions. *)
  Lemma denote_function_mono (df1 df2 : definition dtyp (cfg dtyp)) :
    df_prototype df1 = df_prototype df2 ->
    df_args df1 = df_args df2 ->
    (forall varg,
        refine_cfg eq
          (denote_cfg_map (ocfg_map (blks (df_instrs df1))) (df_instrs df1) (Some varg))
          (denote_cfg_map (ocfg_map (blks (df_instrs df2))) (df_instrs df2) (Some varg))) ->
    fd_refine (denote_function df1) (denote_function df2).
  Proof.
    destruct df1 as [p1 a1 i1], df2 as [p2 a2 i2]. cbn. intros <- <- HB.
    unfold denote_function. cbn.
    destruct (dc_param_attrs p1) as [ret_attrs args_attrs].
    intros cc dt args. unfold refine_cfg, wsim_unit.
    unit_bind eq; [| apply wsim_Lvrel_refl_upd; intros ?; reflexivity].
    intros [] [] ? <-.
    unit_bind eq; [| apply wsim_Lvrel_refl_upd; intros ?; reflexivity].
    intros [] args' ? <-.
    unit_bind eq; [| apply wsim_Lvrel_refl_upd; intros ?; reflexivity].
    intros [] varg ? <-.
    unit_bind (exc_rel eq); [| apply run_exc_mono, HB].
    intros [] [x | x] [y | y] HR; cbn in HR; try contradiction; subst;
      apply wsim_Lvrel_refl; intros ?; reflexivity.
  Qed.

  (** *** Tables *)
  Lemma fn_table_find_add_pos_eq {A} (p q : positive) (a : A) m :
    fn_table_find_pos q (fn_table_add_pos p a m)
    = if Pos.eqb p q then Some a else fn_table_find_pos q m.
  Proof.
    revert q m. induction p as [p IH | p IH |]; intros q m;
      destruct m as [| l o r]; destruct q as [q | q |]; cbn;
      try rewrite IH; try destruct (Pos.eqb p q); try reflexivity;
      try (now destruct q).
  Qed.

  Lemma table_refine_of_list (l1 l2 : list (Z * function_denotation)) :
    Forall2 (fun x y => fst x = fst y /\ fd_refine (snd x) (snd y)) l1 l2 ->
    table_refine (fn_table_of_list l1) (fn_table_of_list l2).
  Proof.
    intros HF. unfold table_refine.
    induction HF as [| [z1 f] [z2 g] l1 l2 [EQ HR] _ IH]; intros z; cbn.
    - destruct z as [| q |]; cbn; auto. destruct q; cbn; auto.
    - cbn in EQ, HR. subst z2. destruct z1 as [| p |]; try apply IH.
      destruct z as [| q |]; cbn; auto.
      rewrite !fn_table_find_add_pos_eq. destruct (Pos.eqb p q); [exact HR |].
      apply (IH (Zpos q)).
  Qed.

  (** *** A refinement of the functions is a refinement of the models *)
  Corollary model_mono fd1 fd2 dt fv args σ :
    table_refine fd1 fd2 ->
    refine_bot (res_rel eq)
      (interp_mcfg (denote_mcfg fd1 dt fv args) σ)
      (interp_mcfg (denote_mcfg fd2 dt fv args) σ).
  Proof. intros TR. now apply interp_mcfg_mono, denote_mcfg_mono. Qed.

End Denotation.
