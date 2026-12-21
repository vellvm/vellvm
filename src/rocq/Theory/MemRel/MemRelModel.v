(** * Adequacy of the relation on memory computations

    [mem_rel] is a statement about terms of the memory monad.  Here: what
    it gives for the trees.  [mem_rel] leaves open what a choice means on
    each side ([choice_sem]); a way of running the computations, to a
    tree, respects such a meaning when it satisfies the rules of
    [src_rules] (on the source) or [tgt_rules] (on the target).  Two
    computations related by [mem_rel] then have trees related by [wsim]
    ([mem_rel_adequate]).

    There are three ways of running: the model with the angel
    ([memM_angel], [angel_sem]), the model that reads the provenance of an
    [inttoptr] pointer by late binding ([memM_model], [model_sem]), and
    the scheduler ([mem_run], [exec_sem]).

    The cut of the source is any set of events that holds undefined
    behaviour and failure; the cut of the target, any that holds running
    out of memory. *)

From Coinduction Require Import all.

From CTree Require Import
  CTree
  Eq
  Eq.WSim.

From Vellvm Require Import
  Utils
  Syntax
  Params
  Semantics.EOU
  Semantics.DynamicValues
  Semantics.LLVMEvents
  Semantics.Interfaces.Memory
  Semantics.Implementations.Memory
  Semantics.Handlers.Memory
  Semantics.InterpretationStack
  Theory.Refinement.MemoryExec
  Theory.MemRel.MemRel.

(** ** The meaning of the choices *)
Section ChoiceSem.
  Context {Pa : Params}.
  Existing Instance MemoryModelPrimitivesV.

  (** The demonic choices, in the model: the answers that the state
      allows ([choice_ok]), and what they do to the state
      ([choice_upd]). *)

  (** The angel, in the model: the provenance of an [inttoptr] pointer is
      that of an exposed object, or none.  The state does not change. *)
  Definition angel_ok (a : memA) : state -> @memAType provenance a -> Prop :=
    match a with
    | Aexposed_prov => fun σ x => exposed_ok (exposed_keys σ.(state_allocs)) x
    end.

  Definition angel_upd (a : memA) : @memAType provenance a -> state -> state :=
    fun _ σ => σ.

  Definition angel_sem : choice_sem state provenance :=
    {| ch_ok := choice_ok; ch_upd := choice_upd;
       an_ok := angel_ok; an_upd := angel_upd; an_angelic := fun _ => true |}.

  (** Late binding answers for the angel: a new provenance variable, of
      which the state remembers the candidates. *)
  Definition late_ok (a : memA) : state -> @memAType provenance a -> Prop :=
    match a with
    | Aexposed_prov =>
        fun σ x => exists v, x = Datatypes.Some v /\ provenance_lt σ.(state_provenance) v
    end.

  Definition late_upd (a : memA) : @memAType provenance a -> state -> state :=
    match a with
    | Aexposed_prov =>
        fun x σ => match x with
                | Datatypes.Some v => with_prov_variable σ v
                | Datatypes.None => σ
                end
    end.

  Definition model_sem : choice_sem state provenance :=
    {| ch_ok := choice_ok; ch_upd := choice_upd;
       an_ok := late_ok; an_upd := late_upd; an_angelic := fun _ => false |}.

  (** In the executable semantics: the answer of the scheduler. *)
  Definition exec_ok (ss : stack_sched) (c : memC)
    : state -> @memCType provenance c -> Prop :=
    fun σ a => a = proj1_sig (mem_answer ss (Choice c σ)).

  Definition exec_late_ok (ss : stack_sched) (a : memA)
    : state -> @memAType provenance a -> Prop :=
    match a with
    | Aexposed_prov =>
        fun σ x => x = Datatypes.Some
                      (proj1_sig (mem_answer ss (Choice Cfresh_prov σ)))
    end.

  Definition exec_sem (ss : stack_sched) : choice_sem state provenance :=
    {| ch_ok := exec_ok ss; ch_upd := choice_upd;
       an_ok := exec_late_ok ss; an_upd := late_upd; an_angelic := fun _ => false |}.

End ChoiceSem.

Section Adequacy.
  (* the target and the source *)
  Context {Pa2 Pa1 : Params}.
  Context {E2 B2 E1 B1 : Type -> Type}.
  Context `{FailureE -< E2} `{UBE -< E2} `{OOME -< E2}.
  Context `{FailureE -< E1} `{UBE -< E1} `{OOME -< E1}.
  Context {X2 X1 : Type}.

  Abbreviation state2 := (@state Pa2 (@mm_state Pa2 (@MemoryModelPrimitivesV Pa2))).
  Abbreviation state1 := (@state Pa1 (@mm_state Pa1 (@MemoryModelPrimitivesV Pa1))).
  Abbreviation memM2 := (@memM Pa2 (@mm_state Pa2 (@MemoryModelPrimitivesV Pa2))).
  Abbreviation memM1 := (@memM Pa1 (@mm_state Pa1 (@MemoryModelPrimitivesV Pa1))).
  Abbreviation prov2 := (@provenance (@PROV Pa2)).
  Abbreviation prov1 := (@provenance (@PROV Pa1)).
  Abbreviation tree2 := (ctree E2 B2 (state2 * X2)).
  Abbreviation tree1 := (ctree E1 B1 (state1 * X1)).

  Variable L : lrel E1 E2 (state1 * X1) (state2 * X2).
  Variable oom : forall Z, E1 Z -> Prop.
  Variable ub : forall Z, E2 Z -> Prop.
  Variable angt : forall Z, E1 Z -> Prop.
  Variable angs : forall Z, E2 Z -> Prop.

  Abbreviation sim t s := (wsim L oom ub angt angs (Active (t : tree1)) (Active (s : tree2))).

  (** ** The rules

      [run2] respects the meaning [sem2] of the choices, as a source:
      undefined behaviour and failure are cut; the state is read and
      written silently; a demonic choice may be answered in any way that
      the state allows, and an angelic one must be followed under every
      such answer. *)
  Record src_rules (sem2 : choice_sem state2 prov2)
    (run2 : memM2 X2 -> state2 -> tree2) : Prop :=
    { src_ret : forall x σ, run2 (Mret x) σ = Ret (σ, x);
      src_ub : forall s σ t, sim t (run2 (Mub s) σ);
      src_err : forall s σ t, sim t (run2 (Merr s) σ);
      src_get : forall k σ, run2 (Mget k) σ = run2 (k σ) σ;
      src_put : forall σ' k σ, run2 (Mput σ' k) σ = run2 (k tt) σ';
      src_dem : forall c k σ a t,
        ch_ok sem2 c σ a ->
        sim t (run2 (k a) (ch_upd sem2 c a σ)) -> sim t (run2 (Mchoose c k) σ);
      src_ang : forall c k σ t,
        an_angelic sem2 c = true ->
        (forall a, an_ok sem2 c σ a -> sim t (run2 (k a) (an_upd sem2 c a σ))) ->
        sim t (run2 (Mangel c k) σ);
      src_ans : forall c k σ a t,
        an_angelic sem2 c = false -> an_ok sem2 c σ a ->
        sim t (run2 (k a) (an_upd sem2 c a σ)) -> sim t (run2 (Mangel c k) σ) }.

  (** As a target: running out of memory is cut, and the choices are the
      other way round. *)
  Record tgt_rules (sem1 : choice_sem state1 prov1)
    (run1 : memM1 X1 -> state1 -> tree1) : Prop :=
    { tgt_ret : forall x σ, run1 (Mret x) σ = Ret (σ, x);
      tgt_oom : forall s σ t, sim (run1 (Moom s) σ) t;
      tgt_get : forall k σ, run1 (Mget k) σ = run1 (k σ) σ;
      tgt_put : forall σ' k σ, run1 (Mput σ' k) σ = run1 (k tt) σ';
      tgt_dem : forall c k σ t,
        (forall a, ch_ok sem1 c σ a -> sim (run1 (k a) (ch_upd sem1 c a σ)) t) ->
        sim (run1 (Mchoose c k) σ) t;
      tgt_ang : forall c k σ a t,
        an_angelic sem1 c = true -> an_ok sem1 c σ a ->
        sim (run1 (k a) (an_upd sem1 c a σ)) t -> sim (run1 (Mangel c k) σ) t;
      tgt_ans : forall c k σ t,
        an_angelic sem1 c = false ->
        (forall a, an_ok sem1 c σ a -> sim (run1 (k a) (an_upd sem1 c a σ)) t) ->
        sim (run1 (Mangel c k) σ) t }.

  (* the cuts hold the three events; used by the ways of running below *)
  Hypothesis ub_ub : forall u, ub (subevent void (ThrowUB u)).
  Hypothesis ub_failure : forall k u, ub (subevent void (Throw k u)).
  Hypothesis oom_oom : forall u, oom (subevent void (ThrowOOM u)).
  Hypothesis oom_not_ang : forall u, ~ angt (subevent void (ThrowOOM u)).

  Variable Φ : state1 -> X1 -> state2 -> X2 -> Prop.
  Hypothesis Φ_RR : forall σ1 x1 σ2 x2, Φ σ1 x1 σ2 x2 -> RR L (σ1, x1) (σ2, x2).

  Theorem mem_rel_adequate sem1 run1 sem2 run2 m1 σ1 m2 σ2 :
    tgt_rules sem1 run1 -> src_rules sem2 run2 ->
    mem_rel (A1 := ptr) (A2 := ptr) sem1 sem2 Φ m1 σ1 m2 σ2 ->
    sim (run1 m1 σ1) (run2 m2 σ2).
  Proof.
    intros TR SR.
    induction 1 as [x1 σ1 x2 σ2 HΦ | m1 σ1 s σ2 | m1 σ1 s σ2 | s σ1 m2 σ2
                   | k1 σ1 m2 σ2 _ IH | σ1' k1 σ1 m2 σ2 _ IH
                   | m1 σ1 k2 σ2 _ IH | m1 σ1 σ2' k2 σ2 _ IH
                   | c k1 σ1 m2 σ2 _ IH | m1 σ1 c k2 σ2 a Ha _ IH
                   | m1 σ1 c k2 σ2 ANG _ IH | c k1 σ1 m2 σ2 a ANG Ha _ IH
                   | c k1 σ1 m2 σ2 ANS _ IH | m1 σ1 c k2 σ2 a ANS Ha _ IH].
    - rewrite (src_ret SR), (tgt_ret TR). apply wsim_ret. now apply Φ_RR.
    - apply (src_ub SR).
    - apply (src_err SR).
    - apply (tgt_oom TR).
    - rewrite (tgt_get TR). exact IH.
    - rewrite (tgt_put TR). exact IH.
    - rewrite (src_get SR). exact IH.
    - rewrite (src_put SR). exact IH.
    - apply (tgt_dem TR); assumption.
    - eapply (src_dem SR); eassumption.
    - apply (src_ang SR); assumption.
    - eapply (tgt_ang TR); eassumption.
    - apply (tgt_ans TR); assumption.
    - eapply (src_ans SR); eassumption.
  Qed.

  (** ** The three ways of running *)

  (* a choice of the source: the branch of an answer that the state allows *)
  Ltac src_branch a Ha :=
    eapply wsim_Seq_r with (s := Active (Br _ _));
    [constructor; symmetry; apply bind_branch |];
    eapply wsim_br_r with (x := exist _ a Ha).

  (* a choice of the target: every branch *)
  Ltac tgt_branch :=
    eapply wsim_Seq_l with (t := Active (Br _ _));
    [constructor; symmetry; apply bind_branch |];
    apply wsim_br_l.

  (** The model that reads [inttoptr] by late binding, as a source. *)
  Lemma model_src `{@MemB Pa2 -< B2} :
    src_rules model_sem (memM_model (E := E2) (B := B2) (T := X2)).
  Proof.
    constructor; try reflexivity.
    - intros. cbn. unfold raiseUB, trigger_cast'. apply wsim_ub_vis, ub_ub.
    - intros. cbn. unfold raise, trigger_cast'. apply wsim_ub_vis, ub_failure.
    - intros c k σ a t Ha IH. cbn. src_branch a Ha. exact IH.
    - intros c k σ t ANG. discriminate ANG.
    - intros [] k σ a t _ (v & -> & Hv) IH. cbn in *. src_branch v Hv. exact IH.
  Qed.

  (** The model with the angel, as a source.  The relation must know that
      the event is angelic. *)
  Lemma angel_src `{@MemB Pa2 -< B2} `{@ProvE Pa2 -< E2} :
    (forall ex, angs (subevent _ (ExposedProv ex))) ->
    src_rules angel_sem (memM_angel (E := E2) (B := B2) (T := X2)).
  Proof.
    intros ANGS. constructor; try reflexivity.
    - intros. cbn. unfold raiseUB, trigger_cast'. apply wsim_ub_vis, ub_ub.
    - intros. cbn. unfold raise, trigger_cast'. apply wsim_ub_vis, ub_failure.
    - intros c k σ a t Ha IH. cbn. src_branch a Ha. exact IH.
    - intros [] k σ t _ IH. cbn in *.
      eapply wsim_Seq_r with (s := Active (Vis _ _));
        [constructor; symmetry; apply bind_trigger |].
      apply wsim_ang_r; [apply ANGS |]. intros [a Ha]. exact (IH a Ha).
    - intros c k σ a t ANS. discriminate ANS.
  Qed.

  (** The model that reads [inttoptr] by late binding, as a target. *)
  Lemma model_tgt `{@MemB Pa1 -< B1} :
    tgt_rules model_sem (memM_model (E := E1) (B := B1) (T := X1)).
  Proof.
    constructor; try reflexivity.
    - intros. cbn. unfold raiseOOM, trigger_cast'.
      apply wsim_oom; [apply oom_oom | apply oom_not_ang].
    - intros c k σ t IH. cbn. tgt_branch. intros [a Ha]. exact (IH a Ha).
    - intros c k σ a t ANG. discriminate ANG.
    - intros [] k σ t _ IH. cbn in *. tgt_branch. intros [v Hv].
      exact (IH (Datatypes.Some v) (ex_intro _ v (conj eq_refl Hv))).
  Qed.

  (** The model with the angel, as a target: one answer of the angel is
      followed.  The relation must know that the event is angelic. *)
  Lemma angel_tgt `{@MemB Pa1 -< B1} `{@ProvE Pa1 -< E1} :
    (forall ex, angt (subevent _ (ExposedProv ex))) ->
    tgt_rules angel_sem (memM_angel (E := E1) (B := B1) (T := X1)).
  Proof.
    intros ANGT. constructor; try reflexivity.
    - intros. cbn. unfold raiseOOM, trigger_cast'.
      apply wsim_oom; [apply oom_oom | apply oom_not_ang].
    - intros c k σ t IH. cbn. tgt_branch. intros [a Ha]. exact (IH a Ha).
    - intros [] k σ a t _ Ha IH. cbn in *.
      eapply wsim_Seq_l with (t := Active (Vis _ _));
        [constructor; symmetry; apply bind_trigger |].
      eapply wsim_ang_l with (x := exist _ a Ha); [apply ANGT | exact IH].
    - intros c k σ t ANS. discriminate ANS.
  Qed.

  (** The scheduler, as a target. *)
  Lemma exec_tgt {Ob : ExtObs} ss :
    tgt_rules (exec_sem ss)
      (fun m σ => out_tree (E := E1) (D := B1) (mem_run ss (X := X1) m σ)).
  Proof.
    constructor; try reflexivity.
    - intros. cbn. unfold raiseOOM, trigger_cast'.
      apply wsim_oom; [apply oom_oom | apply oom_not_ang].
    - intros c k σ t IH. exact (IH _ eq_refl).
    - intros c k σ a t ANG. discriminate ANG.
    - intros [] k σ t _ IH. cbn in *. exact (IH _ eq_refl).
  Qed.

  (** ** Adequacy *)

  (** The model refines the model. *)
  Theorem mem_rel_model `{@MemB Pa1 -< B1} `{@MemB Pa2 -< B2} m1 σ1 m2 σ2 :
    mem_rel (A1 := ptr) (A2 := ptr) model_sem model_sem Φ m1 σ1 m2 σ2 ->
    sim (memM_model m1 σ1) (memM_model m2 σ2).
  Proof. apply mem_rel_adequate; [apply model_tgt | apply model_src]. Qed.

  (** The model with the angel refines itself. *)
  Theorem mem_rel_angel `{@MemB Pa1 -< B1} `{@MemB Pa2 -< B2}
    `{@ProvE Pa1 -< E1} `{@ProvE Pa2 -< E2} m1 σ1 m2 σ2 :
    (forall ex, angt (subevent _ (ExposedProv ex))) ->
    (forall ex, angs (subevent _ (ExposedProv ex))) ->
    mem_rel (A1 := ptr) (A2 := ptr) angel_sem angel_sem Φ m1 σ1 m2 σ2 ->
    sim (memM_angel m1 σ1) (memM_angel m2 σ2).
  Proof.
    intros ANGT ANGS. apply mem_rel_adequate; [now apply angel_tgt | now apply angel_src].
  Qed.

  (** The outcome that the scheduler computes refines the model. *)
  Theorem mem_rel_exec `{@MemB Pa2 -< B2} {Ob : ExtObs} ss m1 σ1 m2 σ2 :
    mem_rel (A1 := ptr) (A2 := ptr) (exec_sem ss) model_sem Φ m1 σ1 m2 σ2 ->
    sim (out_tree (mem_run ss m1 σ1)) (memM_model m2 σ2).
  Proof.
    apply (mem_rel_adequate (run1 := fun m σ => out_tree (mem_run ss m σ)));
      [apply exec_tgt | apply model_src].
  Qed.

  (** The same two, against the model with the angel. *)
  Theorem mem_rel_angel_model `{@MemB Pa1 -< B1} `{@MemB Pa2 -< B2} `{@ProvE Pa2 -< E2}
    m1 σ1 m2 σ2 :
    (forall ex, angs (subevent _ (ExposedProv ex))) ->
    mem_rel (A1 := ptr) (A2 := ptr) model_sem angel_sem Φ m1 σ1 m2 σ2 ->
    sim (memM_model m1 σ1) (memM_angel m2 σ2).
  Proof.
    intros ANGS. apply mem_rel_adequate; [apply model_tgt | now apply angel_src].
  Qed.

  Theorem mem_rel_angel_exec `{@MemB Pa2 -< B2} `{@ProvE Pa2 -< E2} {Ob : ExtObs} ss
    m1 σ1 m2 σ2 :
    (forall ex, angs (subevent _ (ExposedProv ex))) ->
    mem_rel (A1 := ptr) (A2 := ptr) (exec_sem ss) angel_sem Φ m1 σ1 m2 σ2 ->
    sim (out_tree (mem_run ss m1 σ1)) (memM_angel m2 σ2).
  Proof.
    intros ANGS.
    apply (mem_rel_adequate (run1 := fun m σ => out_tree (mem_run ss m σ)));
      [apply exec_tgt | now apply angel_src].
  Qed.

End Adequacy.
