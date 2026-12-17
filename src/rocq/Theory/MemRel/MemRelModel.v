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

  Definition state_mem (σ : state) : memory :=
    σ.(state_memory_stack).(Memory_stack_memory).

  (** In the model: any free address, any placement the memory allows, any
      provenance not used so far. *)
  Definition model_ok (c : memC) : state -> @memCType provenance c -> Prop :=
    match c with
    | Cnext_key size align => fun σ z => key_ok (state_mem σ) size align z
    | Cplace _ size align => fun σ a => place_ok (state_mem σ) size align a
    | Cfresh_prov => fun σ p => provenance_lt σ.(state_provenance) p
    | Cexposed_prov =>
        fun σ a => exists v, a = Datatypes.Some v /\ provenance_lt σ.(state_provenance) v
    end.

  (** The state remembers the last provenance used and, for the
      provenance variable of an [inttoptr], its candidates. *)
  Definition choice_upd (c : memC) : @memCType provenance c -> state -> state :=
    match c with
    | Cfresh_prov => fun p σ => with_provenance σ p
    | Cexposed_prov =>
        fun a σ => match a with
                | Datatypes.Some v => with_prov_variable σ v
                | Datatypes.None => σ
                end
    | _ => fun _ σ => σ
    end.

  Definition model_sem : choice_sem state provenance :=
    {| ch_ok := model_ok; ch_upd := choice_upd; ch_angelic := fun _ => false |}.

  (** In the executable semantics: the answer of the scheduler. *)
  Definition exec_ok (ss : stack_sched) (c : memC)
    : state -> @memCType provenance c -> Prop :=
    match c with
    | Cnext_key size align =>
        fun σ z => z = proj1_sig (mem_answer ss (NextKey (state_mem σ) size align))
    | Cplace k size align =>
        fun σ a => a = proj1_sig (mem_answer ss (Place k (state_mem σ) size align))
    | Cfresh_prov =>
        fun σ p => p = proj1_sig (mem_answer ss (FreshProv σ.(state_provenance)))
    | Cexposed_prov =>
        fun σ a => a = Datatypes.Some
                      (proj1_sig (mem_answer ss (FreshProv σ.(state_provenance))))
    end.

  Definition exec_sem (ss : stack_sched) : choice_sem state provenance :=
    {| ch_ok := exec_ok ss; ch_upd := choice_upd; ch_angelic := fun _ => false |}.

  (** In the model with the angel: the provenance of an [inttoptr] pointer
      is that of an exposed object, or none, and the choice is the
      angel's.  The state does not change.  The other choices are those of
      [model_sem]. *)
  Definition angel_ok (c : memC) : state -> @memCType provenance c -> Prop :=
    match c with
    | Cexposed_prov => fun σ a => exposed_ok (exposed_keys σ.(state_allocs)) a
    | Cnext_key size align => model_ok (Cnext_key size align)
    | Cplace k size align => model_ok (Cplace k size align)
    | Cfresh_prov => model_ok Cfresh_prov
    end.

  Definition angel_upd (c : memC) : @memCType provenance c -> state -> state :=
    match c with
    | Cexposed_prov => fun _ σ => σ
    | Cnext_key size align => choice_upd (Cnext_key size align)
    | Cplace k size align => choice_upd (Cplace k size align)
    | Cfresh_prov => choice_upd Cfresh_prov
    end.

  Definition angel_sem : choice_sem state provenance :=
    {| ch_ok := angel_ok; ch_upd := angel_upd;
       ch_angelic := fun c => match c with Cexposed_prov => true | _ => false end |}.

End ChoiceSem.

Section Adequacy.
  (* the source and the target *)
  Context {Pa1 Pa2 : Params}.
  Context {E1 B1 E2 B2 : Type -> Type}.
  Context `{FailureE -< E1} `{UBE -< E1} `{OOME -< E1}.
  Context `{FailureE -< E2} `{UBE -< E2} `{OOME -< E2}.
  Context {X1 X2 : Type}.

  Abbreviation state1 := (@state Pa1 (@mm_state Pa1 (@MemoryModelPrimitivesV Pa1))).
  Abbreviation state2 := (@state Pa2 (@mm_state Pa2 (@MemoryModelPrimitivesV Pa2))).
  Abbreviation memM1 := (@memM Pa1 (@mm_state Pa1 (@MemoryModelPrimitivesV Pa1))).
  Abbreviation memM2 := (@memM Pa2 (@mm_state Pa2 (@MemoryModelPrimitivesV Pa2))).
  Abbreviation prov1 := (@provenance (@PROV Pa1)).
  Abbreviation prov2 := (@provenance (@PROV Pa2)).
  Abbreviation tree1 := (ctree E1 B1 (state1 * X1)).
  Abbreviation tree2 := (ctree E2 B2 (state2 * X2)).

  Variable L : lrel E2 E1 (state2 * X2) (state1 * X1).
  Variable oom : forall Z, E2 Z -> Prop.
  Variable ub : forall Z, E1 Z -> Prop.
  Variable angt : forall Z, E2 Z -> Prop.
  Variable angs : forall Z, E1 Z -> Prop.

  Abbreviation sim t s := (wsim L oom ub angt angs (Active (t : tree2)) (Active (s : tree1))).

  (** ** The rules

      [run1] respects the meaning [sem1] of the choices, as a source:
      undefined behaviour and failure are cut; the state is read and
      written silently; a demonic choice may be answered in any way that
      the state allows, and an angelic one must be followed under every
      such answer. *)
  Record src_rules (sem1 : choice_sem state1 prov1)
    (run1 : memM1 X1 -> state1 -> tree1) : Prop :=
    { src_ret : forall x σ, run1 (Mret x) σ = Ret (σ, x);
      src_ub : forall s σ t, sim t (run1 (Mub s) σ);
      src_err : forall s σ t, sim t (run1 (Merr s) σ);
      src_get : forall k σ, run1 (Mget k) σ = run1 (k σ) σ;
      src_put : forall σ' k σ, run1 (Mput σ' k) σ = run1 (k tt) σ';
      src_dem : forall c k σ a t,
        ch_angelic sem1 c = false -> ch_ok sem1 c σ a ->
        sim t (run1 (k a) (ch_upd sem1 c a σ)) -> sim t (run1 (Mchoose c k) σ);
      src_ang : forall c k σ t,
        ch_angelic sem1 c = true ->
        (forall a, ch_ok sem1 c σ a -> sim t (run1 (k a) (ch_upd sem1 c a σ))) ->
        sim t (run1 (Mchoose c k) σ) }.

  (** As a target: running out of memory is cut, and the choices are the
      other way round. *)
  Record tgt_rules (sem2 : choice_sem state2 prov2)
    (run2 : memM2 X2 -> state2 -> tree2) : Prop :=
    { tgt_ret : forall x σ, run2 (Mret x) σ = Ret (σ, x);
      tgt_oom : forall s σ t, sim (run2 (Moom s) σ) t;
      tgt_get : forall k σ, run2 (Mget k) σ = run2 (k σ) σ;
      tgt_put : forall σ' k σ, run2 (Mput σ' k) σ = run2 (k tt) σ';
      tgt_dem : forall c k σ t,
        ch_angelic sem2 c = false ->
        (forall a, ch_ok sem2 c σ a -> sim (run2 (k a) (ch_upd sem2 c a σ)) t) ->
        sim (run2 (Mchoose c k) σ) t;
      tgt_ang : forall c k σ a t,
        ch_angelic sem2 c = true -> ch_ok sem2 c σ a ->
        sim (run2 (k a) (ch_upd sem2 c a σ)) t -> sim (run2 (Mchoose c k) σ) t }.

  (* the cuts hold the three events; used by the ways of running below *)
  Hypothesis ub_ub : forall u, ub (subevent void (ThrowUB u)).
  Hypothesis ub_failure : forall u, ub (subevent void (Throw u)).
  Hypothesis oom_oom : forall u, oom (subevent void (ThrowOOM u)).
  Hypothesis oom_not_ang : forall u, ~ angt (subevent void (ThrowOOM u)).

  Variable Φ : state1 -> X1 -> state2 -> X2 -> Prop.
  Hypothesis Φ_RR : forall σ1 x1 σ2 x2, Φ σ1 x1 σ2 x2 -> RR L (σ2, x2) (σ1, x1).

  Theorem mem_rel_adequate sem1 run1 sem2 run2 m1 σ1 m2 σ2 :
    src_rules sem1 run1 -> tgt_rules sem2 run2 ->
    mem_rel (A1 := ptr) (A2 := ptr) sem1 sem2 Φ m1 σ1 m2 σ2 ->
    sim (run2 m2 σ2) (run1 m1 σ1).
  Proof.
    intros SR TR.
    induction 1 as [x1 σ1 x2 σ2 HΦ | s σ1 m2 σ2 | s σ1 m2 σ2 | m1 σ1 s σ2
                   | k1 σ1 m2 σ2 _ IH | σ1' k1 σ1 m2 σ2 _ IH
                   | m1 σ1 k2 σ2 _ IH | m1 σ1 σ2' k2 σ2 _ IH
                   | m1 σ1 c k2 σ2 DEM _ IH | c k1 σ1 m2 σ2 a DEM Ha _ IH
                   | c k1 σ1 m2 σ2 ANG _ IH | m1 σ1 c k2 σ2 a ANG Ha _ IH].
    - rewrite (src_ret SR), (tgt_ret TR). apply wsim_ret. now apply Φ_RR.
    - apply (src_ub SR).
    - apply (src_err SR).
    - apply (tgt_oom TR).
    - rewrite (src_get SR). exact IH.
    - rewrite (src_put SR). exact IH.
    - rewrite (tgt_get TR). exact IH.
    - rewrite (tgt_put TR). exact IH.
    - apply (tgt_dem TR); assumption.
    - eapply (src_dem SR); eassumption.
    - apply (src_ang SR); assumption.
    - eapply (tgt_ang TR); eassumption.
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
  Lemma model_src `{@MemB Pa1 -< B1} :
    src_rules model_sem (memM_model (E := E1) (B := B1) (T := X1)).
  Proof.
    constructor; try reflexivity.
    - intros. cbn. unfold raiseUB, trigger_cast'. apply wsim_ub_vis, ub_ub.
    - intros. cbn. unfold raise, trigger_cast'. apply wsim_ub_vis, ub_failure.
    - intros c k σ a t _ Ha IH.
      destruct c as [size align | pk size align | |]; cbn in *.
      + src_branch a Ha. exact IH.
      + src_branch a Ha. exact IH.
      + src_branch a Ha. exact IH.
      + destruct Ha as (v & -> & Hv). src_branch v Hv. exact IH.
    - intros c k σ t ANG. discriminate ANG.
  Qed.

  (** The model with the angel, as a source.  The relation must know that
      the event is angelic. *)
  Lemma angel_src `{@MemB Pa1 -< B1} `{@ProvE Pa1 -< E1} :
    (forall ex, angs (subevent _ (ExposedProv ex))) ->
    src_rules angel_sem (memM_angel (E := E1) (B := B1) (T := X1)).
  Proof.
    intros ANGS. constructor; try reflexivity.
    - intros. cbn. unfold raiseUB, trigger_cast'. apply wsim_ub_vis, ub_ub.
    - intros. cbn. unfold raise, trigger_cast'. apply wsim_ub_vis, ub_failure.
    - intros c k σ a t DEM Ha IH.
      destruct c as [size align | pk size align | |]; cbn in *; try discriminate DEM.
      + src_branch a Ha. exact IH.
      + src_branch a Ha. exact IH.
      + src_branch a Ha. exact IH.
    - intros c k σ t ANG IH.
      destruct c as [size align | pk size align | |]; cbn in *; try discriminate ANG.
      eapply wsim_Seq_r with (s := Active (Vis _ _));
        [constructor; symmetry; apply bind_trigger |].
      apply wsim_ang_r; [apply ANGS |]. intros [a Ha]. exact (IH a Ha).
  Qed.

  (** The model that reads [inttoptr] by late binding, as a target. *)
  Lemma model_tgt `{@MemB Pa2 -< B2} :
    tgt_rules model_sem (memM_model (E := E2) (B := B2) (T := X2)).
  Proof.
    constructor; try reflexivity.
    - intros. cbn. unfold raiseOOM, trigger_cast'.
      apply wsim_oom; [apply oom_oom | apply oom_not_ang].
    - intros c k σ t _ IH.
      destruct c as [size align | pk size align | |]; cbn in *.
      + tgt_branch. intros [z Hz]. exact (IH z Hz).
      + tgt_branch. intros [a Ha]. exact (IH a Ha).
      + tgt_branch. intros [p Hp]. exact (IH p Hp).
      + tgt_branch. intros [v Hv].
        exact (IH (Datatypes.Some v) (ex_intro _ v (conj eq_refl Hv))).
    - intros c k σ a t ANG. discriminate ANG.
  Qed.

  (** The scheduler, as a target. *)
  Lemma exec_tgt {Ob : ExtObs} ss :
    tgt_rules (exec_sem ss)
      (fun m σ => out_tree (E := E2) (D := B2) (mem_run ss (X := X2) m σ)).
  Proof.
    constructor; try reflexivity.
    - intros. cbn. unfold raiseOOM, trigger_cast'.
      apply wsim_oom; [apply oom_oom | apply oom_not_ang].
    - intros c k σ t _ IH.
      destruct c as [size align | pk size align | |]; cbn in *;
        exact (IH _ eq_refl).
    - intros c k σ a t ANG. discriminate ANG.
  Qed.

  (** ** Adequacy *)

  (** The model refines the model. *)
  Theorem mem_rel_model `{@MemB Pa1 -< B1} `{@MemB Pa2 -< B2} m1 σ1 m2 σ2 :
    mem_rel (A1 := ptr) (A2 := ptr) model_sem model_sem Φ m1 σ1 m2 σ2 ->
    sim (memM_model m2 σ2) (memM_model m1 σ1).
  Proof. apply mem_rel_adequate; [apply model_src | apply model_tgt]. Qed.

  (** The outcome that the scheduler computes refines the model. *)
  Theorem mem_rel_exec `{@MemB Pa1 -< B1} {Ob : ExtObs} ss m1 σ1 m2 σ2 :
    mem_rel (A1 := ptr) (A2 := ptr) model_sem (exec_sem ss) Φ m1 σ1 m2 σ2 ->
    sim (out_tree (mem_run ss m2 σ2)) (memM_model m1 σ1).
  Proof.
    apply (mem_rel_adequate (run2 := fun m σ => out_tree (mem_run ss m σ)));
      [apply model_src | apply exec_tgt].
  Qed.

  (** The same two, against the model with the angel. *)
  Theorem mem_rel_angel_model `{@MemB Pa1 -< B1} `{@ProvE Pa1 -< E1} `{@MemB Pa2 -< B2}
    m1 σ1 m2 σ2 :
    (forall ex, angs (subevent _ (ExposedProv ex))) ->
    mem_rel (A1 := ptr) (A2 := ptr) angel_sem model_sem Φ m1 σ1 m2 σ2 ->
    sim (memM_model m2 σ2) (memM_angel m1 σ1).
  Proof.
    intros ANGS. apply mem_rel_adequate; [now apply angel_src | apply model_tgt].
  Qed.

  Theorem mem_rel_angel_exec `{@MemB Pa1 -< B1} `{@ProvE Pa1 -< E1} {Ob : ExtObs} ss
    m1 σ1 m2 σ2 :
    (forall ex, angs (subevent _ (ExposedProv ex))) ->
    mem_rel (A1 := ptr) (A2 := ptr) angel_sem (exec_sem ss) Φ m1 σ1 m2 σ2 ->
    sim (out_tree (mem_run ss m2 σ2)) (memM_angel m1 σ1).
  Proof.
    intros ANGS.
    apply (mem_rel_adequate (run2 := fun m σ => out_tree (mem_run ss m σ)));
      [now apply angel_src | apply exec_tgt].
  Qed.

End Adequacy.
