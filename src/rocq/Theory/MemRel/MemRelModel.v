(** * Adequacy of the relation on memory computations

    [mem_rel] is a statement about terms of the memory monad.  Here: what
    it gives for the trees.  Two computations related by [mem_rel], under
    the meaning that the model gives to the choices ([model_sem]), have
    trees related by [wsim]; and when the target's choices are those of
    the scheduler ([exec_sem]), the outcome that the scheduler computes
    refines the tree of the source.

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

End ChoiceSem.

Section Adequacy.
  (* the source and the target *)
  Context {Pa1 Pa2 : Params}.
  Context {E1 B1 E2 B2 : Type -> Type}.
  Context `{FailureE -< E1} `{UBE -< E1} `{OOME -< E1} `{@MemB Pa1 -< B1}.
  Context `{FailureE -< E2} `{UBE -< E2} `{OOME -< E2}.
  Context {X1 X2 : Type}.

  Abbreviation state1 := (@state Pa1 (@mm_state Pa1 (@MemoryModelPrimitivesV Pa1))).
  Abbreviation state2 := (@state Pa2 (@mm_state Pa2 (@MemoryModelPrimitivesV Pa2))).

  Variable L : lrel E2 E1 (state2 * X2) (state1 * X1).
  Variable oom : forall Z, E2 Z -> Prop.
  Variable ub : forall Z, E1 Z -> Prop.
  Variable angt : forall Z, E2 Z -> Prop.
  Variable angs : forall Z, E1 Z -> Prop.

  (* the cuts hold the three events *)
  Hypothesis ub_ub : forall u, ub (subevent void (ThrowUB u)).
  Hypothesis ub_failure : forall u, ub (subevent void (Throw u)).
  Hypothesis oom_oom : forall u, oom (subevent void (ThrowOOM u)).
  Hypothesis oom_not_ang : forall u, ~ angt (subevent void (ThrowOOM u)).

  Variable Φ : state1 -> X1 -> state2 -> X2 -> Prop.
  Hypothesis Φ_RR : forall σ1 x1 σ2 x2, Φ σ1 x1 σ2 x2 -> RR L (σ2, x2) (σ1, x1).

  (* a choice of the source: the branch of an answer that the state allows *)
  Ltac src_branch a Ha :=
    eapply wsim_Seq_r with (s := Active (Br _ _));
    [constructor; symmetry; apply bind_branch |];
    eapply wsim_br_r with (x := exist _ a Ha).

  (** The model refines the model. *)
  Theorem mem_rel_model `{@MemB Pa2 -< B2} m1 σ1 m2 σ2 :
    mem_rel (A1 := ptr) (A2 := ptr) model_sem model_sem Φ m1 σ1 m2 σ2 ->
    wsim L oom ub angt angs
      (Active (memM_model (E := E2) (B := B2) m2 σ2))
      (Active (memM_model (E := E1) (B := B1) m1 σ1)).
  Proof.
    induction 1 as [x1 σ1 x2 σ2 HΦ | s σ1 m2 σ2 | s σ1 m2 σ2 | m1 σ1 s σ2
                   | k1 σ1 m2 σ2 _ IH | σ1' k1 σ1 m2 σ2 _ IH
                   | m1 σ1 k2 σ2 _ IH | m1 σ1 σ2' k2 σ2 _ IH
                   | m1 σ1 c k2 σ2 _ _ IH | c k1 σ1 m2 σ2 a _ Ha _ IH
                   | c k1 σ1 m2 σ2 ANG | m1 σ1 c k2 σ2 a ANG];
      try discriminate ANG.
    - cbn. apply wsim_ret. now apply Φ_RR.
    - cbn. unfold raiseUB, trigger_cast'. apply wsim_ub_vis, ub_ub.
    - cbn. unfold raise, trigger_cast'. apply wsim_ub_vis, ub_failure.
    - destruct m1; cbn; unfold raiseOOM, trigger_cast';
        (apply wsim_oom; [apply oom_oom | apply oom_not_ang]).
    - exact IH.
    - exact IH.
    - exact IH.
    - exact IH.
    - destruct c as [size align | pk size align | |]; cbn in *.
      + eapply wsim_Seq_l with (t := Active (Br _ _));
          [constructor; symmetry; apply bind_branch |].
        apply wsim_br_l. intros [z Hz]. exact (IH z Hz).
      + eapply wsim_Seq_l with (t := Active (Br _ _));
          [constructor; symmetry; apply bind_branch |].
        apply wsim_br_l. intros [a Ha]. exact (IH a Ha).
      + eapply wsim_Seq_l with (t := Active (Br _ _));
          [constructor; symmetry; apply bind_branch |].
        apply wsim_br_l. intros [p Hp]. exact (IH p Hp).
      + eapply wsim_Seq_l with (t := Active (Br _ _));
          [constructor; symmetry; apply bind_branch |].
        apply wsim_br_l. intros [v Hv].
        exact (IH (Datatypes.Some v) (ex_intro _ v (conj eq_refl Hv))).
    - destruct c as [size align | pk size align | |]; cbn in *.
      + src_branch a Ha. exact IH.
      + src_branch a Ha. exact IH.
      + src_branch a Ha. exact IH.
      + destruct Ha as (v & -> & Hv). src_branch v Hv. exact IH.
  Qed.

  (** The outcome that the scheduler computes refines the model. *)
  Theorem mem_rel_exec {Ob : ExtObs} {D2 : Type -> Type} ss m1 σ1 m2 σ2 :
    mem_rel (A1 := ptr) (A2 := ptr) model_sem (exec_sem ss) Φ m1 σ1 m2 σ2 ->
    wsim L oom ub angt angs
      (Active (out_tree (E := E2) (D := D2) (mem_run ss m2 σ2)))
      (Active (memM_model (E := E1) (B := B1) m1 σ1)).
  Proof.
    induction 1 as [x1 σ1 x2 σ2 HΦ | s σ1 m2 σ2 | s σ1 m2 σ2 | m1 σ1 s σ2
                   | k1 σ1 m2 σ2 _ IH | σ1' k1 σ1 m2 σ2 _ IH
                   | m1 σ1 k2 σ2 _ IH | m1 σ1 σ2' k2 σ2 _ IH
                   | m1 σ1 c k2 σ2 _ _ IH | c k1 σ1 m2 σ2 a _ Ha _ IH
                   | c k1 σ1 m2 σ2 ANG | m1 σ1 c k2 σ2 a ANG];
      try discriminate ANG.
    - cbn. apply wsim_ret. now apply Φ_RR.
    - cbn. unfold raiseUB, trigger_cast'. apply wsim_ub_vis, ub_ub.
    - cbn. unfold raise, trigger_cast'. apply wsim_ub_vis, ub_failure.
    - cbn. unfold raiseOOM, trigger_cast'.
      apply wsim_oom; [apply oom_oom | apply oom_not_ang].
    - exact IH.
    - exact IH.
    - exact IH.
    - exact IH.
    - destruct c as [size align | pk size align | |]; cbn in *;
        exact (IH _ eq_refl).
    - destruct c as [size align | pk size align | |]; cbn in *.
      + src_branch a Ha. exact IH.
      + src_branch a Ha. exact IH.
      + src_branch a Ha. exact IH.
      + destruct Ha as (v & -> & Hv). src_branch v Hv. exact IH.
  Qed.

End Adequacy.
