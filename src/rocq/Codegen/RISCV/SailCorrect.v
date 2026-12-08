(** * P18: the RVM is refined by the Sail RV64 model.

    [machine_refines] is the simulation argument over [ITree.iter], for any state relation [R]
    that (1) lets the halting and out-of-memory tests agree and (2) has the one-step property:
    an RVM step to a state that can still run is matched by one successful Sail step. *)

From Stdlib Require Import ZArith NArith List String Bool Lia.
From Coinduction Require Import all.
From ITree Require Import ITree Eq HeterogeneousRelations Interp.TranslateFacts.
From Vellvm Require Import Numeric.Integers Utils.rutt_cutoff.
From Vellvm.Codegen Require Import Lib.Refine Sem.Events Sem.Word RISCV.Instr RISCV.Machine
  Emit.Image Sail.Embed Sail.Run RISCV.SailInst RISCV.SailBridge.
Import ITreeNotations.
Local Open Scope itree_scope.
Open Scope Z_scope.

(** The target's only cut: the out-of-memory stop of [sail_machine]. *)
Definition cutS : pred1 (ErrorE +' CgE) := sum_pred1 FF1 cut_oom.

Definition rvm_body (img : image) (ms : rvm_state) : itree CgE (rvm_state + i64) :=
  match rvm_step img ms with
  | RNext ms' => Ret (inl ms')
  | RHalt v => Ret (inr v)
  | ROom => oom "out of stack"
  | RFail m => fail m
  end.

Lemma rvm_iter img args : rvm img args = ITree.iter (rvm_body img) (rvm_init img args).
Proof. reflexivity. Qed.

(** A state whose next RVM step does not fail. *)
Definition alive (img : image) (ms : rvm_state) : Prop :=
  match rvm_step img ms with RFail _ => False | _ => True end.

Lemma rvm_step_next_pc img ms ms' :
  rvm_step img ms = RNext ms' -> pc ms <> img_halt img /\ pc ms <> img_oom img.
Proof.
  unfold rvm_step. destruct (pc ms =? img_halt img) eqn:H1; [discriminate|].
  destruct (pc ms =? img_oom img) eqn:H2; [discriminate|]. intros _. lia.
Qed.

Lemma rvm_step_halt_pc img ms v :
  rvm_step img ms = RHalt v -> pc ms = img_halt img /\ v = rget ms 10.
Proof.
  unfold rvm_step. destruct (pc ms =? img_halt img) eqn:H1.
  - intros [= <-]. split; [lia | reflexivity].
  - destruct (pc ms =? img_oom img); [discriminate|].
    destruct (fetch img (pc ms)) as [[]|]; try discriminate;
      repeat match goal with |- context [if ?b then _ else _] => destruct b end; discriminate.
Qed.

Lemma rvm_step_oom_pc img ms : rvm_step img ms = ROom -> pc ms = img_oom img.
Proof.
  unfold rvm_step. destruct (pc ms =? img_halt img); [discriminate|].
  destruct (pc ms =? img_oom img) eqn:H2; [intros _; lia|].
  destruct (fetch img (pc ms)) as [[]|]; try discriminate;
    repeat match goal with |- context [if ?b then _ else _] => destruct b end; discriminate.
Qed.

Section Sim.
  Context (img : image) (R : rvm_state -> RV.sstate -> Prop).

  Hypothesis H_obs : forall ms s, R ms s ->
    oom_of img s = (pc ms =? img_oom img) /\
    (pc ms = img_halt img -> halt_of img s = Some (to_bv (rget ms 10))) /\
    (pc ms <> img_halt img -> halt_of img s = None).

  Hypothesis H_step : forall ms s ms', R ms s -> rvm_step img ms = RNext ms' -> alive img ms' ->
    exists s', RV.sail_exec rv_step s = RV.SDone tt s' /\ R ms' s'.

  Let RR := fun (v : i64) (w : bv 64) => to_bv v = w.

  Lemma abort_left (e : CgE void) (C : cut_src void e) (k : rvm_state + i64 -> itree CgE i64) (t : itree (ErrorE +' CgE) (bv 64)) :
    ruttc cut_src cutS FF4 FF6 RR (ITree.bind (cg_abort e) k) t.
  Proof.
    unfold cg_abort. rewrite bind_bind. apply ruttc_trigger_cutl. exact C.
  Qed.

  (** The next RVM step aborts: the source is cut whatever the target does. *)
  Lemma dead_left ms ms' (t : itree (ErrorE +' CgE) (bv 64)) :
    rvm_step img ms = RNext ms' -> ~ alive img ms' ->
    ruttc cut_src cutS FF4 FF6 RR (ITree.iter (rvm_body img) ms) t.
  Proof.
    intros E D. rewrite unfold_iter. unfold rvm_body at 1. rewrite E, bind_ret_l.
    rewrite unfold_iter. unfold alive, rvm_body in *.
    destruct (rvm_step img ms') as [| | |m]; try contradiction;
      unfold oom, fail, cg_abort; rewrite !bind_bind, bind_trigger;
      rcstep; apply EqTauL; cbn; apply EqCutL; constructor.
  Qed.

  Theorem machine_refines ms s : R ms s ->
    ruttc cut_src cutS FF4 FF6 RR (ITree.iter (rvm_body img) ms)
      (RV.sail_machine rv_step (halt_of img) (oom_of img) s).
  Proof.
    revert ms s. coinduction c cih. intros ms s HR.
    destruct (H_obs _ _ HR) as (Hoom & Hhalt & Hrun).
    destruct (rvm_step img ms) as [ms'|v| |m] eqn:E.
    - destruct (rvm_step img ms') eqn:E'.
      4: apply (gfp_bchain c); apply (dead_left ms ms'); auto; unfold alive; rewrite E'; auto.
      all: destruct (H_step _ _ ms' HR E) as (s' & Hex & HR'); [unfold alive; rewrite E'; exact I|].
      all: destruct (rvm_step_next_pc _ _ _ E) as [Nh No].
      all: unfold RV.sail_machine; rewrite 2 unfold_iter;
        eapply ruttc_clo_bind_mon with (RU := sum_rel R RR);
        [ unfold rvm_body; rewrite E, Hoom, Hrun by exact Nh;
          replace (pc ms =? img_oom img) with false by lia;
          eapply ruttc_eutt_r;
          [ symmetry; rewrite (RV.sail_exec_run _ _ _ _ Hex), translate_ret, map_ret; reflexivity
          | apply ruttc_ret; constructor; exact HR' ]
        | intros [] [] REL; inversion REL; subst; constructor; first [apply cih; assumption | assumption] ].
    - destruct (rvm_step_halt_pc _ _ _ E) as [Hp ->].
      destruct (pc ms =? img_oom img) eqn:Eo.
      + apply (gfp_bchain c). unfold RV.sail_machine. rewrite (unfold_iter _ s); cbv beta; rewrite Hoom.
        unfold oom, cg_abort. rewrite !bind_bind, bind_trigger.
        rcstep; apply EqCutR; constructor; constructor.
      + unfold RV.sail_machine; rewrite 2 unfold_iter.
        eapply ruttc_clo_bind_mon with (RU := sum_rel R RR).
        * unfold rvm_body; rewrite E, Hoom, Hhalt by exact Hp.
          apply ruttc_ret; constructor; reflexivity.
        * intros [] [] REL; inversion REL; subst; constructor; first [apply cih; assumption | assumption].
    - apply (gfp_bchain c). unfold RV.sail_machine. rewrite (unfold_iter _ s); cbv beta.
      rewrite Hoom, (proj2 (Z.eqb_eq _ _) (rvm_step_oom_pc _ _ E)).
      unfold oom, cg_abort. rewrite !bind_bind, bind_trigger.
      rcstep; apply EqCutR; constructor; constructor.
    - apply (gfp_bchain c). rewrite unfold_iter. unfold rvm_body. rewrite E.
      apply abort_left; constructor.
  Qed.
End Sim.
