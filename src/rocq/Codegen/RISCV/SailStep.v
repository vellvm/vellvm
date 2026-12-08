(** * P18, one step: the RVM state relation and the per-class execution lemmas.

    [sail_exec] algebra (bind, exception handlers), a non-interference theorem (a run that
    touches no "data" register and no memory behaves the same on every state agreeing outside
    the data registers), the relation [Rst] between RVM and Sail states, and the execution
    lemmas for the register file and the register-register / register-immediate classes. *)

From Stdlib Require Import ZArith NArith List String Bool Lia.
From stdpp Require bitvector.definitions.
Require SailStdpp.Base SailStdpp.ConcurrencyInterfaceV2.
Require Riscv.rv64d_types Riscv.rv64d.
Import (hints) Riscv.rv64d_types.
From Vellvm Require Import Numeric.Integers.
From Vellvm.Codegen Require Import Sem.Word Sem.CMem RISCV.Instr RISCV.Machine Emit.Image
  Sail.Run RISCV.SailInst RISCV.SailBridge.
Import ListNotations.
Open Scope Z_scope.

Module T := Riscv.rv64d_types.
Module I := Riscv.rv64d_types.Interface.

(** ** [sail_exec] algebra *)

Section Algebra.
  Context {eO : Type -> Type}.

  Lemma sail_exec_bind {A B} (m : I.iMon eO A) (k : A -> I.iMon eO B) s :
    RV.sail_exec (I.iMon_bind m k) s =
    match RV.sail_exec m s with RV.SDone x s' => RV.sail_exec (k x) s' | RV.SErr e => RV.SErr e end.
  Proof.
    revert s. induction m as [x | T o k' IH]; intros s; [reflexivity|].
    cbn. destruct (RV.h_out o s); auto.
  Qed.

  Lemma sail_exec_ret {A} (x : A) s : RV.sail_exec (I.Ret (eOutcome := eO) x) s = RV.SDone x s.
  Proof. reflexivity. Qed.
End Algebra.

(** [try_catch] (hence [liftR] and [catch_early_return]) is invisible on a run that raises no
    [ExtraOutcome]: such a run is exactly one with an [SDone] result. *)
Lemma sail_exec_try_catch {A E1 E2} (m : T.Defs.monad E1 A) (h : E1 -> T.Defs.monad E2 A) s x s' :
  RV.sail_exec m s = RV.SDone x s' -> RV.sail_exec (T.Defs.try_catch m h) s = RV.SDone x s'.
Proof.
  revert s. induction m as [y | U o k IH]; intros s H; [exact H|].
  destruct o; cbn in *; try discriminate; apply IH; exact H.
Qed.

(** ** Non-interference *)

Section NI.
  Context {eO : Type -> Type} (D : T.register -> bool).

  Definition touches {U} (o : I.outcome eO U) : bool :=
    match o with
    | I.RegRead r _ | I.RegWrite r _ _ => D r
    | I.MemRead _ | I.MemWrite _ _ _ => true
    | _ => false
    end.

  (** [sail_exec], failing on any access to a data register or to memory. *)
  Fixpoint sail_exec_nd {R} (m : I.iMon eO R) (s : RV.sstate) : RV.sres R :=
    match m with
    | I.Ret x => RV.SDone x s
    | I.Next o k =>
        if touches o then RV.SErr "data access" else
        match RV.h_out o s with RV.SDone x s' => sail_exec_nd (k x) s' | RV.SErr e => RV.SErr e end
    end.

  Definition agree (s1 s2 : RV.sstate) : Prop :=
    forall r, D r = false -> RVRegs.reg_get r (RV.s_regs s1) = RVRegs.reg_get r (RV.s_regs s2).

  Lemma sail_exec_nd_sound {R} (m : I.iMon eO R) s1 s2 x s1' :
    sail_exec_nd m s1 = RV.SDone x s1' -> agree s1 s2 ->
    exists s2', RV.sail_exec m s2 = RV.SDone x s2' /\ agree s1' s2' /\
      (forall r, D r = true -> RVRegs.reg_get r (RV.s_regs s2') = RVRegs.reg_get r (RV.s_regs s2)) /\
      RV.s_mem s2' = RV.s_mem s2.
  Proof.
    revert s1 s2. induction m as [y | U o k IH]; intros s1 s2 H HA.
    - cbn in H. injection H as <- <-. exists s2. auto.
    - cbn in H |- *. destruct (touches o) eqn:Et; [discriminate|].
      destruct o; cbn in Et, H |- *; try discriminate;
        try (destruct (IH _ _ _ H HA) as (s2' & H1 & H2 & H3 & H4); eauto; fail).
      + (* RegRead *) rewrite (HA _ Et) in H.
        destruct (IH _ _ _ H HA) as (s2' & H1 & H2 & H3 & H4). eauto.
      + (* RegWrite *)
        edestruct (IH _ _ (RV.mkS (RVRegs.reg_set reg regval (RV.s_regs s2)) (RV.s_mem s2)) H)
          as (s2' & H1 & H2 & H3 & H4).
        { intros r Hr. cbn. destruct (T.register_beq r reg) eqn:Eb.
          - assert (r = reg) as ->.
            { destruct r, reg; cbn in Eb; try discriminate;
                autorewrite with register_beq_iffs in Eb; congruence. }
            now rewrite !RVRegs.get_set_same.
          - unfold RVRegs.reg_get, RVRegs.reg_set.
            rewrite !T.irrelevant_register_set by exact Eb. now apply HA. }
        exists s2'. repeat split; auto.
        intros r Hr. rewrite H3 by exact Hr. cbn. apply RVRegs.get_set_other. congruence.
  Qed.
End NI.
