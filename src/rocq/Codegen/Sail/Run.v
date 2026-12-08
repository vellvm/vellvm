(** * Running Sail instruction-monad code on a concrete state.

    [sail_exec] is the executable (fuelless, structural) interpreter used by [vm_compute];
    [sail_run] is the interaction-tree interpreter used by proofs; [sail_exec_run] relates them.
    One functor over the coq-sail V2 module types plus a register store. *)

From Stdlib Require Import String ZArith NArith.
From ITree Require Import ITree Eq.Eqit Events.State Events.StateFacts.
From stdpp Require bitvector.definitions.
Require SailStdpp.ConcurrencyInterfaceV2.
From Vellvm.Codegen Require Import Sem.Events Sail.Embed.
Import ITreeNotations.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Abbreviation bv := stdpp.bitvector.definitions.bv.
Abbreviation Z_to_bv := stdpp.bitvector.definitions.Z_to_bv.
Abbreviation bv_unsigned := stdpp.bitvector.definitions.bv_unsigned.

(** The register store of a generated model, with the two get-set laws. *)
Module Type RegStore (A : SailStdpp.ConcurrencyInterfaceV2.Arch).
  Parameter regstate : Type.
  Parameter reg_get : forall r : A.reg, regstate -> A.reg_type r.
  Parameter reg_set : forall r : A.reg, A.reg_type r -> regstate -> regstate.
  Parameter get_set_same : forall r v s, reg_get r (reg_set r v s) = v.
  Parameter get_set_other : forall r r' v s, r <> r' -> reg_get r (reg_set r' v s) = reg_get r s.
End RegStore.

Module Run (A : SailStdpp.ConcurrencyInterfaceV2.Arch)
           (I : SailStdpp.ConcurrencyInterfaceV2.InterfaceT A)
           (RS : RegStore A).

Module Export E := Embed.Embed A I.

Record sstate := mkS { s_regs : RS.regstate; s_mem : Z -> bv 8 }.

(** Little-endian, untagged memory. *)
Fixpoint read_bytes (m : Z -> bv 8) (a : Z) (n : nat) : Z :=
  match n with
  | O => 0
  | S n => bv_unsigned (m a) + 256 * read_bytes m (a + 1) n
  end.

Fixpoint write_bytes (m : Z -> bv 8) (a : Z) (n : nat) (x : Z) : Z -> bv 8 :=
  match n with
  | O => m
  | S n => let m' := write_bytes m (a + 1) n (x / 256) in
           fun a' => if Z.eqb a' a then Z_to_bv 8 x else m' a'
  end.

Definition mr_addr (mr : I.MemReq.t) : Z := bv_unsigned (I.MemReq.address mr).

Inductive sres (R : Type) := SDone (x : R) (s : sstate) | SErr (msg : string).
Arguments SDone {R}. Arguments SErr {R}.

Section Exec.
  Context {eO : Type -> Type}.

  (** One outcome on the state: the single source of truth for [sail_exec] and [h_sail]. *)
  Definition h_out {T} (o : I.outcome eO T) (s : sstate) : sres T :=
    match o in I.outcome _ T return sres T with
    | I.RegRead r _ => SDone (RS.reg_get r (s_regs s)) s
    | I.RegWrite r _ v => SDone tt (mkS (RS.reg_set r v (s_regs s)) (s_mem s))
    | I.MemRead mr =>
        SDone (inl (Z_to_bv _ (read_bytes (s_mem s) (mr_addr mr) (N.to_nat (I.MemReq.size mr))),
                    Z_to_bv _ 0)) s
    | I.MemWrite mr v _ =>
        SDone (inl None)
          (mkS (s_regs s) (write_bytes (s_mem s) (mr_addr mr) (N.to_nat (I.MemReq.size mr)) (bv_unsigned v)))
    | I.MemAddressAnnounce _ | I.InstrAnnounce _ | I.BranchAnnounce _ _ | I.Barrier _
    | I.CacheOp _ | I.TlbOp _ | I.TakeException _ | I.ReturnException
    | I.TranslationStart _ | I.TranslationEnd _ | I.CycleCount | I.Message _ => SDone tt s
    | I.GetCycleCount => SDone 0 s
    | I.ExtraOutcome _ => SErr "uncaught exception"
    | I.GenericFail msg => SErr msg
    | I.Choose _ => SErr "nondeterministic choice"
    | I.Discard => SErr "discard"
    end.

  Fixpoint sail_exec {R} (m : I.iMon eO R) (s : sstate) : sres R :=
    match m with
    | I.Ret x => SDone x s
    | I.Next o k => match h_out o s with SDone x s' => sail_exec (k x) s' | SErr msg => SErr msg end
    end.

  Definition h_sail : I.outcome eO ~> Monads.stateT sstate (itree ErrorE) :=
    fun _ o s => match h_out o s with SDone x s' => Ret (s', x) | SErr msg => sfail msg end.

  Definition h_all : ErrorE +' I.outcome eO ~> Monads.stateT sstate (itree ErrorE) :=
    case_ pure_state h_sail.

  Definition sail_run {R} (m : I.iMon eO R) (s : sstate) : itree ErrorE (sstate * R) :=
    interp_state h_all (embed m) s.

  Lemma sail_exec_run {R} (m : I.iMon eO R) s x s' :
    sail_exec m s = SDone x s' -> sail_run m s ≈ Ret (s', x).
  Proof.
    revert s. induction m as [y | T o k IH]; intros s H; unfold sail_run; cbn in *.
    - inversion H; subst. rewrite interp_state_ret. reflexivity.
    - destruct o; cbn in H; try discriminate;
        rewrite interp_state_vis; cbn; unfold h_sail; cbn;
        rewrite bind_ret_l, tau_eutt; exact (IH _ _ H).
  Qed.

  (** The machine: stop with [CgOOM] or the halting value, else run one step. *)
  Definition sail_machine (step : I.iMon eO unit) (halted : sstate -> option (bv 64))
      (is_oom : sstate -> bool) : sstate -> itree (ErrorE +' CgE) (bv 64) :=
    ITree.iter (fun s =>
      if is_oom s then oom "out of stack" else
      match halted s with
      | Some v => Ret (inr v)
      | None => ITree.map (fun '(s', _) => inl s') (translate inl1 (sail_run step s))
      end).
End Exec.

End Run.
