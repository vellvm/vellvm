(** * Computations of the memory monad, as trees related at a world

    [mem_rel_adequate] (Theory/MemRel/MemRelModel.v) for the simulation
    indexed by a world, at the two ways of running that the theorem of
    this directory compares.
    The target is the implementation: the model's computation read by
    [late_reading], with the table of candidates beside the state
    ([late_run], Handlers/MemoryLate.v).  The source is the model
    ([memM_angel]).  The relation on computations is [late_rel]:
    [mem_rel] with the table, in which an angelic node of the target is
    answered with a reserved provenance and the table learns of it.

    The computation does not wait for an answer of the environment, so
    its world moves once, at the result: the postcondition gives a
    later world in which the result is related, and a tree that is not
    waiting is related at every earlier world. *)

From Stdlib Require Import Program.Equality List ZArith String.
From Coinduction Require Import all.
From ITree Require Import Core.Subevent.
From CTree Require Import CTree Eq Eq.WSim Interp.Fold.
From ITree Require Import Basics.Basics.
From Vellvm Require Import
  Utils Syntax Params Semantics.EOU Semantics.DynamicValues Semantics.LLVMEvents
  Semantics.Interfaces.Memory Semantics.Implementations.Memory Semantics.Handlers.Memory
  Semantics.Handlers.MemoryLate
  Theory.EOURel Theory.MemRel.MemRel Theory.MemRel.MemRelModel Theory.MemoryInvariant.
From Vellvm Require Import Theory.WSimK.WSimK.

Import CTree.

(** ** Lockstep, without the angel

    [I2F_memS] (Theory/I2F/I2FMemS.v) less its rule for the angel's
    node: two computations that read, write and choose together.  Where
    the two readings of the angel differ a computation that asks the
    angel is not lockstep, so the rule has no place here. *)
Section Lock.
  Context {S1 S2 A1 A2 P : Type}.

  Inductive lock {X1 X2} (RS : S1 -> S2 -> Prop) (RR : X1 -> X2 -> Prop)
    : memS S1 A1 P X1 -> memS S2 A2 P X2 -> Prop :=
  | lock_ret x1 x2 : RR x1 x2 -> lock RS RR (Mret x1) (Mret x2)
  | lock_err s m1 : lock RS RR m1 (Merr s)
  | lock_ub s m1 : lock RS RR m1 (Mub s)
  | lock_oom m2 s : lock RS RR (Moom s) m2
  | lock_Mget k1 k2 :
      (forall σ1 σ2, RS σ1 σ2 -> lock RS RR (k1 σ1) (k2 σ2)) ->
      lock RS RR (Mget k1) (Mget k2)
  | lock_Mput σ1 σ2 k1 k2 :
      RS σ1 σ2 -> lock RS RR (k1 tt) (k2 tt) -> lock RS RR (Mput σ1 k1) (Mput σ2 k2)
  | lock_Mchoose c k1 k2 :
      (forall a : @memCType P c, lock RS RR (k1 a) (k2 a)) ->
      lock RS RR (Mchoose c k1) (Mchoose c k2).

  Lemma lock_mono {X1 X2} (RS : S1 -> S2 -> Prop) (RR RR' : X1 -> X2 -> Prop) m1 m2 :
    (forall x1 x2, RR x1 x2 -> RR' x1 x2) -> lock RS RR m1 m2 -> lock RS RR' m1 m2.
  Proof. intros SUB H; induction H; try solve [constructor; auto]. Qed.

  Lemma lock_lift {X1 X2} (RS : S1 -> S2 -> Prop) (RR : X1 -> X2 -> Prop)
    (m1 : EOU X1) (m2 : EOU X2) :
    eou_rel RR m1 m2 -> lock RS RR (lift m1) (lift m2).
  Proof. intros H; destruct H; cbn; constructor; auto. Qed.

  Lemma lock_bind {X1 X2 Y1 Y2} (RS : S1 -> S2 -> Prop)
    (RX : X1 -> X2 -> Prop) (RY : Y1 -> Y2 -> Prop)
    (m1 : memS S1 A1 P X1) (m2 : memS S2 A2 P X2)
    (k1 : X1 -> memS S1 A1 P Y1) (k2 : X2 -> memS S2 A2 P Y2) :
    lock RS RX m1 m2 ->
    (forall x1 x2, RX x1 x2 -> lock RS RY (k1 x1) (k2 x2)) ->
    lock RS RY (memS_bind m1 k1) (memS_bind m2 k2).
  Proof.
    intros H HK; induction H; cbn; try (constructor; eauto; fail). now apply HK.
  Qed.

  Lemma lock_get (RS : S1 -> S2 -> Prop) : lock RS RS get get.
  Proof. unfold get. constructor; intros σ1 σ2 Hσ; constructor; auto. Qed.

  Lemma lock_put (RS : S1 -> S2 -> Prop) σ1 σ2 :
    RS σ1 σ2 -> lock RS (fun (_ _ : unit) => True) (put σ1) (put σ2).
  Proof. intros Hσ; unfold put; constructor; auto; constructor; auto. Qed.

  Lemma lock_next_key (RS : S1 -> S2 -> Prop) (size align : N) :
    lock RS (@Logic.eq Z) (next_key size align) (next_key size align).
  Proof. unfold next_key, Mnext_key. constructor; intros a; constructor; auto. Qed.

  Lemma lock_place (RS : S1 -> S2 -> Prop) k (size align : N) :
    lock RS (@Logic.eq placement) (place k size align) (place k size align).
  Proof. unfold place. constructor; intros a; constructor; auto. Qed.

  Lemma lock_fresh_prov (RS : S1 -> S2 -> Prop) :
    lock RS (@Logic.eq P) (fresh_prov tt) (fresh_prov tt).
  Proof. unfold fresh_prov, Mfresh_prov. constructor; intros p; constructor; auto. Qed.

  Lemma lock_map_monad2 {X1 X2 Y1 Y2} (RS : S1 -> S2 -> Prop)
    (RX : X1 -> X2 -> Prop) (RY : Y1 -> Y2 -> Prop)
    (f1 : X1 -> memS S1 A1 P Y1) (f2 : X2 -> memS S2 A2 P Y2) :
    forall l1 l2,
      Forall2 RX l1 l2 ->
      (forall x1 x2, RX x1 x2 -> lock RS RY (f1 x1) (f2 x2)) ->
      lock RS (Forall2 RY) (map_monad f1 l1) (map_monad f2 l2).
  Proof.
    intros l1 l2 F HF; induction F; cbn.
    - do 2 constructor.
    - eapply lock_bind; [now apply HF |]. intros y1 y2 HY.
      eapply lock_bind; [exact IHF |]. intros ys1 ys2 HYs.
      constructor. constructor; auto.
  Qed.
  (** A property of the target's state that the target's computation
      keeps: every state it puts has it, if those it gets have. *)
  Fixpoint stays {X} (Q : S1 -> Prop) (m : memS S1 A1 P X) : Prop :=
    match m with
    | Mret _ | Moom _ | Mub _ | Merr _ => True
    | Mget k => forall σ, Q σ -> stays Q (k σ)
    | Mput σ k => Q σ /\ stays Q (k tt)
    | Mchoose _ k => forall a, stays Q (k a)
    | Mangel _ k => forall a, stays Q (k a)
    end.

  Lemma stays_bind {X Y} (Q : S1 -> Prop) (m : memS S1 A1 P X) (k : X -> memS S1 A1 P Y) :
    stays Q m -> (forall x, stays Q (k x)) -> stays Q (memS_bind m k).
  Proof. intros Hm Hk. induction m; cbn in *; auto. destruct Hm. auto. Qed.

  Lemma stays_lift {X} (Q : S1 -> Prop) (c : EOU X) : stays Q (lift c : memS S1 A1 P X).
  Proof. destruct c; exact I. Qed.

  Lemma lock_stays {X1 X2} (RS : S1 -> S2 -> Prop) (RR : X1 -> X2 -> Prop) (Q : S1 -> Prop)
    (m1 : memS S1 A1 P X1) (m2 : memS S2 A2 P X2) :
    lock RS RR m1 m2 -> stays Q m1 -> lock (fun σ1 σ2 => RS σ1 σ2 /\ Q σ1) RR m1 m2.
  Proof.
    intros H.
    induction H as [x1 x2 R | s m1 | s m1 | m2 s | k1 k2 Hk IH | σ1 σ2 k1 k2 R Hk IH | c k1 k2 Hk IH];
      cbn; intros St.
    - now constructor.
    - constructor.
    - constructor.
    - constructor.
    - constructor. intros s1 s2 [R Qs]. apply IH; auto.
    - destruct St. constructor; auto.
    - constructor. intros a. apply IH, St.
  Qed.

  Lemma lock_map_monad_acc {X1 X2 Y1 Y2} (RS : S1 -> S2 -> Prop)
    (RX : X1 -> X2 -> Prop) (RY : Y1 -> Y2 -> Prop)
    (f1 : X1 -> memS S1 A1 P Y1) (f2 : X2 -> memS S2 A2 P Y2) :
    forall l1 l2,
      Forall2 RX l1 l2 ->
      (forall x1 x2, RX x1 x2 -> lock RS RY (f1 x1) (f2 x2)) ->
      lock RS (Forall2 RY) (map_monad_acc f1 l1) (map_monad_acc f2 l2).
  Proof.
    intros l1 l2 F HF. unfold map_monad_acc.
    assert (H : forall acc1 acc2, Forall2 RY acc1 acc2 ->
               lock RS (Forall2 RY)
                 ((fix loop acc l :=
                     match l with
                     | [] => ret (rev_append acc [])
                     | a :: l' => b <- f1 a;; loop (b :: acc) l'
                     end) acc1 l1)
                 ((fix loop acc l :=
                     match l with
                     | [] => ret (rev_append acc [])
                     | a :: l' => b <- f2 a;; loop (b :: acc) l'
                     end) acc2 l2)).
    { induction F; intros acc1 acc2 HA; cbn.
      - constructor. apply Forall2_rev_append; auto.
      - eapply lock_bind; [now apply HF |]. intros y1 y2 HY. apply IHF. now constructor. }
    apply H. constructor.
  Qed.

  Lemma lock_loop_monad {X1 X2 Y1 Y2} (RS : S1 -> S2 -> Prop)
    (RX : X1 -> X2 -> Prop) (RY : Y1 -> Y2 -> Prop)
    (f1 : X1 -> memS S1 A1 P Y1) (f2 : X2 -> memS S2 A2 P Y2) :
    forall l1 l2,
      Forall2 RX l1 l2 ->
      (forall x1 x2, RX x1 x2 -> lock RS RY (f1 x1) (f2 x2)) ->
      lock RS (fun _ _ : unit => True) (loop_monad f1 l1) (loop_monad f2 l2).
  Proof.
    intros l1 l2 F HF; induction F; cbn.
    - constructor. exact I.
    - eapply lock_bind; [now apply HF |]. intros y1 y2 _. exact IHF.
  Qed.
End Lock.



(** ** The relation, with the table

    [mem_rel] at the two ways of running.  The table of candidates is
    beside the target's state.  It changes at one rule: an angelic node
    of the target is answered, for every provenance that the state has
    not used, with that provenance, and the table gets the objects that
    are exposed as its candidates ([reserve]). *)
Section LateRel.
  Context {Pa : Params}.
  Existing Instance MemoryModelStateV.
  Existing Instance MemoryModelPrimitivesV.

  Inductive late_rel {X1 X2} (Φ : state -> Candidates -> X1 -> state -> X2 -> Prop)
    : memM X1 -> state -> Candidates -> memM X2 -> state -> Prop :=
  | LR_ret x1 σ1 tb x2 σ2 :
      Φ σ1 tb x1 σ2 x2 -> late_rel Φ (Mret x1) σ1 tb (Mret x2) σ2
  | LR_ub m1 σ1 tb s σ2 : late_rel Φ m1 σ1 tb (Mub s) σ2
  | LR_err m1 σ1 tb s σ2 : late_rel Φ m1 σ1 tb (Merr s) σ2
  | LR_oom s σ1 tb m2 σ2 : late_rel Φ (Moom s) σ1 tb m2 σ2
  | LR_get_l k1 σ1 tb m2 σ2 :
      late_rel Φ (k1 σ1) σ1 tb m2 σ2 -> late_rel Φ (Mget k1) σ1 tb m2 σ2
  | LR_put_l σ1' k1 σ1 tb m2 σ2 :
      late_rel Φ (k1 tt) σ1' tb m2 σ2 -> late_rel Φ (Mput σ1' k1) σ1 tb m2 σ2
  | LR_get_r m1 σ1 tb k2 σ2 :
      late_rel Φ m1 σ1 tb (k2 σ2) σ2 -> late_rel Φ m1 σ1 tb (Mget k2) σ2
  | LR_put_r m1 σ1 tb σ2' k2 σ2 :
      late_rel Φ m1 σ1 tb (k2 tt) σ2' -> late_rel Φ m1 σ1 tb (Mput σ2' k2) σ2
  (* a demonic choice: every answer of the target, one of the source *)
  | LR_dem_l c k1 σ1 tb m2 σ2 :
      (forall a, choice_ok c σ1 a -> late_rel Φ (k1 a) (choice_upd c a σ1) tb m2 σ2) ->
      late_rel Φ (Mchoose c k1) σ1 tb m2 σ2
  | LR_dem_r m1 σ1 tb c k2 σ2 a :
      choice_ok c σ2 a ->
      late_rel Φ m1 σ1 tb (k2 a) (choice_upd c a σ2) ->
      late_rel Φ m1 σ1 tb (Mchoose c k2) σ2
  (* the angel of the source: every answer *)
  | LR_ang_r m1 σ1 tb c k2 σ2 :
      (forall a, angel_ok c σ2 a -> late_rel Φ m1 σ1 tb (k2 a) σ2) ->
      late_rel Φ m1 σ1 tb (Mangel c k2) σ2
  (* the answer of the target: a provenance that is reserved *)
  | LR_ans_l k1 σ1 tb m2 σ2 :
      (forall v, provenance_lt (state_provenance σ1) v ->
            late_rel Φ (k1 (Datatypes.Some v)) (with_provenance σ1 v)
              (reserve v (exposed_keys (state_allocs σ1)) tb) m2 σ2) ->
      late_rel Φ (Mangel Aexposed_prov k1) σ1 tb m2 σ2.

  Lemma late_rel_mono {X1 X2} (Φ Ψ : state -> Candidates -> X1 -> state -> X2 -> Prop)
    m1 σ1 tb m2 σ2 :
    (forall σ1 tb x1 σ2 x2, Φ σ1 tb x1 σ2 x2 -> Ψ σ1 tb x1 σ2 x2) ->
    late_rel Φ m1 σ1 tb m2 σ2 -> late_rel Ψ m1 σ1 tb m2 σ2.
  Proof. intros SUB H; induction H; eauto using @late_rel. Qed.

  Lemma late_rel_bind {X1 X2 Y1 Y2}
    (Φ : state -> Candidates -> X1 -> state -> X2 -> Prop)
    (Ψ : state -> Candidates -> Y1 -> state -> Y2 -> Prop)
    m1 σ1 tb m2 σ2 (k1 : X1 -> memM Y1) (k2 : X2 -> memM Y2) :
    late_rel Φ m1 σ1 tb m2 σ2 ->
    (forall σ1 tb x1 σ2 x2, Φ σ1 tb x1 σ2 x2 -> late_rel Ψ (k1 x1) σ1 tb (k2 x2) σ2) ->
    late_rel Ψ (memS_bind m1 k1) σ1 tb (memS_bind m2 k2) σ2.
  Proof. intros H HK; induction H; cbn; eauto using @late_rel. Qed.

  (** Two computations that read, write and choose together, under an
      invariant of the two states that the choices keep: the table
      stays. *)
  Lemma lock_late {X1 X2} (RS : state -> state -> Prop) (RR : X1 -> X2 -> Prop)
    (m1 : memM X1) (m2 : memM X2) :
    (forall c σ1 σ2 a, RS σ1 σ2 -> choice_ok c σ1 a ->
                  choice_ok c σ2 a /\ RS (choice_upd c a σ1) (choice_upd c a σ2)) ->
    lock RS RR m1 m2 ->
    forall σ1 tb σ2, RS σ1 σ2 ->
      late_rel (fun σ1' tb' x1 σ2' x2 => RS σ1' σ2' /\ tb' = tb /\ RR x1 x2) m1 σ1 tb m2 σ2.
  Proof.
    intros CH.
    induction 1 as [x1 x2 HR | s m1 | s m1 | m2 s | k1 k2 _ IH
                   | σa σb k1 k2 HS _ IH | c k1 k2 _ IH];
      intros σ1 tb σ2 Hσ.
    - apply LR_ret. auto.
    - apply LR_err.
    - apply LR_ub.
    - apply LR_oom.
    - apply LR_get_l, LR_get_r. now apply IH.
    - apply LR_put_l, LR_put_r. now apply IH.
    - apply LR_dem_l. intros a Ha. destruct (CH c _ _ a Hσ Ha) as [Ha2 Hσ'].
      eapply LR_dem_r; [exact Ha2 |]. now apply IH.
  Qed.

  (** A computation that only reads the state: it returns, with a
      result in [Q], or fails, and neither writes nor chooses.  Two
      such computations leave the two states and the table as they
      were. *)
  Fixpoint reads {X} (Q : X -> Prop) (m : memM X) : Prop :=
    match m with
    | Mret x => Q x
    | Moom _ | Mub _ | Merr _ => True
    | Mget k => forall σ, reads Q (k σ)
    | _ => False
    end.

  Lemma reads_mono {X} (Q Q' : X -> Prop) (m : memM X) :
    (forall x, Q x -> Q' x) -> reads Q m -> reads Q' m.
  Proof. intros SUB. induction m; cbn; auto. Qed.

  Lemma reads_bind {X Y} (Q : X -> Prop) (Q' : Y -> Prop) (m : memM X) (k : X -> memM Y) :
    reads Q m -> (forall x, Q x -> reads Q' (k x)) -> reads Q' (memS_bind m k).
  Proof. intros H HK. induction m; cbn in *; auto; contradiction. Qed.

  Lemma reads_lift {X} (Q : X -> Prop) (c : EOU X) :
    (forall x, c = raise_ret x -> Q x) -> reads Q (lift c).
  Proof. intros H. destruct c; cbn; auto. Qed.

  Lemma late_rel_reads {X1 X2} (Φ : state -> Candidates -> X1 -> state -> X2 -> Prop)
    (Q1 : X1 -> Prop) (Q2 : X2 -> Prop) m1 σ1 tb m2 σ2 :
    reads Q1 m1 -> reads Q2 m2 ->
    late_rel Φ m1 σ1 tb m2 σ2 ->
    late_rel (fun s1 tb' x1 s2 x2 =>
                Φ s1 tb' x1 s2 x2 /\ s1 = σ1 /\ tb' = tb /\ s2 = σ2 /\ Q1 x1 /\ Q2 x2)
      m1 σ1 tb m2 σ2.
  Proof.
    intros R1 R2 H. induction H; cbn in R1, R2; try contradiction.
    - apply LR_ret. repeat split; auto.
    - apply LR_ub.
    - apply LR_err.
    - apply LR_oom.
    - apply LR_get_l. auto.
    - apply LR_get_r. auto.
  Qed.
  (** What each side returns, added to a relation. *)
  Lemma late_rel_returns {X1 X2} (Φ : state -> Candidates -> X1 -> state -> X2 -> Prop)
    (Q1 : X1 -> Prop) (Q2 : X2 -> Prop) m1 σ1 tb m2 σ2 :
    returns Q1 m1 -> returns Q2 m2 ->
    late_rel Φ m1 σ1 tb m2 σ2 ->
    late_rel (fun s1 tb' x1 s2 x2 => Φ s1 tb' x1 s2 x2 /\ Q1 x1 /\ Q2 x2) m1 σ1 tb m2 σ2.
  Proof.
    intros R1 R2 H. induction H; cbn in R1, R2; eauto using @late_rel.
  Qed.

  (** What the target's computation does to its own state, added to a
      relation. *)
  Lemma late_rel_holds {X1 X2} (Φ : state -> Candidates -> X1 -> state -> X2 -> Prop)
    (Ψ : state -> X1 -> Prop) m1 σ1 tb m2 σ2 :
    late_rel Φ m1 σ1 tb m2 σ2 -> holds Ψ m1 σ1 ->
    late_rel (fun s1 tb' x1 s2 x2 => Φ s1 tb' x1 s2 x2 /\ Ψ s1 x1) m1 σ1 tb m2 σ2.
  Proof.
    intros H. induction H; cbn; intros Hh; eauto using @late_rel.
    apply LR_ans_l. intros v Hv. apply H0; [exact Hv |]. apply (Hh (Datatypes.Some v)).
  Qed.

  (** The target runs alone, the source has its result. *)
  Lemma late_bind_l {X1 Y1 Y2}
    (Φ : state -> Candidates -> X1 -> state -> unit -> Prop)
    (Ψ : state -> Candidates -> Y1 -> state -> Y2 -> Prop)
    m1 σ1 tb (y : Y2) σ2 (k1 : X1 -> memM Y1) :
    late_rel Φ m1 σ1 tb (Mret tt) σ2 ->
    (forall s1 tb1 x1 s2 u, Φ s1 tb1 x1 s2 u -> late_rel Ψ (k1 x1) s1 tb1 (Mret y) s2) ->
    late_rel Ψ (memS_bind m1 k1) σ1 tb (Mret y) σ2.
  Proof.
    intros H K.
    exact (@late_rel_bind _ _ _ _ Φ Ψ m1 σ1 tb (Mret tt) σ2 k1 (fun _ => Mret y) H K).
  Qed.

End LateRel.

Section AdequacyK.
  Context {Pa : Params}.
  Existing Instance MemoryModelStateV.
  Existing Instance MemoryModelPrimitivesV.
  Context {E1 B1 E2 B2 : Type -> Type}.
  Context `{FailureE -< E1} `{UBE -< E1} `{OOME -< E1} `{MemB -< B1}.
  Context `{FailureE -< E2} `{UBE -< E2} `{OOME -< E2} `{MemB -< B2} `{ProvE -< E2}.
  Context {X1 X2 W : Type}.
  Variable ext : W -> W -> Prop.
  Hypothesis ext_refl : forall w, ext w w.
  Hypothesis ext_trans : forall w1 w2 w3, ext w1 w2 -> ext w2 w3 -> ext w1 w3.
  Variable L : @klrel E1 E2 (state * (Candidates * X1)) (state * X2) W.
  Variable oom : forall Z, E1 Z -> Prop.
  Variable ub : forall Z, E2 Z -> Prop.
  Variable angt : forall Z, E1 Z -> Prop.
  Variable angs : forall Z, E2 Z -> Prop.

  Hypothesis ub_ub : forall u, ub (subevent void (ThrowUB u)).
  Hypothesis ub_failure : forall k u, ub (subevent void (Throw k u)).
  Hypothesis oom_oom : forall u, oom (subevent void (ThrowOOM u)).
  Hypothesis oom_not_ang : forall u, ~ angt (subevent void (ThrowOOM u)).
  Hypothesis ang_prov : forall ex, angs (subevent _ (ExposedProv ex)).

  Variable w : W.
  Variable Φ : state -> Candidates -> X1 -> state -> X2 -> Prop.
  Hypothesis Φ_RR : forall σ1 tb x1 σ2 x2,
      Φ σ1 tb x1 σ2 x2 -> exists w', ext w w' /\ KRR L w' (σ1, (tb, x1)) (σ2, x2).

  (** *** The implementation's way of running, node by node *)

  Abbreviation treeL X := (ctree (LateE +' E1) B1 (state * X)).

  Definition late_fin {X} (t : treeL X) (tb : Candidates) : ctree E1 B1 (state * (Candidates * X)) :=
    CTree.bind (interp_state late_h t tb)
      (fun r => Ret (fst (snd r), (fst r, snd (snd r)))).

  Lemma late_run_fin {X} (m : state -> treeL X) tb σ : late_run m tb σ ≅ late_fin (m σ) tb.
  Proof.
    unfold late_run, late_fin. cbn. upto_bind_eq. intros [tb' [σ' x]]. reflexivity.
  Qed.

  Lemma late_fin_ret {X} σ (x : X) tb : late_fin (Ret (σ, x)) tb ≅ Ret (σ, (tb, x)).
  Proof. unfold late_fin. rewrite interp_state_ret, Equ.bind_ret_l. reflexivity. Qed.

  Lemma late_fin_vis {X Z} (e : E1 Z) (k : Z -> treeL X) tb :
    late_fin (Vis (inr1 e) k) tb ≅ Vis e (fun x => Guard (late_fin (k x) tb)).
  Proof.
    unfold late_fin. rewrite interp_state_vis. cbn.
    rewrite !Equ.bind_bind, bind_trigger. step. constructor. intros x.
    rewrite Equ.bind_ret_l, Equ.bind_guard. reflexivity.
  Qed.

  Lemma late_fin_reserve {X} v ex (k : unit -> treeL X) tb :
    late_fin (Vis (inl1 (Reserve v ex)) k) tb ≅ Guard (late_fin (k tt) (reserve v ex tb)).
  Proof.
    unfold late_fin. rewrite interp_state_vis. cbn.
    rewrite Equ.bind_ret_l, Equ.bind_guard. reflexivity.
  Qed.

  Lemma late_fin_br {X Z} (c : B1 Z) (k : Z -> treeL X) tb :
    late_fin (Br c k) tb ≅ Br c (fun x => Guard (late_fin (k x) tb)).
  Proof.
    unfold late_fin. rewrite interp_state_br. cbn. rewrite ?Equ.bind_bind, ?bind_branch, ?Equ.bind_br.
    step. constructor. intros x. rewrite Equ.bind_guard. reflexivity.
  Qed.

  Abbreviation runL m tb σ := (late_run (memM_tree late_reading m) tb σ).

  Abbreviation simK t s :=
    (wsimK ext L oom ub angt angs w (Active (t : ctree E1 B1 (state * (Candidates * X1))))
       (Active (s : ctree E2 B2 (state * X2)))).

  Ltac tgt EQ := eapply wsimK_Seq_l; [apply equ_Seq_active; symmetry; EQ |].

  (** The implementation refines the model, at a world. *)
  Theorem late_rel_adequateK m1 σ1 tb m2 σ2 :
    late_rel Φ m1 σ1 tb m2 σ2 -> simK (runL m1 tb σ1) (memM_angel m2 σ2).
  Proof.
    induction 1 as [x1 σ1 tb x2 σ2 HΦ | m1 σ1 tb s σ2 | m1 σ1 tb s σ2 | s σ1 tb m2 σ2
                   | k1 σ1 tb m2 σ2 _ IH | σ1' k1 σ1 tb m2 σ2 _ IH
                   | m1 σ1 tb k2 σ2 _ IH | m1 σ1 tb σ2' k2 σ2 _ IH
                   | c k1 σ1 tb m2 σ2 _ IH | m1 σ1 tb c k2 σ2 a Ha _ IH
                   | m1 σ1 tb c k2 σ2 _ IH | k1 σ1 tb m2 σ2 _ IH].
    - destruct (Φ_RR HΦ) as (w' & EX & HR).
      tgt ltac:(etransitivity; [apply late_run_fin | apply late_fin_ret]).
      eapply wsimK_earlier; [exact ext_trans | exact EX |].
      apply wsimK_ret; [exact ext_refl | exact HR].
    - cbn. unfold raiseUB, trigger_cast'. apply wsimK_ub_vis, ub_ub.
    - cbn. unfold raise, trigger_cast'. apply wsimK_ub_vis, ub_failure.
    - tgt ltac:(etransitivity; [apply late_run_fin | cbn; unfold raiseOOM, trigger_cast'; apply late_fin_vis]).
      apply wsimK_oom; [apply oom_oom | apply oom_not_ang].
    - exact IH.
    - exact IH.
    - exact IH.
    - exact IH.
    - tgt ltac:(etransitivity; [apply late_run_fin |]; cbn;
                etransitivity; [unfold late_fin; rewrite bind_branch; reflexivity |];
                apply late_fin_br).
      apply wsimK_br_l. intros [a Ha]. apply wsimK_guard_l.
      tgt ltac:(symmetry; apply late_run_fin). exact (IH a Ha).
    - cbn. eapply wsimK_Seq_r with (s := Active (Br _ _));
        [constructor; symmetry; apply bind_branch |].
      eapply wsimK_br_r with (x := exist _ a Ha). exact IH.
    - destruct c. cbn in *.
      eapply wsimK_Seq_r with (s := Active (Vis _ _));
        [constructor; symmetry; apply bind_trigger |].
      apply wsimK_ang_r; [apply ang_prov |]. intros [a Ha]. exact (IH a Ha).
    - tgt ltac:(etransitivity; [apply late_run_fin |]; cbn;
                etransitivity; [unfold late_fin; rewrite bind_branch; reflexivity |];
                apply late_fin_br).
      apply wsimK_br_l. intros [v Hv]. apply wsimK_guard_l. cbn.
      tgt ltac:(etransitivity; [unfold late_fin; rewrite bind_trigger; reflexivity |];
                apply late_fin_reserve).
      apply wsimK_guard_l.
      tgt ltac:(symmetry; apply late_run_fin). exact (IH v Hv).
  Qed.
End AdequacyK.
