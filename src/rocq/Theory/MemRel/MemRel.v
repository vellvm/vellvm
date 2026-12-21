(** * A relation on computations of the memory monad

    Two computations of [memS] are related from two states when the target
    (on the left) is matched by the source (on the right), step by step, and
    the final states and results satisfy a postcondition.  The source may
    have undefined behaviour and the target may run out of memory, whatever
    the other does.  The two computations need not have the same shape: each
    rule but those for results and failures moves one side only. *)

From Stdlib Require Import List ZArith String.

From Vellvm Require Import
  Utils
  Semantics.EOU
  Semantics.Interfaces.Memory
  Theory.EOURel.

Import ListNotations.
Import MonadNotation.

(** ** The meaning of a choice

    [memS] leaves its choices uninterpreted.  A [choice_sem] says, for one
    level of the semantics, which answers a state allows and what an answer
    does to the state.

    A choice of [memC] is demonic at every level.  A choice of [memA] is
    angelic in the model; a level that implements the model answers for
    the angel, and its answer is then a demonic choice of that level.
    [an_angelic] says which.  (The flag is to go: such a level is to be a
    translation of the computation that replaces the angel,
    notes/vellvm-refinement.md, C36.) *)
Record choice_sem (S P : Type) : Type :=
  { ch_ok      : forall c : memC, S -> @memCType P c -> Prop;
    ch_upd     : forall c : memC, @memCType P c -> S -> S;
    an_ok      : forall a : memA, S -> @memAType P a -> Prop;
    an_upd     : forall a : memA, @memAType P a -> S -> S;
    an_angelic : memA -> bool }.
Arguments ch_ok {S P}.
Arguments ch_upd {S P}.
Arguments an_ok {S P}.
Arguments an_upd {S P}.
Arguments an_angelic {S P}.

Section MemRelDef.
  Context {S1 S2 A1 A2 P1 P2 : Type}.
  Context (sem1 : choice_sem S1 P1) (sem2 : choice_sem S2 P2).

  Inductive mem_rel {X1 X2} (Φ : S1 -> X1 -> S2 -> X2 -> Prop)
    : memS S1 A1 P1 X1 -> S1 -> memS S2 A2 P2 X2 -> S2 -> Prop :=
  (* results and failures *)
  | MR_ret x1 σ1 x2 σ2 :
      Φ σ1 x1 σ2 x2 -> mem_rel Φ (Mret x1) σ1 (Mret x2) σ2
  (* the cuts: the target out of memory, undefined behaviour and failure
     of the source *)
  | MR_ub m1 σ1 s σ2   : mem_rel Φ m1 σ1 (Mub s) σ2
  | MR_err m1 σ1 s σ2  : mem_rel Φ m1 σ1 (Merr s) σ2
  | MR_oom s σ1 m2 σ2  : mem_rel Φ (Moom s) σ1 m2 σ2
  (* the state, on the target *)
  | MR_get_l k1 σ1 m2 σ2 :
      mem_rel Φ (k1 σ1) σ1 m2 σ2 -> mem_rel Φ (Mget k1) σ1 m2 σ2
  | MR_put_l σ1' k1 σ1 m2 σ2 :
      mem_rel Φ (k1 tt) σ1' m2 σ2 -> mem_rel Φ (Mput σ1' k1) σ1 m2 σ2
  (* the state, on the source *)
  | MR_get_r m1 σ1 k2 σ2 :
      mem_rel Φ m1 σ1 (k2 σ2) σ2 -> mem_rel Φ m1 σ1 (Mget k2) σ2
  | MR_put_r m1 σ1 σ2' k2 σ2 :
      mem_rel Φ m1 σ1 (k2 tt) σ2' -> mem_rel Φ m1 σ1 (Mput σ2' k2) σ2
  (* a demonic choice: every answer of the target, one of the source *)
  | MR_dem_l c k1 σ1 m2 σ2 :
      (forall a, ch_ok sem1 c σ1 a ->
            mem_rel Φ (k1 a) (ch_upd sem1 c a σ1) m2 σ2) ->
      mem_rel Φ (Mchoose c k1) σ1 m2 σ2
  | MR_dem_r m1 σ1 c k2 σ2 a :
      ch_ok sem2 c σ2 a ->
      mem_rel Φ m1 σ1 (k2 a) (ch_upd sem2 c a σ2) ->
      mem_rel Φ m1 σ1 (Mchoose c k2) σ2
  (* an angelic choice: every answer of the source, one of the target *)
  | MR_ang_r m1 σ1 c k2 σ2 :
      an_angelic sem2 c = true ->
      (forall a, an_ok sem2 c σ2 a ->
            mem_rel Φ m1 σ1 (k2 a) (an_upd sem2 c a σ2)) ->
      mem_rel Φ m1 σ1 (Mangel c k2) σ2
  | MR_ang_l c k1 σ1 m2 σ2 a :
      an_angelic sem1 c = true ->
      an_ok sem1 c σ1 a ->
      mem_rel Φ (k1 a) (an_upd sem1 c a σ1) m2 σ2 ->
      mem_rel Φ (Mangel c k1) σ1 m2 σ2
  (* an angelic choice at a level that answers for the angel: demonic *)
  | MR_ans_l c k1 σ1 m2 σ2 :
      an_angelic sem1 c = false ->
      (forall a, an_ok sem1 c σ1 a ->
            mem_rel Φ (k1 a) (an_upd sem1 c a σ1) m2 σ2) ->
      mem_rel Φ (Mangel c k1) σ1 m2 σ2
  | MR_ans_r m1 σ1 c k2 σ2 a :
      an_angelic sem2 c = false ->
      an_ok sem2 c σ2 a ->
      mem_rel Φ m1 σ1 (k2 a) (an_upd sem2 c a σ2) ->
      mem_rel Φ m1 σ1 (Mangel c k2) σ2.

  (** The form in which the operations of the memory model are specified:
      from states in [Pre], the computations are related and end in [Φ]. *)
  Definition mem_triple {X1 X2} (Pre : S1 -> S2 -> Prop)
    (m1 : memS S1 A1 P1 X1) (m2 : memS S2 A2 P2 X2)
    (Φ : S1 -> X1 -> S2 -> X2 -> Prop) : Prop :=
    forall σ1 σ2, Pre σ1 σ2 -> mem_rel Φ m1 σ1 m2 σ2.


  (** ** Structure *)

  Lemma mem_rel_mono {X1 X2} (Φ Ψ : S1 -> X1 -> S2 -> X2 -> Prop) m1 σ1 m2 σ2 :
    (forall σ1 x1 σ2 x2, Φ σ1 x1 σ2 x2 -> Ψ σ1 x1 σ2 x2) ->
    mem_rel Φ m1 σ1 m2 σ2 -> mem_rel Ψ m1 σ1 m2 σ2.
  Proof.
    intros SUB H; induction H; eauto using @mem_rel.
  Qed.

  Lemma mem_rel_bind {X1 X2 Y1 Y2}
    (Φ : S1 -> X1 -> S2 -> X2 -> Prop) (Ψ : S1 -> Y1 -> S2 -> Y2 -> Prop)
    m1 σ1 m2 σ2 (k1 : X1 -> memS S1 A1 P1 Y1) (k2 : X2 -> memS S2 A2 P2 Y2) :
    mem_rel Φ m1 σ1 m2 σ2 ->
    (forall σ1 x1 σ2 x2, Φ σ1 x1 σ2 x2 -> mem_rel Ψ (k1 x1) σ1 (k2 x2) σ2) ->
    mem_rel Ψ (memS_bind m1 k1) σ1 (memS_bind m2 k2) σ2.
  Proof.
    intros H HK; induction H; cbn; eauto using @mem_rel.
  Qed.

  (** The state: the two sides read it, or write it, together. *)
  Lemma mem_rel_get (Φ : S1 -> S1 -> S2 -> S2 -> Prop) σ1 σ2 :
    Φ σ1 σ1 σ2 σ2 -> mem_rel Φ (get : memS S1 A1 P1 S1) σ1 (get : memS S2 A2 P2 S2) σ2.
  Proof.
    intros H. apply MR_get_l, MR_get_r, MR_ret, H.
  Qed.

  Lemma mem_rel_put (Φ : S1 -> unit -> S2 -> unit -> Prop) σ1' σ1 σ2' σ2 :
    Φ σ1' tt σ2' tt -> mem_rel Φ (put σ1' : memS S1 A1 P1 unit) σ1 (put σ2' : memS S2 A2 P2 unit) σ2.
  Proof.
    intros H. apply MR_put_l, MR_put_r, MR_ret, H.
  Qed.

  (** Pure computations do not touch the state. *)
  Lemma mem_rel_lift {X1 X2} (Φ : S1 -> X1 -> S2 -> X2 -> Prop) e1 σ1 e2 σ2 :
    eou_rel (fun x1 x2 => Φ σ1 x1 σ2 x2) e1 e2 ->
    mem_rel Φ (lift e1 : memS S1 A1 P1 X1) σ1 (lift e2 : memS S2 A2 P2 X2) σ2.
  Proof.
    intros H; destruct H; cbn;
      [apply MR_ret; assumption | apply MR_ub | apply MR_err | apply MR_oom].
  Qed.

  (** ** Specifications *)

  Lemma mem_triple_mono {X1 X2} (Pre Pre' : S1 -> S2 -> Prop)
    (Φ Ψ : S1 -> X1 -> S2 -> X2 -> Prop) m1 m2 :
    (forall σ1 σ2, Pre' σ1 σ2 -> Pre σ1 σ2) ->
    (forall σ1 x1 σ2 x2, Φ σ1 x1 σ2 x2 -> Ψ σ1 x1 σ2 x2) ->
    mem_triple Pre m1 m2 Φ -> mem_triple Pre' m1 m2 Ψ.
  Proof.
    intros HP HΦ H σ1 σ2 Hσ. eapply mem_rel_mono; eauto.
  Qed.

  Lemma mem_triple_ret {X1 X2} (Pre : S1 -> S2 -> Prop)
    (Φ : S1 -> X1 -> S2 -> X2 -> Prop) x1 x2 :
    (forall σ1 σ2, Pre σ1 σ2 -> Φ σ1 x1 σ2 x2) ->
    mem_triple Pre (ret x1) (ret x2) Φ.
  Proof.
    intros H σ1 σ2 Hσ. apply MR_ret; auto.
  Qed.

  Lemma mem_triple_bind {X1 X2 Y1 Y2} (Pre : S1 -> S2 -> Prop)
    (Φ : S1 -> X1 -> S2 -> X2 -> Prop) (Ψ : S1 -> Y1 -> S2 -> Y2 -> Prop)
    m1 m2 (k1 : X1 -> memS S1 A1 P1 Y1) (k2 : X2 -> memS S2 A2 P2 Y2) :
    mem_triple Pre m1 m2 Φ ->
    (forall x1 x2, mem_triple (fun σ1 σ2 => Φ σ1 x1 σ2 x2) (k1 x1) (k2 x2) Ψ) ->
    mem_triple Pre (x <- m1 ;; k1 x) (x <- m2 ;; k2 x) Ψ.
  Proof.
    intros H HK σ1 σ2 Hσ. eapply mem_rel_bind; [now apply H |].
    intros; now apply HK.
  Qed.

  (** *** Lists

      The operations on lists, when each element keeps an invariant [I] of
      the two states. *)
  Section Lists.
    Context {X1 X2 Y1 Y2 : Type}.
    Variable I : S1 -> S2 -> Prop.
    Variable RX : X1 -> X2 -> Prop.
    Variable RY : Y1 -> Y2 -> Prop.
    Variable f1 : X1 -> memS S1 A1 P1 Y1.
    Variable f2 : X2 -> memS S2 A2 P2 Y2.

    Hypothesis Hf : forall x1 x2, RX x1 x2 ->
        mem_triple I (f1 x1) (f2 x2) (fun σ1 y1 σ2 y2 => I σ1 σ2 /\ RY y1 y2).

    Lemma mem_triple_map_monad l1 l2 :
      Forall2 RX l1 l2 ->
      mem_triple I (map_monad f1 l1) (map_monad f2 l2)
        (fun σ1 ys1 σ2 ys2 => I σ1 σ2 /\ Forall2 RY ys1 ys2).
    Proof.
      intros F; induction F; cbn.
      - apply mem_triple_ret; auto.
      - eapply mem_triple_bind; [now apply Hf |].
        intros y1 y2 σ1 σ2 [Hσ HY].
        eapply mem_rel_bind; [now apply IHF |].
        intros σ1' ys1 σ2' ys2 [Hσ' HYS]. apply MR_ret; auto.
    Qed.

    Lemma mem_triple_map_monad_acc l1 l2 :
      Forall2 RX l1 l2 ->
      mem_triple I (map_monad_acc f1 l1) (map_monad_acc f2 l2)
        (fun σ1 ys1 σ2 ys2 => I σ1 σ2 /\ Forall2 RY ys1 ys2).
    Proof.
      intros F. unfold map_monad_acc.
      assert (H : forall acc1 acc2, Forall2 RY acc1 acc2 ->
                 mem_triple I
                   ((fix loop acc l :=
                       match l with
                       | [] => ret (rev_append acc [])
                       | a::l' => b <- f1 a;; loop (b::acc) l'
                       end) acc1 l1)
                   ((fix loop acc l :=
                       match l with
                       | [] => ret (rev_append acc [])
                       | a::l' => b <- f2 a;; loop (b::acc) l'
                       end) acc2 l2)
                   (fun σ1 ys1 σ2 ys2 => I σ1 σ2 /\ Forall2 RY ys1 ys2)).
      { induction F; intros acc1 acc2 HA; cbn.
        - apply mem_triple_ret. intros σ1 σ2 Hσ. split; [exact Hσ |].
          apply Forall2_rev_append; auto.
        - eapply mem_triple_bind; [now apply Hf |].
          intros y1 y2 σ1 σ2 [Hσ HY]. apply IHF; auto. }
      apply H. constructor.
    Qed.

    Lemma mem_triple_loop_monad l1 l2 :
      Forall2 RX l1 l2 ->
      mem_triple I (loop_monad f1 l1) (loop_monad f2 l2)
        (fun σ1 _ σ2 _ => I σ1 σ2).
    Proof.
      intros F; induction F; cbn.
      - apply mem_triple_ret; auto.
      - eapply mem_triple_bind; [now apply Hf |].
        intros y1 y2 σ1 σ2 [Hσ _]. now apply IHF.
    Qed.
  End Lists.

  (** ** Worlds

      When the relation on states grows as the computation runs (a
      bijection on allocation ids, the answers given to the angel so far),
      it is indexed by a world, and the final states and results are
      related in a later one. *)
  Section Worlds.
    Context {W : Type} (ext : W -> W -> Prop) (RS : W -> S1 -> S2 -> Prop).

    Definition mem_krel {X1 X2} (RR : W -> X1 -> X2 -> Prop) (w : W)
      (m1 : memS S1 A1 P1 X1) (m2 : memS S2 A2 P2 X2) : Prop :=
      mem_triple (RS w) m1 m2
        (fun σ1 x1 σ2 x2 => exists w', ext w w' /\ RS w' σ1 σ2 /\ RR w' x1 x2).

    Hypothesis ext_refl : forall w, ext w w.
    Hypothesis ext_trans : forall w1 w2 w3, ext w1 w2 -> ext w2 w3 -> ext w1 w3.

    Lemma mem_krel_ret {X1 X2} (RR : W -> X1 -> X2 -> Prop) w x1 x2 :
      RR w x1 x2 -> mem_krel RR w (ret x1) (ret x2).
    Proof.
      intros HR. apply mem_triple_ret. intros σ1 σ2 Hσ. exists w. auto.
    Qed.

    Lemma mem_krel_mono {X1 X2} (RR RR' : W -> X1 -> X2 -> Prop) w m1 m2 :
      (forall w' x1 x2, ext w w' -> RR w' x1 x2 -> RR' w' x1 x2) ->
      mem_krel RR w m1 m2 -> mem_krel RR' w m1 m2.
    Proof.
      intros SUB. apply mem_triple_mono; [auto |].
      intros σ1 x1 σ2 x2 (w' & E & Hσ & HR). exists w'. auto.
    Qed.

    (* the continuations are related in every later world *)
    Lemma mem_krel_bind {X1 X2 Y1 Y2}
      (RX : W -> X1 -> X2 -> Prop) (RY : W -> Y1 -> Y2 -> Prop) w
      m1 m2 (k1 : X1 -> memS S1 A1 P1 Y1) (k2 : X2 -> memS S2 A2 P2 Y2) :
      mem_krel RX w m1 m2 ->
      (forall w' x1 x2, ext w w' -> RX w' x1 x2 -> mem_krel RY w' (k1 x1) (k2 x2)) ->
      mem_krel RY w (x <- m1 ;; k1 x) (x <- m2 ;; k2 x).
    Proof.
      intros H HK. eapply mem_triple_bind; [exact H |].
      intros x1 x2 σ1 σ2 (w' & E & Hσ & HR).
      eapply mem_rel_mono; [| apply (HK w' x1 x2 E HR σ1 σ2 Hσ)].
      intros σ1' y1 σ2' y2 (w'' & E' & Hσ' & HR'). exists w''. eauto.
    Qed.
  End Worlds.

End MemRelDef.

#[export] Hint Constructors mem_rel : core.

(** ** Every result of a computation

    A fact about one computation: each of its results satisfies [Q],
    whatever the state and the answers to its choices are.  The relation
    says nothing of one side alone, so what a computation returns on
    both sides (a value of a type, say) is stated with this and added
    to the postcondition ([mem_rel_returns]). *)
Section Returns.
  Context {S A P : Type}.

  Fixpoint returns {X} (Q : X -> Prop) (m : memS S A P X) : Prop :=
    match m with
    | Mret x => Q x
    | Mub _ | Merr _ | Moom _ => True
    | Mget k => forall σ, returns Q (k σ)
    | Mput _ k => returns Q (k tt)
    | Mchoose _ k => forall a, returns Q (k a)
    | Mangel _ k => forall a, returns Q (k a)
    end.

  Lemma returns_mono {X} (Q Q' : X -> Prop) (m : memS S A P X) :
    (forall x, Q x -> Q' x) -> returns Q m -> returns Q' m.
  Proof. intros H. induction m; cbn; auto. Qed.

  Lemma returns_top {X} (m : memS S A P X) : returns (fun _ => True) m.
  Proof. induction m; cbn; auto. Qed.

  Lemma returns_bind {X Y} (Q : X -> Prop) (R : Y -> Prop)
    (m : memS S A P X) (k : X -> memS S A P Y) :
    returns Q m -> (forall x, Q x -> returns R (k x)) -> returns R (x <- m ;; k x).
  Proof. intros Hm Hk. induction m; cbn in *; auto. Qed.

  Lemma returns_lift {X} (Q : X -> Prop) (c : EOU X) :
    (forall x, c = raise_ret x -> Q x) -> returns Q (lift c : memS S A P X).
  Proof. intros H. destruct c; cbn; auto. Qed.

  (* a list of results: each has the fact, and there is one for each element *)
  Lemma returns_map_monad {X Y} (Q : Y -> Prop) (f : X -> memS S A P Y) (l : list X) :
    (forall x, returns Q (f x)) ->
    returns (fun r => Forall Q r /\ length r = length l) (map_monad f l).
  Proof.
    intros H. induction l as [| x l IH]; cbn; [auto |].
    eapply returns_bind; [apply H |]. intros y Hy.
    eapply returns_bind; [exact IH |]. intros r [F L]. cbn. auto.
  Qed.
End Returns.

(* what each side returns holds of the results that are related *)
Lemma mem_rel_returns {S1 S2 A1 A2 P1 P2 X1 X2}
  (sem1 : choice_sem S1 P1) (sem2 : choice_sem S2 P2)
  (Φ : S1 -> X1 -> S2 -> X2 -> Prop) (Q1 : X1 -> Prop) (Q2 : X2 -> Prop)
  (m1 : memS S1 A1 P1 X1) σ1 (m2 : memS S2 A2 P2 X2) σ2 :
  returns Q1 m1 -> returns Q2 m2 ->
  mem_rel sem1 sem2 Φ m1 σ1 m2 σ2 ->
  mem_rel sem1 sem2 (fun σ1 x1 σ2 x2 => Φ σ1 x1 σ2 x2 /\ Q1 x1 /\ Q2 x2) m1 σ1 m2 σ2.
Proof.
  intros R1 R2 H. induction H; cbn in *; eauto 6 using mem_rel.
Qed.


