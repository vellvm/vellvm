(** * A relation on computations of the memory monad

    Two computations of [memS] are related from two states when the target
    (on the right) is matched by the source (on the left), step by step, and
    the final states and results satisfy a postcondition.  The source may
    have undefined behaviour and the target may run out of memory, whatever
    the other does.  The two computations need not have the same shape: each
    rule but those for results and failures moves one side only. *)

From Stdlib Require Import List ZArith String.

From Vellvm Require Import
  Utils
  Semantics.EOU
  Semantics.Interfaces.Memory.

Import ListNotations.
Import MonadNotation.

(** ** The meaning of a choice

    [memS] leaves its choices uninterpreted.  A [choice_sem] says, for one
    level of the semantics, which answers a state allows, what an answer
    does to the state, and who makes the choice. *)
Record choice_sem (S P : Type) : Type :=
  { ch_ok      : forall c : memC, S -> @memCType P c -> Prop;
    ch_upd     : forall c : memC, @memCType P c -> S -> S;
    ch_angelic : memC -> bool }.
Arguments ch_ok {S P}.
Arguments ch_upd {S P}.
Arguments ch_angelic {S P}.

Section MemRelDef.
  Context {S1 S2 A1 A2 P1 P2 : Type}.
  Context (sem1 : choice_sem S1 P1) (sem2 : choice_sem S2 P2).

  Inductive mem_rel {X1 X2} (Φ : S1 -> X1 -> S2 -> X2 -> Prop)
    : memS S1 A1 P1 X1 -> S1 -> memS S2 A2 P2 X2 -> S2 -> Prop :=
  (* results and failures *)
  | MR_ret x1 σ1 x2 σ2 :
      Φ σ1 x1 σ2 x2 -> mem_rel Φ (Mret x1) σ1 (Mret x2) σ2
  (* the cuts: undefined behaviour and failure of the source, the target
     out of memory *)
  | MR_ub s σ1 m2 σ2   : mem_rel Φ (Mub s) σ1 m2 σ2
  | MR_err s σ1 m2 σ2  : mem_rel Φ (Merr s) σ1 m2 σ2
  | MR_oom m1 σ1 s σ2  : mem_rel Φ m1 σ1 (Moom s) σ2
  (* the state, on the source *)
  | MR_get_l k1 σ1 m2 σ2 :
      mem_rel Φ (k1 σ1) σ1 m2 σ2 -> mem_rel Φ (Mget k1) σ1 m2 σ2
  | MR_put_l σ1' k1 σ1 m2 σ2 :
      mem_rel Φ (k1 tt) σ1' m2 σ2 -> mem_rel Φ (Mput σ1' k1) σ1 m2 σ2
  (* the state, on the target *)
  | MR_get_r m1 σ1 k2 σ2 :
      mem_rel Φ m1 σ1 (k2 σ2) σ2 -> mem_rel Φ m1 σ1 (Mget k2) σ2
  | MR_put_r m1 σ1 σ2' k2 σ2 :
      mem_rel Φ m1 σ1 (k2 tt) σ2' -> mem_rel Φ m1 σ1 (Mput σ2' k2) σ2
  (* a demonic choice: every answer of the target, one of the source *)
  | MR_dem_r m1 σ1 c k2 σ2 :
      ch_angelic sem2 c = false ->
      (forall a, ch_ok sem2 c σ2 a ->
            mem_rel Φ m1 σ1 (k2 a) (ch_upd sem2 c a σ2)) ->
      mem_rel Φ m1 σ1 (Mchoose c k2) σ2
  | MR_dem_l c k1 σ1 m2 σ2 a :
      ch_angelic sem1 c = false ->
      ch_ok sem1 c σ1 a ->
      mem_rel Φ (k1 a) (ch_upd sem1 c a σ1) m2 σ2 ->
      mem_rel Φ (Mchoose c k1) σ1 m2 σ2
  (* an angelic choice: every answer of the source, one of the target *)
  | MR_ang_l c k1 σ1 m2 σ2 :
      ch_angelic sem1 c = true ->
      (forall a, ch_ok sem1 c σ1 a ->
            mem_rel Φ (k1 a) (ch_upd sem1 c a σ1) m2 σ2) ->
      mem_rel Φ (Mchoose c k1) σ1 m2 σ2
  | MR_ang_r m1 σ1 c k2 σ2 a :
      ch_angelic sem2 c = true ->
      ch_ok sem2 c σ2 a ->
      mem_rel Φ m1 σ1 (k2 a) (ch_upd sem2 c a σ2) ->
      mem_rel Φ m1 σ1 (Mchoose c k2) σ2.

  (** The form in which the operations of the memory model are specified:
      from states in [Pre], the computations are related and end in [Φ]. *)
  Definition mem_triple {X1 X2} (Pre : S1 -> S2 -> Prop)
    (m1 : memS S1 A1 P1 X1) (m2 : memS S2 A2 P2 X2)
    (Φ : S1 -> X1 -> S2 -> X2 -> Prop) : Prop :=
    forall σ1 σ2, Pre σ1 σ2 -> mem_rel Φ m1 σ1 m2 σ2.

  (** ** Worlds

      When the relation on states grows as the computation runs (a
      bijection on allocation ids, the answers given to the angel so far),
      it is indexed by a world, and results are related in a later one. *)
  Section Worlds.
    Context {W : Type} (ext : W -> W -> Prop) (RS : W -> S1 -> S2 -> Prop).

    Definition mem_krel {X1 X2} (RR : W -> X1 -> X2 -> Prop) (w : W)
      (m1 : memS S1 A1 P1 X1) (m2 : memS S2 A2 P2 X2) : Prop :=
      forall w', ext w w' ->
        mem_triple (RS w') m1 m2
          (fun σ1 x1 σ2 x2 =>
             exists w'', ext w' w'' /\ RS w'' σ1 σ2 /\ RR w'' x1 x2).
  End Worlds.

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

End MemRelDef.

#[export] Hint Constructors mem_rel : core.
