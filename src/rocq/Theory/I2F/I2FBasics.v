(** * Infinite to finite: first facts

    - Every value of the finite model is related to a value of the
      infinite one.  The refinement asks it of every answer that the
      environment gives the target.
    - Pure computations ([EOU]) and their embedding in trees.
    - The rules of the refinement at the signature of the denotation:
      return, bind, an event that both sides ask, a pure computation. *)

From Stdlib Require Import Program.Equality List String ZArith.

From CTree Require Import
  CTree
  Eq
  Eq.WSim
  Interp.Fold
  Interp.Recursion
  Interp.WSimInterp
  Interp.WSimRec.

From ITree Require Import
  Basics.Basics.

From Vellvm Require Import
  Theory.EOURel
  Utils
  Syntax
  Params
  Integers
  EOU
  Implementations.DataLayout
  Implementations.Provenance
  Implementations.Pointer
  Implementations.IPtrInfinite
  Implementations.IPtrFinite
  Implementations.ParamsV
  Semantics.DynamicValues
  Semantics.LLVMEvents
  Semantics.Handlers
  Semantics.Denotation
  Semantics.InterpretationStack
  Theory.Refinement.InterpRefinement
  Theory.I2F.I2FRelations
  Theory.WSimK.WSimK.

Import ListNotations.

(** Lists, element by element. *)
Lemma Forall2_total {A B} (R : A -> B -> Prop) (l : list A) :
  Forall (fun a => exists b, R a b) l -> exists l', Forall2 R l l'.
Proof.
  induction 1 as [| b l [a Ha] _ [l' IH]].
  - exists []. constructor.
  - exists (a :: l'). now constructor.
Qed.

(** ** Pure computations

    [eou_rel] (Theory/EOURel.v), under the name the statements about
    trees use. *)
Abbreviation F2I_EOU RR c c' := (eou_rel RR c c').

Section I2F.
  Variable dl : data_layout.

  Abbreviation PI := (PInf dl).
  Abbreviation PF := (PFin dl).

  (** ** Every finite value has an infinite counterpart *)

  Lemma I2F_Iptr_total (i : @iptr (@IPTR PF)) : exists z, I2F_Iptr i z.
  Proof. eexists. reflexivity. Qed.

  Lemma I2F_Addr_total (p : @ptr _ (@PTR PF)) : exists q, I2F_Addr p q.
  Proof.
    destruct p as [i pr]. exists (Integers.unsigned i, pr). split; reflexivity.
  Qed.

  Lemma I2F_memory_bit_total (b : @memory_bit PF) : exists a, I2F_memory_bit b a.
  Proof.
    destruct b as [p idx | | b].
    - destruct (I2F_Addr_total p) as [q Hq]. eexists. constructor. exact Hq.
    - eexists. constructor.
    - eexists. constructor.
  Qed.

  Lemma I2F_dvalue_bv_total {sz} (b : @dvalue_bv PF sz) :
    exists a, I2F_dvalue_bv b a.
  Proof.
    destruct b as [p idx | x | bits].
    - destruct (I2F_Addr_total p) as [q Hq]. eexists. constructor. exact Hq.
    - eexists. constructor.
    - destruct (@Forall2_total _ _ (@I2F_memory_bit dl) bits) as [bits' H].
      { apply Forall_forall. intros b _. apply I2F_memory_bit_total. }
      eexists. constructor. exact H.
  Qed.

  Lemma I2F_dvalue_base_total (b : @dvalue_base PF) :
    exists a, I2F_dvalue_base b a.
  Proof.
    destruct b.
    all: try (eexists; constructor; fail).
    - destruct (I2F_Addr_total p) as [q Hq]. eexists. constructor. exact Hq.
    - destruct (I2F_Iptr_total x) as [z Hz]. eexists. constructor. exact Hz.
    - destruct (I2F_dvalue_bv_total bv) as [a Ha]. eexists. constructor. exact Ha.
  Qed.

  Theorem I2F_dvalue_total (v : @dvalue PF) : exists w, I2F_dvalue v w.
  Proof.
    induction v using dvalue_ind.
    - destruct (I2F_dvalue_base_total dv) as [a Ha]. eexists. constructor. exact Ha.
    - destruct (@Forall2_total _ _ (@I2F_dvalue dl) fields IH) as [l H].
      eexists. constructor. exact H.
    - destruct (@Forall2_total _ _ (@I2F_dvalue dl) elts IH) as [l H].
      eexists. constructor. exact H.
  Qed.

  Corollary F2I_dvalue_total (v : @dvalue PF) : exists w, F2I_dvalue v w.
  Proof. apply I2F_dvalue_total. Qed.

  (** ** Rules, at the signature of the denotation *)

  Lemma F2I_cfg_ret {X Y} (RR : rel X Y) x y :
    RR x y -> F2I_cfg (dl := dl) RR (Ret x) (Ret y).
  Proof. intros HR. apply wsimK_ret; unit_ord. exact HR. Qed.

  Lemma F2I_cfg_bind {X Y X' Y'} (SS : rel X Y) (RR : rel X' Y')
    (t : @CFGtop PF X) (s : @CFGtop PI Y)
    (k : X -> @CFGtop PF X') (k' : Y -> @CFGtop PI Y') :
    F2I_cfg (dl := dl) SS t s ->
    (forall x y, SS x y -> F2I_cfg (dl := dl) RR (k x) (k' y)) ->
    F2I_cfg (dl := dl) RR (CTree.bind t k) (CTree.bind s k').
  Proof.
    intros HT HK. unfold F2I_cfg.
    unit_bind SS; [intros [] x y HS; now apply HK | exact HT].
  Qed.

  (* a silent step on either side, or both *)
  Lemma F2I_cfg_step {X Y} (RR : rel X Y) (t : @CFGtop PF X) (s : @CFGtop PI Y) :
    F2I_cfg (dl := dl) RR t s -> F2I_cfg (dl := dl) RR (Step t) (Step s).
  Proof. apply wsimK_step; unit_ord. Qed.

  (* an event that both sides ask *)
  Lemma F2I_cfg_vis {X Y A B} (RR : rel X Y)
    (e : @CFGEtop PF A) (f : @CFGEtop PI B)
    (k : A -> @CFGtop PF X) (k' : B -> @CFGtop PI Y) :
    Rask (L_cfg dl RR) e f ->
    (forall x, exists y, Rrcv (L_cfg dl RR) e f x y) ->
    (forall x y, Rrcv (L_cfg dl RR) e f x y -> F2I_cfg (dl := dl) RR (k x) (k' y)) ->
    F2I_cfg (dl := dl) RR (Vis e k) (Vis f k').
  Proof.
    intros HA EX HK. apply wsimK_event; unit_ord; auto.
    - intros x. destruct (EX x) as [y H]. exists y, tt. exact H.
    - intros x y [] H. now apply HK.
  Qed.

  Lemma F2I_cfg_trigger {A B} (e : @CFGEtop PF A) (f : @CFGEtop PI B) :
    Rask (L_cfg dl (@Logic.eq unit)) e f ->
    (forall x, exists y, Rrcv (L_cfg dl (@Logic.eq unit)) e f x y) ->
    F2I_cfg (dl := dl) (Rrcv (L_cfg dl (@Logic.eq unit)) e f) (CTree.trigger e) (CTree.trigger f).
  Proof.
    intros HA EX. unfold CTree.trigger. apply F2I_cfg_vis; auto.
    intros x y HXY. apply F2I_cfg_ret. exact HXY.
  Qed.

  (* a pure computation *)
  Lemma F2I_cfg_lift {X Y} (RR : rel X Y) (c : EOU X) (c' : EOU Y) :
    F2I_EOU RR c c' ->
    F2I_cfg (dl := dl) RR (EOU_to_ctree c) (EOU_to_ctree c').
  Proof.
    intros [y x HR | s m | s m | m s]; cbn.
    - apply F2I_cfg_ret. exact HR.
    - unfold raiseUB, trigger_cast'. apply wsimK_ub_vis; unit_ord. exact I.
    - unfold raise, trigger_cast'. apply wsimK_ub_vis; unit_ord. exact I.
    - unfold raiseOOM, trigger_cast'. apply wsimK_oom; unit_ord; [exact I | intros []].
  Qed.

End I2F.
