(** * Definitions and leaf lemmas for [Source/Adequacy.v].

    The source side of a function body is a VeLLVM [CFGtop] tree [X] read
    through [LBT X s]: intrinsics as [interp_intrinsics] does, every other
    event by [interp_vellvm_h] on the fused state [s], and each call left as
    an event [DSCall c s] that carries the caller's state and whose answer
    carries a small copy ([sfused]) of the callee's final state
    (see [AdequacyLib.interp_state_mrec_split]). *)

From Stdlib Require Import ZArith List String Program.
From Coinduction Require Import all.
From ITree Require Import ITree Eq Events.State Events.StateFacts InterpFacts TranslateFacts Interp.Recursion
  HeterogeneousRelations.
From ExtLib Require Import Structures.Maps.
From Vellvm Require Import
  Utils Syntax Params EOU VellvmIntegers Operations
  Semantics.LLVMEvents Semantics.DynamicValues Semantics.Attributes
  Semantics.Denotation Semantics.InterpretationStack Semantics.TopLevel
  Semantics.IntrinsicsDefinitions Semantics.Libraries
  Interfaces.Memory Implementations.Memory Handlers
  Utils.rutt_cutoff Theory.I2F.Refinement Theory.I2F.I2F_denotation.
From Vellvm.Codegen Require Import Sem.Events Lib.StateMrec Source.AdequacyLib Source.LMach.
Import ListNotations ITreeNotations.
Import ITree.Basics.Basics.Monads.
Local Open Scope itree_scope.

Section Defs.
  Context {Pa : Params}.
  Existing Instance MemoryModelPrimitivesV.

  (** ** A small-universe copy of [FusedS] (see the header of [LMach]). *)
  Inductive rtree (A : Type) :=
  | RLeaf
  | RNode (l : rtree A) (k : raw_id) (e : A) (r : rtree A) (h : Z).
  Arguments RLeaf {A}.
  Arguments RNode {A}.

  Fixpoint to_rtree {A} (t : RM.Raw.tree A) : rtree A :=
    match t with
    | RM.Raw.Leaf => RLeaf
    | RM.Raw.Node l k e r h => RNode (to_rtree l) k e (to_rtree r) h
    end.
  Fixpoint of_rtree {A} (s : rtree A) : RM.Raw.tree A :=
    match s with
    | RLeaf => RM.Raw.Leaf _
    | RNode l k e r h => RM.Raw.Node (of_rtree l) k e (of_rtree r) h
    end.
  Lemma of_to_rtree {A} (t : RM.Raw.tree A) : of_rtree (to_rtree t) = t.
  Proof. induction t; cbn; congruence. Qed.

  Definition rsmap A := { s : rtree A | RM.Raw.bst (of_rtree s) }.
  Definition to_rsmap {A} (m : RM.t A) : rsmap A :=
    exist _ (to_rtree (RM.this m))
      (eq_rect _ (@RM.Raw.bst A) (RM.is_bst m) _ (eq_sym (of_to_rtree _))).
  Definition of_rsmap {A} (s : rsmap A) : RM.t A := RM.Bst (proj2_sig s).
  Lemma of_to_rsmap {A} (m : RM.t A) : of_rsmap (to_rsmap m) = m.
  Proof.
    destruct m as [t p]; unfold of_rsmap, to_rsmap; cbn.
    generalize (of_to_rtree t); generalize (of_rtree (to_rtree t)).
    intros t' e; subst t'; reflexivity.
  Qed.

  Definition sframe := (rsmap dvalue * option dvalue * option string)%type.
  Definition to_sframe (f : stack_frame) : sframe :=
    (to_rsmap (stack_vars f), stack_exc f, stack_loc f).
  Definition of_sframe (f : sframe) : stack_frame :=
    let '(l, e, c) := f in Build_stack_frame (of_rsmap l) e c.
  Lemma of_to_sframe f : of_sframe (to_sframe f) = f.
  Proof. destruct f; cbn; now rewrite of_to_rsmap. Qed.

  Definition sfused := (sstate * ((sframe * list sframe) * rsmap dvalue))%type.
  Definition to_sf (s : FusedS) : sfused :=
    let '(m, ((f, stk), g)) := s in (to_sstate m, ((to_sframe f, List.map to_sframe stk), to_rsmap g)).
  Definition of_sf (s : sfused) : FusedS :=
    let '(m, ((f, stk), g)) := s in (of_sstate m, ((of_sframe f, List.map of_sframe stk), of_rsmap g)).
  Lemma of_to_sf s : of_sf (to_sf s) = s.
  Proof.
    destruct s as [m [[[] stk] g]]; cbn.
    rewrite of_to_sstate, !of_to_rsmap, map_map.
    erewrite map_ext by apply of_to_sframe. now rewrite map_id.
  Qed.

  (** ** The source's view of a function body *)
  Definition FE := (GlobalE +' (LocalE +' StackE) +' MemoryE +' DrawE +' OOME +' LLVMExcE +' UBE +' DebugE +' FailureE).
  Definition ih : MCFGEtop ~> itree MCFGEtop := @interp_intrinsics_h _ ExternalCallE FE _ _ _ _.
  Definition lh : CFGEtop ~> itree CFGEtop := StateMrec.lift_h (D := CallE) ih.
  Definition DSE := @DS CallE FusedS sfused.
  Definition lsh : CFGEtop ~> stateT FusedS (itree (DSE +' MCFGEbot)) :=
    lift_s (D := CallE) of_sf interp_vellvm_h.
  Definition LBT {A} (X : CFGtop A) (s : FusedS) : itree (DSE +' MCFGEbot) (FusedS * A) :=
    interp_state lsh (interp lh X) s.

  (** ** Cuts: VeLLVM's aborts *)
  Variant cutV : forall A, MCFGEbot A -> Prop :=
  | CutVOOM v : @cutV void (subevent _ (ThrowOOM v))
  | CutVExc x : @cutV void (subevent _ (LLVMExc x))
  | CutVUB v : @cutV void (subevent _ (ThrowUB v))
  | CutVFail v : @cutV void (subevent _ (Throw v)).

  (** ** Calls *)
  Context (g0 : global_env) (tbl : IntMap (definition dtyp (cfg dtyp))).

  (** A callee that passes [check_callee] is defined in the module. *)
  Definition callee_ok (fv : dvalue) : Prop :=
    forall u, check_callee fv = raise_ret u -> lm_lookup fv tbl <> None.

  Variant RCall : forall A B, DSE A -> CallL B -> Prop :=
  | RCallI t cc fv args (s : FusedS) :
      snd (snd s) = g0 -> callee_ok fv ->
      @RCall _ _ (DSCall (Call t cc fv args) s) (LCall t cc fv args (fst s)).

  (** A call answer: a normal return, the callee's final state restoring the caller's
      stack and globals, and the same memory and value on both sides. *)
  Definition RCall' : forall A B, DSE A -> A -> CallL B -> B -> Prop :=
    fun A B d a c b =>
      match d in DS A0 return A0 -> Prop with
      | DSCall d0 s =>
          match d0 in CallE A1 return A1 * sfused -> Prop with
          | Call _ _ _ _ =>
              fun '(r, s') =>
                match c in CallL B0 return B0 -> Prop with
                | LCall _ _ _ _ _ => fun '(v, sm) => r = inr v /\ of_sf s' = (of_sstate sm, snd s)
                end b
          end
      end a.

  Definition CLb : pred1 (DSE +' MCFGEbot) := sum_pred1 FF1 cutV.
  Definition CRb : pred1 (CallL +' CgE) := sum_pred1 FF1 FF1.
  Definition REb : prerel (DSE +' MCFGEbot) (CallL +' CgE) := sum_prerel RCall FF4.
  Definition RAb : postrel (DSE +' MCFGEbot) (CallL +' CgE) := sum_postrel RCall' FF6.

  Definition fsim {A B} (RR : FusedS * A -> B -> Prop) (X : CFGtop A) (s : FusedS) (t2 : itree (CallL +' CgE) B) :=
    ruttc CLb CRb REb RAb RR (LBT X s) t2.

  (** Inside a function body, run under [run_exc]: no unwinding is related. *)
  Definition no_exc {A B} (RR : FusedS * A -> B -> Prop) : FusedS * (exc + A) -> B -> Prop :=
    fun '(s, r) b => match r with inr a => RR (s, a) b | inl _ => False end.
  Definition bsim {A B} (RR : FusedS * A -> B -> Prop) (X : CFGtop A) (s : FusedS) (t2 : itree (CallL +' CgE) B) :=
    fsim (no_exc RR) (run_exc X) s t2.
End Defs.

(** ** [run_exc] *)
Section RunExc.
  Context {Pa : Params}.

  Definition exc_k {A B} (k : A -> CFGtop (exc + B)) : exc + A -> CFGtop (exc + B) :=
    fun r => match r with inl x => Ret (inl x) | inr a => k a end.

  Lemma run_exc_ret {A} (a : A) : run_exc (Ret a : CFGtop A) ≅ Ret (inr a).
  Proof. rewrite unfold_run_exc_strong; reflexivity. Qed.

  Lemma run_exc_bind {A B} (t : CFGtop A) (k : A -> CFGtop B) :
    run_exc (t >>= k) ≅ run_exc t >>= exc_k (fun a => run_exc (k a)).
  Proof.
    revert t. coinduction c CIH. intros t.
    rewrite (unfold_run_exc_strong (t >>= k)), (unfold_run_exc_strong t).
    rewrite observe_bind. destruct (observe t) as [a | t' | X e k'].
    - rewrite Eqit.bind_ret_l; cbn. apply (gfp_bchain c).
      rewrite (unfold_run_exc_strong (k a)). reflexivity.
    - rewrite bind_tau. constructor. apply CIH.
    - cbn. destruct (exc_of_event e).
      + rewrite Eqit.bind_ret_l. constructor. reflexivity.
      + rewrite bind_vis. constructor. intros y. rewrite bind_tau. step. constructor. apply CIH.
  Qed.

  Lemma run_exc_trigger {A} (e : CFGEtop A) :
    exc_of_event e = None -> run_exc (ITree.trigger e) ≈ ITree.map inr (ITree.trigger e).
  Proof.
    intros He. rewrite unfold_run_exc_strong; cbn. rewrite He.
    unfold ITree.map. rewrite bind_trigger. apply eqit_Vis. intros x.
    rewrite run_exc_ret, tau_eutt. reflexivity.
  Qed.
End RunExc.

(** ** [LBT] *)
Section LBT.
  Context {Pa : Params}.
  Existing Instance MemoryModelPrimitivesV.

  Lemma LBT_ret {A} (a : A) s : LBT (Ret a) s ≅ Ret (s, a).
  Proof. unfold LBT. rewrite interp_ret, interp_state_ret. reflexivity. Qed.

  Lemma LBT_tau {A} (X : CFGtop A) s : LBT (Tau X) s ≅ Tau (LBT X s).
  Proof. unfold LBT. rewrite interp_tau, interp_state_tau. reflexivity. Qed.

  Lemma LBT_bind {A B} (X : CFGtop A) (k : A -> CFGtop B) s :
    LBT (X >>= k) s ≅ LBT X s >>= fun sa => LBT (k (snd sa)) (fst sa).
  Proof. unfold LBT. rewrite interp_bind, interp_state_bind. reflexivity. Qed.

  #[global] Instance LBT_eutt {A} : Proper (eutt eq ==> eq ==> eutt eq) (@LBT _ A).
  Proof. intros X Y EQ s ? <-. unfold LBT. now rewrite EQ. Qed.

  Lemma LBT_vis_call {A B} (e0 : CFGEtop A) (c : CallE A) (k : A -> CFGtop B) s :
    e0 = inl1 c ->
    LBT (Vis e0 k) s ≈
      ITree.trigger (inl1 (DSCall c s)) >>= fun '(a, s') => LBT (k a) (of_sf s').
  Proof.
    intros ->. unfold LBT. rewrite interp_vis. cbn [lh StateMrec.lift_h].
    rewrite interp_state_bind, interp_state_trigger. cbn [lsh lift_s]. unfold ITree.map.
    rewrite Eqit.bind_bind. apply eutt_bind_eutt with (UU := eq); [reflexivity |]. intros [a s'] ? <-.
    rewrite Eqit.bind_ret_l. cbn. rewrite interp_state_tau, tau_eutt. reflexivity.
  Qed.

  Lemma LBT_vis_ev {A B} (e0 : CFGEtop A) (e : MCFGEtop A) (k : A -> CFGtop B) s :
    e0 = inr1 e -> ih e = ITree.trigger e ->
    LBT (Vis e0 k) s ≈ translate inr1 (interp_vellvm_h e s) >>= fun '(s', a) => LBT (k a) s'.
  Proof.
    intros -> He. unfold LBT. rewrite interp_vis. cbn [lh StateMrec.lift_h]. rewrite He.
    unfold ITree.trigger. rewrite translate_vis. setoid_rewrite translate_ret.
    rewrite interp_state_bind, interp_state_vis. cbn [lsh lift_s]. rewrite Eqit.bind_bind.
    apply eutt_bind_eutt with (UU := eq); [reflexivity |]. intros [s' a] ? <-.
    rewrite interp_state_ret, tau_eutt, Eqit.bind_ret_l. cbn. rewrite interp_state_tau, tau_eutt. reflexivity.
  Qed.
End LBT.

Ltac vh := cbv [interp_vellvm_h resum case_ Case_sum1 case_sum1 ReSum_inr ReSum_inl ReSum_id cat
  Cat_IFun inr_ inl_ Inr_sum1 Inl_sum1 id_ Id_IFun fused_trigger fused_memory fused_local fused_global
  fused_stack on_mem on_ls on_genv].

Ltac mnorm := unfold ExtLib.Structures.Monad.bind, ExtLib.Structures.Monad.ret; cbn [Monad_itree].

(** ** Simulation combinators *)
Section Sim.
  Context {Pa : Params}.
  Existing Instance MemoryModelPrimitivesV.
  Context (g0 : global_env) (tbl : IntMap (definition dtyp (cfg dtyp))).
  Abbreviation fs := (fsim g0 tbl).

  Lemma fsim_ret {A B} (RR : FusedS * A -> B -> Prop) a b s :
    RR (s, a) b -> fs RR (Ret a) s (Ret b).
  Proof. intros H. unfold fsim. rewrite LBT_ret. step. now constructor. Qed.

  Lemma fsim_bind {A B C D} (RA : FusedS * A -> B -> Prop) (RB : FusedS * C -> D -> Prop)
    X s t (k : A -> CFGtop C) (k' : B -> itree (CallL +' CgE) D) :
    fs RA X s t ->
    (forall s' a b, RA (s', a) b -> fs RB (k a) s' (k' b)) ->
    fs RB (X >>= k) s (t >>= k').
  Proof.
    unfold fsim. intros H1 H2. rewrite LBT_bind.
    eapply ruttc_bind; [apply H1 |]. intros [s' a] b H. now apply H2.
  Qed.

  Lemma fsim_eutt_l {A B} (RR : FusedS * A -> B -> Prop) X Y s t :
    X ≈ Y -> fs RR Y s t -> fs RR X s t.
  Proof. unfold fsim. intros ->. auto. Qed.

  Lemma fsim_eutt_r {A B} (RR : FusedS * A -> B -> Prop) X s t u :
    t ≈ u -> fs RR X s u -> fs RR X s t.
  Proof. unfold fsim. intros ->. auto. Qed.

  #[global] Instance fsim_Proper {A B} (RR : FusedS * A -> B -> Prop) :
    Proper (eutt eq ==> eq ==> eutt eq ==> iff) (fsim g0 tbl RR).
  Proof. intros X Y EX s ? <- t u Et. unfold fsim. now rewrite EX, Et. Qed.

  Lemma fsim_mono {A B} (RR RR' : FusedS * A -> B -> Prop) X s t :
    (forall x y, RR x y -> RR' x y) -> fs RR X s t -> fs RR' X s t.
  Proof. unfold fsim. intros H. apply ruttc_weaken; auto. Qed.

  Lemma fsim_cut {A B C} (RR : FusedS * A -> B -> Prop) (X : CFGtop A) s t (e : MCFGEbot C) k :
    LBT X s ≈ Vis (inr1 e) k -> @cutV _ C e -> fs RR X s t.
  Proof.
    unfold fsim. intros -> He. step. cbn. constructor. now constructor.
  Qed.

  Ltac cut_tac c :=
    unfold trigger_cast'; eapply fsim_cut with (k := fun v : void => match v with end); [| apply c];
    rewrite LBT_bind; unfold ITree.trigger; erewrite LBT_vis_ev; [| reflexivity | reflexivity];
    vh; cbn; unfold trigger; rewrite translate_bind, translate_vis, !Eqit.bind_bind, Eqit.bind_vis;
    apply eqit_Vis; intros [].

  Lemma fsim_raise {A B} (RR : FusedS * A -> B -> Prop) msg s t : fs RR (raise msg) s t.
  Proof. unfold raise. cut_tac CutVFail. Qed.
  Lemma fsim_raiseUB {A B} (RR : FusedS * A -> B -> Prop) msg s t : fs RR (raiseUB msg) s t.
  Proof. unfold raiseUB. cut_tac CutVUB. Qed.
  Lemma fsim_raiseOOM {A B} (RR : FusedS * A -> B -> Prop) msg s t : fs RR (raiseOOM msg) s t.
  Proof. unfold raiseOOM. cut_tac CutVOOM. Qed.

  Lemma fsim_raiseLLVM {A B} (RR : FusedS * A -> B -> Prop) x s t : fs RR (raiseLLVM x) s t.
  Proof. unfold raiseLLVM. cut_tac CutVExc. Qed.

  Lemma cast_bind {E : Type -> Type} {A B} (e : E void) (k : A -> itree E B) : ITree.bind (trigger_cast' e) k ≈ trigger_cast' e.
  Proof.
    unfold trigger_cast'. rewrite Eqit.bind_bind.
    apply eutt_bind_eutt with (UU := eq); [reflexivity | intros []].
  Qed.

  Definition same {A} (s : FusedS) : FusedS * A -> A -> Prop := fun '(s', a) b => s' = s /\ a = b.

  Lemma fsim_lift {A} (x : EOU A) s : fs (same s) (EOU_to_itree x) s (EOU_to_itree x).
  Proof.
    destruct x; cbn [EOU_to_itree]; [apply fsim_raise | apply fsim_raiseOOM | apply fsim_raiseUB |].
    now apply fsim_ret.
  Qed.
End Sim.
