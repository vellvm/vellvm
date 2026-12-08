(** * [Source/Adequacy.v], layer 1: expressions, memory, instructions. *)

From Stdlib Require Import ZArith List String Program.
From Coinduction Require Import all.
From ITree Require Import ITree Eq Events.State Events.StateFacts InterpFacts TranslateFacts
  HeterogeneousRelations.
From ExtLib Require Import Structures.Maps.
From Vellvm Require Import Utils Syntax Params EOU Semantics.LLVMEvents Semantics.DynamicValues
  Semantics.Attributes Semantics.Denotation Semantics.InterpretationStack
  Semantics.IntrinsicsDefinitions Interfaces.Memory Implementations.Memory Handlers
  Utils.rutt_cutoff Theory.I2F.Refinement.
From Vellvm.Codegen Require Import Sem.Events Lib.StateMrec Source.AdequacyLib Source.LMach
  Source.AdequacyDefs.
Import ListNotations ITreeNotations.
Local Open Scope itree_scope.

Ltac vh := cbv [interp_vellvm_h resum case_ Case_sum1 case_sum1 ReSum_inr ReSum_inl ReSum_id cat
  Cat_IFun inr_ inl_ Inr_sum1 Inl_sum1 id_ Id_IFun fused_trigger fused_memory fused_local fused_global
  fused_stack on_mem on_ls on_genv].

(** The left tree performs a cut ([raise], [raiseUB], [raiseOOM], [raiseLLVM]) first. *)
Ltac cutl :=
  unfold raise, raiseUB, raiseOOM, raiseLLVM, trigger_cast', trigger;
  repeat (rewrite ?translate_bind, ?translate_vis, ?Eqit.bind_bind, ?Eqit.bind_vis);
  step; cbn; apply EqCutL; constructor; constructor.

Section Exp.
  Context {Pa : Params}.
  Existing Instance MemoryModelPrimitivesV.
  Context (g0 : global_env) (tbl : IntMap (definition dtyp (cfg dtyp))).
  Abbreviation fs := (fsim g0 tbl).
  Abbreviation rt := (ruttc CLb CRb (REb g0 tbl) RAb).
  Abbreviation LE := (CallL +' CgE).

  (** ** Memory *)
  Lemma mem_sim {T} (x : memM T) σ :
    rt eq (translate inr1 (memM_interp (E := MCFGEbot) x σ)) (memM_interp (E := LE) x σ).
  Proof.
    revert σ; induction x as [x | msg | msg | msg | k IH | σ' k IH | c k IH]; intros σ; cbn [memM_interp].
    - cbn. rewrite translate_ret. step. now constructor.
    - cutl.
    - cutl.
    - cutl.
    - apply IH.
    - apply IH.
    - destruct c; cbn; try apply IH.
      unfold fresh_provenance. cbn. rewrite translate_bind, translate_ret, !Eqit.bind_ret_l. apply IH.
  Qed.

  Definition mres {A} (s : FusedS) : FusedS * A -> state * A -> Prop :=
    fun '(s', a) '(m', b) => s' = (m', snd s) /\ a = b.

  Lemma fsim_mem {T} (e : MemoryE T) s :
    fs (mres s) (trigger e : CFGtop T) s (lm_mem e (fst s)).
  Proof.
    destruct s as [m rest]. unfold fsim, trigger. erewrite LBT_vis_ev; [| reflexivity | reflexivity].
    vh. cbn. unfold lm_mem, handle_memory. rewrite translate_bind, Eqit.bind_bind.
    rewrite <- (Eqit.bind_ret_r (memM_interp (E := LE) (handle_memoryM e) m)).
    eapply ruttc_bind; [apply mem_sim |]. intros [m' a] ? <-.
    cbn. rewrite translate_ret, Eqit.bind_ret_l. cbn. rewrite LBT_ret. step. constructor. now split.
  Qed.

  (** ** [run_mem] *)
  Lemma run_mem_ret {A} (a : A) m : run_mem (E := LE) (Ret a) m ≅ Ret (m, a).
  Proof. unfold run_mem. now rewrite interp_state_ret. Qed.

  Lemma run_mem_bind {A B} (t : itree (MemoryE +' LE) A) (k : A -> itree (MemoryE +' LE) B) m :
    run_mem (t >>= k) m ≅ run_mem t m >>= fun '(m', a) => run_mem (k a) m'.
  Proof. unfold run_mem. rewrite interp_state_bind. eapply eqit_bind; [reflexivity |]. now intros []. Qed.

  Lemma run_mem_mem {A} (e : MemoryE A) m : run_mem (E := LE) (trigger e) m ≈ lm_mem e m.
  Proof.
    unfold run_mem, trigger. rewrite interp_state_vis. cbn.
    rewrite <- (Eqit.bind_ret_r (lm_mem (E := LE) e m)). unfold lm_mem.
    apply eutt_bind_eutt with (UU := eq); [reflexivity |]. intros [] ? <-.
    rewrite interp_state_ret. apply tau_eutt.
  Qed.

  (** A VeLLVM itree whose events are memory and aborts, against [run_mem] of its copy. *)
  Definition msim {A} (X : CFGtop A) (t : itree (MemoryE +' LE) A) : Prop :=
    forall s, fs (mres s) X s (run_mem t (fst s)).

  Lemma msim_ret {A} (a : A) : msim (Ret a) (Ret a).
  Proof. intros s. rewrite run_mem_ret. apply fsim_ret. destruct s; now split. Qed.

  Lemma msim_bind {A B} X t (k : A -> CFGtop B) k' :
    msim X t -> (forall a, msim (k a) (k' a)) -> msim (X >>= k) (t >>= k').
  Proof.
    intros H1 H2 s. rewrite run_mem_bind. eapply fsim_bind; [apply H1 |].
    intros s' a [m' b] [-> <-]. eapply fsim_mono; [| apply H2]. intros [s1 x] [m1 y] [-> <-]. now split.
  Qed.

  Lemma msim_mem {A} (e : MemoryE A) : msim (trigger e) (trigger e).
  Proof. intros s. rewrite run_mem_mem. apply fsim_mem. Qed.

  Lemma fsim_lift_ok {A} (x y : EOU A) s :
    (forall a, x = raise_ret a -> y = raise_ret a) -> fs (same s) (EOU_to_itree x) s (EOU_to_itree y).
  Proof.
    intros H. destruct x; cbn [EOU_to_itree]; [apply fsim_raise | apply fsim_raiseOOM | apply fsim_raiseUB |].
    rewrite (H x eq_refl). now apply fsim_ret.
  Qed.

  Lemma msim_lift {A} (x y : EOU A) :
    (forall a, x = raise_ret a -> y = raise_ret a) -> msim (EOU_to_itree x) (EOU_to_itree y).
  Proof.
    intros H s. destruct x; cbn [EOU_to_itree]; [apply fsim_raise | apply fsim_raiseOOM | apply fsim_raiseUB |].
    rewrite (H x eq_refl). cbn. rewrite run_mem_ret. apply fsim_ret. destruct s; now split.
  Qed.

  (** ** Leaves *)
  Lemma tr_lift {A} (x : EOU A) : translate inr1 (EOU_to_itree x : MCFGtop A) ≈ (EOU_to_itree x : CFGtop A).
  Proof.
    destruct x; cbn [EOU_to_itree]; [| | | cbn; now rewrite translate_ret];
      unfold raise, raiseUB, raiseOOM, trigger_cast', ITree.trigger;
      rewrite ?translate_bind, ?translate_vis, ?translate_ret, ?Eqit.bind_vis; try reflexivity;
      apply eqit_Vis; intros [].
  Qed.

  Lemma tr_raise {A} msg : translate inr1 (raise msg : MCFGtop A) ≈ (raise msg : CFGtop A).
  Proof. apply (tr_lift (raise_error msg)). Qed.

  Definition ls_of (s : FusedS) : lstate := {| l_env := stack_vars (fst (fst (snd s))); l_mem := fst s |}.

  Lemma fsim_lread x s : fs (same s) (translate inr1 (trigger (LocalRead x))) s (lm_lread x (l_env (ls_of s))).
  Proof.
    destruct s as [m [[[l e c] stk] g]]. unfold fsim, trigger. rewrite translate_vis.
    erewrite LBT_vis_ev; [| reflexivity | reflexivity]. vh. cbn.
    unfold lm_lread, handle_local, ITree.map; cbn.
    destruct (RM.find (elt:=dvalue) x l) eqn:?; cbn.
    - rewrite !Eqit.bind_ret_l. cbn. rewrite !translate_ret, !Eqit.bind_ret_l. cbn. rewrite translate_ret, LBT_ret.
      step. constructor. now split.
    - cutl.
  Qed.

  Lemma fsim_gread x s : snd (snd s) = g0 ->
    fs (fun '(s', a) b => s' = s /\ a = b /\ RM.find x g0 = Some a) (translate inr1 (trigger (GlobalRead x))) s (lm_gread g0 x).
  Proof.
    destruct s as [m [[[l e c] stk] g]]; cbn; intros <-. unfold fsim, trigger. rewrite translate_vis.
    erewrite LBT_vis_ev; [| reflexivity | reflexivity]. vh. cbn.
    unfold lm_gread, handle_global, ITree.map; cbn.
    destruct (RM.find (elt:=dvalue) x g) eqn:?; cbn.
    - rewrite !Eqit.bind_ret_l. cbn. rewrite !translate_ret, !Eqit.bind_ret_l. cbn. rewrite translate_ret, LBT_ret.
      step. constructor. now repeat split.
    - cutl.
  Qed.

  (** ** Expressions *)
  Fixpoint lexp (e : exp dtyp) : Prop :=
    match e with
    | EXP_Ident _ | EXP_Integer _ => True
    | OP_IBinop _ _ e1 e2 | OP_ICmp _ _ _ e1 e2 => lexp e1 /\ lexp e2
    | _ => False
    end.

  Lemma fsim_exp e : lexp e -> forall top s, snd (snd s) = g0 ->
    fs (same s) (translate inr1 (denote_exp top e)) s (lm_exp g0 (ls_of s) top e).
  Proof.
    induction e; cbn [lexp]; intros He top s Hg; try contradiction.
    - destruct id; [| apply fsim_lread].
      eapply fsim_mono; [| now apply fsim_gread]. intros [] ? (? & ? & ?); now split.
    - destruct top; cbn.
      + rewrite tr_lift. apply fsim_lift.
      + rewrite tr_raise. apply fsim_raise.
    - destruct He as [H1 H2]. cbn. rewrite !translate_bind.
      eapply fsim_bind; [now apply IHe1 |]. intros ? ? ? [-> <-]. rewrite translate_bind.
      eapply fsim_bind; [now apply IHe2 |]. intros ? ? ? [-> <-].
      rewrite tr_lift. apply fsim_lift.
    - destruct He as [H1 H2]. cbn. rewrite !translate_bind.
      eapply fsim_bind; [now apply IHe1 |]. intros ? ? ? [-> <-]. rewrite translate_bind.
      eapply fsim_bind; [now apply IHe2 |]. intros ? ? ? [-> <-].
      rewrite tr_lift. apply fsim_lift.
  Qed.

  (** ** Steps *)
  Lemma fsim_lstep {A C B} (RR : FusedS * C -> B -> Prop) (X : CFGtop A) k s s' a t :
    LBT X s ≈ Ret (s', a) -> fs RR (k a) s' t -> fs RR (X >>= k) s t.
  Proof. unfold fsim. intros H1 H2. now rewrite LBT_bind, H1, Eqit.bind_ret_l. Qed.

  Lemma LBT_lwrite x v m f stk g :
    LBT (trigger (LocalWrite x v) : CFGtop unit) (m, ((f, stk), g)) ≈
      Ret ((m, ((upd_local_sf f (Maps.add x v (stack_vars f)), stk), g)), tt).
  Proof.
    unfold trigger. erewrite LBT_vis_ev; [| reflexivity | reflexivity]. vh. cbn.
    repeat setoid_rewrite Eqit.bind_ret_l. cbn. rewrite translate_ret, Eqit.bind_ret_l.
    cbn. rewrite LBT_ret. reflexivity.
  Qed.

  Lemma fsim_call {A B} (RR : FusedS * A -> B -> Prop) t cc fv args s k k' :
    snd (snd s) = g0 -> callee_ok tbl fv ->
    (forall v sm, fs RR (k (inr v)) (of_sstate sm, snd s) (k' (v, sm))) ->
    fs RR (trigger (Call t cc fv args) >>= k) s (trigger (LCall t cc fv args (fst s)) >>= k').
  Proof.
    intros Hg Hc Hk. unfold fsim, trigger. rewrite !Eqit.bind_vis. erewrite LBT_vis_call; [| reflexivity].
    rewrite Eqit.bind_trigger. step. cbn. constructor.
    - now constructor.
    - intros [r s'] [v sm] [-> Hs]. rewrite !Eqit.bind_ret_l, Hs. apply Hk.
  Qed.

  (** ** Instructions *)
  Definition irel (stk : stack) : FusedS * unit -> lstate -> Prop :=
    fun '(s', _) ls => ls = ls_of s' /\ snd (fst (snd s')) = stk /\ snd (snd s') = g0.

  Lemma fsim_op id op md varargs s :
    lexp op -> snd (snd s) = g0 ->
    fs (irel (snd (fst (snd s)))) (denote_instr ((IId id, INSTR_Op op), md) varargs) s
       (lm_instr g0 ((IId id, INSTR_Op op), md) (ls_of s)).
  Proof.
    intros He Hg. cbn [denote_instr lm_instr]. unfold denote_exp', withCall.
    eapply fsim_bind; [now apply fsim_exp |]. intros ? a ? [-> <-].
    destruct s as [m [[f stk] g]]. eapply fsim_lstep; [apply LBT_lwrite |].
    apply fsim_ret. cbn in *. now repeat split.
  Qed.
End Exp.
