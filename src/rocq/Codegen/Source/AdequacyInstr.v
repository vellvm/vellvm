(** * [Source/Adequacy.v], layer 1 (cont.): memory checks and instructions. *)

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
  Source.AdequacyDefs Source.AdequacyExp.
Import ListNotations ITreeNotations.
Local Open Scope itree_scope.

Ltac mnorm := unfold ExtLib.Structures.Monad.bind, ExtLib.Structures.Monad.ret; cbn [Monad_itree].

Section Instr.
  Context {Pa : Params}.
  Existing Instance MemoryModelPrimitivesV.
  Context (g0 : global_env) (tbl : IntMap (definition dtyp (cfg dtyp))).
  Abbreviation fs := (fsim g0 tbl).
  Abbreviation ms := (msim g0 tbl).
  Abbreviation LE := (CallL +' CgE).

  Lemma msim_raise {A} msg (t : itree _ A) : ms (raise msg) t.
  Proof. intros s. apply fsim_raise. Qed.
  Lemma msim_raiseUB {A} msg (t : itree _ A) : ms (raiseUB msg) t.
  Proof. intros s. apply fsim_raiseUB. Qed.

  Ltac msim_tac :=
    repeat first
      [ apply msim_ret | apply msim_raise | apply msim_raiseUB | apply msim_mem
      | apply msim_bind; intros
      | match goal with |- context [match ?x with _ => _ end] => destruct x end ].

  Ltac msim_leaf :=
    match goal with
    | |- ms (raise _) _ => apply msim_raise
    | |- ms (raiseUB _) _ => apply msim_raiseUB
    | |- ms (Ret _) _ => apply msim_ret
    end.

  Lemma msim_deref o n v msg msg' : ms (assert_dereferenceable o n v msg) (assert_dereferenceable o n v msg').
  Proof.
    unfold assert_dereferenceable. destruct v as [[] | |]; cbv beta iota; try msim_leaf.
    match goal with |- context [if ?c then _ else _] => destruct c end.
    - apply msim_ret.
    - apply msim_bind; [apply msim_mem | intros; apply msim_ret].
  Qed.

  Lemma msim_attrs_deref attrs v msg msg' :
    ms (assert_attrs_dereferenceable attrs v msg) (assert_attrs_dereferenceable attrs v msg').
  Proof.
    unfold assert_attrs_dereferenceable. destruct (find_option attr_dereferenceable attrs) as [[] |];
      [destruct v as [[] | |]; cbv beta iota; try apply msim_ret; apply msim_deref | apply msim_ret].
  Qed.

  Lemma msim_load_deref md v msg msg' :
    ms (assert_load_dereferenceable md v msg) (assert_load_dereferenceable md v msg').
  Proof.
    unfold assert_load_dereferenceable. destruct (load_metadata_dereferenceable md) as [[] |];
      [apply msim_deref | apply msim_ret].
  Qed.

  Lemma value_attrs_msg {attrs msg msg' dt v a} :
    apply_value_attrs attrs msg dt v = raise_ret a -> apply_value_attrs attrs msg' dt v = raise_ret a.
  Proof. unfold apply_value_attrs. now destruct (_ && _). Qed.

  Lemma alignment_msg {a anns msg msg' u} :
    assert_alignment a anns msg = raise_ret u -> assert_alignment a anns msg' = raise_ret u.
  Proof.
    unfold assert_alignment, assert_aligned_to.
    destruct a as [[] | |]; try easy; destruct (find_option ann_align anns); try easy.
    match goal with |- context [if ?c then _ else _] => destruct c end; easy.
  Qed.

  Lemma call_result_msg {fa msg msg' args res u} :
    check_call_result fa msg args res = raise_ret u -> check_call_result fa msg' args res = raise_ret u.
  Proof.
    unfold check_call_result. destruct res; [now destruct (existsb _ _) |].
    destruct (existsb fn_attr_is_noreturn fa); [easy |]. now destruct (_ && _ && _).
  Qed.

  Lemma msim_apply_attrs attrs msg msg' dt v :
    ms (apply_attrs attrs msg dt v) (apply_attrs attrs msg' dt v).
  Proof.
    unfold apply_attrs. apply msim_bind; [apply msim_lift; intros ? Hx; eapply value_attrs_msg, Hx |].
    intros a. apply msim_bind; [apply msim_attrs_deref | intros; apply msim_ret].
  Qed.

  Lemma msim_args_attrs attrss msg msg' args :
    ms (apply_args_attrs attrss msg args) (apply_args_attrs attrss msg' args).
  Proof.
    revert attrss; induction args as [| [t v] args IH]; intros attrss; cbn; [apply msim_ret |].
    destruct attrss as [| a r];
      (apply msim_bind; [apply msim_apply_attrs | intros; apply msim_bind; [apply IH | intros; apply msim_ret]]).
  Qed.

  Lemma msim_call_return fa ra rg loc loc' dt args res :
    ms (check_call_return fa ra rg loc dt args res) (check_call_return fa ra rg loc' dt args res).
  Proof.
    unfold check_call_return. apply msim_bind; [apply msim_lift; intros ? Hx; eapply call_result_msg, Hx |].
    intros []. destruct res; [apply msim_ret |].
    apply msim_bind; [apply msim_apply_attrs | intros; apply msim_ret].
  Qed.

  Lemma fsim_lret {A B} (RR : FusedS * A -> B -> Prop) (X : CFGtop A) s s' a b :
    LBT X s ≈ Ret (s', a) -> RR (s', a) b -> fs RR X s (Ret b).
  Proof. unfold fsim. intros -> H. step. now constructor. Qed.

  Lemma raiseUB_bind {A B} msg (k : A -> CFGtop B) : (raiseUB msg >>= k) ≈ raiseUB msg.
  Proof.
    unfold raiseUB, trigger_cast'. rewrite Eqit.bind_bind.
    apply eutt_bind_eutt with (UU := eq); [reflexivity | intros []].
  Qed.

  (** ** Instructions *)
  Lemma fsim_alloca id dt anns md varargs s :
    find_option ann_num_elements anns = None -> snd (snd s) = g0 ->
    fs (irel g0 (snd (fst (snd s)))) (denote_instr ((IId id, INSTR_Alloca dt anns), md) varargs) s
       (lm_instr g0 ((IId id, INSTR_Alloca dt anns), md) (ls_of s)).
  Proof.
    intros Hn Hg. cbn [denote_instr lm_instr]. rewrite Hn. mnorm. rewrite Eqit.bind_bind.
    eapply fsim_bind; [apply fsim_mem |]. intros ? a [m' b] [-> <-].
    destruct s as [m [[f stk] g]]. eapply fsim_lstep; [apply LBT_lwrite |].
    apply fsim_ret. cbn in *. now repeat split.
  Qed.

  Lemma fsim_load id dt du ptr anns md varargs s :
    lexp ptr -> snd (snd s) = g0 ->
    fs (irel g0 (snd (fst (snd s)))) (denote_instr ((IId id, INSTR_Load dt (du, ptr) anns), md) varargs) s
       (lm_instr g0 ((IId id, INSTR_Load dt (du, ptr) anns), md) (ls_of s)).
  Proof.
    intros He Hg. cbn [denote_instr lm_instr]. mnorm. unfold denote_exp', withCall.
    eapply fsim_bind; [now apply fsim_exp |]. intros ? a ? [-> <-].
    eapply fsim_bind; [apply fsim_lift_ok; intros ? Hx; eapply alignment_msg, Hx |].
    intros ? [] ? [-> <-].
    eapply fsim_bind; [apply fsim_mem |]. intros ? v [m' v'] [-> <-]. cbv beta iota.
    eapply fsim_bind; [apply fsim_lift_ok; intros ? Hx; eapply value_attrs_msg, Hx |].
    intros ? w ? [-> <-].
    eapply fsim_bind; [apply msim_load_deref |]. intros ? [] [m'' []] [-> _]. cbv beta iota.
    destruct s as [m [[f stk] g]]. eapply fsim_lret; [apply LBT_lwrite |].
    cbn in *. now repeat split.
  Qed.

  Lemma fsim_store dt val du ptr anns md varargs x s :
    lexp val -> lexp ptr -> snd (snd s) = g0 ->
    fs (irel g0 (snd (fst (snd s)))) (denote_instr ((IVoid x, INSTR_Store (dt, val) (du, ptr) anns), md) varargs) s
       (lm_instr g0 ((IVoid x, INSTR_Store (dt, val) (du, ptr) anns), md) (ls_of s)).
  Proof.
    intros He1 He2 Hg. cbn [denote_instr lm_instr]. mnorm. unfold denote_exp', withCall.
    eapply fsim_bind; [now apply fsim_exp |]. intros ? v ? [-> <-].
    eapply fsim_bind; [now apply fsim_exp |]. intros ? a ? [-> <-].
    eapply fsim_bind; [apply fsim_lift_ok; intros ? Hx; eapply alignment_msg, Hx |].
    intros ? [] ? [-> <-].
    destruct a as [[] | |]; cbv beta iota;
      first [ rewrite raiseUB_bind; apply fsim_raiseUB
            | rewrite <- (Eqit.bind_ret_r (lm_mem _ _)), Eqit.bind_bind;
              eapply fsim_bind; [apply fsim_mem |]; intros ? [] [m' []] [-> _]; cbv beta iota;
              rewrite Eqit.bind_ret_l; apply fsim_ret; destruct s as [m [[f stk] g]]; cbn in *; now repeat split ].
  Qed.

  Lemma value_attrs_poison_nil dt v : value_attrs_poison [] dt v = v.
  Proof. now destruct v as [[] | |]. Qed.

  Lemma apply_attrs_nil msg t v : (apply_attrs [] msg t v : CFGtop dvalue) ≈ Ret v.
  Proof.
    unfold apply_attrs, apply_value_attrs. rewrite value_attrs_poison_nil. cbn. mnorm.
    rewrite !Eqit.bind_ret_l. reflexivity.
  Qed.

  Lemma fsim_args (F : texp dtyp * list param_attr -> itree LE (dtyp * dvalue)) args msg s :
    Forall (fun '((t, op), attrs) => attrs = [] /\ lexp op) args -> snd (snd s) = g0 ->
    (forall t op, F ((t, op), []) = (v <- lm_exp g0 (ls_of s) (Some t) op ;; Ret (t, v))) ->
    fs (same s) (denote_call_args args msg) s (map_monad F args).
  Proof.
    intros Hargs Hg HF. induction Hargs as [| [[t op] attrs] args [-> Hop] _ IH]; unfold denote_call_args in *; cbn [map_monad]; mnorm.
    - now apply fsim_ret.
    - rewrite HF, !Eqit.bind_bind. unfold denote_exp', withCall.
      eapply fsim_bind; [now apply fsim_exp |]. intros ? v ? [-> <-].
      rewrite apply_attrs_nil, !Eqit.bind_ret_l.
      eapply fsim_bind; [apply IH |]. intros ? vs ? [-> <-]. now apply fsim_ret.
  Qed.

  Lemma fsim_call_instr pt dt fn args anns md varargs s :
    Forall (fun '((t, op), attrs) => attrs = [] /\ lexp op) args ->
    intrinsic_exp (EXP_Ident (ID_Global fn) : exp dtyp) = None ->
    (forall v, RM.find fn g0 = Some v -> callee_ok tbl v) ->
    snd (snd s) = g0 ->
    fs (irel g0 (snd (fst (snd s))))
       (denote_instr ((pt, INSTR_Call (dt, EXP_Ident (ID_Global fn)) args anns []), md) varargs) s
       (lm_instr g0 ((pt, INSTR_Call (dt, EXP_Ident (ID_Global fn)) args anns []), md) (ls_of s)).
  Proof.
    intros Hargs Hin Hcal Hg.
    destruct pt as [id | id]; cbn [denote_instr lm_instr]; mnorm; rewrite Hin; cbv beta iota;
    (eapply fsim_bind; [apply fsim_args; [exact Hargs | exact Hg | reflexivity] |]);
    intros ? vs ? [-> <-];
    unfold denote_operand_bundles; cbn [map_monad]; mnorm; rewrite !Eqit.bind_ret_l, !Eqit.bind_bind;
    unfold denote_exp', withCall; cbn [denote_exp lookup_id];
    (eapply fsim_bind; [now apply fsim_gread |]); intros ? fv ? (-> & <- & Hf);

    (apply fsim_call; [exact Hg | now apply Hcal |]); intros v sm; cbv beta iota zeta;
    (eapply fsim_bind; [apply msim_call_return |]); intros ? r [m' r'] [-> <-];
    (destruct r as [e | rv]; cbv beta iota;
     [eapply fsim_eutt_l; [apply cast_bind | apply fsim_raiseLLVM] | rewrite Eqit.bind_ret_l]);
    destruct s as [m [[f stk] g]].
    - eapply fsim_lret; [apply LBT_lwrite |]. cbn in *. now repeat split.
    - apply fsim_ret. cbn in *. now repeat split.
  Qed.
End Instr.
