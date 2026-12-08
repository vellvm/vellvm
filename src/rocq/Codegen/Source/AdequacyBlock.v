(** * [Source/Adequacy.v], layer 2: φs, terminators, code, blocks, control-flow graphs.

    A function body runs under [run_exc]; [bsim] relates such a body.  Every
    construct except a call emits no [LLVMExc] event ([nexc]), so its [bsim]
    follows from its [fsim]; a call raises [LLVMExc] only on an unwinding
    answer, which [RCall'] excludes. *)

From Stdlib Require Import ZArith List String Program.
From Coinduction Require Import all.
From ITree Require Import ITree Eq Events.State Events.StateFacts InterpFacts TranslateFacts
  HeterogeneousRelations KTreeFacts.
From ExtLib Require Import Structures.Maps.
From Vellvm Require Import Utils Syntax Params EOU Semantics.LLVMEvents Semantics.DynamicValues
  Semantics.Attributes Semantics.Denotation Semantics.InterpretationStack
  Semantics.IntrinsicsDefinitions Interfaces.Memory Implementations.Memory Handlers
  Utils.rutt_cutoff Theory.I2F.Refinement Theory.I2F.I2F_denotation Syntax.ScopeTheory.
From Vellvm.Codegen Require Import Sem.Events Lib.StateMrec Source.AdequacyLib Source.LMach
  Source.AdequacyDefs Source.AdequacyExp Source.AdequacyInstr Source.Supported.
Import ListNotations ITreeNotations.
Local Open Scope itree_scope.

Ltac mnorm := unfold ExtLib.Structures.Monad.bind, ExtLib.Structures.Monad.ret; cbn [Monad_itree].

(** ** [run_exc] on trees without [LLVMExc] *)
Section Nexc.
  Context {Pa : Params}.

  Lemma run_exc_eqitree {A} (X Y : CFGtop A) : eq_itree eq X Y -> eq_itree eq (run_exc X) (run_exc Y).
  Proof.
    revert X Y. coinduction c CIH. intros X Y H.
    rewrite (unfold_run_exc_strong X), (unfold_run_exc_strong Y).
    repeat red in H. step in H. induction H; try discriminate.
    - subst. reflexivity.
    - cbn. constructor. now apply CIH.
    - destruct (exc_of_event e); [reflexivity |].
      cbn. constructor. intros v. step. cbn. constructor. apply CIH, REL.
  Qed.

  Definition nexc {A} (X : CFGtop A) : Prop := run_exc X ≈ ITree.map inr X.

  #[global] Instance nexc_Proper {A} : Proper (eq_itree eq ==> iff) (@nexc A).
  Proof.
    intros X Y E. unfold nexc. assert (E' : run_exc X ≅ run_exc Y) by (apply run_exc_eqitree; exact E).
    unfold ITree.map. split; intros H.
    - rewrite <- E', <- E. exact H.
    - rewrite E', E. exact H.
  Qed.

  Lemma nexc_ret {A} (a : A) : nexc (Ret a).
  Proof. unfold nexc, ITree.map. now rewrite run_exc_ret, Eqit.bind_ret_l. Qed.

  Lemma nexc_bindP {A B} (P : A -> Prop) (X : CFGtop A) (k : A -> CFGtop B) :
    nexc X -> eutt (fun a b => a = b /\ P a) X X -> (forall a, P a -> nexc (k a)) -> nexc (X >>= k).
  Proof.
    unfold nexc, ITree.map. intros H1 HP H2.
    rewrite run_exc_bind. rewrite H1, !Eqit.bind_bind.
    eapply eutt_bind_eutt; [exact HP |]. intros a ? [<- Ha].
    rewrite Eqit.bind_ret_l. cbn. apply H2, Ha.
  Qed.

  Lemma nexc_bind {A B} (X : CFGtop A) (k : A -> CFGtop B) :
    nexc X -> (forall a, nexc (k a)) -> nexc (X >>= k).
  Proof.
    unfold nexc, ITree.map. intros H1 H2.
    rewrite run_exc_bind. rewrite H1, !Eqit.bind_bind.
    eapply eutt_bind_eutt with (UU := eq); [reflexivity |]. intros a ? <-.
    rewrite Eqit.bind_ret_l. cbn. apply H2.
  Qed.

  Lemma nexc_trigger {A} (e : CFGEtop A) : exc_of_event e = None -> nexc (ITree.trigger e).
  Proof. intros He. unfold nexc. now rewrite run_exc_trigger. Qed.

  Lemma nexc_vis {A B} (e : CFGEtop A) (k : A -> CFGtop B) :
    exc_of_event e = None -> (forall x, nexc (k x)) -> nexc (Vis e k).
  Proof. intros He Hk. rewrite <- Eqit.bind_trigger. apply nexc_bind; auto. now apply nexc_trigger. Qed.

  Lemma nexc_cast {A} (e : CFGEtop void) : exc_of_event e = None -> nexc (trigger_cast' e : CFGtop A).
  Proof. intros He. unfold trigger_cast'. apply nexc_bind; [now apply nexc_trigger | intros []]. Qed.

  Lemma nexc_raise {A} msg : nexc (raise msg : CFGtop A).
  Proof. now apply nexc_cast. Qed.
  Lemma nexc_raiseUB {A} msg : nexc (raiseUB msg : CFGtop A).
  Proof. now apply nexc_cast. Qed.
  Lemma nexc_raiseOOM {A} msg : nexc (raiseOOM msg : CFGtop A).
  Proof. now apply nexc_cast. Qed.

  Lemma nexc_lift {A} (x : EOU A) : nexc (EOU_to_itree x : CFGtop A).
  Proof.
    destruct x; cbn [EOU_to_itree];
      [apply nexc_raise | apply nexc_raiseOOM | apply nexc_raiseUB | apply nexc_ret].
  Qed.

  Lemma nexc_tr_cast {A} (e : MCFGEtop void) :
    exc_of_event (inr1 e : CFGEtop void) = None -> nexc (translate inr1 (trigger_cast' e : MCFGtop A)).
  Proof.
    intros He. unfold trigger_cast', ITree.trigger. rewrite translate_bind, translate_vis.
    apply nexc_bind; [apply nexc_vis; [exact He | intros; rewrite translate_ret; apply nexc_ret] | intros []].
  Qed.

  Lemma nexc_tr_lift {A} (x : EOU A) : nexc (translate inr1 (EOU_to_itree x : MCFGtop A)).
  Proof.
    destruct x; cbn [EOU_to_itree]; try (now apply nexc_tr_cast).
    cbn; rewrite translate_ret. apply nexc_ret.
  Qed.
End Nexc.

(** ** [bsim] *)
Section BSim.
  Context {Pa : Params}.
  Existing Instance MemoryModelPrimitivesV.
  Context (g0 : global_env) (tbl : IntMap (definition dtyp (cfg dtyp))).
  Abbreviation fs := (fsim g0 tbl).
  Abbreviation bs := (bsim g0 tbl).

  Lemma bsim_of_fsim {A B} (RR : FusedS * A -> B -> Prop) X s t :
    nexc X -> fs RR X s t -> bs RR X s t.
  Proof.
    unfold bsim. intros HX H. eapply fsim_eutt_l; [exact HX |]. unfold ITree.map.
    apply fsim_eutt_r with (u := ITree.bind t (fun b => Ret b)); [now rewrite Eqit.bind_ret_r |]. eapply fsim_bind; [exact H |].
    intros s' a b Hr. apply fsim_ret. exact Hr.
  Qed.

  Lemma bsim_bind {A B C D} (RA : FusedS * A -> B -> Prop) (RB : FusedS * C -> D -> Prop)
    X s t (k : A -> CFGtop C) (k' : B -> itree (CallL +' CgE) D) :
    bs RA X s t -> (forall s' a b, RA (s', a) b -> bs RB (k a) s' (k' b)) ->
    bs RB (X >>= k) s (t >>= k').
  Proof.
    unfold bsim. intros H1 H2. rewrite run_exc_bind.
    eapply fsim_bind; [exact H1 |]. intros s' [x | a] b H; cbn in H; [contradiction |].
    now apply H2.
  Qed.

  Lemma bsim_mono {A B} (RR RR' : FusedS * A -> B -> Prop) X s t :
    (forall x y, RR x y -> RR' x y) -> bs RR X s t -> bs RR' X s t.
  Proof.
    unfold bsim. intros H. apply fsim_mono. intros [s' [x | a]] b; cbn; auto.
  Qed.
End BSim.

(** ** The side conditions [Supported] gives each construct *)
Definition phi_ok (p : local_id * phi dtyp * list (metadata dtyp)) : Prop :=
  let '(_, Phi _ _ args, _) := p in Forall (fun '(_, e) => lexp e) args.

Definition term_ok (t : instr_id * terminator dtyp * list (metadata dtyp)) : Prop :=
  match t with
  | (_, TERM_Ret (_, e), _) | (_, TERM_Br (_, e) _ _, _) => lexp e
  | (_, TERM_Br_1 _, _) => True
  | _ => False
  end.

Definition instr_ok (cok : function_id -> Prop) (i : instr_id * instr dtyp * list (metadata dtyp)) : Prop :=
  match i with
  | (IId _, INSTR_Op op, _) => lexp op
  | (IId _, INSTR_Alloca _ anns, _) => find_option ann_num_elements anns = None
  | (IId _, INSTR_Load _ (_, p) _, _) => lexp p
  | (IVoid _, INSTR_Store (_, v) (_, p) _, _) => lexp v /\ lexp p
  | (_, INSTR_Call (_, EXP_Ident (ID_Global fn)) args _ [], _) =>
      Forall (fun '((_, op), attrs) => attrs = [] /\ lexp op) args /\
      intrinsic_exp (EXP_Ident (ID_Global fn) : exp dtyp) = None /\ cok fn
  | (IVoid _, INSTR_Comment _, _) => True
  | _ => False
  end.

Definition block_ok (cok : function_id -> Prop) (b : LLVMAst.block dtyp) : Prop :=
  Forall phi_ok (blk_phis b) /\ Forall (instr_ok cok) (blk_code b) /\ term_ok (blk_term b).

Definition cfg_ok (cok : function_id -> Prop) (c : cfg dtyp) : Prop := Forall (block_ok cok) (blks c).
Definition fun_ok (cok : function_id -> Prop) (df : definition dtyp (cfg dtyp)) : Prop :=
  cfg_ok cok (df_instrs df).

Lemma instr_ok_mono cok cok' i : (forall fn, cok fn -> cok' fn) -> instr_ok cok i -> instr_ok cok' i.
Proof.
  intros H. destruct i as [[[id | id] []] md]; cbn; auto;
    repeat match goal with |- context [match ?x with _ => _ end] => destruct x end; intuition auto.
Qed.

Lemma fun_ok_mono cok cok' df : (forall fn, cok fn -> cok' fn) -> fun_ok cok df -> fun_ok cok' df.
Proof.
  intros H. unfold fun_ok, cfg_ok. apply Forall_impl. intros b (? & ? & ?). repeat split; auto.
  eapply Forall_impl; [| eassumption]. intros; eapply instr_ok_mono; eauto.
Qed.

Ltac nleaf :=
  lazymatch goal with
  | |- nexc (raise _) => apply nexc_raise
  | |- nexc (raiseUB _) => apply nexc_raiseUB
  | |- nexc (raiseOOM _) => apply nexc_raiseOOM
  | |- nexc (Ret _) => apply nexc_ret
  end.

Ltac nx :=
  repeat (mnorm; unfold lwrite, load, store, alloca, mem_push, mem_pop, stack_push, stack_pop in *;
    match goal with
    | |- nexc (raise _) => apply nexc_raise
    | |- nexc (raiseUB _) => apply nexc_raiseUB
    | |- nexc (raiseOOM _) => apply nexc_raiseOOM
    | |- nexc (Ret _) => apply nexc_ret
    | |- nexc (EOU_to_itree _) => apply nexc_lift
    | |- nexc (ITree.trigger _) => apply nexc_trigger; reflexivity
    | |- nexc (ITree.bind _ _) => apply nexc_bind; [| intros]
    | |- nexc (match ?x with _ => _ end) => destruct x; cbv beta iota
    end).

Section NexcLeaves.
  Context {Pa : Params}.

  Lemma nexc_exp e top : lexp e -> nexc (denote_exp' top e).
  Proof.
    unfold denote_exp', withCall. revert top.
    induction e; cbn [lexp]; intros top He; try contradiction.
    - destruct id; cbn; unfold gread, lread; try unfold trigger; unfold ITree.trigger; rewrite translate_vis;
        (apply nexc_vis; [reflexivity | intros; rewrite translate_ret; apply nexc_ret]).
    - destruct top; cbn; [apply nexc_tr_lift | apply nexc_tr_cast; reflexivity].
    - destruct He as [H1 H2]. cbn. rewrite !translate_bind.
      apply nexc_bind; [now apply IHe1 | intros]. rewrite translate_bind.
      apply nexc_bind; [now apply IHe2 | intros]. apply nexc_tr_lift.
    - destruct He as [H1 H2]. cbn. rewrite !translate_bind.
      apply nexc_bind; [now apply IHe1 | intros]. rewrite translate_bind.
      apply nexc_bind; [now apply IHe2 | intros]. apply nexc_tr_lift.
  Qed.

  Lemma nexc_apply_attrs attrs msg t v : nexc (apply_attrs attrs msg t v : CFGtop dvalue).
  Proof. unfold apply_attrs, assert_attrs_dereferenceable, assert_dereferenceable. nx. Qed.

  Lemma assoc_lexp (from : block_id) (args : list (block_id * exp dtyp)) op :
    Forall (fun '(_, e) => lexp e) args -> assoc from args = Some op -> lexp op.
  Proof.
    induction 1 as [| [p e] args He _ IH]; cbn; [discriminate |].
    match goal with |- context [if ?c then _ else _] => destruct c end; [intros [= <-]; exact He | exact IH].
  Qed.

  Lemma nexc_map_monad {X Y} (f : X -> CFGtop Y) l :
    (forall x, In x l -> nexc (f x)) -> nexc (map_monad f l).
  Proof.
    induction l as [| x l IH]; intros H; cbn [map_monad]; mnorm; [apply nexc_ret |].
    apply nexc_bind; [apply H; now left | intros].
    apply nexc_bind; [apply IH; intros; apply H; now right | intros; apply nexc_ret].
  Qed.

  Lemma nexc_phi from p : phi_ok p -> nexc (denote_phi from p).
  Proof.
    destruct p as [[id [? dt args]] md]; cbn [phi_ok denote_phi]. intros Hp.
    destruct (assoc from args) eqn:Ha; mnorm; [| apply nexc_raise].
    apply nexc_bind; [apply nexc_exp; eapply assoc_lexp; eauto | intros; apply nexc_ret].
  Qed.

  Lemma nexc_phis from phis : Forall phi_ok phis -> nexc (denote_phis from phis).
  Proof.
    intros Hp. unfold denote_phis. mnorm.
    apply nexc_bind; [apply nexc_map_monad; intros; apply nexc_phi; eapply Forall_forall; eauto | intros].
    apply nexc_bind; [apply nexc_map_monad; intros [] _; apply nexc_trigger; reflexivity | intros; apply nexc_ret].
  Qed.

  Lemma nexc_term t : term_ok t -> nexc (denote_terminator t).
  Proof.
    destruct t as [[iid []] md]; cbn [term_ok]; intros Ht; try contradiction;
      repeat match goal with p : (_ * _)%type |- _ => destruct p | p : texp _ |- _ => destruct p end;
      cbn [denote_terminator]; mnorm; try apply nexc_ret.
    all: apply nexc_bind; [now apply nexc_exp | intros a]. all: try apply nexc_ret.
    destruct a as [b | |]; try nleaf. destruct b; try nleaf.
    destruct sz; cbv beta iota; try nleaf. destruct (VellvmIntegers.equ _ _); nleaf.
  Qed.

  Lemma nexc_instr cok i varargs :
    instr_ok cok i -> (forall t f args anns obs, snd (fst i) <> INSTR_Call (t, f) args anns obs) ->
    nexc (denote_instr i varargs).
  Proof.
    destruct i as [[[id | id] []] md]; cbn [instr_ok snd fst]; intros Hi Hc; try contradiction;
      repeat match goal with p : (_ * _)%type |- _ => destruct p | p : texp _ |- _ => destruct p end;
      try (exfalso; eapply Hc; reflexivity);
      cbn [denote_instr instr_ok] in *; mnorm; try contradiction.
    - apply nexc_bind; [now apply nexc_exp | intros]. nx.
    - match goal with H : find_option _ _ = _ |- _ => rewrite H end. nx.
    - apply nexc_bind; [now apply nexc_exp | intros].
      unfold assert_load_dereferenceable, assert_dereferenceable. nx.
    - nx.
    - destruct Hi. apply nexc_bind; [now apply nexc_exp | intros].
      apply nexc_bind; [now apply nexc_exp | intros]. nx.
  Qed.
End NexcLeaves.

#[global] Instance run_exc_Proper {Pa : Params} {A} : Proper (eq_itree eq ==> eq_itree eq) (@run_exc _ A).
Proof. intros X Y E. now apply run_exc_eqitree. Qed.

Ltac fleaf :=
  lazymatch goal with
  | |- fsim _ _ _ (raise _) _ _ => apply fsim_raise
  | |- fsim _ _ _ (raiseUB _) _ _ => apply fsim_raiseUB
  | |- fsim _ _ _ (raiseOOM _) _ _ => apply fsim_raiseOOM
  | |- fsim _ _ _ (Ret _) _ (Ret _) => now apply fsim_ret
  end.

Section BlockSim.
  Context {Pa : Params}.
  Existing Instance MemoryModelPrimitivesV.
  Context (g0 : global_env) (tbl : IntMap (definition dtyp (cfg dtyp))).
  Abbreviation fs := (fsim g0 tbl).
  Abbreviation bs := (bsim g0 tbl).
  Abbreviation ms := (msim g0 tbl).
  Abbreviation LE := (CallL +' CgE).

  Definition ok_callee : function_id -> Prop := fun fn => forall v, RM.find fn g0 = Some v -> callee_ok tbl v.

  #[global] Instance bsim_Proper {A B} (RR : FusedS * A -> B -> Prop) :
    Proper (eq_itree eq ==> eq ==> eutt eq ==> iff) (bsim g0 tbl RR).
  Proof. intros X Y E s ? <- t u E2. unfold bsim. now rewrite E, E2. Qed.

  Lemma fsim_map_same {X Y} (f : X -> CFGtop Y) (g : X -> itree LE Y) l s :
    (forall x, In x l -> fs (same s) (f x) s (g x)) -> fs (same s) (map_monad f l) s (map_monad g l).
  Proof.
    induction l as [| x l IH]; intros H; cbn [map_monad]; mnorm; [now apply fsim_ret |].
    eapply fsim_bind; [apply H; now left |]. intros ? a ? [-> <-].
    eapply fsim_bind; [apply IH; intros; apply H; now right |]. intros ? b ? [-> <-].
    now apply fsim_ret.
  Qed.

  (** ** φs *)
  Lemma fsim_phi from p s : phi_ok p -> snd (snd s) = g0 ->
    fs (same s) (denote_phi from p) s (lm_phi g0 (ls_of s) from p).
  Proof.
    destruct p as [[id [? dt args]] md]; cbn [phi_ok denote_phi lm_phi]. intros Hp Hg.
    destruct (assoc from args) eqn:Ha; mnorm; [| apply fsim_raise].
    unfold denote_exp', withCall. eapply fsim_bind; [apply fsim_exp; [eapply assoc_lexp; eauto | exact Hg] |].
    intros ? v ? [-> <-]. now apply fsim_ret.
  Qed.

  Lemma LBT_writes dvs m f stk g : exists us,
    LBT (map_monad (fun '(id, dv) => lwrite id dv) dvs : CFGtop (list unit)) (m, ((f, stk), g)) ≈
      Ret ((m, ((upd_local_sf f (fold_left (fun l '(id, dv) => Maps.add id dv l) dvs (stack_vars f)), stk), g)), us).
  Proof.
    revert f. induction dvs as [| [id dv] dvs IH]; intros f; cbn [map_monad fold_left]; mnorm.
    - exists []. rewrite LBT_ret. destruct f; reflexivity.
    - destruct (IH (upd_local_sf f (Maps.add id dv (stack_vars f)))) as [us Hus].
      exists (tt :: us). rewrite LBT_bind. unfold lwrite. rewrite LBT_lwrite, Eqit.bind_ret_l. cbn.
      rewrite LBT_bind, Hus, Eqit.bind_ret_l. cbn. rewrite LBT_ret. reflexivity.
  Qed.

  Lemma lm_writes dvs l m :
    fold_left (fun s '(id, dv) => lm_lwrite id dv s) dvs {| l_env := l; l_mem := m |} =
      {| l_env := fold_left (fun l '(id, dv) => Maps.add id dv l) dvs l; l_mem := m |}.
  Proof. revert l; induction dvs as [| [id dv] dvs IH]; intros l; cbn; [reflexivity | apply IH]. Qed.

  Lemma fsim_phis from phis s : Forall phi_ok phis -> snd (snd s) = g0 ->
    fs (irel g0 (snd (fst (snd s)))) (denote_phis from phis) s (lm_phis g0 from phis (ls_of s)).
  Proof.
    intros Hp Hg. unfold denote_phis, lm_phis. mnorm.
    eapply fsim_bind; [apply fsim_map_same; intros p Hin; apply fsim_phi; [eapply Forall_forall; eauto | exact Hg] |].
    intros ? dvs ? [-> <-]. destruct s as [m [[f stk] g]].
    destruct (LBT_writes dvs m f stk g) as [us Hus].
    eapply fsim_lstep; [exact Hus |]. apply fsim_ret. cbn [irel snd fst] in *.
    split; [| now split]. unfold ls_of; cbn [fst snd]. rewrite lm_writes. reflexivity.
  Qed.

  (** ** Terminators *)
  Lemma fsim_term t s : term_ok t -> snd (snd s) = g0 ->
    fs (same s) (denote_terminator t) s (lm_term g0 (ls_of s) t).
  Proof.
    destruct t as [[iid []] md]; cbn [term_ok]; intros Ht Hg; try contradiction;
      repeat match goal with p : (_ * _)%type |- _ => destruct p | p : texp _ |- _ => destruct p end;
      cbn [denote_terminator lm_term]; mnorm; try (now apply fsim_ret).
    all: unfold denote_exp', withCall; eapply fsim_bind; [now apply fsim_exp | intros ? a ? [-> <-]].
    all: try now apply fsim_ret.
    destruct a as [b | |]; try fleaf. destruct b; try fleaf.
    destruct sz; cbv beta iota; try fleaf. destruct (VellvmIntegers.equ _ _); fleaf.
  Qed.
  (** ** Instructions *)
  Lemma bsim_call {A B} (RR : FusedS * A -> B -> Prop) t cc fv args s (k : exc + dvalue -> CFGtop A) k' :
    snd (snd s) = g0 -> callee_ok tbl fv ->
    (forall v sm, bs RR (k (inr v)) (of_sstate sm, snd s) (k' (v, sm))) ->
    bs RR (trigger (Call t cc fv args) >>= k) s (trigger (LCall t cc fv args (fst s)) >>= k').
  Proof.
    intros Hg Hc Hk. unfold bsim. rewrite run_exc_bind.
    eapply fsim_eutt_l.
    { rewrite run_exc_trigger by reflexivity. unfold ITree.map. rewrite Eqit.bind_bind.
      setoid_rewrite Eqit.bind_ret_l. reflexivity. }
    apply fsim_call; auto.
  Qed.

  Lemma bsim_lift_call_return fa ra rng loc loc' dt args v s :
    bs (fun '(s', r) '(m', r') => s' = (m', snd s) /\ r = r' /\ exists w, r = inr w)
      (check_call_return fa ra rng loc dt args (inr v)) s
      (run_mem (check_call_return fa ra rng loc' dt args (inr v)) (fst s)).
  Proof.
    apply bsim_of_fsim.
    - unfold check_call_return, apply_attrs, assert_attrs_dereferenceable, assert_dereferenceable. nx.
    - unfold check_call_return. mnorm. rewrite run_mem_bind.
      eapply fsim_bind; [apply msim_lift; intros ? Hx; eapply call_result_msg, Hx |].
      intros s' [] [m' []] [-> _]. cbv beta iota. rewrite run_mem_bind.
      eapply fsim_bind; [apply msim_apply_attrs |]. intros s'' w [m'' w'] [-> <-].
      rewrite run_mem_ret. apply fsim_ret. cbn. eauto.
  Qed.

  Lemma bsim_instr i varargs s : instr_ok ok_callee i -> snd (snd s) = g0 ->
    bs (irel g0 (snd (fst (snd s)))) (denote_instr i varargs) s (lm_instr g0 i (ls_of s)).
  Proof.
    intros Hi Hg.
    destruct i as [[pt ins] md] eqn:Hieq.
    destruct (match ins with INSTR_Call _ _ _ _ => true | _ => false end) eqn:Hcall.
    2:{ apply bsim_of_fsim.
        - eapply nexc_instr; [exact Hi |]. intros ? ? ? ? ? E. cbn in E. subst ins. discriminate.
        - destruct pt as [id | id], ins; cbn [instr_ok] in Hi; try contradiction; try discriminate;
            repeat match goal with p : (_ * _)%type |- _ => destruct p | p : texp _ |- _ => destruct p end;
            cbn [instr_ok] in Hi; try contradiction.
          + now apply fsim_op.
          + now apply fsim_alloca.
          + now apply fsim_load.
          + apply fsim_ret. cbn. now repeat split.
          + destruct Hi. now apply fsim_store. }
    destruct ins; try discriminate.
    repeat match goal with p : (_ * _)%type |- _ => destruct p | p : texp _ |- _ => destruct p end.
    cbn [instr_ok] in Hi.
    repeat match type of Hi with context [match ?x with _ => _ end] => destruct x; try contradiction end.
    all: destruct Hi as (Hargs & Hin & Hcal).
    all: cbn [denote_instr lm_instr]; mnorm; rewrite Hin; cbv beta iota;
    (eapply bsim_bind;
      [apply bsim_of_fsim; [ | apply fsim_args; [exact Hargs | exact Hg | reflexivity]] |]);
    [ apply nexc_map_monad; intros [[t op] attrs] Hx; eapply Forall_forall in Hargs; [| exact Hx];
      destruct Hargs as [-> Hop]; apply nexc_bind; [now apply nexc_exp | intros];
      apply nexc_bind; [apply nexc_apply_attrs | intros; apply nexc_ret]
    | intros ? vs ? [-> <-] ];
    unfold denote_operand_bundles; cbn [map_monad]; mnorm; rewrite !Eqit.bind_ret_l, !Eqit.bind_bind;
    (eapply bsim_bind;
      [apply bsim_of_fsim; [now apply nexc_exp | unfold denote_exp', withCall; cbn [denote_exp lookup_id]; now apply fsim_gread] |]);
    intros ? fv ? (-> & <- & Hf); try rewrite !Eqit.bind_bind;
    (apply bsim_call; [exact Hg | now apply Hcal |]); intros v sm; cbv beta iota zeta;
    (eapply bsim_bind; [apply bsim_lift_call_return |]); intros ? r [m' r'] (-> & <- & w & ->); cbv beta iota;
    mnorm; rewrite Eqit.bind_ret_l; idtac.
    - apply bsim_of_fsim; [nx |]. cbn [snd fst] in *. eapply fsim_lret; [unfold lwrite; apply LBT_lwrite |].
      cbn [irel]. now repeat split.
    - apply bsim_of_fsim; [nx |]. apply fsim_ret. cbn [irel snd fst] in *. now repeat split.
  Qed.
  (** ** Code and blocks *)
  Lemma bsim_code c varargs s : Forall (instr_ok ok_callee) c -> snd (snd s) = g0 ->
    bs (irel g0 (snd (fst (snd s)))) (denote_code c varargs) s (lm_code g0 c (ls_of s)).
  Proof.
    unfold denote_code. intros Hc. revert s. induction Hc as [| i c Hi Hc IH]; intros s Hg;
      cbn [loop_monad lm_code]; mnorm.
    - apply bsim_of_fsim; [apply nexc_ret | apply fsim_ret]. cbn. now repeat split.
    - eapply bsim_bind; [now apply bsim_instr |]. intros s' [] ls (-> & Hs & Hg').
      rewrite <- Hs. now apply IH.
  Qed.

  Definition brel {A} (stk : stack) : FusedS * A -> lstate * A -> Prop :=
    fun '(s', r) '(ls, r') => ls = ls_of s' /\ snd (fst (snd s')) = stk /\ snd (snd s') = g0 /\ r = r'.

  Lemma bsim_block b from varargs s : block_ok ok_callee b -> snd (snd s) = g0 ->
    bs (brel (snd (fst (snd s)))) (denote_block b from varargs) s (lm_block g0 b from (ls_of s)).
  Proof.
    intros (Hp & Hc & Ht) Hg. unfold denote_block, lm_block. mnorm.
    eapply bsim_bind; [apply bsim_of_fsim; [now apply nexc_phis | now apply fsim_phis] |].
    intros s1 [] ls1 (-> & H1 & H2).
    eapply bsim_bind; [now apply bsim_code |]. intros s2 [] ls2 (-> & H3 & H4).
    rewrite <- (Eqit.bind_ret_r (denote_terminator (blk_term b))).
    eapply bsim_bind; [apply bsim_of_fsim; [now apply nexc_term | now apply fsim_term] |].
    intros s3 r r' [-> <-]. apply bsim_of_fsim; [apply nexc_ret | apply fsim_ret].
    cbn [brel]. repeat split; congruence.
  Qed.

  (** ** Control-flow graphs *)
  Lemma run_exc_iter {I R} (f : I -> CFGtop (I + R)) i :
    run_exc (ITree.iter f i) ≈
      ITree.iter (fun i => run_exc (f i) >>= fun r => match r with
                                                  | inl x => Ret (inr (inl x))
                                                  | inr (inl j) => Ret (inl j)
                                                  | inr (inr a) => Ret (inr (inr a))
                                                  end) i.
  Proof.
    revert i. coinduction c CIH. intros i.
    rewrite (unfold_iter f i), unfold_iter, run_exc_bind, Eqit.bind_bind.
    ebind. intros r ? <-. destruct r as [x | [j | a]]; cbn [exc_k]; rewrite ?Eqit.bind_ret_l; cbv beta iota.
    - reflexivity.
    - rewrite unfold_run_exc_strong. cbn [observe]. constructor. apply CIH.
    - rewrite run_exc_ret. reflexivity.
  Qed.
  Lemma fsim_iter {I1 I2 R1 R2} (II : FusedS * I1 -> I2 -> Prop) (RR : FusedS * R1 -> R2 -> Prop)
    (f : I1 -> CFGtop (I1 + R1)) (g : I2 -> itree LE (I2 + R2)) :
    (forall s i j, II (s, i) j ->
       fs (fun '(s', r) r' => match r, r' with
                            | inl i, inl j => II (s', i) j
                            | inr a, inr b => RR (s', a) b
                            | _, _ => False
                            end) (f i) s (g j)) ->
    forall s i j, II (s, i) j -> fs RR (ITree.iter f i) s (ITree.iter g j).
  Proof.
    intros H s i j Hij. unfold fsim, LBT.
    rewrite (interp_iter' lh f (fun i => interp lh (f i)) ltac:(intros; cbv beta; reflexivity) i).
    rewrite (interp_state_iter' _ lsh (fun i => interp lh (f i)) i s).
    unfold Basics.iter, MonadIter_stateT0, Basics.iter, MonadIter_itree. cbn.
    revert Hij. generalize (s, i). clear s i. intros si Hij.
    eapply ruttc_iter with (II := II); [| exact Hij].
    intros [s i] j' Hj. cbn [fst snd]. rewrite <- (Eqit.bind_ret_r (g j')).
    eapply ruttc_bind; [apply H, Hj |]. intros [s' [x | a]] [y | b] Hr; try contradiction;
      step; cbn; constructor; constructor; exact Hr.
  Qed.
  Lemma bsim_ocfg bmap varargs from src s :
    (forall id b, RM.find id bmap = Some b -> block_ok ok_callee b) -> snd (snd s) = g0 ->
    bs (brel (snd (fst (snd s)))) (denote_ocfg_map bmap varargs (from, src)) s
       (lm_ocfg g0 bmap ((from, src), ls_of s)).
  Proof.
    intros Hb Hg. unfold bsim, denote_ocfg_map, lm_ocfg.
    eapply fsim_eutt_l; [apply run_exc_iter |].
    remember (snd (fst (snd s))) as stk eqn:Hs. symmetry in Hs.
    eapply fsim_iter with
      (II := fun '(s, i) '(j, ls) => i = j /\ ls = ls_of s /\ snd (fst (snd s)) = stk /\ snd (snd s) = g0);
      [| now repeat split].
    clear s Hs Hg. intros s [from' src'] [i' ls] (<- & -> & Hs & Hg). cbv beta iota.
    destruct (RM.find src' bmap) eqn:Hf; mnorm.
    - rewrite run_exc_bind, Eqit.bind_bind.
      eapply fsim_bind; [apply bsim_block; [eapply Hb; eauto | exact Hg] |].
      intros s3 [x | bd] [ls3 bd'] H; [contradiction |]. destruct H as (-> & H1 & H2 & <-).
      destruct bd; cbn [exc_k]; rewrite run_exc_ret, Eqit.bind_ret_l; cbv beta iota;
        apply fsim_ret; cbn [brel no_exc]; repeat split; congruence.
    - rewrite run_exc_ret, Eqit.bind_ret_l. cbv beta iota. apply fsim_ret. cbn. now repeat split.
  Qed.

  Lemma bsim_cfg bmap (c : cfg dtyp) varargs s :
    (forall id b, RM.find id bmap = Some b -> block_ok ok_callee b) -> snd (snd s) = g0 ->
    bs (brel (snd (fst (snd s)))) (denote_cfg_map bmap c varargs) s (lm_cfg g0 bmap c (ls_of s)).
  Proof.
    intros Hb Hg. unfold denote_cfg_map, lm_cfg. mnorm.
    eapply bsim_bind; [now apply bsim_ocfg |]. intros s' r [ls r'] (-> & Hs & Hg' & <-).
    destruct r; cbv beta iota.
    - apply bsim_of_fsim; [apply nexc_raise | apply fsim_raise].
    - apply bsim_of_fsim; [apply nexc_ret | apply fsim_ret]. cbn. now repeat split.
  Qed.
End BlockSim.

(** ** [supported] gives [fun_ok] *)
Section Supp.
  Lemma raw_eqb_eq a b : raw_eqb a b = true -> a = b.
  Proof.
    destruct a, b; cbn; try discriminate; intros H;
      try apply String.eqb_eq in H; try apply Z.eqb_eq in H; congruence.
  Qed.

  Lemma op_is_lexp lty t e : op_is lty t e = true -> lexp e.
  Proof. destruct e; cbn; try discriminate; trivial. Qed.

  Lemma sup_align_num anns : sup_align anns = true -> find_option ann_num_elements anns = None.
  Proof.
    induction anns as [| a anns IH]; cbn; auto. destruct a; try discriminate.
    rewrite Bool.andb_true_iff. intros [_ H]. now apply IH.
  Qed.

  Lemma arity_in defs f n : arity_of defs f = Some n -> In f (map fst defs).
  Proof.
    unfold arity_of. destruct (find _ _) as [[g k] |] eqn:Hf; cbn; [| discriminate]. intros _.
    apply find_some in Hf as [Hin He]. apply raw_eqb_eq in He. subst g.
    apply (in_map fst) in Hin. exact Hin.
  Qed.

  Ltac andb := repeat match goal with
    | H : (_ && _)%bool = true |- _ => apply Bool.andb_true_iff in H; destruct H
    end.

  Lemma sup_instr_ok defs (cok : function_id -> Prop) lty entry i :
    (forall f, In f (map fst defs) -> cok f /\ IntrinsicsDefinitions.is_intrinsic f = false) ->
    sup_instr defs lty entry i = true -> instr_ok cok i.
  Proof.
    intros Hd. destruct i as [[[id | id] ins] md]; destruct ins; cbn; try discriminate;
      repeat match goal with p : (_ * _)%type |- _ => destruct p | p : texp _ |- _ => destruct p end;
      intros H;
      repeat (match type of H with context [match ?x with _ => _ end] => destruct x eqn:?; try discriminate end);
      andb; try discriminate;
      repeat match goal with
        | H : op_is _ _ _ = true |- _ => apply op_is_lexp in H
        | H : sup_align _ = true |- _ => apply sup_align_num in H
        end; cbn; auto.
    all: destruct (Hd id1 ltac:(eapply arity_in; eassumption)) as [Hc Hi].
    all: repeat split; auto.
    all: try (unfold IntrinsicsDefinitions.is_intrinsic in Hi; destruct id1;
              try destruct (IntrinsicsDefinitions.lookup_intrinsic _); congruence).
    all: apply Forall_forall; intros [[ta ea] attrs] Hx;
         match goal with H : forallb _ ?l = true, Hx : In _ ?l |- _ => eapply forallb_forall in H; [| exact Hx] end;
         cbn in *; andb; split; [destruct attrs; congruence | eapply op_is_lexp; eauto].
  Qed.
  Lemma sup_term_ok lty bids t : (let '(_, t, _) := t in sup_term lty bids t) = true -> term_ok t.
  Proof.
    destruct t as [[iid t] md]; destruct t; cbn; try discriminate;
      repeat match goal with p : (_ * _)%type |- _ => destruct p | p : texp _ |- _ => destruct p end;
      intros H; andb; auto; eapply op_is_lexp; eauto.
  Qed.

  Lemma sup_cfg_ok defs (cok : function_id -> Prop) ptys args c :
    (forall f, In f (map fst defs) -> cok f /\ IntrinsicsDefinitions.is_intrinsic f = false) ->
    sup_cfg defs ptys args c = true -> cfg_ok cok c.
  Proof.
    intros Hd H. unfold sup_cfg in H. andb. unfold cfg_ok. apply Forall_forall. intros b Hb.
    match goal with H : forallb _ (blks c) = true |- _ => eapply forallb_forall in H; [| exact Hb] end.
    andb. repeat split.
    - apply Forall_forall. intros [[id [? t pargs]] md] Hp.
      match goal with H : forallb _ (blk_phis b) = true |- _ => eapply forallb_forall in H; [| exact Hp] end.
      cbn in *. andb. apply Forall_forall. intros [p e] Hpe.
      match goal with H : forallb _ pargs = true |- _ => eapply forallb_forall in H; [| exact Hpe] end.
      cbn in *. andb. eapply op_is_lexp; eauto.
    - apply Forall_forall. intros i Hi.
      match goal with H : forallb _ (blk_code b) = true |- _ => eapply forallb_forall in H; [| exact Hi] end.
      eapply sup_instr_ok; eauto.
    - eapply sup_term_ok; eauto.
  Qed.

  Definition dnames' (p : CFG.mcfg dtyp) : list function_id :=
    map (fun d => dc_name (df_prototype d)) (m_definitions p).

  Lemma supported_fun_ok p df : supported p = true -> In df (m_definitions p) ->
    fun_ok (fun fn => In fn (dnames' p)) df.
  Proof.
    unfold supported. intros H Hdf. andb.
    match goal with H : forallb (fun d => _) (m_definitions p) = true |- _ =>
      eapply forallb_forall in H; [| exact Hdf] end.
    andb. unfold fun_ok. eapply sup_cfg_ok; [| eassumption].
    intros f Hf. rewrite map_map in Hf. cbn in Hf. split; [exact Hf |].
    match goal with H : forallb (fun '(f, _) => negb _) _ = true |- _ =>
      apply in_map_iff in Hf as (d & <- & Hd); eapply forallb_forall in H;
        [| apply in_map_iff; exists d; split; [reflexivity | exact Hd]] end.
    cbn in *. now apply Bool.negb_true_iff.
  Qed.
End Supp.
