(** * Rules for the monotonicity of the denotation

    [mono_topK] is the simulation indexed by a world (Theory/WSimK/),
    at the signature of the denotation and the relations of
    Theory/DenotationRelations.v over a world structure
    (Theory/World.v).  The questions of the two sides are related at
    the current world.  An answer leads to any later world, and is
    related there.  The proofs with these rules do not move the world:
    the trees are not interpreted yet.

    This file has the rules for the constructs the denotation is made
    of, a predicate for a tree of the target that runs with no step of
    the source ([tgt_allK]), and the same rules at the signature with
    calls ([mono_cfgK]).  It starts with two facts that say nothing of
    a world: a related pair of computations with what each returns,
    and the relation on [unit]. *)

From Stdlib Require Import
  Program.Equality List String ZArith Lia.

From CTree Require Import
  CTree Eq Eq.WSim Interp.Fold Interp.Recursion Interp.WSimInterp Interp.WSimTranslate
  Interp.WSimRec.

From ITree Require Import
  Basics.Basics.

From Vellvm Require Import
  Theory.EOURel Utils Syntax Params EOU Semantics.DynamicValues Semantics.LLVMEvents
  Semantics.Handlers Semantics.Operations Semantics.Denotation Semantics.InterpretationStack
  Theory.Refinement.InterpRefinement Theory.ValueRefinement Theory.OperationFailure
  Theory.OperationMonotone Theory.OperationTyped Theory.DenotationRelations Theory.FreezeFacts
  Theory.MemoryBytesFacts Semantics.MemoryBytes Theory.WSimK.WSimK Theory.WSimK.WSimKTranslate
  Theory.World.

Import ListNotations.

(* a computation related to another, with what each returns *)
Lemma eou_rel_rets {A1 A2} (R : A1 -> A2 -> Prop) (P1 : A1 -> Prop) (P2 : A2 -> Prop)
  (c1 : EOU A1) (c2 : EOU A2) :
  eou_rel R c1 c2 -> rets P1 c1 -> rets P2 c2 ->
  eou_rel (fun x y => R x y /\ P1 x /\ P2 y) c1 c2.
Proof.
  intros H H1 H2. destruct H; constructor.
  repeat split; auto.
Qed.

(* a computation related to another, with the fact that each returns *)
Lemma eou_rel_eqs {A1 A2} (R : A1 -> A2 -> Prop) (c1 : EOU A1) (c2 : EOU A2) :
  eou_rel R c1 c2 ->
  eou_rel (fun x y => R x y /\ c1 = raise_ret x /\ c2 = raise_ret y) c1 c2.
Proof. intros H. destruct H; constructor. repeat split; auto. Qed.

Definition unit_rel : rel unit unit := fun _ _ => True.

(** ** The value refinement is monotone in the relation on pointers *)
Section Incl.
  Context {Pa : Params}.
  Variables RP RP' : ptr -> ptr -> Prop.
  Hypothesis INCL : forall p' p, RP p' p -> RP' p' p.

  Lemma bit_refine_incl b' b : bit_refine RP b' b -> bit_refine RP' b' b.
  Proof. intros []; constructor; auto. Qed.

  Lemma base_refine_incl b' b : base_refine RP b' b -> base_refine RP' b' b.
  Proof.
    intros []; constructor; auto.
    unfold bv_refine in *. eapply Forall2_impl; [| eassumption]. apply bit_refine_incl.
  Qed.

  Lemma dvalue_refine_incl v' v : dvalue_refine RP v' v -> dvalue_refine RP' v' v.
  Proof.
    revert v' v. apply (@dvalue_refine_ind _ RP (fun v' v => dvalue_refine RP' v' v));
      [intros v' | intros b' b H | intros p s' s _ IH | intros a s' s _ IH].
    - constructor.
    - constructor. now apply base_refine_incl.
    - constructor. exact IH.
    - constructor. exact IH.
  Qed.

  Lemma dvalue_refine_at_incl t v' v :
    dvalue_refine_at RP t v' v -> dvalue_refine_at RP' t v' v.
  Proof. intros (H & T' & T). repeat split; auto. now apply dvalue_refine_incl. Qed.
End Incl.

Section RulesK.
  Context {Pa : Params}.
  Variable K : world.
  Context {KL : world_laws K}.

  (** ** The label relation and the refinement *)

  (* the questions and the answers of the top signature, at a world *)
  Definition askK (w : K) : forall [A B], MCFGEtop A -> MCFGEtop B -> Prop :=
    ask_top (RP K w) (RG K w).
  Definition ansK (w : K) : forall [A B], MCFGEtop A -> MCFGEtop B -> A -> B -> Prop :=
    ans_top (RP K w) (RG K w).

  Definition KL_top {X Y} (RR : K -> rel X Y) : @klrel MCFGEtop MCFGEtop X Y K :=
    {| KRR := RR;
       KRask := askK;
       KRrcv := fun w A B e f x y w' => ext K w w' /\ ansK w' e f x y |}.

  (* the relations on answers, as families *)
  Definition ref_toK (t : dtyp) : K -> rel dvalue dvalue :=
    fun w => ref_to (RP K w) t.
  Definition ref_optK (top : option dtyp) : K -> rel dvalue dvalue :=
    fun w => ref_opt (RP K w) top.
  Definition grefK : K -> rel dvalue dvalue := fun w => gref (RP K w) (RG K w).
  Definition resK (ot : option dtyp) : K -> rel dvalue dvalue :=
    fun w => res_at (RP K w) ot.

  Lemma ref_toK_vref t w v' v : ref_toK t w v' v -> vref (RP K w) v' v.
  Proof. apply ref_to_vref. Qed.

  Lemma ref_toK_test t w v' v : ref_toK t w v' v -> test_at (RP K w) t v' v.
  Proof. apply ref_to_test. Qed.

  Lemma ref_optK_test top w v' v : ref_optK top w v' v -> test_opt (RP K w) top v' v.
  Proof. apply ref_opt_test. Qed.

  Lemma grefK_opt top w v' v :
    match top with Some t => dtyp_eqb t (DTYPE_Base DTYPE_Pointer) = true | None => True end ->
    grefK w v' v -> ref_optK top w v' v.
  Proof. apply gref_opt. Qed.

  Lemma grefK_ref_to w v' v : grefK w v' v -> ref_toK (DTYPE_Base DTYPE_Pointer) w v' v.
  Proof. apply gref_ref_to. Qed.

  (* Every answer of the target that names an object has one of the
     source: a pointer by the law of the world, and what is no pointer
     as any answer at the type of pointers. *)
  Lemma gref_totalK (w : K) v' :
    (exists w' v, ext K w w' /\ ref_to (RP K w') (DTYPE_Base DTYPE_Pointer) v' v) ->
    exists v w', ext K w w' /\ grefK w' v' v.
  Proof.
    intros (w' & v & EX & H).
    assert (NP : (forall p', v' <> DVALUE_Base (DVALUE_Pointer p')) ->
                 exists v w', ext K w w' /\ grefK w' v' v).
    { intros N. exists v, w'. split; [exact EX |]. split; [exact H |].
      intros p' p E. now apply N in E. }
    destruct v' as [[p' | | | | | | |] | |]; try (apply NP; discriminate).
    destruct (RG_total KL w p') as (w1 & p & EX1 & G & R).
    exists (DVALUE_Base (DVALUE_Pointer p)), w1. split; [exact EX1 |]. split.
    - split; [now repeat constructor | intros _; now repeat constructor].
    - intros q' q E' E. inversion E'; inversion E; subst. exact G.
  Qed.

  Definition mono_topK {X Y} (RR : K -> rel X Y) (w : K)
    (t : MCFGtop X) (s : MCFGtop Y) : Prop :=
    wsimK Logic.eq (KL_top RR) oom_top ub_top (@no_ang _) (@no_ang _) w
      (Active t) (Active s).

  (* the relations on values, carried to a later world *)
  Lemma vref_later (w w' : K) v' v :
    ext K w w' -> vref (RP K w) v' v -> vref (RP K w') v' v.
  Proof. intros EX. apply dvalue_refine_incl. intros ? ?. now apply (RP_mono KL). Qed.

  Lemma vat_later (w w' : K) t v' v :
    ext K w w' -> vat (RP K w) t v' v -> vat (RP K w') t v' v.
  Proof. intros EX. apply dvalue_refine_at_incl. intros ? ?. now apply (RP_mono KL). Qed.

  (** ** The constructs *)

  Lemma mono_topK_ret {X Y} (RR : K -> rel X Y) w x y :
    RR w x y -> mono_topK RR w (Ret x) (Ret y).
  Proof. intros HR. apply wsimK_ret; [reflexivity | exact HR]. Qed.

  (* the continuation runs in a world later than that of the prefix *)
  Lemma mono_topK_bind {X Y X' Y'} (SS : K -> rel X Y) (RR : K -> rel X' Y') w
    (t : MCFGtop X) (s : MCFGtop Y) (k : X -> MCFGtop X') (k' : Y -> MCFGtop Y') :
    mono_topK SS w t s ->
    (forall w' x y, ext K w w' -> SS w' x y -> mono_topK RR w' (k x) (k' y)) ->
    mono_topK RR w (CTree.bind t k) (CTree.bind s k').
  Proof.
    intros HT HK. unfold mono_topK.
    eapply wsimK_bind with (SS := fun w' x y => ext K w w' /\ SS w' x y).
    - intros; subst; reflexivity.
    - intros w' x y [EX HS]. now apply HK.
    - eapply wsimK_later with (later := ext K) in HT; [exact HT | ..].
      + apply (ext_refl KL).
      + apply (ext_trans KL).
      + intros ? ? <-. apply (ext_refl KL).
      + intros ? ? ? ? ? ? ? ? [EX _]. exact EX.
  Qed.

  Lemma mono_topK_vis {X Y A B} (RR : K -> rel X Y) w
    (e : MCFGEtop A) (f : MCFGEtop B) (k : A -> MCFGtop X) (k' : B -> MCFGtop Y) :
    askK w e f ->
    (forall x, exists y w', ext K w w' /\ ansK w' e f x y) ->
    (forall w' x y, ext K w w' -> ansK w' e f x y -> mono_topK RR w' (k x) (k' y)) ->
    mono_topK RR w (Vis e k) (Vis f k').
  Proof.
    intros HA EX HK. apply wsimK_event; cbn; auto.
    intros x y w' [EX' H]. now apply HK.
  Qed.

  (* an event alone: it returns its answer, in the world the answer led to *)
  Lemma mono_topK_event {A B} (RR : K -> rel A B) w (e : MCFGEtop A) (f : MCFGEtop B) :
    askK w e f ->
    (forall x, exists y w', ext K w w' /\ ansK w' e f x y) ->
    (forall w' x y, ext K w w' -> ansK w' e f x y -> RR w' x y) ->
    mono_topK RR w (Vis e (fun x => Ret x)) (Vis f (fun x => Ret x)).
  Proof.
    intros HA EX HR. apply mono_topK_vis; auto.
    intros w' x y EX' HXY. apply mono_topK_ret. auto.
  Qed.

  (* a pure computation: one world *)
  Lemma mono_topK_lift {X Y} (RR : K -> rel X Y) w (c : EOU X) (c' : EOU Y) :
    eou_rel (RR w) c c' -> mono_topK RR w (EOU_to_ctree c) (EOU_to_ctree c').
  Proof.
    intros [y x HR | s m | s m | m s]; cbn.
    - apply mono_topK_ret. exact HR.
    - unfold raiseUB, trigger_cast'. apply wsimK_ub_vis. exact I.
    - unfold raise, trigger_cast'. apply wsimK_ub_vis. exact I.
    - unfold raiseOOM, trigger_cast'. apply wsimK_oom; [exact I | intros []].
  Qed.

  (* the source fails *)
  Lemma mono_topK_fail {X Y} (RR : K -> rel X Y) w (t : MCFGtop X) k s :
    mono_topK RR w t (raise (E := MCFGEtop) (B := DrawB) k s).
  Proof. unfold raise, trigger_cast'. apply wsimK_ub_vis. exact I. Qed.

  (* a weaker relation on the results, at the worlds later than [w] *)
  Lemma mono_topK_weaken {X Y} (RR RR' : K -> rel X Y) w (t : MCFGtop X) (s : MCFGtop Y) :
    (forall w' x y, ext K w w' -> RR w' x y -> RR' w' x y) ->
    mono_topK RR w t s -> mono_topK RR' w t s.
  Proof.
    intros WK H.
    eapply wsimK_Seq_l with (t := Active (CTree.bind t (fun x => Ret x)));
      [apply ActAct; apply Equ.bind_ret_r |].
    eapply wsimK_Seq_r with (s := Active (CTree.bind s (fun y => Ret y)));
      [apply ActAct; apply Equ.bind_ret_r |].
    eapply mono_topK_bind; [exact H |]. intros w' x y EX HR. apply mono_topK_ret. auto.
  Qed.

  (* a list of expressions, each at its type: the values of the earlier
     ones are carried to the world of the last *)
  Lemma mono_topK_map_monad {A} (ts : A -> dtyp)
    (f g : A -> MCFGtop dvalue) (l : list A) : forall w,
    (forall w' a, ext K w w' -> In a l ->
             mono_topK (fun w'' => vat (RP K w'') (ts a)) w' (f a) (g a)) ->
    mono_topK (fun w' xs ys => Forall2 (vref (RP K w')) xs ys
                             /\ Forall2 dvalue_has_dtyp xs (map ts l)
                             /\ Forall2 dvalue_has_dtyp ys (map ts l))
      w (map_monad f l) (map_monad g l).
  Proof.
    induction l as [| a l IH]; intros w HIN; cbn.
    - apply mono_topK_ret. repeat split; constructor.
    - eapply mono_topK_bind; [apply HIN; [apply (ext_refl KL) | now left] |].
      intros w1 x y EX1 (R & T' & T).
      eapply mono_topK_bind.
      { apply IH. intros w' b EX' Hb. apply HIN; [| now right].
        eapply (ext_trans KL); eauto. }
      intros w2 xs ys EX2 (HR & HT' & HT). apply mono_topK_ret.
      repeat split; constructor; auto.
      eapply vref_later; eauto.
  Qed.

  (* two results, each a function of a value *)
  Lemma mono_idK {X Y X' Y'} (RR : K -> rel X' Y') w (a : X) (b : Y) (f : X -> X') (g : Y -> Y') :
    RR w (f a) (g b) ->
    mono_topK RR w (CTree.bind (Ret a) (fun x => Ret (f x)))
                   (CTree.bind (Ret b) (fun y => Ret (g y))).
  Proof.
    intros H. unfold mono_topK.
    eapply wsimK_bind with (SS := fun w' x y => w' = w /\ x = a /\ y = b).
    - intros; subst; reflexivity.
    - intros ? ? ? (-> & -> & ->). now apply mono_topK_ret.
    - apply wsimK_ret; [reflexivity | cbn; auto].
  Qed.

  (** ** What the target does by itself *)
  Definition tgt_allK {X} (P : X -> Prop) (t : MCFGtop X) : Prop :=
    forall Y (RR : K -> rel X Y) w (s : MCFGtop Y),
      (forall x, P x -> mono_topK RR w (Ret x) s) -> mono_topK RR w t s.

  Lemma tgt_allK_ret {X} (P : X -> Prop) x : P x -> tgt_allK P (Ret x).
  Proof. intros H Y RR w s HK. now apply HK. Qed.

  Lemma tgt_allK_stuck {X} (P : X -> Prop) : tgt_allK P (Stuck : MCFGtop X).
  Proof. intros Y RR w s HK. apply wsimK_stuck_Seq. reflexivity. Qed.

  Lemma tgt_allK_impl {X} (P Q : X -> Prop) (t : MCFGtop X) :
    (forall x, P x -> Q x) -> tgt_allK P t -> tgt_allK Q t.
  Proof. intros H Ht Y RR w s HK. apply Ht. auto. Qed.

  Lemma tgt_allK_br {X Z} (P : X -> Prop) (c : DrawB Z) (k : Z -> MCFGtop X) :
    (forall z, tgt_allK P (k z)) -> tgt_allK P (Br c k).
  Proof. intros H Y RR w s HK. apply wsimK_br_l. intros z. now apply H. Qed.

  Lemma tgt_allK_bind {X X'} (P : X -> Prop) (Q : X' -> Prop)
    (t : MCFGtop X) (k : X -> MCFGtop X') :
    tgt_allK P t -> (forall x, P x -> tgt_allK Q (k x)) -> tgt_allK Q (CTree.bind t k).
  Proof.
    intros Ht Hk Y RR w s HK. unfold mono_topK.
    eapply wsimK_Seq_r with (s := Active (CTree.bind (Ret tt) (fun _ : unit => s)));
      [apply ActAct; apply Equ.bind_ret_l |].
    eapply wsimK_bind with (SS := fun w' x (_ : unit) => w' = w /\ P x).
    - intros; subst; reflexivity.
    - intros w' x [] [-> Px]. now apply Hk.
    - apply (Ht unit (fun w' x (_ : unit) => w' = w /\ P x)).
      intros x Px. apply mono_topK_ret. auto.
  Qed.

  (** ** The rules, at the signature with calls *)

  Definition KL_cfg {X Y} (RR : K -> rel X Y) : @klrel CFGEtop CFGEtop X Y K :=
    {| KRR := RR;
       KRask := fun w => sum_ask (ask_Call (RP K w)) (askK w);
       KRrcv := fun w A B e f x y w' =>
                  ext K w w' /\ sum_rcv (ans_Call (RP K w')) (ansK w') e f x y |}.

  Definition mono_cfgK {X Y} (RR : K -> rel X Y) (w : K)
    (t : CFGtop X) (s : CFGtop Y) : Prop :=
    wsimK Logic.eq (KL_cfg RR) (ext_oom oom_top) (ext_ub ub_top) (@no_ang _) (@no_ang _) w
      (Active t) (Active s).

  Lemma mono_cfgK_ret {X Y} (RR : K -> rel X Y) w x y :
    RR w x y -> mono_cfgK RR w (Ret x) (Ret y).
  Proof. intros HR. apply wsimK_ret; [reflexivity | exact HR]. Qed.

  Lemma mono_cfgK_bind {X Y X' Y'} (SS : K -> rel X Y) (RR : K -> rel X' Y') w
    (t : CFGtop X) (s : CFGtop Y) (k : X -> CFGtop X') (k' : Y -> CFGtop Y') :
    mono_cfgK SS w t s ->
    (forall w' x y, ext K w w' -> SS w' x y -> mono_cfgK RR w' (k x) (k' y)) ->
    mono_cfgK RR w (CTree.bind t k) (CTree.bind s k').
  Proof.
    intros HT HK. unfold mono_cfgK.
    eapply wsimK_bind with (SS := fun w' x y => ext K w w' /\ SS w' x y).
    - intros; subst; reflexivity.
    - intros w' x y [EX HS]. now apply HK.
    - eapply wsimK_later with (later := ext K) in HT; [exact HT | ..].
      + apply (ext_refl KL).
      + apply (ext_trans KL).
      + intros ? ? <-. apply (ext_refl KL).
      + intros ? ? ? ? ? ? ? ? [EX _]. exact EX.
  Qed.

  Lemma mono_cfgK_vis {X Y A B} (RR : K -> rel X Y) w
    (e : CFGEtop A) (f : CFGEtop B) (k : A -> CFGtop X) (k' : B -> CFGtop Y) :
    KRask (KL_cfg RR) w e f ->
    (forall x, exists y w', KRrcv (KL_cfg RR) w e f x y w') ->
    (forall w' x y, KRrcv (KL_cfg RR) w e f x y w' -> mono_cfgK RR w' (k x) (k' y)) ->
    mono_cfgK RR w (Vis e k) (Vis f k').
  Proof.
    intros HA EX HK. apply wsimK_event; auto.
    intros x y w' H. now apply HK.
  Qed.

  Lemma mono_cfgK_event {A B} (RR : K -> rel A B) w (e : CFGEtop A) (f : CFGEtop B) :
    KRask (KL_cfg RR) w e f ->
    (forall x, exists y w', KRrcv (KL_cfg RR) w e f x y w') ->
    (forall w' x y, KRrcv (KL_cfg RR) w e f x y w' -> RR w' x y) ->
    mono_cfgK RR w (Vis e (fun x => Ret x)) (Vis f (fun x => Ret x)).
  Proof.
    intros HA EX HR. apply mono_cfgK_vis; auto.
    intros w' x y HXY. apply mono_cfgK_ret. eauto.
  Qed.

  Lemma mono_cfgK_lift {X Y} (RR : K -> rel X Y) w (c : EOU X) (c' : EOU Y) :
    eou_rel (RR w) c c' -> mono_cfgK RR w (EOU_to_ctree c) (EOU_to_ctree c').
  Proof.
    intros [y x HR | s m | s m | m s]; cbn.
    - apply mono_cfgK_ret. exact HR.
    - unfold raiseUB, trigger_cast'. apply wsimK_ub_vis. exact I.
    - unfold raise, trigger_cast'. apply wsimK_ub_vis. exact I.
    - unfold raiseOOM, trigger_cast'. apply wsimK_oom; [exact I | intros []].
  Qed.

  (* the source fails, or is undefined *)
  Lemma mono_cfgK_fail {X Y} (RR : K -> rel X Y) w (t : CFGtop X) k s :
    mono_cfgK RR w t (raise (E := CFGEtop) (B := DrawB) k s).
  Proof. unfold raise, trigger_cast'. apply wsimK_ub_vis. exact I. Qed.

  Lemma mono_cfgK_ub {X Y} (RR : K -> rel X Y) w (t : CFGtop X) s :
    mono_cfgK RR w t (raiseUB (E := CFGEtop) (B := DrawB) s).
  Proof. unfold raiseUB, trigger_cast'. apply wsimK_ub_vis. exact I. Qed.

  Lemma mono_cfgK_weaken {X Y} (RR RR' : K -> rel X Y) w (t : CFGtop X) (s : CFGtop Y) :
    (forall w' x y, ext K w w' -> RR w' x y -> RR' w' x y) ->
    mono_cfgK RR w t s -> mono_cfgK RR' w t s.
  Proof.
    intros WK H.
    eapply wsimK_Seq_l with (t := Active (CTree.bind t (fun x => Ret x)));
      [apply ActAct; apply Equ.bind_ret_r |].
    eapply wsimK_Seq_r with (s := Active (CTree.bind s (fun y => Ret y)));
      [apply ActAct; apply Equ.bind_ret_r |].
    eapply mono_cfgK_bind; [exact H |]. intros w' x y EX HR. apply mono_cfgK_ret. auto.
  Qed.

  (* a list: the relation on the elements has to go to later worlds *)
  Lemma mono_cfgK_map_monad {A X Y} (RR : K -> rel X Y)
    (f : A -> CFGtop X) (g : A -> CFGtop Y) (l : list A) :
    (forall w w' x y, ext K w w' -> RR w x y -> RR w' x y) ->
    forall w,
    (forall w' a, ext K w w' -> In a l -> mono_cfgK RR w' (f a) (g a)) ->
    mono_cfgK (fun w' => Forall2 (RR w')) w (map_monad f l) (map_monad g l).
  Proof.
    intros LATER. induction l as [| a l IH]; intros w HIN; cbn.
    - apply mono_cfgK_ret. constructor.
    - eapply mono_cfgK_bind; [apply HIN; [apply (ext_refl KL) | now left] |].
      intros w1 x y EX1 HXY.
      eapply mono_cfgK_bind.
      { apply IH. intros w' b EX' Hb. apply HIN; [| now right].
        eapply (ext_trans KL); eauto. }
      intros w2 xs ys EX2 HXS. apply mono_cfgK_ret. constructor; eauto.
  Qed.

  (* the events of expressions, embedded *)
  Lemma mono_withCallK {X Y} (RR : K -> rel X Y) w (t : MCFGtop X) (s : MCFGtop Y) :
    mono_topK RR w t s -> mono_cfgK RR w (withCall t) (withCall s).
  Proof.
    intros SIM. unfold mono_cfgK, withCall.
    eapply wsimK_translate with (L1 := KL_top RR); [.. | exact SIM]; cbn; auto;
      intros; tauto.
  Qed.

  (* the source returns at once *)
  Lemma mono_cfgK_src_ret {X Y Z} (RR : K -> rel X Y) w (t : CFGtop X) (z : Z)
    (k : Z -> CFGtop Y) :
    mono_cfgK RR w t (k z) -> mono_cfgK RR w t (CTree.bind (Ret z) k).
  Proof.
    intros H. eapply wsimK_Seq_r with (s := Active (k z)); [| exact H].
    apply ActAct. symmetry. apply Equ.bind_ret_l.
  Qed.

  (* the source is undefined under a continuation *)
  Lemma mono_cfgK_ub_bind {X Y Z} (RR : K -> rel X Y) w (t : CFGtop X) s
    (k : Z -> CFGtop Y) :
    mono_cfgK RR w t (CTree.bind (raiseUB (E := CFGEtop) (B := DrawB) s) k).
  Proof.
    unfold raiseUB, trigger_cast'.
    eapply wsimK_Seq_r; [apply ActAct; symmetry; apply bind_vis |].
    apply wsimK_ub_vis. exact I.
  Qed.

End RulesK.

(** ** Values without provenance

    A value none of whose pointers has a provenance is related to
    itself at every world: this is what stands for reflexivity at the
    literals. *)
Section NoProv.
  Context {Pa : Params}.
  Variable R : ptr -> ptr -> Prop.
  Hypothesis HR : forall p, ptr_no_provenance p = true -> R p p.

  Lemma bits_np_refl bits :
    forallb memory_bit_no_provenance bits = true -> Forall2 (bit_refine R) bits bits.
  Proof.
    induction bits as [| b bits IH]; cbn; intros H; constructor.
    - apply andb_prop in H as [H _]. destruct b; constructor. now apply HR.
    - apply andb_prop in H as [_ H]. now apply IH.
  Qed.

  Lemma map_refl {A} (f : A -> memory_bit) l :
    (forall a, bit_refine R (f a) (f a)) -> Forall2 (bit_refine R) (map f l) (map f l).
  Proof. intros H. induction l; cbn; constructor; auto. Qed.

  Lemma base_np_refl b : dvalue_base_no_provenance b = true -> base_refine R b b.
  Proof.
    destruct b as [| | | | | | | sz bv]; cbn; intros H; try (constructor; auto; fail).
    constructor. unfold bv_refine. destruct bv; cbn [dvalue_bv_to_memory_bits].
    - rewrite memory_bits_from_map. apply map_refl. intros. constructor. now apply HR.
    - rewrite memory_bits_from_map. apply map_refl. intros. constructor.
    - now apply bits_np_refl.
  Qed.

  Lemma np_refl v : dvalue_no_provenance v = true -> dvalue_refine R v v.
  Proof.
    induction v as [b | p fields IH | a elts IH] using dvalue_ind; cbn; intros H.
    - constructor. now apply base_np_refl.
    - constructor. induction IH as [| v vs Hv _ IHl]; cbn in H; constructor.
      + apply andb_prop in H as [H _]. now apply Hv.
      + apply andb_prop in H as [_ H]. now apply IHl.
    - constructor. induction IH as [| v vs Hv _ IHl]; cbn in H; constructor.
      + apply andb_prop in H as [H _]. now apply Hv.
      + apply andb_prop in H as [_ H]. now apply IHl.
  Qed.
End NoProv.

Section NoProvK.
  Context {Pa : Params} {K : world} {KL : world_laws K}.

  Lemma ptr_np_RP (w : K) p : ptr_no_provenance p = true -> RP K w p p.
  Proof.
    unfold ptr_no_provenance. intros H.
    pose proof (RP_nil KL w (ptr_to_int p)) as N.
    destruct (int_to_ptr (ptr_to_int p) nil_prov) as [| | | q]; try discriminate H.
    destruct (eq_dec_ptr p q); [subst | discriminate H].
    now inversion N.
  Qed.

  Lemma np_vref (w : K) v : dvalue_no_provenance v = true -> vref (RP K w) v v.
  Proof. apply np_refl, ptr_np_RP. Qed.
End NoProvK.

(** ** Facts that go to a later world

    [Later P]: [P] holds at every world later than one where it holds.
    The tactic [later EX], for [EX : ext K w w'], carries to [w'] every
    hypothesis at [w] that has an instance; the others stay. *)
Section Later.
  Context {Pa : Params} {K : world} {KL : world_laws K}.

  Class Later (P : K -> Prop) : Prop :=
    later : forall w w', ext K w w' -> P w -> P w'.

  #[export] Instance Later_const (P : Prop) : Later (fun _ => P).
  Proof. intros w w' _ H. exact H. Qed.

  #[export] Instance Later_and (P Q : K -> Prop) :
    Later P -> Later Q -> Later (fun w => P w /\ Q w).
  Proof. intros HP HQ w w' EX [H1 H2]. split; [eapply HP | eapply HQ]; eauto. Qed.

  #[export] Instance Later_or (P Q : K -> Prop) :
    Later P -> Later Q -> Later (fun w => P w \/ Q w).
  Proof. intros HP HQ w w' EX [H | H]; [left; eapply HP | right; eapply HQ]; eauto. Qed.

  #[export] Instance Later_ext w0 : Later (fun w => ext K w0 w).
  Proof. intros w w' EX H. eapply (ext_trans KL); eauto. Qed.

  (* a fact asked at every later world *)
  #[export] Instance Later_all (Q : K -> Prop) :
    Later (fun w => forall w', ext K w w' -> Q w').
  Proof. intros w w' EX H w'' EX'. apply H. eapply (ext_trans KL); eauto. Qed.

  #[export] Instance Later_RP p' p : Later (fun w => RP K w p' p).
  Proof. intros w w' EX. now apply (RP_mono KL). Qed.

  #[export] Instance Later_gref v' v : Later (fun w => grefK K w v' v).
  Proof.
    intros w w' EX [[R T] G]. split; [split; [| exact T] |].
    - eapply dvalue_refine_incl; [| exact R]. intros ? ?. now apply (RP_mono KL).
    - intros p' p E' E. eapply (RG_mono KL); eauto.
  Qed.

  Lemma RP_later (w w' : K) : ext K w w' -> forall p' p, RP K w p' p -> RP K w' p' p.
  Proof. intros EX p' p. now apply (RP_mono KL). Qed.

  #[export] Instance Later_bit b' b : Later (fun w => bit_refine (RP K w) b' b).
  Proof. intros w w' EX. apply bit_refine_incl, RP_later, EX. Qed.

  #[export] Instance Later_base b' b : Later (fun w => base_refine (RP K w) b' b).
  Proof. intros w w' EX. apply base_refine_incl, RP_later, EX. Qed.

  #[export] Instance Later_bv sz (b' b : dvalue_bv sz) : Later (fun w => bv_refine (RP K w) b' b).
  Proof.
    intros w w' EX. unfold bv_refine. apply Forall2_impl. intros ? ?.
    apply bit_refine_incl, RP_later, EX.
  Qed.

  #[export] Instance Later_vref v' v : Later (fun w => vref (RP K w) v' v).
  Proof. intros w w' EX. apply dvalue_refine_incl, RP_later, EX. Qed.

  #[export] Instance Later_vat t v' v : Later (fun w => vat (RP K w) t v' v).
  Proof. intros w w' EX. apply dvalue_refine_at_incl, RP_later, EX. Qed.

  #[export] Instance Later_ref_to t v' v : Later (fun w => ref_toK K t w v' v).
  Proof. unfold ref_toK, ref_to, test_at. typeclasses eauto. Qed.

  #[export] Instance Later_res ot v' v : Later (fun w => resK K ot w v' v).
  Proof. unfold resK. destruct ot; cbn; typeclasses eauto. Qed.

  #[export] Instance Later_res_at ot v' v : Later (fun w => res_at (RP K w) ot v' v).
  Proof. apply Later_res. Qed.

  #[export] Instance Later_ref_opt top v' v : Later (fun w => ref_optK K top w v' v).
  Proof. unfold ref_optK. destruct top; cbn; [apply Later_ref_to | typeclasses eauto]. Qed.

  #[export] Instance Later_Forall2 {A B} (R : K -> A -> B -> Prop) l l' :
    (forall a b, Later (fun w => R w a b)) -> Later (fun w => Forall2 (R w) l l').
  Proof. intros HR w w' EX. apply Forall2_impl. intros a b. now apply HR. Qed.
End Later.

Ltac later_in EX H :=
  match type of EX with
  | ext _ ?w _ =>
      pattern w in H;
      match type of H with
      | ?P _ => let I := constr:(_ : Later P) in apply (@later _ _ P I _ _ EX) in H
      end;
      cbv beta in H
  end.

Ltac later EX :=
  match type of EX with
  | ext _ ?w _ =>
      repeat match goal with
        | H : context [w] |- _ =>
            tryif constr_eq H EX then fail else later_in EX H
        end
  end.

(** ** The tactics of the proofs on trees *)
(* the laws of the world are found from the world of the goal *)
Ltac tbind :=
  match goal with |- mono_topK ?K _ _ _ _ => eapply (mono_topK_bind (K := K)) end.
Ltac tweaken :=
  match goal with |- mono_topK ?K _ _ _ _ => eapply (mono_topK_weaken (K := K)) end.
Ltac tret := apply mono_topK_ret.
Ltac tlift R := eapply (mono_topK_lift (RR := R)).

(* an event alone: its question, then what is left of its answers *)
Ltac tevent := apply mono_topK_event; unfold askK, ansK; cbn; auto.

(* the continuation of a bind: its world is new, with the two results
   and their relation; what was known goes to that world *)
Tactic Notation "tnext" simple_intropattern(x) simple_intropattern(y)
  simple_intropattern(H) :=
  let w := fresh "w" in
  let EX := fresh "EX" in
  intros w x y EX; cbv beta; intros H; later EX.
