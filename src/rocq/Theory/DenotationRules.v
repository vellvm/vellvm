(** * Rules for the monotonicity of the denotation

    [mono_top] (Theory/DenotationRelations.v) is a weak simulation at
    the signature of the denotation.  These are its rules for the
    constructs the denotation is made of, a predicate for a tree of
    the target that runs with no step of the source ([tgt_all]), and
    the same rules for [mono_cfg], at the signature with calls. *)

From Stdlib Require Import Program.Equality List String ZArith Lia.

From CTree Require Import
  CTree Eq Eq.WSim Interp.Fold Interp.Recursion Interp.WSimInterp Interp.WSimTranslate
  Interp.WSimRec.

From ITree Require Import Basics.Basics.

From Vellvm Require Import
  Theory.EOURel
  Utils Syntax Params EOU
  Semantics.DynamicValues Semantics.LLVMEvents Semantics.Handlers
  Semantics.Operations Semantics.Denotation Semantics.InterpretationStack
  Theory.Refinement.InterpRefinement
  Theory.ValueRefinement Theory.OperationFailure Theory.OperationMonotone Theory.OperationTyped Theory.DenotationRelations.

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

Section Rules.
  Context {Pa : Params} {RP : ptr -> ptr -> Prop}.

  Abbreviation vref := (vref RP).
  Abbreviation vat := (vat RP).
  Abbreviation L_top := (L_top RP).
  Abbreviation mono_top := (mono_top RP).

  (** ** The constructs *)

  Lemma mono_top_ret {X Y} (RR : rel X Y) x y :
    RR x y -> mono_top RR (Ret x) (Ret y).
  Proof. intros HR. apply wsim_ret. exact HR. Qed.

  Lemma mono_top_bind {X Y X' Y'} (SS : rel X Y) (RR : rel X' Y')
    (t : MCFGtop X) (s : MCFGtop Y) (k : X -> MCFGtop X') (k' : Y -> MCFGtop Y') :
    mono_top SS t s ->
    (forall x y, SS x y -> mono_top RR (k x) (k' y)) ->
    mono_top RR (CTree.bind t k) (CTree.bind s k').
  Proof.
    intros HT HK. unfold mono_top.
    eapply wsim_bind with (SS := SS); [exact HK | exact HT].
  Qed.

  Lemma mono_top_vis {X Y A B} (RR : rel X Y)
    (e : MCFGEtop A) (f : MCFGEtop B) (k : A -> MCFGtop X) (k' : B -> MCFGtop Y) :
    Rask (L_top RR) e f ->
    (forall x, exists y, Rrcv (L_top RR) e f x y) ->
    (forall x y, Rrcv (L_top RR) e f x y -> mono_top RR (k x) (k' y)) ->
    mono_top RR (Vis e k) (Vis f k').
  Proof. intros HA EX HK. apply wsim_event; auto. Qed.

  Lemma mono_top_event {A B} (RR : rel A B) (e : MCFGEtop A) (f : MCFGEtop B) :
    Rask (L_top RR) e f ->
    (forall x, exists y, Rrcv (L_top RR) e f x y) ->
    (forall x y, Rrcv (L_top RR) e f x y -> RR x y) ->
    mono_top RR (Vis e (fun x => Ret x)) (Vis f (fun x => Ret x)).
  Proof.
    intros HA EX HR. apply mono_top_vis; auto.
    intros x y HXY. apply mono_top_ret. auto.
  Qed.

  Lemma mono_top_lift {X Y} (RR : X -> Y -> Prop) (c : EOU X) (c' : EOU Y) :
    eou_rel RR c c' -> mono_top RR (EOU_to_ctree c) (EOU_to_ctree c').
  Proof.
    intros [y x HR | s m | s m | m s]; cbn.
    - apply mono_top_ret. exact HR.
    - unfold raiseUB, trigger_cast'. apply wsim_ub_vis. exact I.
    - unfold raise, trigger_cast'. apply wsim_ub_vis. exact I.
    - unfold raiseOOM, trigger_cast'. apply wsim_oom; [exact I | intros []].
  Qed.

  (* the source fails *)
  Lemma mono_top_fail {X Y} (RR : rel X Y) (t : MCFGtop X) k s :
    mono_top RR t (raise (E := MCFGEtop) (B := DrawB) k s).
  Proof. unfold raise, trigger_cast'. apply wsim_ub_vis. exact I. Qed.

  (* a list of expressions, each at its type *)
  Lemma mono_top_map_monad {A} (ts : A -> dtyp)
    (f g : A -> MCFGtop dvalue) (l : list A) :
    (forall a, In a l -> mono_top (vat (ts a)) (f a) (g a)) ->
    mono_top (fun xs ys => Forall2 vref xs ys
                           /\ Forall2 dvalue_has_dtyp xs (map ts l)
                           /\ Forall2 dvalue_has_dtyp ys (map ts l))
      (map_monad f l) (map_monad g l).
  Proof.
    induction l as [| a l IH]; intros HIN; cbn.
    - apply mono_top_ret. repeat split; constructor.
    - eapply mono_top_bind; [apply HIN; now left |].
      intros x y (R & T' & T).
      eapply mono_top_bind; [apply IH; intros; apply HIN; now right |].
      intros xs ys (HR & HT' & HT). apply mono_top_ret.
      repeat split; constructor; auto.
  Qed.

  (* a weaker relation on the results *)
  Lemma mono_top_weaken {X Y} (RR RR' : rel X Y) (t : MCFGtop X) (s : MCFGtop Y) :
    (forall x y, RR x y -> RR' x y) -> mono_top RR t s -> mono_top RR' t s.
  Proof.
    intros W H.
    eapply wsim_Seq_l with (t := Active (CTree.bind t (fun x => Ret x)));
      [apply ActAct; apply Equ.bind_ret_r |].
    eapply wsim_Seq_r with (s := Active (CTree.bind s (fun y => Ret y)));
      [apply ActAct; apply Equ.bind_ret_r |].
    eapply mono_top_bind; [exact H |]. intros x y HR. apply mono_top_ret. auto.
  Qed.

  (* two values that are returned, each then put under a constructor *)
  Lemma mono_id {X Y X' Y'} (RR : rel X' Y') (a : X) (b : Y) (f : X -> X') (g : Y -> Y') :
    RR (f a) (g b) ->
    mono_top RR (CTree.bind (Ret a) (fun x => Ret (f x)))
                (CTree.bind (Ret b) (fun y => Ret (g y))).
  Proof.
    intros H. eapply mono_top_bind with (SS := fun x y => x = a /\ y = b).
    - apply mono_top_ret. auto.
    - intros ? ? [-> ->]. now apply mono_top_ret.
  Qed.

  (** ** What the target does by itself

      Where the source has poison, [freeze] of the target is a tree of
      draws that the source does not follow step by step: the source
      draws once, after the target has returned.  [tgt_all P t]: the
      tree [t] of the target has no event, and what it returns
      satisfies [P]. *)
  Definition tgt_all {X} (P : X -> Prop) (t : MCFGtop X) : Prop :=
    forall Y (RR : rel X Y) (s : MCFGtop Y),
      (forall x, P x -> mono_top RR (Ret x) s) -> mono_top RR t s.

  Lemma tgt_all_ret {X} (P : X -> Prop) x : P x -> tgt_all P (Ret x).
  Proof. intros H Y RR s K. now apply K. Qed.

  Lemma tgt_all_stuck {X} (P : X -> Prop) : tgt_all P (Stuck : MCFGtop X).
  Proof. intros Y RR s K. apply wsim_stuck_Seq. reflexivity. Qed.

  Lemma tgt_all_br {X Z} (P : X -> Prop) (c : DrawB Z) (k : Z -> MCFGtop X) :
    (forall z, tgt_all P (k z)) -> tgt_all P (Br c k).
  Proof. intros H Y RR s K. apply wsim_br_l. intros z. now apply H. Qed.

  Lemma tgt_all_bind {X X'} (P : X -> Prop) (Q : X' -> Prop)
    (t : MCFGtop X) (k : X -> MCFGtop X') :
    tgt_all P t -> (forall x, P x -> tgt_all Q (k x)) -> tgt_all Q (CTree.bind t k).
  Proof.
    intros Ht Hk Y RR s K. unfold DenotationRelations.mono_top.
    eapply wsim_Seq_r with (s := Active (CTree.bind (Ret tt) (fun _ : unit => s)));
      [apply ActAct; apply Equ.bind_ret_l |].
    eapply wsim_bind with (SS := fun x (_ : unit) => P x).
    - intros x [] Px. now apply Hk.
    - apply Ht. intros x Px. apply wsim_ret. exact Px.
  Qed.

  Lemma tgt_all_impl {X} (P Q : X -> Prop) (t : MCFGtop X) :
    (forall x, P x -> Q x) -> tgt_all P t -> tgt_all Q t.
  Proof. intros H Ht Y RR s K. apply Ht. auto. Qed.


  (** ** The rules, at the signature with calls

      [mono_cfg] is the same simulation at the signature of a function
      body, which has the calls. *)

  Abbreviation L_cfg := (L_cfg RP).
  Abbreviation mono_cfg := (mono_cfg RP).

  Definition unit_rel : rel unit unit := fun _ _ => True.

  Lemma mono_cfg_ret {X Y} (RR : rel X Y) x y :
    RR x y -> mono_cfg RR (Ret x) (Ret y).
  Proof. intros HR. apply wsim_ret. exact HR. Qed.

  Lemma mono_cfg_bind {X Y X' Y'} (SS : rel X Y) (RR : rel X' Y')
    (t : CFGtop X) (s : CFGtop Y) (k : X -> CFGtop X') (k' : Y -> CFGtop Y') :
    mono_cfg SS t s ->
    (forall x y, SS x y -> mono_cfg RR (k x) (k' y)) ->
    mono_cfg RR (CTree.bind t k) (CTree.bind s k').
  Proof.
    intros HT HK. unfold mono_cfg, DenotationRelations.mono_cfg.
    eapply wsim_bind with (SS := SS); [exact HK | exact HT].
  Qed.

  Lemma mono_cfg_vis {X Y A B} (RR : rel X Y)
    (e : CFGEtop A) (f : CFGEtop B) (k : A -> CFGtop X) (k' : B -> CFGtop Y) :
    Rask (L_cfg RR) e f ->
    (forall x, exists y, Rrcv (L_cfg RR) e f x y) ->
    (forall x y, Rrcv (L_cfg RR) e f x y -> mono_cfg RR (k x) (k' y)) ->
    mono_cfg RR (Vis e k) (Vis f k').
  Proof. intros HA EX HK. apply wsim_event; auto. Qed.

  Lemma mono_cfg_event {A B} (RR : rel A B) (e : CFGEtop A) (f : CFGEtop B) :
    Rask (L_cfg RR) e f ->
    (forall x, exists y, Rrcv (L_cfg RR) e f x y) ->
    (forall x y, Rrcv (L_cfg RR) e f x y -> RR x y) ->
    mono_cfg RR (Vis e (fun x => Ret x)) (Vis f (fun x => Ret x)).
  Proof.
    intros HA EX HR. apply mono_cfg_vis; auto.
    intros x y HXY. apply mono_cfg_ret. auto.
  Qed.

  Lemma mono_cfg_lift {X Y} (RR : X -> Y -> Prop) (c : EOU X) (c' : EOU Y) :
    eou_rel RR c c' -> mono_cfg RR (EOU_to_ctree c) (EOU_to_ctree c').
  Proof.
    intros [y x HR | s m | s m | m s]; cbn.
    - apply mono_cfg_ret. exact HR.
    - unfold raiseUB, trigger_cast'. apply wsim_ub_vis. exact I.
    - unfold raise, trigger_cast'. apply wsim_ub_vis. exact I.
    - unfold raiseOOM, trigger_cast'. apply wsim_oom; [exact I | intros []].
  Qed.

  (* the source fails, or is undefined *)
  Lemma mono_cfg_fail {X Y} (RR : rel X Y) (t : CFGtop X) k s :
    mono_cfg RR t (raise (E := CFGEtop) (B := DrawB) k s).
  Proof. unfold raise, trigger_cast'. apply wsim_ub_vis. exact I. Qed.

  Lemma mono_cfg_ub {X Y} (RR : rel X Y) (t : CFGtop X) s :
    mono_cfg RR t (raiseUB (E := CFGEtop) (B := DrawB) s).
  Proof. unfold raiseUB, trigger_cast'. apply wsim_ub_vis. exact I. Qed.

  Lemma mono_cfg_map_monad {A X Y} (RR : rel X Y)
    (f : A -> CFGtop X) (g : A -> CFGtop Y) (l : list A) :
    (forall a, In a l -> mono_cfg RR (f a) (g a)) ->
    mono_cfg (Forall2 RR) (map_monad f l) (map_monad g l).
  Proof.
    induction l as [| a l IH]; intros HIN; cbn.
    - apply mono_cfg_ret. constructor.
    - eapply mono_cfg_bind; [apply HIN; now left |].
      intros x y HXY.
      eapply mono_cfg_bind; [apply IH; intros; apply HIN; now right |].
      intros xs ys HXS. apply mono_cfg_ret. now constructor.
  Qed.

  (* a weaker relation on the results *)
  Lemma mono_cfg_weaken {X Y} (RR RR' : rel X Y) (t : CFGtop X) (s : CFGtop Y) :
    (forall x y, RR x y -> RR' x y) -> mono_cfg RR t s -> mono_cfg RR' t s.
  Proof.
    intros W H.
    eapply wsim_Seq_l with (t := Active (CTree.bind t (fun x => Ret x)));
      [apply ActAct; apply Equ.bind_ret_r |].
    eapply wsim_Seq_r with (s := Active (CTree.bind s (fun y => Ret y)));
      [apply ActAct; apply Equ.bind_ret_r |].
    eapply mono_cfg_bind; [exact H |]. intros x y HR. apply mono_cfg_ret. auto.
  Qed.

  (* the events of expressions, embedded *)
  Lemma mono_withCall {X Y} (RR : rel X Y) (t : MCFGtop X) (s : MCFGtop Y) :
    mono_top RR t s -> mono_cfg RR (withCall t) (withCall s).
  Proof.
    intros SIM. unfold mono_cfg, DenotationRelations.mono_cfg, withCall.
    eapply wsim_translate with (L1 := L_top RR); [.. | exact SIM]; cbn; auto.
  Qed.

  (* the source returns at once *)
  Lemma mono_cfg_src_ret {X Y Z} (RR : rel X Y) (t : CFGtop X) (z : Z) (k : Z -> CFGtop Y) :
    mono_cfg RR t (k z) -> mono_cfg RR t (CTree.bind (Ret z) k).
  Proof.
    intros H. eapply wsim_Seq_r with (s := Active (k z)); [| exact H].
    apply ActAct. symmetry. apply Equ.bind_ret_l.
  Qed.

  (* the source is undefined, or fails, under a continuation *)
  Lemma mono_cfg_ub_bind {X Y Z} (RR : rel X Y) (t : CFGtop X) s (k : Z -> CFGtop Y) :
    mono_cfg RR t (CTree.bind (raiseUB (E := CFGEtop) (B := DrawB) s) k).
  Proof.
    unfold raiseUB, trigger_cast'.
    eapply wsim_Seq_r; [apply ActAct; symmetry; apply bind_vis |].
    apply wsim_ub_vis. exact I.
  Qed.

End Rules.

Ltac tbind := eapply mono_top_bind.
Ltac tret := apply mono_top_ret.
Ltac tlift R := refine (mono_top_lift (RR := R) _).
