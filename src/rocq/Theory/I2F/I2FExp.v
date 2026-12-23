(** * Infinite to finite: expressions

    The rules of the refinement at the signature of expressions (no
    calls), and the two denotations of an expression.  Each case is a
    fact of [I2FValues] on what is computed, under the binds. *)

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
  EOU
  Implementations.DataLayout
  Implementations.ParamsV
  Semantics.DynamicValues
  Semantics.LLVMEvents
  Semantics.Handlers
  Semantics.Attributes
  Semantics.Operations
  Semantics.Denotation
  Semantics.InterpretationStack
  Theory.Refinement.InterpRefinement
  Theory.I2F.I2FRelations
  Theory.I2F.I2FBasics
  Theory.I2F.I2FValues
  Theory.I2F.I2FCanonical
  Theory.WSimK.WSimK.

Import ListNotations.

Section I2F.
  Variable dl : data_layout.

  Abbreviation PI := (PInf dl).
  Abbreviation PF := (PFin dl).

  (** ** Rules, at the signature of expressions *)

  Lemma F2I_top_ret {X Y} (RR : rel X Y) x y :
    RR x y -> F2I_top (dl := dl) RR (Ret x) (Ret y).
  Proof. intros HR. apply wsimK_ret; unit_ord. exact HR. Qed.

  Lemma F2I_top_bind {X Y X' Y'} (SS : rel X Y) (RR : rel X' Y')
    (t : @MCFGtop PF X) (s : @MCFGtop PI Y)
    (k : X -> @MCFGtop PF X') (k' : Y -> @MCFGtop PI Y') :
    F2I_top (dl := dl) SS t s ->
    (forall x y, SS x y -> F2I_top (dl := dl) RR (k x) (k' y)) ->
    F2I_top (dl := dl) RR (CTree.bind t k) (CTree.bind s k').
  Proof.
    intros HT HK. unfold F2I_top.
    unit_bind SS; [intros [] x y HS; now apply HK | exact HT].
  Qed.

  Lemma F2I_top_vis {X Y A B} (RR : rel X Y)
    (e : @MCFGEtop PF A) (f : @MCFGEtop PI B)
    (k : A -> @MCFGtop PF X) (k' : B -> @MCFGtop PI Y) :
    Rask (L_top dl RR) e f ->
    (forall x, exists y, Rrcv (L_top dl RR) e f x y) ->
    (forall x y, Rrcv (L_top dl RR) e f x y -> F2I_top (dl := dl) RR (k x) (k' y)) ->
    F2I_top (dl := dl) RR (Vis e k) (Vis f k').
  Proof.
    intros HA EX HK. apply wsimK_event; unit_ord; auto.
    - intros x. destruct (EX x) as [y H]. exists y, tt. exact H.
    - intros x y [] H. now apply HK.
  Qed.

  (* one event on each side *)
  Lemma F2I_top_event {A B} (RR : rel A B) (e : @MCFGEtop PF A) (f : @MCFGEtop PI B) :
    Rask (L_top dl RR) e f ->
    (forall x, exists y, Rrcv (L_top dl RR) e f x y) ->
    (forall x y, Rrcv (L_top dl RR) e f x y -> RR x y) ->
    F2I_top (dl := dl) RR (Vis e (fun x => Ret x)) (Vis f (fun x => Ret x)).
  Proof.
    intros HA EX HR. apply F2I_top_vis; auto.
    intros x y HXY. apply F2I_top_ret. auto.
  Qed.

  (* a pure computation *)
  Lemma F2I_top_lift {X Y} (RR : X -> Y -> Prop) (c : EOU X) (c' : EOU Y) :
    eou_rel RR c c' ->
    F2I_top (dl := dl) RR (EOU_to_ctree c) (EOU_to_ctree c').
  Proof.
    intros [y x HR | s m | s m | m s]; cbn.
    - apply F2I_top_ret. exact HR.
    - unfold raiseUB, trigger_cast'. apply wsimK_ub_vis; unit_ord. exact I.
    - unfold raise, trigger_cast'. apply wsimK_ub_vis; unit_ord. exact I.
    - unfold raiseOOM, trigger_cast'. apply wsimK_oom; unit_ord; [exact I | intros []].
  Qed.

  Lemma F2I_top_raise {X Y} (RR : rel X Y) s s' :
    F2I_top (dl := dl) RR
      (raise (E := @MCFGEtop PF) (B := @DrawB PF) FK_unclassified s)
      (raise (E := @MCFGEtop PI) (B := @DrawB PI) FK_unclassified s').
  Proof.
    unfold raise, trigger_cast'. apply F2I_top_vis.
    - exact I.
    - intros [].
    - intros [].
  Qed.

  Lemma F2I_top_map_monad {A X Y} (RR : rel X Y)
    (f : A -> @MCFGtop PF X) (g : A -> @MCFGtop PI Y) (l : list A) :
    (forall a, In a l -> F2I_top (dl := dl) RR (f a) (g a)) ->
    F2I_top (dl := dl) (Forall2 RR) (map_monad f l) (map_monad g l).
  Proof.
    induction l as [| a l IH]; intros HIN; cbn.
    - apply F2I_top_ret. constructor.
    - eapply F2I_top_bind; [apply HIN; now left |].
      intros x y HXY.
      eapply F2I_top_bind; [apply IH; intros; apply HIN; now right |].
      intros xs ys HXS. apply F2I_top_ret. now constructor.
  Qed.

  Ltac tbind := eapply F2I_top_bind.
  Ltac tret := apply F2I_top_ret.
  Ltac tevent := apply F2I_top_event; cbn; auto; try (intros; apply F2I_dvalue_total).
  Ltac tlift R := refine (F2I_top_lift (RR := R) _).

  Lemma F2I_Forall2 (xs : list (@dvalue PF)) (ys : list (@dvalue PI)) :
    Forall2 (@F2I_dvalue dl) xs ys -> Forall2 (@I2F_dvalue dl) xs ys.
  Proof. induction 1; constructor; auto. Qed.

  (** ** Expressions *)

  (* a value is tested against the type it is used at: related values
     are of the same types *)
  Lemma I2F_assert_typed top (v : @dvalue PF) (w : @dvalue PI) :
    I2F_dvalue (dl := dl) v w ->
    eou_rel (@I2F_dvalue dl) (assert_typed (Pa := PF) top v) (assert_typed (Pa := PI) top w).
  Proof.
    intros H. unfold assert_typed. destruct top as [t |]; [| now constructor].
    rewrite (I2F_dvalue_is_canonical H t).
    destruct (dvalue_is_canonical t v); now constructor.
  Qed.

  #[local] Arguments assert_typed : simpl never.

  (* an event that answers with a value, and the test of the answer *)
  Ltac tchecked :=
    eapply F2I_top_bind with (SS := @F2I_dvalue dl);
    [| intros ? ? ?; tlift (@I2F_dvalue dl); now apply I2F_assert_typed].

  (* a literal: related values pass the test alike *)
  Ltac tlit := unfold literal; tlift (@I2F_dvalue dl); apply I2F_assert_typed.

  (** Conversions: a bitcast goes through the bytes, the pure ones are
      computed, and the others are events of the memory. *)
  Lemma F2I_convert ct t_from t_to v w :
    F2I_dvalue (dl := dl) v w ->
    F2I_top (dl := dl) (@F2I_dvalue dl)
      (convert (Pa := PF) ct t_from v t_to) (convert (Pa := PI) ct t_from w t_to).
  Proof.
    intros HV. destruct ct; cbn.
    - destruct (dtyp_eqb t_from t_to); [tret; exact HV |].
      match goal with |- context [if ?c then _ else _] => destruct c end.
      + tlift (@I2F_dvalue dl). apply I2F_bitcast_bytes. exact HV.
      + apply F2I_top_raise.
    - tlift (@I2F_dvalue dl). apply I2F_convert_pure. exact HV.
    - tchecked. unfold conv, CTree.trigger. tevent.
  Qed.

  (** [freeze] branches: for a value that the target draws, the source
      must draw a related one.  Stated here; to be proved. *)
  Definition F2I_freeze : Prop :=
    forall dt v w,
      F2I_dvalue (dl := dl) v w ->
      F2I_top (dl := dl) (@F2I_dvalue dl)
        (freeze (Pa := PF) (E := @MCFGEtop PF) (B := @DrawB PF) dt v)
        (freeze (Pa := PI) (E := @MCFGEtop PI) (B := @DrawB PI) dt w).

  Theorem F2I_denote_exp :
    F2I_freeze ->
    forall (e : exp dtyp) τ,
      F2I_top (dl := dl) (@F2I_dvalue dl)
        (denote_exp (Pa := PF) τ e) (denote_exp (Pa := PI) τ e).
  Proof.
    intros HFR.
    (* the test of the type of use is the same on both sides *)
    induction e; intros τ; cbn [denote_exp];
      (destruct (used_at τ _); cbn [negb]; [| apply F2I_top_raise]); revert τ.
    - destruct id; intros; cbn -[assert_typed]; tchecked; unfold gread, lread, CTree.trigger; tevent.
    - intros [d |]; cbn; [| apply F2I_top_raise].
      tlift (@I2F_dvalue dl). apply I2F_denote_int_syntax_as_int.
    - intros [d |]; cbn; [| apply F2I_top_raise].
      tlift (@I2F_dvalue dl). apply I2F_denote_float_syntax_as_float.
    - destruct b; intros ?; cbn; tlit; repeat constructor.
    - intros; cbn; tlit; repeat constructor.
    - (* zero initializer *)
      intros [d |]; cbn; [| apply F2I_top_raise].
      tbind; [tlift (@I2F_dvalue dl); apply I2F_default_dvalue_of_dtyp |].
      intros ? ? HR. tlit. exact HR.
    - (* a string *)
      cbn; intros. tbind.
      + apply F2I_top_map_monad. intros [d e] HIN. now apply (H (d, e)).
      + intros xs ys HF. tlit. constructor. apply F2I_Forall2, HF.
    - (* undef *)
      intros [d |]; cbn -[poison_of_dtyp];
        [tlit; apply I2F_poison_of_dtyp | tret; repeat constructor].
    - (* poison *)
      intros [d |]; cbn -[poison_of_dtyp];
        [tlit; apply I2F_poison_of_dtyp | tret; repeat constructor].
    - (* a struct *)
      cbn -[canonicalize_agg]; intros. tbind.
      + apply F2I_top_map_monad. intros [d e] HIN. now apply (H (d, e)).
      + intros xs ys HF. tlit. apply I2F_canonicalize_agg, F2I_Forall2, HF.
    - (* a packed struct *)
      cbn -[canonicalize_agg]; intros. tbind.
      { tlift (@Logic.eq unit). apply eou_rel_refl. }
      intros [] [] _. tbind.
      + apply F2I_top_map_monad. intros [d e] HIN. now apply (H (d, e)).
      + intros xs ys HF. tlit. apply I2F_canonicalize_agg, F2I_Forall2, HF.
    - (* an array *)
      cbn -[canonicalize_agg]; intros. tbind.
      + apply F2I_top_map_monad. intros [d e] HIN. now apply (H (d, e)).
      + intros xs ys HF. tlit. apply I2F_canonicalize_agg, F2I_Forall2, HF.
    - (* a vector *)
      cbn -[canonicalize_agg]; intros. tbind.
      + apply F2I_top_map_monad. intros [d e] HIN. now apply (H (d, e)).
      + intros xs ys HF. tlit. apply I2F_canonicalize_agg, F2I_Forall2, HF.
    - cbn; intros.
      tbind; [apply IHe1 | intros]. tbind; [apply IHe2 | intros].
      tlift (@I2F_dvalue dl). apply I2F_eval_iop; assumption.
    - destruct v; cbn; intros.
      tbind; [apply IHe | intros].
      tlift (@I2F_dvalue dl). apply I2F_eval_fneg; assumption.
    - cbn; intros.
      tbind; [apply IHe1 | intros]. tbind; [apply IHe2 | intros].
      tlift (@I2F_dvalue dl). apply I2F_eval_icmp; assumption.
    - cbn; intros.
      tbind; [apply IHe1 | intros]. tbind; [apply IHe2 | intros].
      tlift (@I2F_dvalue dl). apply I2F_eval_fop; assumption.
    - cbn; intros.
      tbind; [apply IHe1 | intros]. tbind; [apply IHe2 | intros].
      tlift (@I2F_dvalue dl). apply I2F_eval_fcmp; assumption.
    - cbn; intros _.
      tbind; [apply IHe | intros]. apply F2I_convert; assumption.
    - (* getelementptr *)
      destruct ptrval; cbn; intros _.
      tbind; [apply IHe | intros v w HV]. tbind.
      + apply F2I_top_map_monad. intros [x y] HIN. now apply (H (x, y)).
      + intros vs ws HF. tbind.
        { tlift (@I2F_dvalue dl). apply I2F_eval_gep; [assumption | apply F2I_Forall2, HF]. }
        intros r r' HR. destruct (gep_inbounds flags); [| tret; exact HR].
        tchecked. unfold in_bounds, CTree.trigger. tevent.
    - destruct vec, idx; cbn; intros _.
      tbind; [apply IHe | intros]. tbind; [apply IHe0 | intros].
      tlift (@I2F_dvalue dl). apply I2F_extract_element; assumption.
    - destruct vec, elt, idx; cbn; intros _.
      tbind; [apply IHe | intros]. tbind; [apply IHe0 | intros].
      tbind; [apply IHe1 | intros].
      tlift (@I2F_dvalue dl). apply I2F_insert_element; assumption.
    - destruct vec1, vec2, idxmask; cbn; intros _.
      tbind; [apply IHe | intros]. tbind; [apply IHe0 | intros].
      tbind; [apply IHe1 | intros].
      tlift (@I2F_dvalue dl). apply I2F_shuffle_vector; assumption.
    - destruct vec; cbn; intros _.
      tbind; [apply IHe | intros].
      tlift (@I2F_dvalue dl). unfold eval_extract_value.
      destruct (agg_supported _); cbn [negb]; [apply I2F_extract_value; assumption | apply ER_err].
    - destruct vec, elt; cbn; intros _.
      tbind; [apply IHe | intros]. tbind; [apply IHe0 | intros].
      tlift (@I2F_dvalue dl). unfold eval_insert_value.
      destruct (agg_supported _); cbn [negb]; [apply I2F_insert_value; assumption | apply ER_err].
    - destruct cnd, v1, v2; cbn; intros _.
      tbind; [apply IHe | intros]. tbind; [apply IHe0 | intros].
      tbind; [apply IHe1 | intros].
      tlift (@I2F_dvalue dl). apply I2F_eval_select; assumption.
    - destruct v; cbn; intros _.
      tbind; [apply IHe | intros]. apply HFR; assumption.
    - cbn; intros _. apply F2I_top_raise.
    - cbn; intros _; destruct m; try (tret; repeat constructor).
      destruct tv; cbn. tbind; [eapply H; eauto |].
      intros; tret; repeat constructor.
    - (* splat *)
      destruct elt; cbn; intros. tbind.
      { tlift (@Logic.eq (N * dtyp)). apply eou_rel_refl. }
      intros [sz t'] ? E; subst; cbn -[canonicalize_agg].
      tbind; [apply IHe |].
      intros ? ? HR. tlit. apply I2F_canonicalize_agg, Forall2_repeat. exact HR.
    - (* the address of a block *)
      intros; cbn; tchecked; unfold gread, CTree.trigger; tevent.
  Qed.

End I2F.
