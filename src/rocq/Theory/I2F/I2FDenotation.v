(** * Infinite to finite: the denotation

    The two denotations of one program are related.  This file goes
    top down: the control structure first (blocks, the loop of the
    jumps, the function body), each from the refinement of its parts.
    The leaves (expressions, instructions, terminators) are hypotheses
    here until they are proved. *)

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
  Semantics.Denotation
  Semantics.InterpretationStack
  Theory.Refinement.InterpRefinement
  Theory.I2F.I2FRelations
  Theory.I2F.I2FBasics
  Theory.WSimK.WSimK Theory.WSimK.WSimKCatch.

Import ListNotations.

Section I2F.
  Variable dl : data_layout.
  Context {OR : ObsRel dl}.

  Abbreviation PI := (PInf dl).
  Abbreviation PF := (PFin dl).

  (* a returned value, with the type of the [ret] *)
  Definition tv_rel : rel (dtyp * @dvalue PF) (dtyp * @dvalue PI) :=
    fun p q => fst p = fst q /\ F2I_dvalue (dl := dl) (snd p) (snd q).

  (* what a block returns: the block to jump to, or the returned value *)
  Definition blk_rel : rel (block_id + dtyp * @dvalue PF) (block_id + dtyp * @dvalue PI) :=
    sum_rel Logic.eq tv_rel.

  Definition unit_rel : rel unit unit := fun _ _ => True.

  (** A block, from its phi nodes, its code and its terminator; the
      code, from its instructions. *)
  Section Block.
    Variable v1 : option (@ptr _ (@PTR PF)).
    Variable v2 : option (@ptr _ (@PTR PI)).

    Lemma F2I_denote_code (c : code dtyp) :
      Forall (fun i => F2I_cfg (dl := dl) unit_rel
                      (denote_instr (Pa := PF) i v1) (denote_instr (Pa := PI) i v2)) c ->
      F2I_cfg (dl := dl) unit_rel
        (denote_code (Pa := PF) c v1) (denote_code (Pa := PI) c v2).
    Proof.
      unfold denote_code. induction 1 as [| i c Hi _ IH]; cbn.
      - apply F2I_cfg_ret. exact I.
      - eapply F2I_cfg_bind; [exact Hi |]. intros _ _ _. exact IH.
    Qed.

    Lemma F2I_denote_block (b : block dtyp) from :
      F2I_cfg (dl := dl) unit_rel
        (denote_phis (Pa := PF) from (blk_phis b))
        (denote_phis (Pa := PI) from (blk_phis b)) ->
      F2I_cfg (dl := dl) unit_rel
        (denote_code (Pa := PF) (blk_code b) v1)
        (denote_code (Pa := PI) (blk_code b) v2) ->
      F2I_cfg (dl := dl) blk_rel
        (denote_terminator (Pa := PF) (blk_term b))
        (denote_terminator (Pa := PI) (blk_term b)) ->
      F2I_cfg (dl := dl) blk_rel
        (denote_block (Pa := PF) b from v1) (denote_block (Pa := PI) b from v2).
    Proof.
      intros HP HC HT. unfold denote_block.
      eapply F2I_cfg_bind; [exact HP |]. intros _ _ _.
      eapply F2I_cfg_bind; [exact HC |]. intros _ _ _. exact HT.
    Qed.

  End Block.

  Section Body.
    Variable bmap : rmap (block dtyp).
    Variable v1 : option (@ptr _ (@PTR PF)).
    Variable v2 : option (@ptr _ (@PTR PI)).

    (** The blocks of the function are related, whatever the block they
        are entered from. *)
    Hypothesis H_block : forall b from,
        F2I_cfg (dl := dl) blk_rel
          (denote_block (Pa := PF) b from v1) (denote_block (Pa := PI) b from v2).

    Definition ocfg_rel :
      rel (block_id * block_id + dtyp * @dvalue PF) (block_id * block_id + dtyp * @dvalue PI) :=
      sum_rel Logic.eq tv_rel.

    Theorem F2I_denote_ocfg_map x :
      F2I_cfg (dl := dl) ocfg_rel
        (denote_ocfg_map (Pa := PF) bmap v1 x) (denote_ocfg_map (Pa := PI) bmap v2 x).
    Proof.
      unfold F2I_cfg, wsim_unit, denote_ocfg_map.
      eapply wsimK_iterS with (Ra := fun _ : unit => Logic.eq) (Rb := fun _ : unit => ocfg_rel);
        unit_ord; [intros [] ? ? H; exact H | | reflexivity].
      intros [] [from src] ? <-.
      destruct (RM.find src bmap) as [b |].
      - unit_bind blk_rel; [| apply H_block].
        intros [] [bid | dv] [bid' | dv'] HR; cbn in HR; try contradiction.
        + subst. apply wsimK_ret; unit_ord. cbn. reflexivity.
        + apply wsimK_ret; unit_ord. cbn. exact HR.
      - apply wsimK_ret; unit_ord. cbn. reflexivity.
    Qed.

    Theorem F2I_denote_cfg_map (f : cfg dtyp) :
      F2I_cfg (dl := dl) tv_rel
        (denote_cfg_map (Pa := PF) bmap f v1) (denote_cfg_map (Pa := PI) bmap f v2).
    Proof.
      unfold denote_cfg_map.
      eapply F2I_cfg_bind; [apply F2I_denote_ocfg_map |].
      intros [bid | dv] [bid' | dv'] HR; cbn in HR; try contradiction.
      - refine (F2I_cfg_lift (dl := dl) (c := raise_error _) (c' := raise_error _) _).
        constructor.
      - apply F2I_cfg_ret. exact HR.
    Qed.

  End Body.

  (** ** Events *)
  Lemma F2I_event {A B} (RR : rel A B) (e : @CFGEtop PF A) (f : @CFGEtop PI B) :
    Rask (L_cfg dl RR) e f ->
    (forall x, exists y, Rrcv (L_cfg dl RR) e f x y) ->
    (forall x y, Rrcv (L_cfg dl RR) e f x y -> RR x y) ->
    F2I_cfg (dl := dl) RR (Vis e (fun x => Ret x)) (Vis f (fun x => Ret x)).
  Proof.
    intros HA EX HR. apply F2I_cfg_vis; auto.
    intros x y HXY. apply F2I_cfg_ret. auto.
  Qed.

  Ltac f2i_event := apply F2I_event; cbn.

  Ltac f2i_triv := auto; try (intros; exists tt; auto).

  (** ** Small facts on values and lists *)
  Lemma F2I_EOU_same {X} (RR : rel X X) (c : EOU X) :
    (forall x, RR x x) -> F2I_EOU RR c c.
  Proof. intros HR. destruct c; constructor. apply HR. Qed.

  Lemma I2F_Addr_ptr_to_int (q : @ptr _ (@PTR PI)) (p : @ptr _ (@PTR PF)) :
    I2F_Addr p q -> ptr_to_int q = ptr_to_int p.
  Proof. destruct q as [z pr], p as [i pr']. intros [HI _]. exact HI. Qed.

  Lemma F2I_targs_fst args args' :
    F2I_targs (dl := dl) args args' -> map fst args = map fst args'.
  Proof.
    induction 1 as [| a b l l' [HT _] _ IH]; cbn; [reflexivity |].
    now rewrite HT, IH.
  Qed.

  Lemma F2I_targs_snd args args' :
    F2I_targs (dl := dl) args args' ->
    Forall2 (@F2I_dvalue dl) (map snd args) (map snd args').
  Proof.
    induction 1 as [| a b l l' [_ HV] _ IH]; cbn; constructor; auto.
  Qed.

  (** ** The call frame *)
  Lemma F2I_pop_call_frame :
    F2I_cfg (dl := dl) unit_rel
      (pop_call_frame (Pa := PF) (E := @CFGEtop PF) (B := @DrawB PF))
      (pop_call_frame (Pa := PI) (E := @CFGEtop PI) (B := @DrawB PI)).
  Proof.
    unfold pop_call_frame, stack_pop, mem_pop.
    eapply F2I_cfg_bind with (SS := unit_rel).
    - f2i_event; f2i_triv.
    - intros _ _ _. f2i_event; f2i_triv.
  Qed.

  (* the parameters bound to their arguments, and the variadic ones *)
  Definition bs_rel :
    rel (list (local_id * (dtyp * @dvalue PF))) (list (local_id * (dtyp * @dvalue PI))) :=
    Forall2 (fun a b => fst a = fst b /\ fst (snd a) = fst (snd b)
                     /\ F2I_dvalue (snd (snd a)) (snd (snd b))).

  Lemma F2I_combine (xs : list local_id) :
    forall args args',
      F2I_targs (dl := dl) args args' ->
      F2I_EOU (fun p q => bs_rel (fst p) (fst q) /\ F2I_targs (dl := dl) (snd p) (snd q))
        (combine_lists_varargs xs args) (combine_lists_varargs xs args').
  Proof.
    induction xs as [| x xs IH]; intros args args' HA.
    - destruct HA as [| a b l l' Hab HL]; cbn; constructor; cbn.
      + split; constructor.
      + split; [constructor | now constructor].
    - destruct HA as [| a b l l' Hab HL]; cbn; [constructor |].
      pose proof (IH _ _ HL) as IH'.
      inversion IH' as [p q [HB HV] E1 E2 | s1 s2 E1 E2 | m s E1 E2 | s m E1 E2];
        cbn; try constructor.
      destruct p as [bs vs], q as [bs' vs']. constructor. cbn in *.
      split; [| exact HV]. constructor; [| exact HB].
      destruct Hab as [HT HV']. cbn. auto.
  Qed.

  Lemma bs_rel_push bs bs' :
    bs_rel bs bs' ->
    Forall2 (fun a b => fst a = fst b /\ F2I_dvalue (snd a) (snd b))
      (map (fun '(x, (_, v)) => (x, v)) bs)
      (map (fun '(x, (_, v)) => (x, v)) bs').
  Proof.
    induction 1 as [| [x [t v]] [x' [t' v']] l l' (HX & _ & HV) _ IH]; cbn;
      constructor; auto.
  Qed.

  (** Building an aggregate from related fields.  A fact on values, to
      be proved with the others. *)
  Definition F2I_canonicalize : Prop :=
    forall dt vs vs',
      Forall2 (@F2I_dvalue dl) vs vs' ->
      F2I_dvalue (canonicalize_agg (Pa := PF) dt vs) (canonicalize_agg (Pa := PI) dt vs').

  Lemma F2I_push_call_frame (df : definition dtyp (cfg dtyp)) args args' :
    F2I_canonicalize ->
    F2I_targs (dl := dl) args args' ->
    F2I_cfg (dl := dl) (@F2I_Addr dl)
      (push_call_frame (Pa := PF) df args) (push_call_frame (Pa := PI) df args').
  Proof.
    intros HC HA. unfold push_call_frame.
    eapply F2I_cfg_bind; [apply F2I_cfg_lift, F2I_combine; exact HA |].
    intros [bs vs] [bs' vs'] [HB HV]; cbn in HB, HV.
    rewrite (F2I_targs_fst HV).
    unfold mem_push, stack_push, alloca, store.
    eapply F2I_cfg_bind with (SS := unit_rel); [f2i_event; f2i_triv |].
    intros _ _ _.
    eapply F2I_cfg_bind with (SS := unit_rel);
      [f2i_event; f2i_triv; now apply bs_rel_push |].
    intros _ _ _.
    eapply F2I_cfg_bind with (SS := @F2I_dvalue dl);
      [f2i_event; auto; intros x; apply F2I_dvalue_total |].
    intros va va' HVA.
    eapply F2I_cfg_bind with (SS := unit_rel).
    { f2i_event; f2i_triv. split; [reflexivity | split; [exact HVA |]].
      apply HC. exact (F2I_targs_snd HV). }
    intros _ _ _.
    inversion HVA as [b b' HBs | |]; subst.
    2,3: refine (F2I_cfg_lift (dl := dl) (c := raise_error _) (c' := raise_error _) _);
         constructor.
    inversion HBs; subst;
      try (refine (F2I_cfg_lift (dl := dl) (c := raise_error _) (c' := raise_error _) _);
           constructor).
    apply F2I_cfg_ret. assumption.
  Qed.

  (** ** Functions

      What is asked of the attributes is a fact on values and on the
      events of the memory; it is stated here and proved with the
      leaves. *)
  Definition F2I_args_attrs : Prop :=
    forall attrss msg args args',
      F2I_targs (dl := dl) args args' ->
      F2I_cfg (dl := dl) (@F2I_targs dl)
        (apply_args_attrs (Pa := PF) attrss msg args)
        (apply_args_attrs (Pa := PI) attrss msg args').

  Definition F2I_call_return : Prop :=
    forall fattrs ret_attrs ranges loc ret_t args args' res res',
      Forall2 (@F2I_dvalue dl) args args' ->
      F2I_exc_dvalue (dl := dl) res res' ->
      F2I_cfg (dl := dl) (@F2I_exc_dvalue dl)
        (check_call_return (Pa := PF) fattrs ret_attrs ranges loc ret_t args res)
        (check_call_return (Pa := PI) fattrs ret_attrs ranges loc ret_t args' res').

  (* a function, on related arguments *)
  Definition F2I_fd (f : @function_denotation PF) (g : @function_denotation PI) : Prop :=
    forall cc dt args args',
      F2I_targs (dl := dl) args args' ->
      F2I_cfg (dl := dl) (@F2I_exc_dvalue dl) (f cc dt args) (g cc dt args').

  Theorem F2I_denote_function (df : definition dtyp (cfg dtyp)) :
    F2I_canonicalize -> F2I_args_attrs -> F2I_call_return ->
    (forall v1 v2 b from,
        opt_rel (@F2I_Addr dl) v1 v2 ->
        F2I_cfg (dl := dl) blk_rel
          (denote_block (Pa := PF) b from v1) (denote_block (Pa := PI) b from v2)) ->
    F2I_fd (denote_function (Pa := PF) df) (denote_function (Pa := PI) df).
  Proof.
    intros HC HAA HCR HB. unfold denote_function.
    destruct (dc_param_attrs (df_prototype df)) as [ret_attrs args_attrs].
    intros cc dt args args' HA.
    eapply F2I_cfg_bind with (SS := unit_rel).
    { apply F2I_cfg_lift, F2I_EOU_same. intros; exact I. }
    intros _ _ _.
    eapply F2I_cfg_bind; [apply HAA; exact HA |].
    intros a a' HA'.
    eapply F2I_cfg_bind; [apply F2I_push_call_frame; [exact HC | exact HA'] |].
    intros va va' HV.
    eapply F2I_cfg_bind.
    { apply F2I_run_exc, F2I_denote_cfg_map. intros b from. apply HB. exact HV. }
    intros rv rv' HR.
    eapply F2I_cfg_bind; [apply F2I_pop_call_frame |].
    intros _ _ _.
    eapply F2I_cfg_bind with (SS := @F2I_exc_dvalue dl).
    { destruct rv as [e | [t v]], rv' as [e' | [t' v']]; cbn in HR; try contradiction.
      - apply F2I_cfg_ret. exact HR.
      - destruct HR as [E HV']. cbn in E, HV'. subst t'.
        destruct (dtyp_eqb t dt).
        + apply F2I_cfg_ret. exact HV'.
        + refine (F2I_cfg_lift (dl := dl) (c := raise_error _) (c' := raise_error _) _).
          constructor. }
    intros q q' HQ.
    apply HCR; [exact (F2I_targs_snd HA') | exact HQ].
  Qed.

  (** ** The knot of the calls *)

  Lemma F2I_check_callee fv fv' :
    F2I_dvalue (dl := dl) fv fv' ->
    F2I_EOU unit_rel (check_callee (Pa := PF) fv) (check_callee (Pa := PI) fv').
  Proof.
    intros HV. inversion HV as [b b' HBs | |]; subst; cbn; try constructor.
    inversion HBs as [q p HP | | | | | | |]; subst; cbn; try constructor.
    pose proof (I2F_Addr_ptr_to_int _ _ HP) as E. cbn in E. rewrite E.
    match goal with |- context [if ?c then _ else _] => destruct c end;
      constructor. exact I.
  Qed.

  (* two tables that define the same functions, with related bodies *)
  Definition F2I_table
    (fd1 : fn_table (@function_denotation PF)) (fd2 : fn_table (@function_denotation PI)) : Prop :=
    forall z,
      match fn_table_find z fd1, fn_table_find z fd2 with
      | Some f, Some g => F2I_fd f g
      | None, None => True
      | _, _ => False
      end.

  Lemma F2I_table_of_list
    (l1 : list (Z * @function_denotation PF)) (l2 : list (Z * @function_denotation PI)) :
    Forall2 (fun x y => fst x = fst y /\ F2I_fd (snd x) (snd y)) l1 l2 ->
    F2I_table (fn_table_of_list l1) (fn_table_of_list l2).
  Proof.
    intros HF.
    induction HF as [| [z1 f] [z2 g] l1 l2 [EQ HR] _ IH]; intros z; cbn.
    - destruct z as [| q |]; cbn; auto. destruct q; cbn; auto.
    - cbn in EQ, HR. subst z2. destruct z1 as [| p |]; try apply IH.
      destruct z as [| q |]; cbn; auto.
      rewrite !fn_table_find_add_pos_eq. destruct (Pos.eqb p q); [exact HR |].
      apply (IH (Zpos q)).
  Qed.

  (* which function a pointer calls: the same on both sides *)
  Lemma F2I_callee a a' :
    F2I_dvalue (dl := dl) a a' ->
    F2I_cfg (dl := dl) (@Logic.eq Z)
      (callee (E := @CFGEtop PF) (B := @DrawB PF) a)
      (callee (E := @CFGEtop PI) (B := @DrawB PI) a').
  Proof.
    intros H. unfold callee, CTree.trigger. f2i_event; auto.
    intros k. exists k. reflexivity.
  Qed.

  (* the body of a call *)
  Lemma F2I_call_body fd1 fd2 A B (d : @CallE PF A) (d' : @CallE PI B) :
    F2I_table fd1 fd2 ->
    ask_Call d d' ->
    F2I_cfg (dl := dl) (ans_Call d d')
      (call_body (Pa := PF) fd1 d) (call_body (Pa := PI) fd2 d').
  Proof.
    intros HT HA. destruct d as [dt cc fv args], d' as [dt' cc' fv' args'].
    destruct HA as (<- & <- & HV & HAs). unfold call_body. cbn.
    eapply F2I_cfg_bind with (SS := unit_rel);
      [apply F2I_cfg_lift, F2I_check_callee; exact HV |].
    intros _ _ _.
    eapply F2I_cfg_bind with (SS := @Logic.eq Z); [apply F2I_callee; exact HV |].
    intros k ? <-.
    pose proof (HT k) as HL.
    destruct (fn_table_find k fd1), (fn_table_find k fd2); try contradiction.
    - apply HL. exact HAs.
    - unfold CTree.map, external_call.
      eapply F2I_cfg_bind
        with (SS := fun a b => Ro_top (fst a) (fst b) /\ F2I_dvalue (dl := dl) (snd a) (snd b)).
      + f2i_event; unfold Ro_top; auto. intros [u x].
        destruct (F2I_dvalue_total (dl := dl) x) as [y Hy].
        exists (tt, y). cbn. auto.
      + intros x y [_ HXY]. apply F2I_cfg_ret. exact HXY.
  Qed.

  (** Two tables of related functions give related programs, once the
      calls are resolved. *)
  Theorem F2I_denote_mcfg fd1 fd2 dt fv fv' args args' :
    F2I_table fd1 fd2 ->
    F2I_dvalue (dl := dl) fv fv' ->
    F2I_targs (dl := dl) args args' ->
    F2I_top (dl := dl) (@F2I_exc_dvalue dl)
      (denote_mcfg (Pa := PF) fd1 dt fv args) (denote_mcfg (Pa := PI) fd2 dt fv' args').
  Proof.
    intros HT HV HA.
    change (denote_mcfg (Pa := PF) fd1 dt fv args)
      with (interp_mrecS (call_body (Pa := PF) fd1)
              (call_body (Pa := PF) fd1 (Call dt CC_Ccc fv args))).
    change (denote_mcfg (Pa := PI) fd2 dt fv' args')
      with (interp_mrecS (call_body (Pa := PI) fd2)
              (call_body (Pa := PI) fd2 (Call dt CC_Ccc fv' args'))).
    apply F2I_interp_mrecS.
    - intros A B d d' HD. now apply F2I_call_body.
    - apply (@F2I_call_body fd1 fd2 _ _ (Call dt CC_Ccc fv args) (Call dt CC_Ccc fv' args') HT).
      cbn. auto.
  Qed.

  (** ** The model, from the functions

      What remains to be proved is in the hypotheses: the handlers of
      the two passes, and with [F2I_denote_function] the leaves of the
      denotation. *)
  Corollary F2I_model (Rs : @FusedS PF -> @FusedS PI -> Prop)
    fd1 fd2 dt fv fv' args args' σ σ' :
    F2I_intrinsics_handlers dl -> F2I_state_handlers Rs ->
    F2I_table fd1 fd2 ->
    F2I_dvalue (dl := dl) fv fv' ->
    F2I_targs (dl := dl) args args' ->
    Rs σ σ' ->
    F2I_bot (dl := dl) (res_rel2 Rs (@F2I_exc_dvalue dl))
      (interp_mcfg (denote_mcfg (Pa := PF) fd1 dt fv args) σ)
      (interp_mcfg (denote_mcfg (Pa := PI) fd2 dt fv' args') σ').
  Proof.
    intros HI HS HT HV HA HR.
    apply F2I_interp_mcfg; auto. now apply F2I_denote_mcfg.
  Qed.

End I2F.
