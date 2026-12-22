(** * The top level is monotone

    The initialization of a program, the table of its functions and the
    library functions, at the signature of the denotation
    ([denote_vellvm_mono]); then the model, from states
    of which the target's refines the source's and on arguments that
    refine ([model_mono]).  After [Theory/I2F/I2FTopLevel.v],
    which does the same across the two models.

    The two sides are two runs of one program: an allocation answers
    them with one address, and the tables of their functions are one
    table, or the source has failed. *)

From Stdlib Require Import Program.Equality List String ZArith.
From ExtLib Require Import Structures.Maps Structures.Monads.
From CTree Require Import
  CTree Eq Eq.WSim Interp.Fold Interp.Recursion Interp.WSimInterp Interp.WSimTranslate
  Interp.WSimRec.
From ITree Require Import Basics.Basics Basics.HeterogeneousRelations.
From Vellvm Require Import
  Utils Syntax Params EOU
  Interfaces.Memory Implementations.Memory
  Semantics.DynamicValues Semantics.LLVMEvents Semantics.Handlers
  Semantics.IntrinsicsDefinitions
  Semantics.Denotation Semantics.InterpretationStack Semantics.Libraries Semantics.TopLevel
  Theory.Refinement.InterpRefinement
  Theory.EOURel Theory.ValueRefinement Theory.PointerRefinement
  Theory.DenotationRelations Theory.DenotationRules Theory.ExpMonotone Theory.InstrMonotone
  Theory.IntrinsicsMonotone
  Theory.MemRel.MemRel Theory.MemRel.MemRelModel
  Theory.MemoryMonotone Theory.MemIntrinsicsMonotone Theory.HandlersMonotone.

Import ListNotations.

Existing Instance MemoryModelStateV.
Existing Instance MemoryModelPrimitivesV.

Section TopLevel.
  Context {Pa : Params}.

  Abbreviation RP := (@ptr_refine Pa).
  Abbreviation TT := (fun _ _ : unit => True).
  Abbreviation ptrT := (DTYPE_Base DTYPE_Pointer).
  Abbreviation mtop := (mono_top RP).
  Abbreviation mcfg := (mono_cfg RP).

  (** ** Events, at the signature of the program *)

  Ltac tev :=
    unfold CTree.trigger; apply mono_top_event; cbn; auto;
    try (intros x; exists x; first [exact I | reflexivity | now right]).

  Ltac tstep L := eapply mono_top_bind; [apply L | intros ? ? ?].

  Lemma t_gread id :
    mtop (gref RP) (gread (E := MCFGEtop) (B := DrawB) id) (gread (E := MCFGEtop) (B := DrawB) id).
  Proof. unfold gread. tev. Qed.

  Lemma t_gwrite id v' v :
    gref RP v' v ->
    mtop TT (gwrite (E := MCFGEtop) (B := DrawB) id v') (gwrite (E := MCFGEtop) (B := DrawB) id v).
  Proof. intros H. unfold gwrite. tev. Qed.

  Lemma t_seal a' a :
    vref RP a' a ->
    mtop TT (seal (E := MCFGEtop) (B := DrawB) a') (seal (E := MCFGEtop) (B := DrawB) a).
  Proof. intros H. unfold seal. tev. Qed.

  Lemma ref_vref' t v' v : ref_to RP t v' v -> vref RP v' v.
  Proof. apply ref_to_vref. apply ptr_refine_refl. Qed.

  (* an allocation is answered the same on both sides *)
  Lemma t_alloca k dt n al :
    mtop Logic.eq (alloca (E := MCFGEtop) (B := DrawB) k dt n al)
                  (alloca (E := MCFGEtop) (B := DrawB) k dt n al).
  Proof. unfold alloca. tev. Qed.

  (* a store, of values at the type or of one value *)
  Lemma t_store dt a' a v' v :
    vref RP a' a -> ref_to RP dt v' v ->
    mtop TT (store (E := MCFGEtop) (B := DrawB) dt a' v') (store (E := MCFGEtop) (B := DrawB) dt a v).
  Proof. intros H H'. unfold store. tev. Qed.

  Lemma vref_same v : vref RP v v.
  Proof. apply (ref_vref' (t := ptrT)). now right. Qed.

  Lemma t_loop {A} (f g : A -> MCFGtop unit) l :
    (forall a, mtop TT (f a) (g a)) -> mtop TT (loop_monad f l) (loop_monad g l).
  Proof.
    intros H. induction l as [| a l IH]; cbn.
    - apply mono_top_ret. exact I.
    - eapply mono_top_bind; [apply H |]. intros _ _ _. exact IH.
  Qed.

  Lemma t_map_monad2 {A A' X Y} (RA : rel A A') (RR : rel X Y)
    (f : A -> MCFGtop X) (g : A' -> MCFGtop Y) l l' :
    Forall2 RA l l' ->
    (forall a a', RA a a' -> mtop RR (f a) (g a')) ->
    mtop (Forall2 RR) (map_monad f l) (map_monad g l').
  Proof.
    intros HL H. induction HL as [| a a' l l' Ha _ IH]; cbn.
    - apply mono_top_ret. constructor.
    - eapply mono_top_bind; [apply H; exact Ha |].
      intros x y HXY.
      eapply mono_top_bind; [exact IH |].
      intros xs ys HXS. apply mono_top_ret. now constructor.
  Qed.

  Lemma t_ub {X Y} (RR : rel X Y) (t : MCFGtop X) s :
    mtop RR t (raiseUB (E := MCFGEtop) (B := DrawB) s).
  Proof. unfold raiseUB, trigger_cast'. apply wsim_ub_vis. exact I. Qed.

  (** ** The global environment *)

  Lemma allocate_global_mono g : mtop TT (allocate_global g) (allocate_global g).
  Proof.
    unfold allocate_global. destruct (g_alias g).
    - apply mono_top_ret. exact I.
    - tstep t_alloca. subst. apply t_gwrite. now right.
  Qed.

  Lemma allocate_declaration_mono d : mtop TT (allocate_declaration d) (allocate_declaration d).
  Proof.
    unfold allocate_declaration. destruct (is_intrinsic (dc_name d)).
    - apply mono_top_ret. exact I.
    - tstep t_alloca. subst. apply t_gwrite. now right.
  Qed.

  Lemma allocate_block_address_mono fb :
    mtop TT (allocate_block_address fb) (allocate_block_address fb).
  Proof.
    destruct fb as [f b]. unfold allocate_block_address.
    tstep t_alloca. subst. apply t_gwrite. now right.
  Qed.

  Lemma initialize_global_mono g : mtop TT (initialize_global g) (initialize_global g).
  Proof.
    unfold initialize_global. destruct (g_alias g).
    - destruct (g_exp g) as [e |]; [| apply t_ub].
      destruct e; try apply t_ub.
      destruct id; try apply t_ub.
      tstep t_gread. apply t_gwrite. assumption.
    - tstep t_gread.
      eapply mono_top_bind with (SS := ref_to RP (g_typ g)).
      + destruct (g_exp g).
        * eapply mono_top_weaken; [| apply denote_exp_mono_ptr]. cbn. intros ? ? ?. now left.
        * apply mono_top_lift. eapply eou_rel_mono; [| apply eou_rel_refl].
          intros ? ? <-. now right.
      + intros uv' uv Huv.
        eapply mono_top_bind; [apply t_store; [eapply ref_vref'; eassumption | exact Huv] |].
        intros _ _ _. destruct (g_constant g).
        * apply t_seal. eapply ref_vref'; eassumption.
        * apply mono_top_ret. exact I.
  Qed.

  Lemma build_global_environment_mono m :
    mtop TT (build_global_environment m) (build_global_environment m).
  Proof.
    unfold build_global_environment, allocate_declarations, allocate_block_addresses,
      allocate_globals, initialize_globals.
    eapply mono_top_bind; [apply t_loop, allocate_declaration_mono |]. intros _ _ _.
    eapply mono_top_bind; [apply t_loop, allocate_block_address_mono |]. intros _ _ _.
    eapply mono_top_bind; [apply t_loop, allocate_global_mono |]. intros _ _ _.
    apply t_loop, initialize_global_mono.
  Qed.

  (** ** The arguments of [main] *)

  Lemma allocate_arg_mono arg : mtop Logic.eq (allocate_arg arg) (allocate_arg arg).
  Proof.
    unfold allocate_arg. tstep t_alloca. subst.
    eapply mono_top_bind; [apply t_store; [apply vref_same | now right] |].
    intros _ _ _. apply mono_top_ret. reflexivity.
  Qed.

  Lemma Forall2_eq_same {A} (l l' : list A) : Forall2 Logic.eq l l' -> l = l'.
  Proof. induction 1; subst; auto. Qed.

  Lemma allocate_args_mono args : mtop Logic.eq (allocate_args args) (allocate_args args).
  Proof.
    unfold allocate_args. tstep t_alloca. subst.
    eapply mono_top_bind.
    { eapply t_map_monad2 with (RA := Logic.eq) (RR := Logic.eq).
      - clear. induction args; constructor; auto.
      - intros a ? <-. apply allocate_arg_mono. }
    intros vs ? E. apply Forall2_eq_same in E. subst. cbn zeta.
    eapply mono_top_bind with (SS := Logic.eq); [apply mono_top_lift, eou_rel_refl |].
    intros arr ? <-.
    eapply mono_top_bind; [apply t_store; [apply vref_same | now right] |].
    intros _ _ _. apply mono_top_ret. reflexivity.
  Qed.

  (* [argv] is a pointer, so the arguments are at their types *)
  Lemma build_main_args_mono args :
    mtop (targs RP) (build_main_args args) (build_main_args args).
  Proof.
    unfold build_main_args. tstep allocate_args_mono. subst.
    destruct y as [[] | |]; try apply mono_top_fail.
    apply mono_top_ret.
    repeat (constructor;
            [split; [reflexivity |];
             split; [apply dvalue_refine_same | split; repeat constructor] |]).
    constructor.
  Qed.

  (** ** The table of functions *)

  Abbreviation fdm := (fd_mono RP).
  Abbreviation FR := (fun (x' x : Z * function_denotation) => x' = x /\ fdm (snd x)).
  Abbreviation LR :=
    (fun (x' x : function_id * function_denotation) => x' = x /\ fdm (snd x)).

  Lemma denote_function_fdm df : fdm (denote_function df).
  Proof.
    apply denote_function_mono.
    - apply ptr_refine_refl.
    - apply @ptr_refine_addr.
    - apply @ptr_refine_int_to_ptr.
    - apply @ptr_refine_bytes.
    - apply ptr_refine_strip.
  Qed.

  Lemma t_callee a' a :
    vref RP a' a ->
    mtop (@Logic.eq Z) (callee (E := MCFGEtop) (B := DrawB) a') (callee (E := MCFGEtop) (B := DrawB) a).
  Proof. intros H. unfold callee. tev. Qed.

  (* the memory answers the same key on the two sides *)
  Lemma function_entry_mono fid p' p d :
    RP p' p -> fdm d -> mtop FR (function_entry fid p' d) (function_entry fid p d).
  Proof.
    intros HP Hd; unfold function_entry.
    eapply mono_top_bind; [apply t_callee; apply dvalue_refine_Base; constructor; exact HP |].
    intros k ? <-. apply mono_top_ret. split; [reflexivity | exact Hd].
  Qed.

  Lemma address_mono fid d (k := fun fv : dvalue =>
      match fv with
      | DVALUE_Base (DVALUE_Pointer p) => function_entry fid p d
      | _ => raise FK_unclassified "address_one_function: invalid address, should not happen."
      end) v' v :
    fdm d -> gref RP v' v -> mtop FR (k v') (k v).
  Proof.
    intros Hd H. subst k. cbv beta.
    destruct v as [[] | |]; try apply mono_top_fail.
    apply ref_vref' in H. apply vref_ptr_inv in H as (p' & -> & HP).
    now apply function_entry_mono.
  Qed.

  Lemma address_one_function_mono df :
    mtop FR (address_one_function df) (address_one_function df).
  Proof.
    unfold address_one_function. tstep t_gread.
    eapply address_mono; [apply denote_function_fdm | eassumption].
  Qed.

  Lemma address_one_library_function_mono fid d :
    fdm d ->
    mtop FR (address_one_library_function (fid, d)) (address_one_library_function (fid, d)).
  Proof.
    intros Hd. unfold address_one_library_function. tstep t_gread.
    destruct y as [[] | |]; try apply mono_top_fail.
    match goal with H : gref _ _ _ |- _ =>
      apply ref_vref' in H; apply vref_ptr_inv in H as (p' & -> & HP) end.
    now apply function_entry_mono.
  Qed.

  Lemma table_of_list_mono (l : list (Z * function_denotation)) :
    Forall (fun x => fdm (snd x)) l -> table_mono RP (fn_table_of_list l).
  Proof.
    intros HF. induction HF as [| [z1 f] l Hf _ IH]; intros z g; cbn.
    - destruct z as [| q |]; cbn; try discriminate. destruct q; discriminate.
    - cbn in Hf. destruct z1 as [| p |]; try apply IH.
      destruct z as [| q |]; cbn; try discriminate.
      rewrite fn_table_find_add_pos_eq. destruct (Pos.eqb p q).
      + intros E. inversion E. subst. exact Hf.
      + apply (IH (Zpos q)).
  Qed.

  (** ** The library functions *)

  Ltac cbind := eapply mono_cfg_bind.
  Ltac cret := apply mono_cfg_ret.

  Lemma cfg_inr dt (t s : CFGtop dvalue) :
    mcfg Logic.eq t s -> mcfg (ret_to RP dt) (inr <$> t) (inr <$> s).
  Proof.
    intros H. eapply mono_cfg_bind with (SS := Logic.eq); [exact H |].
    intros x ? <-. cret. cbn. right. reflexivity.
  Qed.

  Lemma io_stdout_mono str :
    mcfg TT (io_stdout (E := CFGEtop) (B := DrawB) str) (io_stdout (E := CFGEtop) (B := DrawB) str).
  Proof.
    unfold io_stdout, CTree.trigger. apply mono_cfg_event; cbn; auto.
    intros _. exists tt. exact I.
  Qed.

  #[local] Arguments Pos.eq_dec : simpl never.
  #[local] Arguments Integers.eq : simpl never.

  Lemma putchar_mono : fdm putchar_denotation.
  Proof.
    intros cc dt args' args Hargs. unfold putchar_denotation.
    destruct Hargs as [| [t1 u1] [t2 u2] l' l [_ Hu] Hargs]; [apply mono_cfg_ub |].
    destruct Hargs; [| apply mono_cfg_ub]. cbn in Hu.
    apply cfg_inr. destruct Hu as (R & _ & _).
    destruct u2 as [[] | |]; try apply mono_cfg_ub.
    apply dvalue_refine_rigid in R; [subst u1 | reflexivity].
    destruct (Pos.eq_dec 32 sz); [| apply mono_cfg_ub].
    eapply mono_cfg_bind with (SS := TT); [apply io_stdout_mono |].
    intros _ _ _. cret. reflexivity.
  Qed.

  (* a pure computation in front: it returns on both sides, or what
     follows does not matter *)
  Lemma lift_shape {X Y X' Y'} (RR : X -> Y -> Prop) (c : EOU X) (c' : EOU Y)
    (k : X -> CFGtop X') (k' : Y -> CFGtop Y') t t' :
    t = CTree.bind (EOU_to_ctree c) k ->
    t' = CTree.bind (EOU_to_ctree c') k' ->
    eou_rel RR c c' ->
    mcfg (fun _ _ => False) t t' \/
    exists x y, RR x y /\ t ≅ k x /\ t' ≅ k' y.
  Proof.
    intros -> -> H. destruct H as [x y HR | s m | s m | m s].
    - right. exists x, y. cbn. split; [exact HR | split; apply Equ.bind_ret_l].
    - left. eapply mono_cfg_bind with (SS := fun _ _ => False); [| intros ? ? []].
      apply mono_cfg_lift. constructor.
    - left. eapply mono_cfg_bind with (SS := fun _ _ => False); [| intros ? ? []].
      apply mono_cfg_lift. constructor.
    - left. eapply mono_cfg_bind with (SS := fun _ _ => False); [| intros ? ? []].
      apply mono_cfg_lift. constructor.
  Qed.

  Lemma ptr_byte_offset_mono p' p i :
    RP p' p -> eou_rel RP (ptr_byte_offset p' i) (ptr_byte_offset p i).
  Proof.
    intros H. unfold ptr_byte_offset. rewrite (ptr_refine_addr H).
    now apply ptr_refine_int_to_ptr.
  Qed.

  (* reading a character: the address fails to compute, or it asks the
     memory; the two characters are the same, or the source's is no
     character and the source is undefined *)
  Lemma i8_shape p' p z :
    RP p' p ->
    mcfg (fun _ _ => False) (i8_str_index p' z) (i8_str_index p z) \/
    exists Z Z' (e : CFGEtop Z) (f : CFGEtop Z') k k',
      i8_str_index p' z ≅ Vis e k /\
      i8_str_index p z ≅ Vis f k' /\
      Rask (L_cfg RP (@Logic.eq (@Integers.bit_int 8))) e f /\
      (forall x, exists y, Rrcv (L_cfg RP (@Logic.eq (@Integers.bit_int 8))) e f x y) /\
      (forall x y, Rrcv (L_cfg RP (@Logic.eq (@Integers.bit_int 8))) e f x y ->
              mcfg (@Logic.eq _) (k x) (k' y)).
  Proof.
    intros HP.
    destruct (@lift_shape _ _ _ _ Logic.eq (from_Z z) (from_Z z) _ _
                (i8_str_index p' z) (i8_str_index p z)
                eq_refl eq_refl (eou_rel_refl _))
      as [F | (i' & i & Hi & EQ1 & EQ1')]; [left; exact F |]. subst i'.
    match type of EQ1 with _ ≅ ?t1 => match type of EQ1' with _ ≅ ?t1' =>
      destruct (@lift_shape _ _ _ _ RP
                  (ptr_byte_offset p' i) (ptr_byte_offset p i) _ _ t1 t1'
                  eq_refl eq_refl (ptr_byte_offset_mono i HP))
        as [F | (a' & a & Ha & EQ2 & EQ2')]
    end end.
    - left. unfold mono_cfg, DenotationRelations.mono_cfg.
      eapply wsim_Seq_l; [apply equ_Seq_active; symmetry; exact EQ1 |].
      eapply wsim_Seq_r; [apply equ_Seq_active; symmetry; exact EQ1' |].
      exact F.
    - right. do 6 eexists. split; [| split; [| split; [| split]]].
      + etransitivity; [exact EQ1 |]. etransitivity; [exact EQ2 |].
        unfold load, CTree.trigger. apply Equ.bind_vis.
      + etransitivity; [exact EQ1' |]. etransitivity; [exact EQ2' |].
        unfold load, CTree.trigger. apply Equ.bind_vis.
      + cbn. split; [reflexivity |]. constructor. apply base_refine_Pointer. exact Ha.
      + intros x. exists x. cbn. right. reflexivity.
      + intros x y Hxy. cbn in Hxy. apply ref_vref' in Hxy.
        eapply wsim_Seq_l; [apply equ_Seq_active; symmetry; apply Equ.bind_ret_l |].
        eapply wsim_Seq_r; [apply equ_Seq_active; symmetry; apply Equ.bind_ret_l |].
        destruct y as [[] | |]; try apply mono_cfg_ub.
        apply dvalue_refine_rigid in Hxy; [subst x | reflexivity].
        repeat (destruct sz as [sz | sz |]; try apply mono_cfg_ub).
        apply mono_cfg_ret. reflexivity.
  Qed.

  Lemma i8_bind {X Y} (RR : rel X Y) p' p z (k : _ -> CFGtop X) (k' : _ -> CFGtop Y) :
    RP p' p ->
    (forall c, mcfg RR (k c) (k' c)) ->
    mcfg RR (CTree.bind (i8_str_index p' z) k) (CTree.bind (i8_str_index p z) k').
  Proof.
    intros HP HK.
    destruct (@i8_shape _ _ z HP)
      as [F | (Z & Z' & e & f & k1 & k1' & EQ & EQ' & HA & EX & ALL)].
    - eapply mono_cfg_bind with (SS := fun _ _ => False); [exact F | intros ? ? []].
    - eapply mono_cfg_bind with (SS := @Logic.eq _); [| intros c ? <-; apply HK].
      unfold mono_cfg, DenotationRelations.mono_cfg.
      eapply wsim_Seq_l; [apply equ_Seq_active; symmetry; exact EQ |].
      eapply wsim_Seq_r; [apply equ_Seq_active; symmetry; exact EQ' |].
      apply wsim_event; auto.
  Qed.

  Lemma puts_mono : fdm puts_denotation.
  Proof.
    intros cc dt args' args Hargs. unfold puts_denotation.
    destruct Hargs as [| [t1 u1] [t2 u2] l' l [_ Hu] Hargs]; [apply mono_cfg_ub |].
    destruct Hargs; [| apply mono_cfg_ub]. cbn in Hu.
    apply cfg_inr. destruct Hu as (R & _ & _).
    destruct u2 as [[q | | | | | | |] | |]; try apply mono_cfg_ub.
    apply vref_ptr_inv in R as (q' & -> & HQ).
    apply i8_bind; [exact HQ |]. intros c.
    eapply mono_cfg_bind with (SS := @Logic.eq _).
    - (* the loop: an iteration ends it, or reads memory *)
      unfold mono_cfg, DenotationRelations.mono_cfg.
      eapply wsim_iter_event with (Ra := @Logic.eq _) (Rb := @Logic.eq _);
        [intros ? ? H; exact H | | reflexivity].
      intros [[c0 bytes] off] ? <-.
      match goal with |- context [if ?b then _ else _] => destruct b end.
      + apply ib_end. apply wsim_ret. cbn. reflexivity.
      + destruct (@i8_shape _ _ off HQ)
          as [F | (T & T' & e & f & k1 & k1' & EQ & EQ' & HA & EX & ALL)].
        * apply ib_end.
          eapply mono_cfg_bind with (SS := fun _ _ => False); [exact F | intros ? ? []].
        * pose (g := fun n : @Integers.bit_int 8 =>
                       (Ret (inl (n, c0 :: bytes, (off + 1)%Z))
                        : CFGtop ((@Integers.bit_int 8 * list (@Integers.bit_int 8) * Z)
                                  + list (@Integers.bit_int 8)))).
          eapply ib_event with (e := e) (f := f)
                               (k := fun x => CTree.bind (k1 x) g)
                               (k' := fun x => CTree.bind (k1' x) g);
            [ | | exact HA | intros [] | intros [] | exact EX | ].
          -- transitivity (CTree.bind (Vis e k1) g);
               [apply equ_clo_bind with (S := @Logic.eq _);
                [exact EQ | intros ? ? <-; reflexivity]
               | apply Equ.bind_vis].
          -- transitivity (CTree.bind (Vis f k1') g);
               [apply equ_clo_bind with (S := @Logic.eq _);
                [exact EQ' | intros ? ? <-; reflexivity]
               | apply Equ.bind_vis].
          -- intros x y Hxy.
             eapply mono_cfg_bind with (SS := @Logic.eq _); [apply ALL; exact Hxy |].
             intros n ? <-. apply mono_cfg_ret. cbn. reflexivity.
    - intros bytes ? <-.
      eapply mono_cfg_bind with (SS := TT); [apply io_stdout_mono |].
      intros _ _ _. apply mono_cfg_ret. reflexivity.
  Qed.

  (* a source that fails is a cut *)
  Lemma unsupported_intrinsic_mono s : fdm (unsupported_intrinsic s).
  Proof. intros cc dt args' args _. unfold unsupported_intrinsic. apply mono_cfg_fail. Qed.

  Lemma unsupported_intrinsics_mono defined decls :
    Forall (fun x => fdm (snd x)) (unsupported_intrinsics defined decls).
  Proof.
    unfold unsupported_intrinsics. induction decls as [| d decls IH]; cbn; [constructor |].
    destruct (unknown_intrinsic (dc_name d)); cbn; [| exact IH].
    match goal with |- context [if ?b then _ else _] => destruct b end; cbn; [exact IH |].
    constructor; [apply unsupported_intrinsic_mono | exact IH].
  Qed.

  Lemma library_functions_mono decls :
    Forall (fun x => fdm (snd x)) (library_functions decls).
  Proof.
    unfold library_functions, _LIBRARIES. cbn [filter].
    repeat match goal with |- context [if ?b then _ else _] => destruct b end;
      repeat first [ apply Forall_nil
                   | apply Forall_cons; [first [apply puts_mono | apply putchar_mono] |] ].
  Qed.

  Lemma named_functions_mono m : Forall (fun x => fdm (snd x)) (named_functions m).
  Proof.
    apply Forall_app. split; [apply library_functions_mono | apply unsupported_intrinsics_mono].
  Qed.

  (** ** The program *)

  Lemma Forall2_FR (l' l : list (Z * function_denotation)) :
    Forall2 FR l' l -> l' = l /\ Forall (fun x => fdm (snd x)) l.
  Proof. induction 1 as [| ? ? ? ? [-> ?] _ [-> ?]]; auto. Qed.

  Theorem denote_vellvm_mono ret_typ entry args' args m :
    targs RP args' args ->
    mtop (ref_to RP ret_typ)
      (denote_vellvm ret_typ entry args' m) (denote_vellvm ret_typ entry args m).
  Proof.
    intros HA. unfold denote_vellvm.
    eapply mono_top_bind; [apply build_global_environment_mono |]. intros _ _ _.
    eapply mono_top_bind.
    { eapply t_map_monad2 with (RA := Logic.eq) (RR := FR).
      - induction (m_definitions m); constructor; auto.
      - intros a ? <-. apply address_one_function_mono. }
    intros defs' defs Hdefs. apply Forall2_FR in Hdefs as [-> Hdefs].
    eapply mono_top_bind.
    { eapply t_map_monad2 with (RA := LR) (RR := FR).
      - pose proof (named_functions_mono m) as HN.
        induction HN; constructor; auto.
      - intros [fid d] ? [<- Hd]. apply address_one_library_function_mono. exact Hd. }
    intros libs' libs Hlibs. apply Forall2_FR in Hlibs as [-> Hlibs].
    eapply mono_top_bind; [apply t_gread |]. intros addr' addr Haddr.
    eapply mono_top_bind.
    { apply denote_mcfg_mono; [apply @ptr_refine_addr | | eapply ref_vref'; exact Haddr | exact HA].
      apply table_of_list_mono, Forall_app. split; assumption. }
    intros [e' | v'] [e | v] Hrv; cbn in Hrv; try contradiction.
    - unfold raiseLLVM, trigger_cast'. apply mono_top_vis; [exact Hrv | intros [] | intros []].
    - apply mono_top_ret. exact Hrv.
  Qed.

  (** ** The model *)

  Context {Ob : ExtObs} {Ro : rel obs obs} {OK : ObsOK Ro}.

  (** Two runs of one program, from states of which the target's
      refines the source's and on arguments that refine: the final
      states are related, and so are the results. *)
  Theorem model_mono ret_typ entry arg_gen' arg_gen prog σ' σ :
    mtop (targs RP) arg_gen' arg_gen -> fused_ref σ' σ ->
    mono_bot Ro (res_ref (ref_to RP ret_typ))
      (interp_mcfg (denote_gen ret_typ entry arg_gen' prog) σ')
      (interp_mcfg (denote_gen ret_typ entry arg_gen prog) σ).
  Proof.
    intros HG HS. apply mono_interp_mcfg; [exact OK | | exact HS].
    unfold denote_gen. eapply mono_top_bind; [exact HG |].
    intros args' args HA. apply denote_vellvm_mono. exact HA.
  Qed.

  Lemma initial_fused_ref : fused_ref initial_fused_state initial_fused_state.
  Proof.
    constructor; cbn.
    - constructor; cbn; try reflexivity.
      + split; [apply IntMaps.IM_Refine_empty |].
        intros z b aid E. unfold memory_empty in E. rewrite IntMaps.IP.F.empty_o in E. discriminate E.
      + apply IntMaps.IM_Refine_empty.
    - constructor; cbn; [apply RM_Refine_empty | exact I | reflexivity].
    - constructor.
    - apply RM_Refine_empty.
  Qed.

  (** A program from [main], with the arguments of the command line,
      from the initial state: the model refines itself. *)
  Corollary model_main args prog :
    mono_bot Ro (res_ref (ref_to RP (DTYPE_I 32%positive)))
      (interp_mcfg
         (denote_gen (DTYPE_I 32%positive) (Name "main") (build_main_args args) prog)
         initial_fused_state)
      (interp_mcfg
         (denote_gen (DTYPE_I 32%positive) (Name "main") (build_main_args args) prog)
         initial_fused_state).
  Proof. apply model_mono; [apply build_main_args_mono | apply initial_fused_ref]. Qed.
End TopLevel.
