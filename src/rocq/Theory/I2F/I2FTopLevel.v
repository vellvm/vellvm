(** * Infinite to finite: the program

    The model of a program in the finite memory refines its model in the
    infinite one.  The initial states are related; the global
    environment is built by related computations; the table of functions
    has related entries, the library functions included; then
    [F2I_denote_mcfg] and the two passes of interpretation. *)

From Stdlib Require Import Program.Equality List String ZArith.

From ExtLib Require Import Structures.Maps.

From CTree Require Import
  CTree
  Eq
  Eq.WSim
  Interp.Fold
  Interp.Recursion
  Interp.WSimInterp
  Interp.WSimRec.

From ITree Require Import
  Basics.Basics
  Basics.HeterogeneousRelations.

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
  Implementations.Memory
  Implementations.ParamsV
  Interfaces.Memory
  Semantics.DynamicValues
  Semantics.LLVMEvents
  Semantics.Handlers
  Semantics.IntrinsicsDefinitions
  Semantics.Denotation
  Semantics.InterpretationStack
  Semantics.Libraries
  Semantics.TopLevel
  Theory.Refinement.InterpRefinement
  Theory.Refinement.ExecRefinement
  Theory.I2F.I2FRelations
  Theory.I2F.I2FBasics
  Theory.I2F.I2FValues
  Theory.I2F.I2FMemS
  Theory.I2F.I2FMemory
  Theory.I2F.I2FExp
  Theory.I2F.I2FDenotation
  Theory.I2F.I2FInstr
  Theory.I2F.I2FFreeze
  Theory.I2F.I2FInterp
  Theory.I2F.I2FIntrinsics.

Import ListNotations.

Existing Instance MemoryModelStateV.
Existing Instance MemoryModelPrimitivesV.

Section I2F.
  Variable dl : data_layout.
  Context {OR : ObsRel dl}.

  Abbreviation PI := (PInf dl).
  Abbreviation PF := (PFin dl).
  Abbreviation TT := (fun _ _ : unit => True).

  (** ** The initial state *)
  Lemma F2I_initial_fused_state :
    @F2I_FusedS dl (initial_fused_state (Pa := PF)) (initial_fused_state (Pa := PI)).
  Proof.
    constructor; cbn.
    - constructor; cbn.
      + constructor; cbn.
        * apply IntMaps.IM_Refine_empty.
        * constructor. constructor.
        * apply IntMaps.IM_Refine_empty.
      + reflexivity.
      + reflexivity.
      + reflexivity.
    - constructor; cbn.
      + apply RM_Refine_empty.
      + exact I.
      + reflexivity.
    - constructor.
    - apply RM_Refine_empty.
  Qed.

  (** ** Events, at the signature of the program *)

  Ltac tev :=
    unfold CTree.trigger; apply F2I_top_event; cbn; auto;
    try (intros; apply F2I_dvalue_total); try (intros; exists tt; auto).

  Lemma F2I_t_gread id :
    F2I_top (dl := dl) (@F2I_dvalue dl)
      (gread (E := @MCFGEtop PF) (B := @DrawB PF) id)
      (gread (E := @MCFGEtop PI) (B := @DrawB PI) id).
  Proof. unfold gread. tev. Qed.

  Lemma F2I_t_gwrite id v w :
    F2I_dvalue (dl := dl) v w ->
    F2I_top (dl := dl) TT
      (gwrite (E := @MCFGEtop PF) (B := @DrawB PF) id v)
      (gwrite (E := @MCFGEtop PI) (B := @DrawB PI) id w).
  Proof. intros H. unfold gwrite. tev. Qed.

  Lemma F2I_t_alloca k dt n al :
    F2I_top (dl := dl) (@F2I_dvalue dl)
      (alloca (Pa := PF) (E := @MCFGEtop PF) (B := @DrawB PF) k dt n al)
      (alloca (Pa := PI) (E := @MCFGEtop PI) (B := @DrawB PI) k dt n al).
  Proof. unfold alloca. tev. Qed.

  Lemma F2I_t_store dt a a' v v' :
    F2I_dvalue (dl := dl) a a' -> F2I_dvalue (dl := dl) v v' ->
    F2I_top (dl := dl) TT
      (store (E := @MCFGEtop PF) (B := @DrawB PF) dt a v)
      (store (E := @MCFGEtop PI) (B := @DrawB PI) dt a' v').
  Proof. intros H H'. unfold store. tev. Qed.

  Lemma F2I_t_seal a a' :
    F2I_dvalue (dl := dl) a a' ->
    F2I_top (dl := dl) TT
      (seal (E := @MCFGEtop PF) (B := @DrawB PF) a)
      (seal (E := @MCFGEtop PI) (B := @DrawB PI) a').
  Proof. intros H. unfold seal. tev. Qed.

  Lemma F2I_t_ub {X Y} (RR : rel X Y) (t : @MCFGtop PF X) s :
    F2I_top (dl := dl) RR t (raiseUB (E := @MCFGEtop PI) (B := @DrawB PI) s).
  Proof. unfold raiseUB, trigger_cast'. apply wsim_ub_vis. exact I. Qed.

  Lemma F2I_t_loop {A X Y} (f : A -> @MCFGtop PF X) (g : A -> @MCFGtop PI Y) l :
    (forall a, F2I_top (dl := dl) (fun _ _ => True) (f a) (g a)) ->
    F2I_top (dl := dl) TT (loop_monad f l) (loop_monad g l).
  Proof.
    intros H. induction l as [| a l IH]; cbn.
    - apply F2I_top_ret. exact I.
    - eapply F2I_top_bind; [apply H |]. intros _ _ _. exact IH.
  Qed.

  Lemma F2I_t_map_monad2 {A A' X Y} (RA : rel A A') (RR : rel X Y)
    (f : A -> @MCFGtop PF X) (g : A' -> @MCFGtop PI Y) l l' :
    Forall2 RA l l' ->
    (forall a a', RA a a' -> F2I_top (dl := dl) RR (f a) (g a')) ->
    F2I_top (dl := dl) (Forall2 RR) (map_monad f l) (map_monad g l').
  Proof.
    intros HL H. induction HL as [| a a' l l' Ha _ IH]; cbn.
    - apply F2I_top_ret. constructor.
    - eapply F2I_top_bind; [apply H; exact Ha |].
      intros x y HXY.
      eapply F2I_top_bind; [exact IH |].
      intros xs ys HXS. apply F2I_top_ret. now constructor.
  Qed.

  (** ** The global environment *)

  Ltac tstep L := eapply F2I_top_bind; [apply L | intros ? ? ?].

  Lemma F2I_allocate_global g :
    F2I_top (dl := dl) TT
      (allocate_global (Pa := PF) g) (allocate_global (Pa := PI) g).
  Proof.
    unfold allocate_global. destruct (g_alias g).
    - apply F2I_top_ret. exact I.
    - tstep F2I_t_alloca. apply F2I_t_gwrite. assumption.
  Qed.

  Lemma F2I_allocate_declaration d :
    F2I_top (dl := dl) TT
      (allocate_declaration (Pa := PF) d) (allocate_declaration (Pa := PI) d).
  Proof.
    unfold allocate_declaration. destruct (is_intrinsic (dc_name d)).
    - apply F2I_top_ret. exact I.
    - tstep F2I_t_alloca. apply F2I_t_gwrite. assumption.
  Qed.

  Lemma F2I_allocate_block_address fb :
    F2I_top (dl := dl) TT
      (allocate_block_address (Pa := PF) fb) (allocate_block_address (Pa := PI) fb).
  Proof.
    destruct fb as [f b]. unfold allocate_block_address.
    tstep F2I_t_alloca. apply F2I_t_gwrite. assumption.
  Qed.

  Lemma F2I_initialize_global g :
    F2I_top (dl := dl) TT
      (initialize_global (Pa := PF) g) (initialize_global (Pa := PI) g).
  Proof.
    unfold initialize_global. destruct (g_alias g).
    - destruct (g_exp g) as [e |]; [| apply F2I_t_ub].
      destruct e; try apply F2I_t_ub.
      destruct id; try apply F2I_t_ub.
      tstep F2I_t_gread. apply F2I_t_gwrite. assumption.
    - tstep F2I_t_gread.
      eapply F2I_top_bind with (SS := @F2I_dvalue dl).
      + destruct (g_exp g).
        * apply F2I_denote_exp, F2I_freeze_all.
        * apply F2I_top_ret. apply I2F_poison_of_dtyp.
      + intros uv uv' Huv.
        eapply F2I_top_bind; [apply F2I_t_store; eassumption |]. intros _ _ _.
        destruct (g_constant g).
        * apply F2I_t_seal. assumption.
        * apply F2I_top_ret. exact I.
  Qed.

  Lemma F2I_build_global_environment m :
    F2I_top (dl := dl) TT
      (build_global_environment (Pa := PF) m) (build_global_environment (Pa := PI) m).
  Proof.
    unfold build_global_environment, allocate_declarations, allocate_block_addresses,
      allocate_globals, initialize_globals.
    eapply F2I_top_bind; [apply F2I_t_loop, F2I_allocate_declaration |]. intros _ _ _.
    eapply F2I_top_bind; [apply F2I_t_loop, F2I_allocate_block_address |]. intros _ _ _.
    eapply F2I_top_bind; [apply F2I_t_loop, F2I_allocate_global |]. intros _ _ _.
    apply F2I_t_loop, F2I_initialize_global.
  Qed.

  (** ** The arguments of [main] *)

  Lemma F2I_i8_array_of_string s :
    F2I_dvalue (dl := dl) (i8_array_of_string (Pa := PF) s) (i8_array_of_string (Pa := PI) s).
  Proof.
    unfold i8_array_of_string. red. constructor.
    apply Forall2_app; [| repeat constructor].
    induction (list_ascii_of_string s); cbn; repeat constructor. assumption.
  Qed.

  Lemma F2I_allocate_arg arg :
    F2I_top (dl := dl) (@F2I_dvalue dl)
      (allocate_arg (Pa := PF) arg) (allocate_arg (Pa := PI) arg).
  Proof.
    unfold allocate_arg. tstep F2I_t_alloca.
    eapply F2I_top_bind;
      [apply F2I_t_store; [eassumption | apply F2I_i8_array_of_string] |].
    intros _ _ _. apply F2I_top_ret. assumption.
  Qed.

  Lemma F2I_allocate_args args :
    F2I_top (dl := dl) (@F2I_dvalue dl)
      (allocate_args (Pa := PF) args) (allocate_args (Pa := PI) args).
  Proof.
    unfold allocate_args. tstep F2I_t_alloca.
    eapply F2I_top_bind;
      [apply F2I_top_map_monad; intros; apply F2I_allocate_arg |].
    intros vs vs' HVs.
    eapply F2I_top_bind; [apply F2I_t_store; [eassumption |] |].
    - red. constructor. apply F2I_Forall2. exact HVs.
    - intros _ _ _. apply F2I_top_ret. assumption.
  Qed.

  Lemma F2I_build_main_args args :
    F2I_top (dl := dl) (@F2I_targs dl)
      (build_main_args (Pa := PF) args) (build_main_args (Pa := PI) args).
  Proof.
    unfold build_main_args. tstep F2I_allocate_args.
    match goal with H : F2I_dvalue _ _ |- _ =>
      pose proof H as H0; red in H; destruct H as [b b' Hb | |] end;
      try apply F2I_top_raise.
    destruct Hb; try apply F2I_top_raise.
    apply F2I_top_ret. repeat constructor; cbn; auto.
  Qed.

  (** ** The table of functions *)

  Abbreviation FR :=
    (fun (x : Z * @function_denotation PF) (y : Z * @function_denotation PI) =>
       fst x = fst y /\ F2I_fd (dl := dl) (snd x) (snd y)).

  (* the two pointers have the same provenance, so the same key *)
  Lemma F2I_function_entry fid p p' d d' :
    I2F_Addr (dl := dl) p' p ->
    F2I_fd (dl := dl) d d' ->
    F2I_top (dl := dl) FR
      (function_entry (Pa := PF) fid p' d) (function_entry (Pa := PI) fid p d').
  Proof.
    destruct p as [z pr], p' as [z' pr']. intros [_ ->] Hd.
    unfold function_entry. cbn.
    destruct (prov_key pr'); [| apply F2I_top_raise].
    apply F2I_top_ret. split; [reflexivity | exact Hd].
  Qed.

  Lemma F2I_address_one_function df :
    F2I_top (dl := dl) FR
      (address_one_function (Pa := PF) df) (address_one_function (Pa := PI) df).
  Proof.
    unfold address_one_function. tstep F2I_t_gread.
    match goal with H : F2I_dvalue _ _ |- _ => red in H; destruct H as [b b' Hb | |] end;
      try apply F2I_top_raise.
    destruct Hb; try apply F2I_top_raise.
    apply F2I_function_entry; [assumption | apply F2I_denote_function_all].
  Qed.

  Lemma F2I_address_one_library_function fid d d' :
    F2I_fd (dl := dl) d d' ->
    F2I_top (dl := dl) FR
      (address_one_library_function (Pa := PF) (fid, d))
      (address_one_library_function (Pa := PI) (fid, d')).
  Proof.
    intros Hd. unfold address_one_library_function. tstep F2I_t_gread.
    match goal with H : F2I_dvalue _ _ |- _ => red in H; destruct H as [b b' Hb | |] end;
      try apply F2I_top_raise.
    destruct Hb; try apply F2I_top_raise.
    apply F2I_function_entry; assumption.
  Qed.

  (** ** The library functions *)

  (* a pure computation in front: it returns on both sides, or what
     follows does not matter *)
  Lemma F2I_lift_shape {X Y X' Y'} (RR : X -> Y -> Prop) (c : EOU X) (c' : EOU Y)
    (k : X -> @CFGtop PF X') (k' : Y -> @CFGtop PI Y') t t' :
    t = CTree.bind (EOU_to_ctree c) k ->
    t' = CTree.bind (EOU_to_ctree c') k' ->
    eou_rel RR c c' ->
    F2I_cfg (dl := dl) (fun _ _ => False) t t' \/
    exists x y, RR x y /\ t ≅ k x /\ t' ≅ k' y.
  Proof.
    intros -> -> H. destruct H as [x y HR | s m | s m | m s].
    - right. exists x, y. cbn. split; [exact HR | split; apply Equ.bind_ret_l].
    - left. eapply F2I_cfg_bind with (SS := fun _ _ => False); [| intros ? ? []].
      apply F2I_cfg_lift. constructor.
    - left. eapply F2I_cfg_bind with (SS := fun _ _ => False); [| intros ? ? []].
      apply F2I_cfg_lift. constructor.
    - left. eapply F2I_cfg_bind with (SS := fun _ _ => False); [| intros ? ? []].
      apply F2I_cfg_lift. constructor.
  Qed.

  (* reading a character: the address fails to compute, or it asks the memory *)
  Lemma F2I_i8_shape p p' z :
    F2I_Addr (dl := dl) p p' ->
    F2I_cfg (dl := dl) (fun _ _ => False)
      (i8_str_index (Pa := PF) p z) (i8_str_index (Pa := PI) p' z) \/
    exists Z Z' (e : @CFGEtop PF Z) (f : @CFGEtop PI Z') k k',
      i8_str_index (Pa := PF) p z ≅ Vis e k /\
      i8_str_index (Pa := PI) p' z ≅ Vis f k' /\
      Rask (L_cfg dl (@Logic.eq (@Integers.bit_int 8))) e f /\
      (forall x, exists y, Rrcv (L_cfg dl (@Logic.eq (@Integers.bit_int 8))) e f x y) /\
      (forall x y, Rrcv (L_cfg dl (@Logic.eq (@Integers.bit_int 8))) e f x y ->
              F2I_cfg (dl := dl) (@Logic.eq _) (k x) (k' y)).
  Proof.
    intros HP.
    destruct (@F2I_lift_shape _ _ _ _ (@I2F_Iptr dl) (from_Z z) (from_Z z) _ _
                (i8_str_index (Pa := PF) p z) (i8_str_index (Pa := PI) p' z)
                eq_refl eq_refl (I2F_from_Z dl z))
      as [F | (i & i' & Hi & EQ1 & EQ1')]; [left; exact F |].
    match type of EQ1 with _ ≅ ?t1 => match type of EQ1' with _ ≅ ?t1' =>
      destruct (@F2I_lift_shape _ _ _ _ (@I2F_Addr dl)
                  (ptr_byte_offset p i) (ptr_byte_offset p' i') _ _ t1 t1'
                  eq_refl eq_refl (@I2F_ptr_byte_offset dl _ _ _ _ HP Hi))
        as [F | (a & a' & Ha & EQ2 & EQ2')]
    end end.
    - left. unfold F2I_cfg.
      eapply wsim_Seq_l; [apply equ_Seq_active; symmetry; exact EQ1 |].
      eapply wsim_Seq_r; [apply equ_Seq_active; symmetry; exact EQ1' |].
      exact F.
    - right. do 6 eexists. split; [| split; [| split; [| split]]].
      + etransitivity; [exact EQ1 |]. etransitivity; [exact EQ2 |].
        unfold load, CTree.trigger. apply Equ.bind_vis.
      + etransitivity; [exact EQ1' |]. etransitivity; [exact EQ2' |].
        unfold load, CTree.trigger. apply Equ.bind_vis.
      + cbn. split; [reflexivity |]. constructor. constructor. exact Ha.
      + intros x. apply F2I_dvalue_total.
      + intros x y Hxy. cbn in Hxy.
        eapply F2I_cfg_bind with (SS := @F2I_dvalue dl); [apply F2I_cfg_ret; exact Hxy |].
        intros d d' Hd. red in Hd. destruct Hd as [b b' Hb | |]; try apply F2I_cfg_ub.
        destruct Hb; try apply F2I_cfg_ub.
        repeat (destruct sz as [sz | sz |]; try apply F2I_cfg_ub).
        apply F2I_cfg_ret. reflexivity.
  Qed.

  Lemma F2I_i8_bind {X Y} (RR : rel X Y) p p' z
    (k : _ -> @CFGtop PF X) (k' : _ -> @CFGtop PI Y) :
    F2I_Addr (dl := dl) p p' ->
    (forall c, F2I_cfg (dl := dl) RR (k c) (k' c)) ->
    F2I_cfg (dl := dl) RR
      (CTree.bind (i8_str_index (Pa := PF) p z) k)
      (CTree.bind (i8_str_index (Pa := PI) p' z) k').
  Proof.
    intros HP HK.
    destruct (@F2I_i8_shape _ _ z HP)
      as [F | (Z & Z' & e & f & k1 & k1' & EQ & EQ' & HA & EX & ALL)].
    - eapply F2I_cfg_bind with (SS := fun _ _ => False); [exact F | intros ? ? []].
    - eapply F2I_cfg_bind with (SS := @Logic.eq _); [| intros c ? <-; apply HK].
      unfold F2I_cfg.
      eapply wsim_Seq_l; [apply equ_Seq_active; symmetry; exact EQ |].
      eapply wsim_Seq_r; [apply equ_Seq_active; symmetry; exact EQ' |].
      apply wsim_event; auto.
  Qed.

  #[local] Arguments Pos.eq_dec : simpl never.
  #[local] Arguments Integers.eq : simpl never.

  Lemma F2I_cfg_inr (t : @CFGtop PF _) (s : @CFGtop PI _) :
    F2I_cfg (dl := dl) (@F2I_dvalue dl) t s ->
    F2I_cfg (dl := dl) (@F2I_exc_dvalue dl) (inr <$> t) (inr <$> s).
  Proof.
    intros H. eapply F2I_cfg_bind with (SS := @F2I_dvalue dl); [exact H |].
    intros x y Hxy. apply F2I_cfg_ret. exact Hxy.
  Qed.

  Lemma F2I_io_stdout str :
    F2I_cfg (dl := dl) TT
      (io_stdout (Pa := PF) (E := @CFGEtop PF) (B := @DrawB PF) str)
      (io_stdout (Pa := PI) (E := @CFGEtop PI) (B := @DrawB PI) str).
  Proof.
    unfold io_stdout, CTree.trigger. apply F2I_event; cbn; auto.
    intros. exists tt. auto.
  Qed.

  Lemma F2I_putchar :
    F2I_fd (dl := dl) (putchar_denotation (Pa := PF)) (putchar_denotation (Pa := PI)).
  Proof.
    intros cc dt args args' Hargs. unfold putchar_denotation.
    destruct Hargs as [| [t1 u1] [t2 u2] l l' [_ Hu] Hargs]; [apply F2I_cfg_ub |].
    destruct Hargs; [| apply F2I_cfg_ub]. cbn in Hu.
    apply F2I_cfg_inr.
    red in Hu. destruct Hu as [b b' Hb | |]; try apply F2I_cfg_ub.
    destruct Hb; try apply F2I_cfg_ub.
    destruct (Pos.eq_dec 32 sz); [| apply F2I_cfg_ub].
    eapply F2I_cfg_bind with (SS := TT); [apply F2I_io_stdout |].
    intros _ _ _. apply F2I_cfg_ret. repeat constructor.
  Qed.

  Lemma F2I_puts :
    F2I_fd (dl := dl) (puts_denotation (Pa := PF)) (puts_denotation (Pa := PI)).
  Proof.
    intros cc dt args args' Hargs. unfold puts_denotation.
    destruct Hargs as [| [t1 u1] [t2 u2] l l' [_ Hu] Hargs]; [apply F2I_cfg_ub |].
    destruct Hargs; [| apply F2I_cfg_ub]. cbn in Hu.
    apply F2I_cfg_inr.
    red in Hu. destruct Hu as [b b' Hb | |]; try apply F2I_cfg_ub.
    destruct Hb as [q q' HQ | | | | | | |]; try apply F2I_cfg_ub.
    apply F2I_i8_bind; [exact HQ |]. intros c.
    eapply F2I_cfg_bind with (SS := @Logic.eq _).
    - (* the loop: an iteration ends it, or reads memory *)
      unfold F2I_cfg.
      eapply wsim_iter_event with (Ra := @Logic.eq _) (Rb := @Logic.eq _);
        [intros ? ? H; exact H | | reflexivity].
      intros [[c0 bytes] off] ? <-.
      match goal with |- context [if ?b then _ else _] => destruct b end.
      + apply ib_end. apply wsim_ret. cbn. reflexivity.
      + destruct (@F2I_i8_shape _ _ off HQ)
          as [F | (T & T' & e & f & k1 & k1' & EQ & EQ' & HA & EX & ALL)].
        * apply ib_end.
          eapply F2I_cfg_bind with (SS := fun _ _ => False); [exact F | intros ? ? []].
        * pose (g := fun n : @Integers.bit_int 8 =>
                       (Ret (inl (n, c0 :: bytes, (off + 1)%Z))
                        : @CFGtop PF ((@Integers.bit_int 8 * list (@Integers.bit_int 8) * Z)
                                      + list (@Integers.bit_int 8)))).
          pose (g' := fun n : @Integers.bit_int 8 =>
                        (Ret (inl (n, c0 :: bytes, (off + 1)%Z))
                         : @CFGtop PI ((@Integers.bit_int 8 * list (@Integers.bit_int 8) * Z)
                                       + list (@Integers.bit_int 8)))).
          eapply ib_event with (e := e) (f := f)
                               (k := fun x => CTree.bind (k1 x) g)
                               (k' := fun x => CTree.bind (k1' x) g');
            [ | | exact HA | intros [] | intros [] | exact EX | ].
          -- transitivity (CTree.bind (Vis e k1) g);
               [apply equ_clo_bind with (S := @Logic.eq _);
                [exact EQ | intros ? ? <-; reflexivity]
               | apply Equ.bind_vis].
          -- transitivity (CTree.bind (Vis f k1') g');
               [apply equ_clo_bind with (S := @Logic.eq _);
                [exact EQ' | intros ? ? <-; reflexivity]
               | apply Equ.bind_vis].
          -- intros x y Hxy.
             eapply F2I_cfg_bind with (SS := @Logic.eq _); [apply ALL; exact Hxy |].
             intros n ? <-. apply F2I_cfg_ret. cbn. reflexivity.
    - intros bytes ? <-.
      eapply F2I_cfg_bind with (SS := TT); [apply F2I_io_stdout |].
      intros _ _ _. apply F2I_cfg_ret. repeat constructor.
  Qed.

  Abbreviation LR :=
    (fun (x : function_id * @function_denotation PF) (y : function_id * @function_denotation PI) =>
       fst x = fst y /\ F2I_fd (dl := dl) (snd x) (snd y)).

  (* a source that fails is a cut *)
  Lemma F2I_unsupported_intrinsic s :
    F2I_fd (dl := dl) (unsupported_intrinsic (Pa := PF) s) (unsupported_intrinsic (Pa := PI) s).
  Proof.
    intros cc dt args args' _. unfold unsupported_intrinsic, F2I_cfg, raise, trigger_cast'.
    apply wsim_ub_vis. exact I.
  Qed.

  Lemma F2I_unsupported_intrinsics defined decls :
    Forall2 LR (unsupported_intrinsics (Pa := PF) defined decls)
      (unsupported_intrinsics (Pa := PI) defined decls).
  Proof.
    unfold unsupported_intrinsics. induction decls as [| d decls IH]; cbn; [constructor |].
    destruct (unknown_intrinsic (dc_name d)); cbn; [| exact IH].
    match goal with |- context [if ?b then _ else _] => destruct b end; cbn; [exact IH |].
    constructor; [| exact IH]. split; [reflexivity | apply F2I_unsupported_intrinsic].
  Qed.

  Lemma F2I_library_functions decls :
    Forall2 LR (library_functions (Pa := PF) decls) (library_functions (Pa := PI) decls).
  Proof.
    unfold library_functions, _LIBRARIES. cbn [filter].
    repeat match goal with |- context [if ?b then _ else _] => destruct b end;
      repeat first [ apply Forall2_nil
                   | apply Forall2_cons;
                     [split; [reflexivity | first [apply F2I_puts | apply F2I_putchar]] |] ].
  Qed.

  Lemma F2I_named_functions m :
    Forall2 LR (named_functions (Pa := PF) m) (named_functions (Pa := PI) m).
  Proof.
    apply Forall2_app; [apply F2I_library_functions | apply F2I_unsupported_intrinsics].
  Qed.

  (** ** The program *)

  Lemma F2I_denote_vellvm ret_typ entry args args' m :
    F2I_targs (dl := dl) args args' ->
    F2I_top (dl := dl) (@F2I_dvalue dl)
      (denote_vellvm (Pa := PF) ret_typ entry args m)
      (denote_vellvm (Pa := PI) ret_typ entry args' m).
  Proof.
    intros HA. unfold denote_vellvm.
    eapply F2I_top_bind; [apply F2I_build_global_environment |]. intros _ _ _.
    eapply F2I_top_bind;
      [apply F2I_top_map_monad; intros; apply F2I_address_one_function |].
    intros defs defs' Hdefs.
    eapply F2I_top_bind.
    { eapply F2I_t_map_monad2 with (RA := LR); [apply F2I_named_functions |].
      intros [fid d] [fid' d'] [E Hd]; cbn in E, Hd; subst.
      apply F2I_address_one_library_function. exact Hd. }
    intros libs libs' Hlibs.
    eapply F2I_top_bind; [apply F2I_t_gread |]. intros addr addr' Haddr.
    eapply F2I_top_bind.
    { apply F2I_denote_mcfg; [| exact Haddr | exact HA].
      apply F2I_table_of_list, Forall2_app; assumption. }
    intros [e | v] [e' | v'] Hrv; cbn in Hrv; try contradiction.
    - unfold raiseLLVM, trigger_cast'. apply F2I_top_vis; [exact Hrv | intros [] | intros []].
    - apply F2I_top_ret. exact Hrv.
  Qed.

  (* the observations of the two models are compatible (I2FInterp.v) *)
  Context {ORK : @ObsRelOK dl OR}.

  (** The model of a program in the finite memory refines its model in
      the infinite one: related final states, and related results. *)
  Theorem F2I_model_gen ret_typ entry arg_gen arg_gen' prog :
    F2I_top (dl := dl) (@F2I_targs dl) arg_gen arg_gen' ->
    F2I_bot (dl := dl) (@res_rel2 dl (@F2I_FusedS dl) _ _ (@F2I_dvalue dl))
      (model_gen (Pa := PF) (Ob := @obsF dl OR) ret_typ entry arg_gen prog)
      (model_gen (Pa := PI) (Ob := @obsI dl OR) ret_typ entry arg_gen' prog).
  Proof.
    intros HG. unfold model_gen.
    apply F2I_interp_mcfg.
    - apply F2I_intrinsics_handlers_all.
    - apply F2I_state_handlers_all. exact ORK.
    - unfold denote_gen. eapply F2I_top_bind; [exact HG |].
      intros args args' HA. apply F2I_denote_vellvm. exact HA.
    - apply F2I_initial_fused_state.
  Qed.

  (* from [main], with the arguments of the command line *)
  Corollary F2I_model_main args prog :
    F2I_bot (dl := dl) (@res_rel2 dl (@F2I_FusedS dl) _ _ (@F2I_dvalue dl))
      (model_gen (Pa := PF) (Ob := @obsF dl OR) (DTYPE_I 32%positive) (Name "main") (build_main_args args) prog)
      (model_gen (Pa := PI) (Ob := @obsI dl OR) (DTYPE_I 32%positive) (Name "main") (build_main_args args) prog).
  Proof. apply F2I_model_gen, F2I_build_main_args. Qed.

  (** The interpreter in the finite memory refines the model in the
      infinite one: it resolves the choices of the finite model
      ([interpreter_gen_refines]), which refines the infinite one. *)
  Corollary F2I_interpreter_gen ss ret_typ entry arg_gen arg_gen' prog :
    F2I_top (dl := dl) (@F2I_targs dl) arg_gen arg_gen' ->
    wsim (L_bot (dl := dl) (@res_rel2 dl (@F2I_FusedS dl) _ _ (@F2I_dvalue dl)))
      (@oom_bot PF _) (@ub_bot PI _) (@no_ang _) (@no_ang _)
      (Active (interpreter_gen (Pa := PF) (Ob := @obsF dl OR) ss ret_typ entry arg_gen prog))
      (Active (model_gen (Pa := PI) (Ob := @obsI dl OR) ret_typ entry arg_gen' prog)).
  Proof.
    intros HG. eapply ssim_wsim_trans.
    - apply interpreter_gen_refines.
    - apply F2I_model_gen, HG.
  Qed.

  Corollary F2I_interpreter_main ss args prog :
    wsim (L_bot (dl := dl) (@res_rel2 dl (@F2I_FusedS dl) _ _ (@F2I_dvalue dl)))
      (@oom_bot PF _) (@ub_bot PI _) (@no_ang _) (@no_ang _)
      (Active (interpreter_gen (Pa := PF) (Ob := @obsF dl OR) ss (DTYPE_I 32%positive) (Name "main")
                 (build_main_args args) prog))
      (Active (model_gen (Pa := PI) (Ob := @obsI dl OR) (DTYPE_I 32%positive) (Name "main")
                 (build_main_args args) prog)).
  Proof. apply F2I_interpreter_gen, F2I_build_main_args. Qed.

End I2F.
