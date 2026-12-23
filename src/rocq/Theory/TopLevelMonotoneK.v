(** The top level is monotone, at the simulation
    indexed by a world.

    The port of Theory/TopLevelMonotone.v: the initialization of a
    program and the table of its functions, at the signature of the
    denotation ([denote_vellvm_monoK]), with the library functions;
    then the model ([model_monoK]), under what HandlersMonotoneK.v
    asks of the world.

    An allocation answers the two sides with two related addresses, so
    what start-up builds from addresses is related and not the same:
    the globals, the strings of [argv].  The table of functions is
    one table for the two sides: the memory answers the key of a
    function ([function_entry], notes/series-x-design-log.md, entries 5 and 15). *)

From Stdlib Require Import Program.Equality List String ZArith.
From ExtLib Require Import Structures.Maps Structures.Monads.
From CTree Require Import
  CTree Eq Eq.WSim Interp.Fold Interp.Recursion Interp.WSimInterp Interp.WSimTranslate
  Interp.WSimRec.
From ITree Require Import Basics.Basics Basics.HeterogeneousRelations.
From Vellvm Require Import
  Utils Syntax Params EOU Interfaces.Memory Implementations.Memory
  Semantics.DynamicValues Semantics.LLVMEvents Semantics.Handlers
  Semantics.IntrinsicsDefinitions Semantics.Attributes Semantics.MemoryBytes Semantics.Operations
  Semantics.Denotation Semantics.InterpretationStack Semantics.Libraries Semantics.TopLevel
  Theory.Refinement.InterpRefinement
  Theory.EOURel Theory.ValueRefinement Theory.OperationMonotone Theory.FreezeFacts Theory.MemoryBytesFacts
  Theory.DenotationRelations Theory.DenotationRules Theory.ExpMonotone Theory.InstrMonotone.

From Vellvm Require Import Theory.WSimK.WSimK Theory.WSimK.WSimKRec Theory.WSimK.WSimKCatch Theory.WSimK.WSimKIter.
From Vellvm Require Import Theory.World Theory.DenotationRelationsK Theory.DenotationRulesK Theory.FreezeMonotoneK Theory.ExpMonotoneK Theory.InstrMonotoneK Theory.IntrinsicsMonotoneK Theory.HandlersMonotoneK.

Import ListNotations.

(* an array of answers, each at the type of the elements *)
Lemma ref_to_array {Pa : Params} (R : ptr -> ptr -> Prop) vf n t vs' vs :
  Forall2 (ref_to R t) vs' vs ->
  ref_to R (DTYPE_Array vf n t) (DVALUE_Array vf vs') (DVALUE_Array vf vs).
Proof.
  intros F.
  assert (FV : Forall2 (dvalue_refine R) vs' vs)
    by (eapply Forall2_impl; [| exact F]; intros ? ? H; exact (ref_to_vref H)).
  split; [now apply dvalue_refine_Array |].
  intros HT. inversion HT as [| | | v xs sz dt NV NP HF HL]; subst.
  constructor; auto.
  - unfold agg_is_poison in *.
    destruct (negb (dtyp_is_empty _)); cbn [andb] in *; [| reflexivity].
    destruct (forallb dvalue_is_poison vs') eqn:P'; [| reflexivity].
    now rewrite (elts_all_poison FV P') in NP.
  - clear - F HF. induction F as [| x' x l' l [_ Hx] _ IH]; constructor;
      inversion HF; subst; auto.
  - rewrite <- HL. exact (Forall2_length F).
Qed.

From Vellvm Require Import Theory.RefTotalK.
Section TopLevelK.
  Context {Pa : Params}.
  Variable K : world.
  Context {KL : world_laws K}.

  Abbreviation TT := (fun (_ : K) (_ _ : unit) => True).
  Abbreviation ptrT := (DTYPE_Base DTYPE_Pointer).
  Abbreviation mtop := (mono_topK K).
  Abbreviation ref_toK := (ref_toK K).
  Abbreviation fdm := (fd_monoK K).

  Ltac ttot :=
    let x := fresh "x" in
    intros x; first [ apply (gref_totalK (KL := KL)), (ref_totalK (K := K)) | apply (ref_total' (K := K))
                    | apply (unit_total (KL := KL)) ].

  (** ** Events, at the signature of the program *)

  Lemma t_gread id w :
    mtop (grefK K) w (gread (E := MCFGEtop) (B := DrawB) id)
                     (gread (E := MCFGEtop) (B := DrawB) id).
  Proof. unfold gread. tevent. ttot. Qed.

  Lemma t_gwrite id v' v w :
    gref (RP K w) (RG K w) v' v ->
    mtop TT w (gwrite (E := MCFGEtop) (B := DrawB) id v')
              (gwrite (E := MCFGEtop) (B := DrawB) id v).
  Proof. intros H. unfold gwrite. tevent. ttot. Qed.

  Lemma t_seal a' a w :
    gref (RP K w) (RG K w) a' a ->
    mtop TT w (seal (E := MCFGEtop) (B := DrawB) a') (seal (E := MCFGEtop) (B := DrawB) a).
  Proof. intros H. unfold seal. tevent. ttot. Qed.

  (* the two addresses are related, in the world the answer leads to *)
  Lemma t_alloca k dt n al w :
    mtop (grefK K) w (alloca (E := MCFGEtop) (B := DrawB) k dt n al)
                          (alloca (E := MCFGEtop) (B := DrawB) k dt n al).
  Proof. unfold alloca. tevent. ttot. Qed.

  Lemma t_store dt a' a v' v w :
    vref (RP K w) a' a -> vat (RP K w) dt v' v ->
    mtop TT w (store (E := MCFGEtop) (B := DrawB) dt a' v')
              (store (E := MCFGEtop) (B := DrawB) dt a v).
  Proof. intros H H'. unfold store. tevent. ttot. Qed.

  Lemma t_loop {A} (f g : A -> MCFGtop unit) l :
    (forall w a, mtop TT w (f a) (g a)) ->
    forall w, mtop TT w (loop_monad f l) (loop_monad g l).
  Proof.
    intros H. induction l as [| a l IH]; intros w; cbn.
    - tret. exact I.
    - tbind; [apply H |]. intros w1 ? ? _ _. apply IH.
  Qed.

  Lemma t_map_monad2 {A A' X Y} (RA : rel A A') (RR : K -> rel X Y)
    (f : A -> MCFGtop X) (g : A' -> MCFGtop Y) l l' :
    Forall2 RA l l' ->
    (forall w w' x y, ext K w w' -> RR w x y -> RR w' x y) ->
    (forall w a a', RA a a' -> mtop RR w (f a) (g a')) ->
    forall w, mtop (fun w => Forall2 (RR w)) w (map_monad f l) (map_monad g l').
  Proof.
    intros HL LT H. induction HL as [| a a' l l' Ha _ IH]; intros w; cbn.
    - tret. constructor.
    - tbind; [apply H; exact Ha |]. intros w1 x y EX1 HXY.
      tbind; [apply IH |]. intros w2 xs ys EX2 HXS.
      tret. constructor; [eapply LT; eauto | exact HXS].
  Qed.

  Lemma t_ub {X Y} (RR : K -> rel X Y) (t : MCFGtop X) s w :
    mtop RR w t (raiseUB (E := MCFGEtop) (B := DrawB) s).
  Proof. unfold raiseUB, trigger_cast'. apply wsimK_ub_vis. exact I. Qed.

  (** ** The global environment *)

  Lemma allocate_global_monoK g w : mtop TT w (allocate_global g) (allocate_global g).
  Proof.
    unfold allocate_global. destruct (g_alias g).
    - tret. exact I.
    - tbind; [apply t_alloca |]. tnext v' v H. apply t_gwrite. exact H.
  Qed.

  Lemma allocate_declaration_monoK d w :
    mtop TT w (allocate_declaration d) (allocate_declaration d).
  Proof.
    unfold allocate_declaration. destruct (is_intrinsic (dc_name d)).
    - tret. exact I.
    - tbind; [apply t_alloca |]. tnext v' v H. apply t_gwrite. exact H.
  Qed.

  Lemma allocate_block_address_monoK fb w :
    mtop TT w (allocate_block_address fb) (allocate_block_address fb).
  Proof.
    destruct fb as [f b]. unfold allocate_block_address.
    tbind; [apply t_alloca |]. tnext v' v H. apply t_gwrite. exact H.
  Qed.

  Lemma initialize_global_monoK g w : mtop TT w (initialize_global g) (initialize_global g).
  Proof.
    unfold initialize_global. destruct (g_alias g).
    - destruct (g_exp g) as [e |]; [| apply t_ub].
      destruct e; try apply t_ub.
      destruct id; try apply t_ub.
      tbind; [apply t_gread |]. tnext p' p H. apply t_gwrite. exact H.
    - tbind; [apply t_gread |]. tnext a' a HA.
      eapply mono_topK_bind with (KL := KL) (SS := fun w => vat (RP K w) (g_typ g)).
      + destruct (g_exp g).
        * tweaken; [| apply (denote_exp_monoK _ (Some (g_typ g)))].
          intros w1 x y _ H. exact H.
        * tlift (fun w => vat (RP K w) (g_typ g)). apply assert_typed_testK.
          split; [apply np_vref, poison_np | auto].
      + tnext uv' uv Huv.
        tbind; [apply t_store; [exact (ref_to_vref (proj1 HA)) | exact Huv] |].
        intros w2 ? ? EX2 _. later EX2. destruct (g_constant g).
        * apply t_seal. exact HA.
        * tret. exact I.
  Qed.

  Lemma build_global_environment_monoK m w :
    mtop TT w (build_global_environment m) (build_global_environment m).
  Proof.
    unfold build_global_environment, allocate_declarations, allocate_block_addresses,
      allocate_globals, initialize_globals.
    tbind; [apply t_loop; intros; apply allocate_declaration_monoK |]. intros ? ? ? _ _.
    tbind; [apply t_loop; intros; apply allocate_block_address_monoK |]. intros ? ? ? _ _.
    tbind; [apply t_loop; intros; apply allocate_global_monoK |]. intros ? ? ? _ _.
    apply t_loop; intros; apply initialize_global_monoK.
  Qed.

  (** ** The arguments of [main] *)

  Lemma i8_array_np s : dvalue_no_provenance (i8_array_of_string s) = true.
  Proof.
    unfold i8_array_of_string. cbn.
    induction (list_ascii_of_string s) as [| c l IH]; cbn; [reflexivity | exact IH].
  Qed.

  Lemma i8_array_typed s :
    dvalue_has_dtyp (i8_array_of_string s)
      (DTYPE_Array false (N.of_nat (String.length s) + 1) i8).
  Proof.
    unfold i8_array_of_string.
    assert (L : Datatypes.length (list_ascii_of_string s) = String.length s).
    { induction s; cbn; auto. }
    apply DVALUE_Array_typ.
    - cbn. auto.
    - unfold agg_is_poison. rewrite forallb_app. cbn. rewrite !andb_false_r. reflexivity.
    - apply Forall_app. split; [| constructor; [apply DVALUE_Base_typ; reflexivity | constructor]].
      clear L. induction (list_ascii_of_string s) as [| c l IH]; cbn [map].
      + constructor.
      + constructor; [apply DVALUE_Base_typ; reflexivity | exact IH].
    - rewrite length_app, length_map, L. cbn. lia.
  Qed.

  Lemma allocate_arg_monoK arg w :
    mtop (ref_toK ptrT) w (allocate_arg arg) (allocate_arg arg).
  Proof.
    unfold allocate_arg. tbind; [apply t_alloca |]. tnext v' v H. apply (grefK_ref_to (K := K)) in H.
    tbind; [apply t_store; [exact (ref_to_vref H) |]|].
    { split; [apply np_vref, i8_array_np | split; apply i8_array_typed]. }
    intros w2 ? ? EX2 _. later EX2. tret. exact H.
  Qed.

  Lemma allocate_args_monoK args w :
    mtop (ref_toK ptrT) w (allocate_args args) (allocate_args args).
  Proof.
    unfold allocate_args. tbind; [apply t_alloca |]. tnext v' v H. apply (grefK_ref_to (K := K)) in H.
    tbind.
    { eapply t_map_monad2 with (RA := Logic.eq) (RR := ref_toK ptrT).
      - clear. induction args; constructor; auto.
      - intros ? ? ? ? EXa HR. eapply Later_ref_to; eauto.
      - intros w1 a ? <-. apply allocate_arg_monoK. }
    tnext vs' vs HVS. cbn zeta.
    tbind.
    { tlift (fun w => vat (RP K w)
                       (DTYPE_Array false (N.of_nat (Datatypes.length args)) DTYPE_Pointer)).
      apply assert_typed_testK, ref_to_array. exact HVS. }
    tnext arr' arr HA.
    tbind; [apply t_store; [exact (ref_to_vref H) | exact HA] |].
    intros w3 ? ? EX3 _. later EX3. tret. exact H.
  Qed.

  (* [argv] is a pointer, so the arguments are at their types *)
  Lemma build_main_args_monoK args w :
    mtop (targsK K) w (build_main_args args) (build_main_args args).
  Proof.
    unfold build_main_args. tbind; [apply allocate_args_monoK |]. tnext v' v H.
    destruct v as [[] | |]; try apply mono_topK_fail.
    pose proof (ref_to_vref H) as HV. apply vref_ptr_inv in HV as (p' & -> & HP).
    tret. constructor; [| constructor; [| constructor]]; (split; [reflexivity |]).
    - split; [apply np_vref; reflexivity | split; repeat constructor].
    - split; [apply dvalue_refine_Base, base_refine_Pointer; exact HP | split; repeat constructor].
  Qed.

  (** ** The table of functions *)

  Abbreviation FR := (fun (_ : K) (x' x : Z * function_denotation) => x' = x /\ fdm (snd x)).
  Abbreviation LR :=
    (fun (x' x : function_id * function_denotation) => x' = x /\ fdm (snd x)).

  Lemma denote_function_fdm df : fdm (denote_function df).
  Proof. now apply denote_function_monoK. Qed.

  (* the memory answers the same key on the two sides *)
  Lemma t_callee a' a w :
    vref (RP K w) a' a ->
    mtop (fun _ => @Logic.eq Z) w (callee (E := MCFGEtop) (B := DrawB) a')
                                  (callee (E := MCFGEtop) (B := DrawB) a).
  Proof.
    intros H. unfold callee. tevent.
    intros k. exists k, w. split; [apply (ext_refl KL) | reflexivity].
  Qed.

  Lemma function_entry_monoK fid p' p d w :
    RP K w p' p -> fdm d -> mtop FR w (function_entry fid p' d) (function_entry fid p d).
  Proof.
    intros HP Hd. unfold function_entry.
    tbind; [apply t_callee; apply dvalue_refine_Base; constructor; exact HP |].
    intros w1 k ? _ <-. tret. split; [reflexivity | exact Hd].
  Qed.

  Lemma address_one_function_monoK df w :
    mtop FR w (address_one_function df) (address_one_function df).
  Proof.
    unfold address_one_function. tbind; [apply t_gread |]. tnext v' v H. apply (grefK_ref_to (K := K)) in H.
    destruct v as [[] | |]; try apply mono_topK_fail.
    pose proof (ref_to_vref H) as HV. apply vref_ptr_inv in HV as (p' & -> & HP).
    apply function_entry_monoK; [exact HP | apply denote_function_fdm].
  Qed.

  Lemma address_one_library_function_monoK fid d w :
    fdm d ->
    mtop FR w (address_one_library_function (fid, d)) (address_one_library_function (fid, d)).
  Proof.
    intros Hd. unfold address_one_library_function. tbind; [apply t_gread |]. tnext v' v H. apply (grefK_ref_to (K := K)) in H.
    destruct v as [[] | |]; try apply mono_topK_fail.
    pose proof (ref_to_vref H) as HV. apply vref_ptr_inv in HV as (p' & -> & HP).
    now apply function_entry_monoK.
  Qed.

  Lemma table_of_list_monoK (l : list (Z * function_denotation)) :
    Forall (fun x => fdm (snd x)) l -> table_monoK K (fn_table_of_list l).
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

  Abbreviation mcfg := (mono_cfgK K).
  Abbreviation eqK := (fun (_ : K) => @Logic.eq (@Integers.bit_int 8)).
  Abbreviation noK := (fun (_ : K) (_ _ : @Integers.bit_int 8) => False).

  (* a library function returns one value on both sides, which holds
     no pointer *)
  Lemma cfg_inr dt w (t s : CFGtop dvalue) :
    mcfg (fun _ x y => x = y /\ dvalue_no_provenance y = true) w t s ->
    mcfg (ret_toK K dt) w (inr <$> t) (inr <$> s).
  Proof.
    intros H. cbind; [exact H |].
    intros w1 x ? _ [<- NP]. cret. cbn. split; [now apply np_vref | auto].
  Qed.

  Lemma io_stdout_monoK str w :
    mcfg TT w (io_stdout (E := CFGEtop) (B := DrawB) str)
              (io_stdout (E := CFGEtop) (B := DrawB) str).
  Proof.
    unfold io_stdout, CTree.trigger. apply mono_cfgK_event; cbn; auto.
    intros _. exists tt, w. split; [apply (ext_refl KL) | exact I].
  Qed.

  #[local] Arguments Pos.eq_dec : simpl never.
  #[local] Arguments Integers.eq : simpl never.

  Lemma putchar_monoK : fdm putchar_denotation.
  Proof.
    intros w cc dt args' args Hargs. unfold putchar_denotation.
    destruct Hargs as [| [t1 u1] [t2 u2] l' l [_ Hu] Hargs]; [apply mono_cfgK_ub |].
    destruct Hargs; [| apply mono_cfgK_ub]. cbn in Hu.
    apply cfg_inr. destruct Hu as (R & _ & _).
    destruct u2 as [[] | |]; try apply mono_cfgK_ub.
    apply dvalue_refine_rigid in R; [subst u1 | reflexivity].
    destruct (Pos.eq_dec 32 sz); [| apply mono_cfgK_ub].
    cbind; [apply io_stdout_monoK |].
    intros w1 ? ? _ _. cret. split; reflexivity.
  Qed.

  (* a pure computation in front: it returns on both sides, or what
     follows does not matter *)
  Lemma lift_shape {X Y X' Y'} (RR : X -> Y -> Prop) (c : EOU X) (c' : EOU Y)
    (k : X -> CFGtop X') (k' : Y -> CFGtop Y') w t t' :
    t = CTree.bind (EOU_to_ctree c) k ->
    t' = CTree.bind (EOU_to_ctree c') k' ->
    eou_rel RR c c' ->
    mono_cfgK K (fun _ (_ : X') (_ : Y') => False) w t t' \/
    exists x y, RR x y /\ t ≅ k x /\ t' ≅ k' y.
  Proof.
    intros -> -> H. destruct H as [x y HR | s m | s m | m s].
    - right. exists x, y. cbn. split; [exact HR | split; apply Equ.bind_ret_l].
    - left. eapply (mono_cfgK_bind (K := K) (SS := fun _ _ _ => False));
        [| intros ? ? ? _ []].
      apply mono_cfgK_lift. constructor.
    - left. eapply (mono_cfgK_bind (K := K) (SS := fun _ _ _ => False));
        [| intros ? ? ? _ []].
      apply mono_cfgK_lift. constructor.
    - left. eapply (mono_cfgK_bind (K := K) (SS := fun _ _ _ => False));
        [| intros ? ? ? _ []].
      apply mono_cfgK_lift. constructor.
  Qed.

  Lemma ptr_byte_offset_monoK w p' p i :
    RP K w p' p -> eou_rel (RP K w) (ptr_byte_offset p' i) (ptr_byte_offset p i).
  Proof.
    intros H. unfold ptr_byte_offset. rewrite (RP_addr KL _ _ _ H).
    now apply (RP_int_to_ptr KL).
  Qed.

  (* reading a character: the address fails to compute, or it asks the
     memory; the two characters are the same, or the source's is no
     character and the source is undefined *)
  Lemma i8_shape w p' p z :
    RP K w p' p ->
    mcfg noK w (i8_str_index p' z) (i8_str_index p z) \/
    exists Z Z' (e : CFGEtop Z) (f : CFGEtop Z') k k',
      i8_str_index p' z ≅ Vis e k /\
      i8_str_index p z ≅ Vis f k' /\
      KRask (KL_cfg K eqK) w e f /\
      (forall x, exists y w', KRrcv (KL_cfg K eqK) w e f x y w') /\
      (forall x y w', KRrcv (KL_cfg K eqK) w e f x y w' -> mcfg eqK w' (k x) (k' y)).
  Proof.
    intros HP.
    destruct (@lift_shape _ _ _ _ Logic.eq (from_Z z) (from_Z z) _ _ w
                (i8_str_index p' z) (i8_str_index p z)
                eq_refl eq_refl (eou_rel_refl _))
      as [F | (i' & i & Hi & EQ1 & EQ1')]; [left; exact F |]. subst i'.
    match type of EQ1 with _ ≅ ?t1 => match type of EQ1' with _ ≅ ?t1' =>
      destruct (@lift_shape _ _ _ _ (RP K w)
                  (ptr_byte_offset p' i) (ptr_byte_offset p i) _ _ w t1 t1'
                  eq_refl eq_refl (ptr_byte_offset_monoK _ _ _ i HP))
        as [F | (a' & a & Ha & EQ2 & EQ2')]
    end end.
    - left. unfold mono_cfgK.
      eapply wsimK_Seq_l; [apply equ_Seq_active; symmetry; exact EQ1 |].
      eapply wsimK_Seq_r; [apply equ_Seq_active; symmetry; exact EQ1' |].
      exact F.
    - right. do 6 eexists. split; [| split; [| split; [| split]]].
      + etransitivity; [exact EQ1 |]. etransitivity; [exact EQ2 |].
        unfold load, CTree.trigger. apply Equ.bind_vis.
      + etransitivity; [exact EQ1' |]. etransitivity; [exact EQ2' |].
        unfold load, CTree.trigger. apply Equ.bind_vis.
      + cbn. split; [reflexivity |]. constructor. apply base_refine_Pointer. exact Ha.
      + intros x. cbn. apply (ref_total' (K := K)).
      + intros x y w' [EX Hxy]. cbn in Hxy. apply ref_to_vref in Hxy.
        eapply wsimK_Seq_l; [apply equ_Seq_active; symmetry; apply Equ.bind_ret_l |].
        eapply wsimK_Seq_r; [apply equ_Seq_active; symmetry; apply Equ.bind_ret_l |].
        destruct y as [[] | |]; try apply mono_cfgK_ub.
        apply dvalue_refine_rigid in Hxy; [subst x | reflexivity].
        repeat (destruct sz as [sz | sz |]; try apply mono_cfgK_ub).
        apply mono_cfgK_ret. reflexivity.
  Qed.

  Lemma i8_monoK w p' p z :
    RP K w p' p -> mcfg eqK w (i8_str_index p' z) (i8_str_index p z).
  Proof.
    intros HP.
    destruct (i8_shape _ _ _ z HP)
      as [F | (Z & Z' & e & f & k1 & k1' & EQ & EQ' & HA & EX & ALL)].
    - cweaken; [| exact F]. intros ? ? ? _ [].
    - unfold mono_cfgK.
      eapply wsimK_Seq_l; [apply equ_Seq_active; symmetry; exact EQ |].
      eapply wsimK_Seq_r; [apply equ_Seq_active; symmetry; exact EQ' |].
      apply wsimK_event; auto.
  Qed.

  Lemma puts_monoK : fdm puts_denotation.
  Proof.
    intros w cc dt args' args Hargs. unfold puts_denotation.
    destruct Hargs as [| [t1 u1] [t2 u2] l' l [_ Hu] Hargs]; [apply mono_cfgK_ub |].
    destruct Hargs; [| apply mono_cfgK_ub]. cbn in Hu.
    apply cfg_inr. destruct Hu as (R & _ & _).
    destruct u2 as [[q | | | | | | |] | |]; try apply mono_cfgK_ub.
    apply vref_ptr_inv in R as (q' & -> & HQ).
    cbind; [apply i8_monoK; exact HQ |]. intros w1 c ? EX1 <-.
    eapply (mono_cfgK_bind (K := K) (SS := fun _ => @Logic.eq (list (@Integers.bit_int 8)))).
    - (* the loop: an iteration ends it, or reads memory *)
      unfold mono_cfgK.
      eapply (@wsimK_iter_event _ _ _ _ _ _ _ _ _ Logic.eq)
        with (Ra := fun w2 a a' => a = a' /\ ext K w w2)
             (Rb := fun _ => @Logic.eq (list (@Integers.bit_int 8)));
        [intros ?; reflexivity | intros ? ? ? -> ->; reflexivity
        | intros ? ? ? H; exact H | | split; [reflexivity | exact EX1]].
      intros w2 [[c0 bytes] off] ? [<- EX2].
      match goal with |- context [if ?b then _ else _] => destruct b end.
      + apply ibk_end. apply wsimK_ret; [reflexivity |]. cbn. reflexivity.
      + destruct (i8_shape _ _ _ off (RP_mono KL _ _ _ _ EX2 HQ))
          as [F | (T & T' & e & f & k1 & k1' & EQ & EQ' & HA & EX & ALL)].
        * apply ibk_end.
          eapply (mono_cfgK_bind (K := K) (SS := noK)); [exact F | intros ? ? ? _ []].
        * pose (g := fun n : @Integers.bit_int 8 =>
                       (Ret (inl (n, c0 :: bytes, (off + 1)%Z))
                        : CFGtop ((@Integers.bit_int 8 * list (@Integers.bit_int 8) * Z)
                                  + list (@Integers.bit_int 8)))).
          eapply ibk_event with (e := e) (f := f)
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
          -- intros x y w3 Hxy.
             eapply (mono_cfgK_bind (K := K) (SS := eqK)); [apply ALL; exact Hxy |].
             intros w4 n ? EX4 <-. apply mono_cfgK_ret. cbn. split; [reflexivity |].
             destruct Hxy as [EX3 _].
             eapply (ext_trans KL); [exact EX2 |]. eapply (ext_trans KL); eassumption.
    - intros w2 bytes ? _ <-.
      cbind; [apply io_stdout_monoK |].
      intros w3 ? ? _ _. cret. split; reflexivity.
  Qed.

  (* a source that fails is a cut *)
  Lemma unsupported_intrinsic_monoK s : fdm (unsupported_intrinsic s).
  Proof. intros w cc dt args' args _. unfold unsupported_intrinsic. apply mono_cfgK_fail. Qed.

  Lemma unsupported_intrinsics_monoK defined decls :
    Forall (fun x => fdm (snd x)) (unsupported_intrinsics defined decls).
  Proof.
    unfold unsupported_intrinsics. induction decls as [| d decls IH]; cbn; [constructor |].
    destruct (unknown_intrinsic (dc_name d)); cbn; [| exact IH].
    match goal with |- context [if ?b then _ else _] => destruct b end; cbn; [exact IH |].
    constructor; [apply unsupported_intrinsic_monoK | exact IH].
  Qed.

  Lemma library_functions_monoK decls :
    Forall (fun x => fdm (snd x)) (library_functions decls).
  Proof.
    unfold library_functions, _LIBRARIES. cbn [filter].
    repeat match goal with |- context [if ?b then _ else _] => destruct b end;
      repeat first [ apply Forall_nil
                   | apply Forall_cons; [first [apply puts_monoK | apply putchar_monoK] |] ].
  Qed.

  Lemma lib_mono m : Forall (fun x => fdm (snd x)) (named_functions m).
  Proof.
    apply Forall_app. split; [apply library_functions_monoK | apply unsupported_intrinsics_monoK].
  Qed.

  (** ** The program *)

  Lemma Forall2_FR (l' l : list (Z * function_denotation)) :
    Forall2 (fun x' x => x' = x /\ fdm (snd x)) l' l ->
    l' = l /\ Forall (fun x => fdm (snd x)) l.
  Proof. induction 1 as [| ? ? ? ? [-> ?] _ [-> ?]]; auto. Qed.

  Theorem denote_vellvm_monoK ret_typ entry args' args m w :
    targs (RP K w) args' args ->
    mtop (ref_toK ret_typ) w
      (denote_vellvm ret_typ entry args' m) (denote_vellvm ret_typ entry args m).
  Proof.
    intros HA. unfold denote_vellvm.
    tbind; [apply build_global_environment_monoK |]. intros w1 ? ? EX1 _. later EX1.
    tbind.
    { eapply t_map_monad2 with (RA := Logic.eq) (RR := FR).
      - induction (m_definitions m); constructor; auto.
      - auto.
      - intros w2 a ? <-. apply address_one_function_monoK. }
    tnext defs' defs Hdefs. apply Forall2_FR in Hdefs as [-> Hdefs].
    tbind.
    { eapply t_map_monad2 with (RA := LR) (RR := FR).
      - pose proof (lib_mono m) as HN.
        induction HN; constructor; auto.
      - auto.
      - intros w3 [fid d] ? [<- Hd]. apply address_one_library_function_monoK. exact Hd. }
    tnext libs' libs Hlibs. apply Forall2_FR in Hlibs as [-> Hlibs].
    tbind; [apply t_gread |]. tnext addr' addr Haddr. apply (grefK_ref_to (K := K)) in Haddr.
    eapply mono_topK_bind with (KL := KL) (SS := ret_toK K ret_typ).
    { apply denote_mcfg_monoK; [exact KL | | exact (ref_to_vref Haddr) | exact HA].
      apply table_of_list_monoK, Forall_app. split; assumption. }
    intros w5 [e' | v'] [e | v] _ Hrv; cbn in Hrv; try contradiction.
    - unfold raiseLLVM, trigger_cast'.
      apply mono_topK_vis; [unfold askK; cbn; exact Hrv | intros [] | intros ? []].
    - tret. exact Hrv.
  Qed.

  (* a program, with the arguments its start-up builds *)
  Lemma denote_gen_monoK ret_typ entry arg_gen' arg_gen prog w :
    mtop (targsK K) w arg_gen' arg_gen ->
    mtop (ref_toK ret_typ) w
      (denote_gen ret_typ entry arg_gen' prog) (denote_gen ret_typ entry arg_gen prog).
  Proof.
    intros HG. unfold denote_gen. tbind; [exact HG |].
    intros w1 args' args _ HA. now apply denote_vellvm_monoK.
  Qed.

  Lemma denote_main_monoK args prog w :
    mtop (ref_toK (DTYPE_I 32%positive)) w
      (denote_gen (DTYPE_I 32%positive) (Name "main") (build_main_args args) prog)
      (denote_gen (DTYPE_I 32%positive) (Name "main") (build_main_args args) prog).
  Proof. apply denote_gen_monoK, build_main_args_monoK. Qed.

End TopLevelK.

(** ** The model

    Two runs of one program, from states related at a world and on
    arguments that refine there: the final states are related in a
    later world, and so are the results.  The relation on memories,
    the relation on external calls after interpretation, and the
    monotonicity of their handlers are those HandlersMonotoneK.v asks
    of the world. *)
Section ModelK.
  Context {Pa : Params} {Ob : ExtObs}.
  Variable K : world.
  Context {KL : world_laws K}.

  Variable ask_call : K -> forall [A B], ExternalCallE obs A -> ExternalCallE obs B -> Prop.
  Variable rcv_call :
    K -> forall [A B], ExternalCallE obs A -> ExternalCallE obs B -> A -> B -> K -> Prop.
  Variable SRK : K -> state -> state -> Prop.

  Abbreviation mbot := (mono_botK K ask_call rcv_call).
  Abbreviation fref := (fused_refK K SRK).

  Hypothesis memory_monoK : forall w A B (e : MemoryE A) (f : MemoryE B) m' m,
      ask_Memory (RP K w) (RG K w) e f -> SRK w m' m ->
      mbot (st_refK K SRK w (fun w' => ans_Memory (RP K w') (RG K w') e f)) w
        (handle_memory (E := MCFGEmodel) (B := ModelB) memM_angel e m')
        (handle_memory (E := MCFGEmodel) (B := ModelB) memM_angel f m).
  Hypothesis intrinsic_monoK : forall w A B (e : IntrinsicE A) (f : IntrinsicE B) m' m,
      ask_Intrinsic (RP K w) e f -> SRK w m' m ->
      mbot (st_refK K SRK w (fun w' => ans_Intrinsic (RP K w') e f)) w
        (handle_intrinsic (E := MCFGEmodel) (B := ModelB) memM_angel e m')
        (handle_intrinsic (E := MCFGEmodel) (B := ModelB) memM_angel f m).
  Hypothesis fused_ext_monoK :
    forall w A B (e : ExternalCallE unit A) (f : ExternalCallE unit B) σ' σ,
      ask_ExternalCall (RP K w) Ro_top e f -> fref w σ' σ ->
      mbot
        (hres K SRK w (fun w' => ans_ExternalCall (RP K w') e f)) w
        (fused_ext (fun σ => σ) (fun σ _ => σ) e σ') (fused_ext (fun σ => σ) (fun σ _ => σ) f σ).

  Theorem model_monoK ret_typ entry arg_gen' arg_gen prog w σ' σ :
    mono_topK K (targsK K) w arg_gen' arg_gen -> fref w σ' σ ->
    mbot (res_refK K SRK (ref_toK K ret_typ)) w
      (interp_mcfg (denote_gen ret_typ entry arg_gen' prog) σ')
      (interp_mcfg (denote_gen ret_typ entry arg_gen prog) σ).
  Proof.
    intros HG HS.
    eapply mono_interp_mcfgK; try eassumption.
    unfold denote_gen. tbind; [exact HG |].
    intros w1 args' args _ HA. now apply denote_vellvm_monoK.
  Qed.
End ModelK.
