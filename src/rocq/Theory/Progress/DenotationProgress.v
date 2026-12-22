(** * The denotation has no reachable [Stuck]

    Under the answers of the executable scheduler to [freeze]'s choices
    ([ch_draw]), the tree that denotes a program never reaches [Stuck].
    With [ExecProgress.interpreter_gen_nostuck], this gives progress of the
    executable semantics for every program.

    The proof follows the denotation: each definition is a combination of
    [bind], events, errors, pure computations and [draw_value], so a tactic
    does most of it.  The exceptions are the loops ([iter], [mrec]) and
    [run_exc]. *)

From Stdlib Require Import
  ZArith
  List
  String.

From ExtLib Require Import
  Structures.Functor
  Structures.Monad.

From CTree Require Import
  CTree
  Eq
  Interp.Fold
  Interp.FoldCTree
  Interp.Recursion.

From Vellvm Require Import
  Utils
  Syntax
  Params
  Semantics.EOU
  Semantics.DynamicValues
  Semantics.LLVMEvents
  Semantics.Operations
  Semantics.Attributes
  Semantics.IntrinsicsDefinitions
  Semantics.Denotation
  Semantics.Libraries
  Semantics.TopLevel
  Semantics.Interfaces.Memory
  Theory.Progress.ExecProgress.

From CTree Require Import
  Interp.NoStuck.

Import ListNotations.
Import MonadNotation.
Import EquNotations.

#[local] Abbreviation ns t := (nostuck ch_draw (fun _ => True) t).

(** ** Leaves and lists, over any events *)
Section Generic.
  Context {Pa : Params} {E : Type -> Type}.

  Lemma ns_trigger_cast {X} (e : E void) :
    ns (trigger_cast' e : ctree E DrawB X).
  Proof. apply nostuck_vis. intros []. Qed.

  Lemma ns_lift `{FailureE -< E} `{OOME -< E} `{UBE -< E} {X} (x : EOU X) :
    ns (EOU_to_ctree x : ctree E DrawB X).
  Proof.
    destruct x; cbn; try apply ns_trigger_cast. now apply nostuck_ret.
  Qed.

  Lemma ns_map_monad_post {A B} (P : B -> Prop) (f : A -> ctree E DrawB B) l :
    (forall a, In a l -> nostuck ch_draw P (f a)) ->
    nostuck ch_draw (Forall P) (map_monad f l).
  Proof.
    induction l as [| a l IH]; intros Hf; cbn.
    - apply nostuck_ret. constructor.
    - eapply nostuck_bind; [apply Hf; now left |].
      intros b Pb. eapply nostuck_bind; [apply IH; intros; apply Hf; now right |].
      intros bs Pbs. apply nostuck_ret. now constructor.
  Qed.

  Lemma ns_map_monad {A B} (f : A -> ctree E DrawB B) l :
    (forall a, In a l -> ns (f a)) -> ns (map_monad f l).
  Proof.
    intros Hf. eapply nostuck_True. apply (@ns_map_monad_post _ _ (fun _ => True)).
    exact Hf.
  Qed.

  Lemma ns_loop_monad {A B} (f : A -> ctree E DrawB B) l :
    (forall a, In a l -> ns (f a)) -> ns (loop_monad f l).
  Proof.
    induction l as [| a l IH]; intros Hf; cbn.
    - now apply nostuck_ret.
    - eapply nostuck_bind_weak; [apply Hf; now left |].
      intros _. apply IH. intros; apply Hf; now right.
  Qed.

End Generic.

Create HintDb nostuck.
#[export] Hint Resolve ns_trigger_cast ns_lift : nostuck.

Ltac ns_unfold :=
  progress unfold lread, lwrite, lwrite_opaque, gread, gwrite, load, store, alloca, conv,
    in_bounds, seal, callee, mem_push, mem_pop, stack_push, stack_pop,
    stack_raise,
    stack_get_exc, call, external_call, io_stdout, io_stderr, intrinsic,
    raise, raiseUB, raiseOOM, raiseLLVM.

Ltac ns1 :=
  match goal with
  | |- forall _, _ => intro
  | H : context [snd (_, _)] |- _ => cbn [snd] in H
  | H : forall p, In p ?l -> _, HIn : In ?x ?l |- nostuck _ _ _ =>
      exact (H x HIn _)
  | |- nostuck _ _ (map_monad _ _) => apply ns_map_monad
  | |- nostuck _ _ (loop_monad _ _) => apply ns_loop_monad
  | |- nostuck _ _ (Ret _) => apply nostuck_ret; exact I
  | |- nostuck _ _ (ret _) => apply nostuck_ret; exact I
  | |- nostuck _ _ (trigger_cast' _) => apply ns_trigger_cast
  | |- nostuck _ _ (EOU_to_ctree _) => apply ns_lift
  | |- nostuck _ _ (CTree.trigger _) => apply nostuck_trigger
  | |- nostuck _ _ (CTree.bind _ _) => eapply nostuck_bind_weak
  | |- nostuck _ _ (bind _ _) => eapply nostuck_bind_weak
  | |- nostuck _ _ (fmap _ _) => eapply nostuck_bind_weak
  | |- nostuck _ _ (CTree.map _ _) => eapply nostuck_bind_weak
  | |- nostuck _ _ (match ?x with _ => _ end) => destruct x
  | |- nostuck _ _ (match ?x with _ => _ end _) => destruct x
  | |- nostuck _ _ (if ?x then _ else _) => destruct x
  | |- nostuck _ _ (let (_, _) := ?x in _) => destruct x
  | |- nostuck _ _ _ => solve [eauto with nostuck]
  | |- nostuck _ _ _ => ns_unfold
  end.

Ltac ns_auto := repeat ns1.

Section Operations.
  Context {Pa : Params} {E : Type -> Type}
    `{FailureE -< E} `{UBE -< E} `{OOME -< E}.

  Lemma ns_draw_value dt : ns (draw_value dt : ctree E DrawB dvalue).
  Proof. apply draw_value_nostuck. Qed.
  Hint Resolve ns_draw_value : nostuck.

  Lemma ns_freeze_base dt dv : ns (freeze_base dt dv : ctree E DrawB dvalue).
  Proof. unfold freeze_base. ns_auto. Qed.
  Hint Resolve ns_freeze_base : nostuck.

  Lemma ns_freeze dt dv : ns (freeze dt dv : ctree E DrawB dvalue).
  Proof.
    unfold freeze. revert dt.
    induction dv as [b | p fields IH | v elts IH] using dvalue_ind; intros dt.
    - apply ns_freeze_base.
    - simpl. destruct dt; try (apply ns_trigger_cast).
      eapply nostuck_bind_weak; [| ns_auto].
      match goal with
      | |- nostuck _ _ (?loop fields ?dts []) =>
          enough (HL : forall dts acc, ns (loop fields dts acc)) by apply HL
      end.
      induction IH as [| x xs Hx Hxs IHxs]; intros [| t ts] acc; simpl;
        try (apply ns_trigger_cast); try (now apply nostuck_ret).
      eapply nostuck_bind_weak; [apply Hx | intros; apply IHxs].
    - simpl. destruct dt; try (apply ns_trigger_cast).
      eapply nostuck_bind_weak; [| ns_auto].
      match goal with
      | |- nostuck _ _ (?loop elts []) =>
          enough (HL : forall acc, ns (loop elts acc)) by apply HL
      end.
      induction IH as [| x xs Hx Hxs IHxs]; intros acc; simpl;
        try (now apply nostuck_ret).
      eapply nostuck_bind_weak; [apply Hx | intros; apply IHxs].
  Qed.

End Operations.

#[export] Hint Resolve ns_draw_value ns_freeze_base ns_freeze : nostuck.

(** ** Attributes and operand bundles *)
Section MemoryChecks.
  Context {Pa : Params} {E : Type -> Type}
    `{FailureE -< E} `{UBE -< E} `{OOME -< E} `{MemoryE -< E}.

  Lemma ns_assert_dereferenceable or_null n v msg :
    ns (assert_dereferenceable or_null n v msg : ctree E DrawB unit).
  Proof. unfold assert_dereferenceable. ns_auto. Qed.
  Hint Resolve ns_assert_dereferenceable : nostuck.

  Lemma ns_assert_attrs_dereferenceable attrs v msg :
    ns (assert_attrs_dereferenceable attrs v msg : ctree E DrawB unit).
  Proof. unfold assert_attrs_dereferenceable. ns_auto. Qed.
  Hint Resolve ns_assert_attrs_dereferenceable : nostuck.

  Lemma ns_assert_load_dereferenceable md v msg :
    ns (assert_load_dereferenceable md v msg : ctree E DrawB unit).
  Proof. unfold assert_load_dereferenceable. ns_auto. Qed.

  Lemma ns_apply_attrs attrs msg dt v :
    ns (apply_attrs attrs msg dt v : ctree E DrawB dvalue).
  Proof. unfold apply_attrs. ns_auto. Qed.
  Hint Resolve ns_apply_attrs : nostuck.

  Lemma ns_apply_args_attrs attrss msg args :
    ns (apply_args_attrs attrss msg args : ctree E DrawB _).
  Proof.
    revert attrss. induction args as [| [t v] vs IH]; intros attrss; simpl.
    - now apply nostuck_ret.
    - destruct attrss; ns_auto.
  Qed.

  Lemma ns_check_call_return fattrs ret_attrs ranges loc ret_t args res :
    ns (check_call_return fattrs ret_attrs ranges loc ret_t args res
        : ctree E DrawB _).
  Proof. unfold check_call_return. ns_auto. Qed.

  Lemma ns_bundle_check f tag (check : assume_bundle_check) loc vs :
    bundle_check f tag = Some check ->
    ns (check loc vs : ctree E DrawB unit).
  Proof.
    unfold bundle_check. destruct (is_llvm_assume f); [| discriminate].
    unfold assume_bundle_checks. cbn [find option_map snd].
    repeat (destruct (String.eqb _ tag);
            [cbn [find option_map snd]; intros [= <-];
             unfold assume_nonnull, assume_noundef, assume_align,
               assume_dereferenceable, assume_violated, assume_malformed;
             ns_auto |]).
    discriminate.
  Qed.

End MemoryChecks.

#[export] Hint Resolve ns_assert_dereferenceable ns_assert_attrs_dereferenceable
  ns_assert_load_dereferenceable ns_apply_attrs ns_apply_args_attrs
  ns_check_call_return : nostuck.

(** ** The denotation *)
Section Denotation.
  Context {Pa : Params}.

  Lemma ns_convert ct t dv t' : ns (convert ct t dv t').
  Proof. unfold convert. ns_auto. Qed.
  Hint Resolve ns_convert : nostuck.

  Lemma ns_lookup_id top i : ns (lookup_id top i).
  Proof. unfold lookup_id. ns_auto. Qed.
  Hint Resolve ns_lookup_id : nostuck.

  Lemma ns_denote_exp : forall e top, ns (denote_exp top e).
  Proof.
    induction e using exp_ind; intros top; simpl; ns_auto.
  Qed.
  Hint Resolve ns_denote_exp : nostuck.

  Lemma ns_withCall {X} (t : MCFGtop X) : ns t -> ns (withCall t).
  Proof. apply nostuck_translate. Qed.

  Lemma ns_denote_exp' top e : ns (denote_exp' top e).
  Proof. apply ns_withCall, ns_denote_exp. Qed.
  Hint Resolve ns_denote_exp' : nostuck.

  Lemma ns_denote_cmpxchg id cpx : ns (denote_cmpxchg id cpx).
  Proof. unfold denote_cmpxchg. ns_auto. Qed.

  Lemma ns_denote_atomic_rmw_operation op dt pv val :
    ns (denote_atomic_rmw_operation op dt pv val).
  Proof. unfold denote_atomic_rmw_operation. ns_auto. Qed.
  Hint Resolve ns_denote_atomic_rmw_operation : nostuck.

  Lemma ns_denote_atomicrmw id armw : ns (denote_atomicrmw id armw).
  Proof. unfold denote_atomicrmw. ns_auto. Qed.

  Lemma ns_denote_call_args args msg : ns (denote_call_args args msg).
  Proof. unfold denote_call_args. ns_auto. Qed.

  Lemma ns_denote_operand_bundles loc f obs :
    ns (denote_operand_bundles loc f obs).
  Proof.
    unfold denote_operand_bundles.
    eapply nostuck_bind_weak; [| ns_auto].
    apply ns_map_monad. intros ob _.
    eapply nostuck_bind_weak; [ns_auto |].
    intros vs. destruct (bundle_check f (ob_tag ob)) eqn:BC; ns_auto.
    eapply ns_bundle_check; eassumption.
  Qed.

  Hint Resolve ns_denote_cmpxchg ns_denote_atomicrmw ns_denote_call_args
    ns_denote_operand_bundles : nostuck.

  Lemma ns_denote_instr i varargs : ns (denote_instr i varargs).
  Proof. unfold denote_instr. ns_auto. Qed.

  Lemma ns_denote_terminator t : ns (denote_terminator t).
  Proof. unfold denote_terminator. ns_auto. Qed.

  Hint Resolve ns_denote_instr ns_denote_terminator : nostuck.

  Lemma ns_denote_code c varargs : ns (denote_code c varargs).
  Proof. unfold denote_code. ns_auto. Qed.

  Lemma ns_denote_phi bid p : ns (denote_phi bid p).
  Proof. unfold denote_phi. ns_auto. Qed.
  Hint Resolve ns_denote_code ns_denote_phi : nostuck.

  Lemma ns_denote_phis bid phis : ns (denote_phis bid phis).
  Proof. unfold denote_phis. ns_auto. Qed.
  Hint Resolve ns_denote_phis : nostuck.

  Lemma ns_denote_block b bid varargs : ns (denote_block b bid varargs).
  Proof. unfold denote_block. ns_auto. Qed.
  Hint Resolve ns_denote_block : nostuck.

  Lemma ns_denote_ocfg_map bmap varargs bids :
    ns (denote_ocfg_map bmap varargs bids).
  Proof.
    unfold denote_ocfg_map.
    apply (nostuck_iterS ch_draw (fun _ => True) (fun _ => True)); [| exact I].
    intros [bf bs] _. eapply nostuck_weaken with (P := fun _ => True).
    - ns_auto.
    - intros [|]; cbn; auto.
  Qed.
  Hint Resolve ns_denote_ocfg_map : nostuck.

  Lemma ns_denote_cfg_map bmap f varargs : ns (denote_cfg_map bmap f varargs).
  Proof. unfold denote_cfg_map. ns_auto. Qed.
  Hint Resolve ns_denote_cfg_map : nostuck.

  (* [run_exc] goes through the tree it is given, node by node *)
  Lemma ns_run_exc {A} (t : CFGtop A) : ns t -> ns (run_exc t).
  Proof.
    unfold run_exc.
    apply (nostuck_iter ch_draw (fun u => ns u) (fun _ => True)).
    intros u Hu. apply nostuck_unfold in Hu. unfold nsb in Hu.
    destruct (observe u).
    - now apply nostuck_ret.
    - contradiction.
    - apply nostuck_step. now apply nostuck_ret.
    - now apply nostuck_ret.
    - destruct (exc_of_event e).
      + now apply nostuck_ret.
      + apply nostuck_vis. intros y. apply nostuck_ret. apply Hu.
    - destruct (ch_draw c) eqn:CH; [| contradiction].
      eapply nostuck_br; [exact CH |]. now apply nostuck_ret.
  Qed.

  Lemma ns_pop_call_frame : ns (pop_call_frame : CFGtop unit).
  Proof. unfold pop_call_frame. ns_auto. Qed.

  Lemma ns_push_call_frame df args : ns (push_call_frame df args).
  Proof. unfold push_call_frame. ns_auto. Qed.
  Hint Resolve ns_pop_call_frame ns_push_call_frame : nostuck.

  (** A function denotation that is never stuck, whatever it is called
      with. *)
  Definition good_den (f : function_denotation) : Prop :=
    forall cc dt args, ns (f cc dt args).

  Lemma good_denote_function df : good_den (denote_function df).
  Proof.
    unfold good_den, denote_function. intros cc dt args.
    destruct (dc_param_attrs (df_prototype df)) as [ret_attrs args_attrs].
    ns_auto. apply ns_run_exc. ns_auto.
  Qed.

  (* the library functions *)
  Lemma ns_i8_str_index p z : ns (i8_str_index p z).
  Proof. unfold i8_str_index. ns_auto. Qed.
  Hint Resolve ns_i8_str_index : nostuck.

  Lemma good_putchar : good_den putchar_denotation.
  Proof. unfold good_den, putchar_denotation. ns_auto. Qed.

  Lemma good_puts : good_den puts_denotation.
  Proof.
    unfold good_den, puts_denotation. ns_auto.
    apply (nostuck_iter ch_draw (fun _ => True) (fun _ => True)); [| exact I].
    intros [[c bytes] off] _. eapply nostuck_weaken with (P := fun _ => True).
    - ns_auto.
    - intros [|]; cbn; auto.
  Qed.

  Lemma good_unsupported_intrinsic s : good_den (unsupported_intrinsic s).
  Proof. unfold good_den, unsupported_intrinsic. ns_auto. Qed.

  Lemma good_library_functions decls :
    Forall (fun p => good_den (snd p)) (library_functions decls).
  Proof.
    unfold library_functions. apply Forall_forall. intros p HIn.
    apply filter_In in HIn as [HIn _]. unfold _LIBRARIES in HIn.
    cbn in HIn. destruct HIn as [<- | [<- | []]]; cbn.
    - apply good_puts.
    - apply good_putchar.
  Qed.

  Lemma good_unsupported_intrinsics defined decls :
    Forall (fun p => good_den (snd p)) (unsupported_intrinsics defined decls).
  Proof.
    unfold unsupported_intrinsics. apply Forall_flat_map, Forall_forall.
    intros d _. destruct (unknown_intrinsic (dc_name d)); [| constructor].
    match goal with |- context [if ?b then _ else _] => destruct b end;
      constructor; cbn; auto.
    apply good_unsupported_intrinsic.
  Qed.

  (** *** The table of functions *)
  Definition good_table (m : fn_table function_denotation) : Prop :=
    forall z f, fn_table_find z m = Some f -> good_den f.

  Lemma fn_table_find_add_pos {A} (p q : positive) (a b : A) m :
    fn_table_find_pos q (fn_table_add_pos p a m) = Some b ->
    b = a \/ fn_table_find_pos q m = Some b.
  Proof.
    revert q m. induction p as [p IH | p IH |]; intros q m HF;
      destruct m as [| l o r]; destruct q as [q | q |]; cbn in HF |- *;
      try discriminate; auto.
    all: try (apply IH in HF as [-> | HF];
              [now left | cbn in HF; try discriminate; now right]).
    all: try (injection HF as <-; now left).
    all: try (apply IH in HF as [-> | HF]; [now left |]).
    all: destruct q; discriminate.
  Qed.

  Lemma good_table_of_list l :
    Forall (fun p => good_den (snd p)) l -> good_table (fn_table_of_list l).
  Proof.
    unfold good_table, fn_table_find.
    induction 1 as [| [z a] l Ha Hl IH]; intros z' f; cbn.
    - destruct z' as [| [] |]; discriminate.
    - destruct z' as [| p' |]; try discriminate.
      destruct z as [| p |]; try (apply (IH (Zpos p'))).
      intros HF. apply fn_table_find_add_pos in HF as [-> | HF];
        [exact Ha | exact (IH (Zpos p') f HF)].
  Qed.

  Lemma ns_denote_mcfg fundefs dt fv args :
    good_table fundefs -> ns (denote_mcfg fundefs dt fv args).
  Proof.
    intros GT. unfold denote_mcfg. apply nostuck_mrecS.
    intros Y [dt' cc fv' args'].
    eapply nostuck_bind_weak; [apply ns_lift |]. intros _.
    eapply nostuck_bind_weak; [ns_auto |]. intros k.
    destruct (fn_table_find k fundefs) as [fd |] eqn:LK; [| ns_auto].
    eapply GT; eassumption.
  Qed.

End Denotation.

#[export] Hint Resolve ns_denote_exp ns_denote_mcfg : nostuck.

(** ** The whole program *)
Section TopLevel.
  Context {Pa : Params}.

  Lemma ns_allocate_global g : ns (allocate_global g).
  Proof. unfold allocate_global. ns_auto. Qed.

  Lemma ns_allocate_declaration d : ns (allocate_declaration d).
  Proof. unfold allocate_declaration. ns_auto. Qed.

  Lemma ns_initialize_global g : ns (initialize_global g).
  Proof. unfold initialize_global. ns_auto. Qed.

  Lemma ns_allocate_block_address fb : ns (allocate_block_address fb).
  Proof. unfold allocate_block_address. ns_auto. Qed.

  Hint Resolve ns_allocate_global ns_allocate_declaration
    ns_initialize_global ns_allocate_block_address : nostuck.

  Lemma ns_build_global_environment m : ns (build_global_environment m).
  Proof.
    unfold build_global_environment, allocate_declarations,
      allocate_block_addresses, allocate_globals, initialize_globals.
    ns_auto.
  Qed.
  Hint Resolve ns_build_global_environment : nostuck.

  Lemma ns_allocate_arg s : ns (allocate_arg s).
  Proof. unfold allocate_arg. ns_auto. Qed.
  Hint Resolve ns_allocate_arg : nostuck.

  (* the arguments the driver gives to [main] *)
  Lemma ns_build_main_args args : ns (build_main_args args).
  Proof. unfold build_main_args, allocate_args. ns_auto. Qed.

  Lemma good_function_entry fid p den :
    good_den den ->
    nostuck ch_draw (fun p => good_den (snd p)) (function_entry fid p den).
  Proof.
    intros G. unfold function_entry, callee.
    eapply nostuck_bind_weak; [apply nostuck_trigger |]. intros k. apply nostuck_ret. exact G.
  Qed.

  Lemma good_address_one_function df :
    nostuck ch_draw (fun p => good_den (snd p)) (address_one_function df).
  Proof.
    unfold address_one_function.
    eapply nostuck_bind_weak; [ns_auto |].
    intros fv. destruct fv as [[] | |]; try (apply nostuck_vis; intros []).
    apply good_function_entry, good_denote_function.
  Qed.

  Lemma good_named_functions mcfg :
    Forall (fun p => good_den (snd p)) (named_functions mcfg).
  Proof.
    apply Forall_app; split;
      [apply good_library_functions | apply good_unsupported_intrinsics].
  Qed.

  Lemma good_address_one_library_function p :
    good_den (snd p) ->
    nostuck ch_draw (fun p => good_den (snd p)) (address_one_library_function p).
  Proof.
    intros HIn. unfold address_one_library_function. destruct p as [fid den].
    eapply nostuck_bind_weak; [ns_auto |].
    intros fv. destruct fv as [[] | |]; try (apply nostuck_vis; intros []).
    apply good_function_entry. exact HIn.
  Qed.

  Lemma ns_denote_vellvm ret_typ entry args mcfg :
    ns (denote_vellvm ret_typ entry args mcfg).
  Proof.
    unfold denote_vellvm.
    eapply nostuck_bind_weak; [ns_auto |]. intros _.
    eapply nostuck_bind;
      [apply ns_map_monad_post; intros; apply good_address_one_function |].
    intros defns Hdefns.
    eapply nostuck_bind;
      [apply ns_map_monad_post; intros p HIn;
       apply good_address_one_library_function;
       exact (proj1 (Forall_forall _ _) (good_named_functions mcfg) p HIn) |].
    intros libs Hlibs.
    eapply nostuck_bind_weak; [ns_auto |]. intros addr.
    eapply nostuck_bind_weak; [| ns_auto].
    apply ns_denote_mcfg, good_table_of_list, Forall_app. now split.
  Qed.

  (** The denotation of a program is never stuck, provided the tree that
      builds the arguments of the entry point is not. *)
  Theorem denote_gen_nostuck ret_typ entry arg_gen prog :
    ns arg_gen -> ns (denote_gen ret_typ entry arg_gen prog).
  Proof.
    intros Hargs. unfold denote_gen.
    eapply nostuck_bind_weak; [exact Hargs |]. intros args.
    apply ns_denote_vellvm.
  Qed.

  (** ** Progress of the executable semantics

      For every program and every setting of the scheduler, the tree
      the driver runs has no reachable [Stuck]. *)
  Context {Ob : InterpretationStack.ExtObs}.

  Theorem interpreter_gen_progress ss ret_typ entry arg_gen prog :
    ns arg_gen ->
    nostuck ch_none (fun _ => True)
      (interpreter_gen ss ret_typ entry arg_gen prog).
  Proof.
    intros Hargs. apply interpreter_gen_nostuck.
    now apply denote_gen_nostuck.
  Qed.

  (* the tree the driver runs, with the arguments of [main] it builds *)
  Corollary interpreter_param_progress ss args prog :
    nostuck ch_none (fun _ => True) (interpreter_param ss args prog).
  Proof.
    unfold interpreter_param.
    apply interpreter_gen_progress. apply ns_build_main_args.
  Qed.

End TopLevel.

(** In either model, with the layout of the program. *)
Corollary interpreter_progress finite dl ss args prog :
  nostuck ch_none (fun _ => True) (interpreter finite dl ss args prog).
Proof. unfold interpreter. apply interpreter_param_progress. Qed.
