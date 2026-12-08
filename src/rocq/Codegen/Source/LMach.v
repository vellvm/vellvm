(** * LMach: VeLLVM's semantics of the supported subset on explicit state.

    Each construct calls the pure function that [denote_exp] / [denote_instr] /
    [denote_terminator] / [denote_phis] / [denote_function]
    (Semantics/Denotation.v) calls, and the handler that [interp_vellvm_h]
    (Semantics/InterpretationStack.v) applies to each event: locals by
    [handle_local], globals by [handle_global], memory by
    [handle_memory memM_interp].  VeLLVM's [OOME]/[UBE]/[FailureE] are read as
    [CgOOM]/[CgUB]/[CgFail] through the subevent instances below.
    Constructs outside [Source/Supported.v] raise a failure.
    Call answers carry memory as [sstate]: VeLLVM's universes forbid [IntMap]s in event answers. *)

From Stdlib Require Import ZArith List String.
From ITree Require Import ITree Events.State Interp.Recursion.
From ExtLib Require Import Structures.Maps.
From Vellvm Require Import
  Utils Syntax Params EOU VellvmIntegers Operations
  Semantics.LLVMEvents Semantics.DynamicValues Semantics.Attributes
  Semantics.Denotation Semantics.InterpretationStack Semantics.TopLevel
  Semantics.IntrinsicsDefinitions Semantics.Libraries
  Interfaces.Memory Implementations.Memory Handlers.
From Vellvm.Codegen Require Import Sem.Events.
Import ListNotations ITreeNotations.
Local Open Scope itree_scope.
Local Open Scope string_scope.

(** VeLLVM's abort events as Codegen events (their payload is [tt]: VeLLVM erases messages). *)
#[export] Instance FailureE_CgE : FailureE -< CgE :=
  fun T e => match e in FailureE T return CgE T with Throw _ => CgFail "vellvm" end.
#[export] Instance UBE_CgE : UBE -< CgE :=
  fun T e => match e in UBE T return CgE T with ThrowUB _ => CgUB "vellvm" end.
#[export] Instance OOME_CgE : OOME -< CgE :=
  fun T e => match e in OOME T return CgE T with ThrowOOM _ => CgOOM "vellvm" end.

Section LMach.
  Context {Pa : Params}.
  Existing Instance MemoryModelPrimitivesV.
  #[local] Abbreviation lift := EOU_to_itree.

  Record lstate := { l_env : local_env; l_mem : state }.

  (** ** A small-universe copy of the memory state, for call answers.
      VeLLVM forces [sum1.u0 < FMapAVL.IntMake.bst.u0] (and the same for
      [itreeF]), so no event answer may contain an [IntMap]; a callee hands its
      final memory back as an [sstate], with the raw AVL trees copied into
      [stree] and their [bst] proofs kept. *)
  Inductive stree (A : Type) :=
  | SLeaf
  | SNode (l : stree A) (k : Z) (e : A) (r : stree A) (h : Z).
  Arguments SLeaf {A}.
  Arguments SNode {A}.

  Fixpoint to_stree {A} (t : IM.Raw.tree A) : stree A :=
    match t with
    | IM.Raw.Leaf => SLeaf
    | IM.Raw.Node l k e r h => SNode (to_stree l) k e (to_stree r) h
    end.
  Fixpoint of_stree {A} (s : stree A) : IM.Raw.tree A :=
    match s with
    | SLeaf => IM.Raw.Leaf _
    | SNode l k e r h => IM.Raw.Node (of_stree l) k e (of_stree r) h
    end.
  Lemma of_to_stree {A} (t : IM.Raw.tree A) : of_stree (to_stree t) = t.
  Proof. induction t; cbn; congruence. Qed.

  Definition smap A := { s : stree A | IM.Raw.bst (of_stree s) }.
  Definition to_smap {A} (m : IntMap A) : smap A :=
    exist _ (to_stree (IM.this m))
      (eq_rect _ (@IM.Raw.bst A) (IM.is_bst m) _ (eq_sym (of_to_stree _))).
  Definition of_smap {A} (s : smap A) : IntMap A := IM.Bst (proj2_sig s).
  Lemma of_to_smap {A} (m : IntMap A) : of_smap (to_smap m) = m.
  Proof.
    destruct m as [t p]; unfold of_smap, to_smap; cbn.
    generalize (of_to_stree t); generalize (of_stree (to_stree t)).
    intros t' e; subst t'; reflexivity.
  Qed.

  Definition sstate := (smap byte * Framestack * smap block * provenance)%type.
  Definition to_sstate (m : state) : sstate :=
    let '(mkState (mkMemoryStack mem fs h) p) := m in (to_smap mem, fs, to_smap h, p).
  Definition of_sstate (s : sstate) : state :=
    let '(mem, fs, h, p) := s in mkState (mkMemoryStack (of_smap mem) fs (of_smap h)) p.
  Lemma of_to_sstate (m : state) : of_sstate (to_sstate m) = m.
  Proof.
    destruct m as [[mem fs h] p]; cbn; now rewrite !of_to_smap.
  Qed.
  Lemma to_sstate_inj (m m' : state) : to_sstate m = to_sstate m' -> m = m'.
  Proof. intros E; now rewrite <- (of_to_sstate m), E, of_to_sstate. Qed.

  (** A call: [t] and [cc] as in VeLLVM's [Call] (used by the callee's checks),
      the callee, its arguments, and the caller's memory; the answer is the
      returned value (no exceptions arise in the subset) and the memory.
      Calls in the subset change neither globals nor the caller's locals. *)
  Variant CallL : Type -> Type :=
  | LCall (t : dtyp) (cc : cconv) (f : dvalue) (args : list (dtyp * dvalue)) (m : state)
    : CallL (dvalue * sstate).

  Abbreviation LE := (CallL +' CgE).

  Section Ev.
    Context {E : Type -> Type} `{FailureE -< E} `{UBE -< E} `{OOME -< E}.

    (** One memory event, as [fused_memory]. *)
    Definition lm_mem {T} (e : MemoryE T) (m : state) : itree E (state * T) :=
      handle_memory memM_interp e m.

    (** A VeLLVM itree using only memory and abort events (attribute checks). *)
    Definition run_mem {T} (t : itree (MemoryE +' E) T) (m : state) : itree E (state * T) :=
      @interp_state _ (itree E) _ Functor_itree Monad_itree MonadIter_itree
        (case_ (handle_memory memM_interp) pure_state) _ t m.

    Definition lm_lread (x : raw_id) (l : local_env) : itree E dvalue :=
      ITree.map snd (handle_local (LocalRead x) l).
    Definition lm_lwrite (x : raw_id) (v : dvalue) (s : lstate) : lstate :=
      {| l_env := Maps.add x v (l_env s); l_mem := l_mem s |}.
    Definition lm_gread (g : global_env) (x : raw_id) : itree E dvalue :=
      ITree.map snd (handle_global (GlobalRead x) g).

    (** [denote_exp] on the subset. *)
    Fixpoint lm_exp (g : global_env) (s : lstate) (top : option dtyp) (o : exp dtyp)
      : itree E dvalue :=
      match o with
      | EXP_Ident (ID_Local x) => lm_lread x (l_env s)
      | EXP_Ident (ID_Global x) => lm_gread g x
      | EXP_Integer x =>
          match top with
          | None => raise "denote_exp given untyped EXP_Integer"
          | Some t => lift (denote_int_syntax_as_int t x)
          end
      | OP_IBinop iop dt op1 op2 =>
          v1 <- lm_exp g s (Some dt) op1 ;;
          v2 <- lm_exp g s (Some dt) op2 ;;
          lift (eval_iop iop dt v1 v2)
      | OP_ICmp samesign cmp dt op1 op2 =>
          v1 <- lm_exp g s (Some dt) op1 ;;
          v2 <- lm_exp g s (Some dt) op2 ;;
          lift (eval_icmp samesign cmp dt v1 v2)
      | _ => raise "LMach: unsupported expression"
      end.

    (** [denote_terminator] on the subset; terminators change no state. *)
    Definition lm_term (g : global_env) (s : lstate)
      (trm : instr_id * terminator dtyp * list (metadata dtyp)) : itree E (block_id + dvalue) :=
      let '(_, t, _) := trm in
      match t with
      | TERM_Ret (dt, op) => dv <- lm_exp g s (Some dt) op ;; Ret (inr dv)
      | TERM_Br (dt, op) br1 br2 =>
          v <- lm_exp g s (Some dt) op ;;
          match v with
          | DVALUE_Base (DVALUE_I 1 comparison_bit) =>
              if equ comparison_bit one then Ret (inl br1) else Ret (inl br2)
          | DVALUE_Base DVALUE_Poison => raiseUB "Branching on poison."
          | _ => raise "Br got non-bool value"
          end
      | TERM_Br_1 br => Ret (inl br)
      | _ => raise "LMach: unsupported terminator"
      end.

    (** [denote_phi] / [denote_phis]: all φs read the state on block entry. *)
    Definition lm_phi (g : global_env) (s : lstate) (from : block_id)
      (id_p : local_id * phi dtyp * list (metadata dtyp)) : itree E (local_id * dvalue) :=
      let '(id, Phi _ dt args, _) := id_p in
      match assoc from args with
      | Some op => uv <- lm_exp g s (Some dt) op ;; Ret (id, uv)
      | None => raise "jump: phi node doesn't include block "
      end.

    Definition lm_phis (g : global_env) (from : block_id)
      (phis : list (local_id * phi dtyp * list (metadata dtyp))) (s : lstate) : itree E lstate :=
      dvs <- map_monad (lm_phi g s from) phis ;;
      Ret (fold_left (fun s '(id, dv) => lm_lwrite id dv s) dvs s).
  End Ev.

  (** [denote_instr] on the subset. *)
  Definition lm_instr (g : global_env) (i : instr_id * instr dtyp * list (metadata dtyp))
    (s : lstate) : itree LE lstate :=
    let '(i, md) := i in
    match i with
    | (IId id, INSTR_Op op) =>
        uv <- lm_exp g s None op ;;
        Ret (lm_lwrite id uv s)
    | (IId id, INSTR_Alloca dt anns) =>
        match find_option ann_num_elements anns with
        | None =>
            '(m, v) <- lm_mem (Alloca dt 1 (explicit_alignment anns)) (l_mem s) ;;
            Ret (lm_lwrite id v {| l_env := l_env s; l_mem := m |})
        | Some _ => raise "LMach: unsupported alloca"
        end
    | (IId id, INSTR_Load dt (du, ptr) anns) =>
        a <- lm_exp g s (Some du) ptr ;;
        lift (assert_alignment a anns "Load with overestimated alignment.") ;;
        '(m, v) <- lm_mem (Load dt a) (l_mem s) ;;
        v <- lift (apply_value_attrs (load_metadata_attrs md) "Loaded value violates !noundef."
                     dt (value_metadata_range (metadata_range md) dt v)) ;;
        '(m, _) <- run_mem (assert_load_dereferenceable md v
                              "Loaded value violates !dereferenceable.") m ;;
        Ret (lm_lwrite id v {| l_env := l_env s; l_mem := m |})
    | (IVoid _, INSTR_Store (dt, val) (du, ptr) anns) =>
        v <- lm_exp g s (Some dt) val ;;
        a <- lm_exp g s (Some du) ptr ;;
        lift (assert_alignment a anns "Store with overestimated alignment.") ;;
        match a with
        | DVALUE_Base DVALUE_Poison => raiseUB "Store to poisoned address."
        | _ => '(m, _) <- lm_mem (Store dt a v) (l_mem s) ;; Ret {| l_env := l_env s; l_mem := m |}
        end
    | (pt, INSTR_Call (dt, f) args anns []) =>
        (* [denote_call_args], with the empty attribute lists of the subset *)
        vs <- map_monad (fun '((t, op), attrs) =>
                match attrs with
                | [] => v <- lm_exp g s (Some t) op ;; Ret (t, v)
                | _ => raise "LMach: unsupported argument attributes"
                end) args ;;
        match intrinsic_exp f with
        | Some _ => raise "LMach: unsupported intrinsic"
        | None =>
            fv <- lm_exp g s None f ;;
            '(v, sm) <- trigger (LCall dt (anns_cconv anns) fv vs (l_mem s)) ;;
            let m := of_sstate sm in
            '(m, res) <- run_mem (check_call_return (ann_fun_attributes anns) (ann_ret_attributes anns)
                                   (metadata_range md) "Call" dt (List.map snd vs) (inr v)) m ;;
            match res with
            | inl _ => raise "LMach: unwinding call"
            | inr rv =>
                let s := {| l_env := l_env s; l_mem := m |} in
                match pt with
                | IVoid _ => Ret s
                | IId id => Ret (lm_lwrite id rv s)
                end
            end
        end
    | (IVoid _, INSTR_Comment _) => Ret s
    | _ => raise "LMach: unsupported instruction"
    end.

  Fixpoint lm_code (g : global_env) (c : code dtyp) (s : lstate) : itree LE lstate :=
    match c with
    | [] => Ret s
    | i :: c => s <- lm_instr g i s ;; lm_code g c s
    end.

  (** [denote_block]. *)
  Definition lm_block (g : global_env) (b : LLVMAst.block dtyp) (from : block_id) (s : lstate)
    : itree LE (lstate * (block_id + dvalue)) :=
    s <- lm_phis g from (blk_phis b) s ;;
    s <- lm_code g (blk_code b) s ;;
    r <- lm_term g s (blk_term b) ;;
    Ret (s, r).

  (** [denote_ocfg_map] and [denote_cfg_map] with the state threaded.
      ([FunSem.run_cfg] is indexed by [positive] block ids; this is its
      [raw_id] counterpart, shaped as VeLLVM's loop.) *)
  Definition lm_ocfg (g : global_env) (bmap : rmap (LLVMAst.block dtyp))
    : (block_id * block_id) * lstate -> itree LE (lstate * ((block_id * block_id) + dvalue)) :=
    ITree.iter (fun '((from, src), s) =>
      match RM.find src bmap with
      | None => Ret (inr (s, inl (from, src)))
      | Some b =>
          '(s, bd) <- lm_block g b from s ;;
          match bd with
          | inr dv => Ret (inr (s, inr dv))
          | inl tgt => Ret (inl ((src, tgt), s))
          end
      end).

  Definition lm_cfg (g : global_env) (bmap : rmap (LLVMAst.block dtyp)) (f : cfg dtyp) (s : lstate)
    : itree LE (lstate * dvalue) :=
    '(s, r) <- lm_ocfg g bmap ((init f, init f), s) ;;
    match r with
    | inl _ => raise "Can't find block in denote_cfg"
    | inr uv => Ret (s, uv)
    end.

  (** [denote_function]: check the calling convention and the parameter
      attributes, [push_call_frame] (MemPush, fresh locals, the varargs
      object), the body, [pop_call_frame] (MemPop), the return checks. *)
  Definition lm_fun (g : global_env) (df : definition dtyp (cfg dtyp)) (cc : cconv)
    (ret_t : dtyp) (args : list (dtyp * dvalue)) (m : state) : itree LE (dvalue * state) :=
    let bmap := ocfg_map (blks (df_instrs df)) in
    let '(ret_attrs, args_attrs) := dc_param_attrs (df_prototype df) in
    let fname := show_raw_id (dc_name (df_prototype df)) in
    let fcc := anns_cconv (dc_annotations (df_prototype df)) in
    lift (check_cconv fcc cc fname) ;;
    '(m, args) <- run_mem (apply_args_attrs args_attrs "Argument violates noundef." args) m ;;
    '(bs, vs) <- lift (combine_lists_varargs (df_args df) args) ;;
    let dt := DTYPE_Struct true (List.map fst vs) in
    '(m, _) <- lm_mem MemPush m ;;
    let l := List.fold_right (fun '(x, dv) => Maps.add x dv) Maps.empty
               (List.map (fun '(x, (_, v)) => (x, v)) bs) in
    '(m, varargs) <- lm_mem (Alloca dt 1 None) m ;;
    '(m, _) <- lm_mem (Store dt varargs (canonicalize_agg dt (List.map snd vs))) m ;;
    match varargs with
    | DVALUE_Base (DVALUE_Pointer _) =>
        '(s, rv) <- lm_cfg g bmap (df_instrs df) {| l_env := l; l_mem := m |} ;;
        '(m, _) <- lm_mem MemPop (l_mem s) ;;
        '(m, res) <- run_mem (check_call_return (dc_attrs (df_prototype df)) ret_attrs None fname
                               ret_t (List.map snd args) (inr rv)) m ;;
        match res with
        | inl _ => raise "LMach: unwinding function"
        | inr v => Ret (v, m)
        end
    | _ => raise "Non-address returned from alloca of varargs"
    end.

  (** [lookup_defn] over definitions instead of their denotations. *)
  Definition lm_lookup (dv : dvalue) (tbl : IntMap (definition dtyp (cfg dtyp)))
    : option (definition dtyp (cfg dtyp)) :=
    match dv with
    | DVALUE_Base (DVALUE_Pointer addr) => lookup (ptr_to_int addr) tbl
    | _ => None
    end.

  (** The body of [denote_mcfg]'s [mrec]. *)
  Definition lm_call (g : global_env) (tbl : IntMap (definition dtyp (cfg dtyp)))
    : CallL ~> itree LE :=
    fun T c =>
      match c in CallL T return itree LE T with
      | LCall t cc fv args m =>
          lift (check_callee fv) ;;
          match lm_lookup fv tbl with
          | Some df => '(v, m) <- lm_fun g df cc t args m ;; Ret (v, to_sstate m)
          | None => raise "LMach: external call"
          end
      end.

  (** VeLLVM's bottom events as Codegen events: debug output is dropped. *)
  Definition ext_to_cg : ExternalCallE ~> itree CgE := fun T _ => fail "LMach: external call".
  Definition exc_to_cg : LLVMExcE ~> itree CgE := fun T _ => fail "LMach: exception".
  Definition debug_to_cg : DebugE ~> itree CgE :=
    fun T e => match e in DebugE T return itree CgE T with Debug _ => Ret tt end.
  Definition abort_to_cg {F} `{F -< CgE} : F ~> itree CgE := fun T e => trigger e.
  Definition bot_to_cg : MCFGEbot ~> itree CgE :=
    case_ ext_to_cg (case_ abort_to_cg (case_ exc_to_cg (case_ abort_to_cg
      (case_ debug_to_cg abort_to_cg)))).

  (** The initialisation prefix of [denote_vellvm], keeping each definition
      next to the address [address_one_function] gives it. *)
  Definition lm_init (p : CFG.mcfg dtyp) (entry : function_id)
    : MCFGtop (list (Z * definition dtyp (cfg dtyp)) * dvalue) :=
    build_global_environment p ;;
    defns <- map_monad (fun df => '(z, _) <- address_one_function df ;; Ret (z, df))
                       (m_definitions p) ;;
    _ <- map_monad address_one_library_function (library_functions (m_declarations p)) ;;
    addr <- gread entry ;;
    Ret (defns, addr).

  Definition lm_prog (ret_t : dtyp) (p : CFG.mcfg dtyp) (entry : function_id)
    (args : list (dtyp * dvalue)) : itree CgE (dvalue * state) :=
    '(s, (defns, addr)) <-
      interp bot_to_cg
        (interp_mcfg (lm_init p entry)
           (initial_state, ((Build_stack_frame Maps.empty None None, []), Maps.empty))) ;;
    let '(m, (_, g)) := s in
    '(v, sm) <- mrec (lm_call g (IP.of_list defns)) (LCall ret_t CC_Ccc addr args m) ;;
    Ret (v, of_sstate sm).

End LMach.

Arguments lstate {Pa}.
Arguments CallL {Pa}.

(** Sanity checks at the finite parameters. *)
From Vellvm Require Import Theory.I2F.Refinement.

Section Sanity.
  Existing Instance MemoryModelPrimitivesV.

  (** A binop: evaluate both operands, apply [eval_iop], write the result. *)
  Lemma lm_instr_binop (g : global_env (Pa := PFin)) s x md iop dt e1 e2 :
    lm_instr g ((IId x, INSTR_Op (OP_IBinop iop dt e1 e2)), md) s =
      (uv <- (v1 <- lm_exp g s (Some dt) e1 ;;
              v2 <- lm_exp g s (Some dt) e2 ;;
              EOU_to_itree (eval_iop iop dt v1 v2)) ;;
       Ret (lm_lwrite x uv s)).
  Proof. reflexivity. Qed.
End Sanity.
