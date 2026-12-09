(** * The source subset the code generator accepts. *)

From Stdlib Require Import ZArith List String Bool.
From Vellvm Require Import Syntax.LLVMAst Syntax.AstLib Syntax.CFG Syntax.DynamicTypes.
From Vellvm Require Semantics.IntrinsicsDefinitions.
Import ListNotations.
Open Scope bool_scope.

(** Computes under [vm_compute] (VeLLVM's [RawIDOrd.eq_dec] goes through an opaque [RelDec]). *)
Definition raw_eqb (a b : raw_id) : bool :=
  match a, b with
  | Name x, Name y => String.eqb x y
  | Anon x, Anon y | Raw x, Raw y => Z.eqb x y
  | _, _ => false
  end.
Definition mem_raw (a : raw_id) (l : list raw_id) : bool := existsb (raw_eqb a) l.

Lemma raw_eqb_eq a b : raw_eqb a b = true <-> a = b.
Proof.
  destruct a, b; cbn; split; intros H; try discriminate; try congruence;
    try (apply String.eqb_eq in H; congruence);
    try (apply Z.eqb_eq in H; congruence);
    inversion H; subst; try apply String.eqb_refl; apply Z.eqb_refl.
Qed.

Definition dnames (p : CFG.mcfg dtyp) : list function_id :=
  map (fun d => dc_name (df_prototype d)) (m_definitions p).

Definition is_i64 (t : dtyp) : bool :=
  match t with DTYPE_Base (DTYPE_I 64) => true | _ => false end.
Definition is_i1 (t : dtyp) : bool :=
  match t with DTYPE_Base (DTYPE_I 1) => true | _ => false end.
Definition is_ptr (t : dtyp) : bool :=
  match t with DTYPE_Base DTYPE_Pointer => true | _ => false end.
(** Bits of a supported integer type. *)
Definition int_bits (t : dtyp) : option Z :=
  match t with
  | DTYPE_Base (DTYPE_I 8) => Some 8%Z | DTYPE_Base (DTYPE_I 16) => Some 16%Z
  | DTYPE_Base (DTYPE_I 32) => Some 32%Z | DTYPE_Base (DTYPE_I 64) => Some 64%Z
  | _ => None
  end.
Definition is_int (t : dtyp) : bool := match int_bits t with Some _ => true | None => false end.
(** Fits a register. *)
Definition is_word (t : dtyp) : bool := is_int t || is_ptr t.
(** What [alloca] allocates. *)
Definition is_slot (t : dtyp) : bool := is_i64 t || is_ptr t.

(** Locals are typed [i8]..[i64], [i1] or [ptr], and every operand has the type its use needs:
    pointers are only addresses (never computed with, compared, stored or returned), [i1]s
    only branch conditions.  Without this the frame addresses of the target would be
    observable: VeLLVM loads a stored pointer as an [i64] by [ptr_to_int], and orders its
    allocations upward where the frame lays them out downward. *)
Definition same_ty (a b : dtyp) : bool :=
  match int_bits a, int_bits b with
  | Some x, Some y => Z.eqb x y
  | None, None => (is_i1 a && is_i1 b) || (is_ptr a && is_ptr b)
  | _, _ => false
  end.

Definition find_ty (lty : list (raw_id * dtyp)) (x : raw_id) : option dtyp :=
  option_map snd (find (fun '(y, _) => raw_eqb x y) lty).

(** Operand [e] at type [t]: an integer constant or a local of type [t]. *)
Definition op_is (lty : list (raw_id * dtyp)) (t : dtyp) (e : exp dtyp) : bool :=
  match e with
  | EXP_Integer _ => is_int t
  | EXP_Ident (ID_Local y) => match find_ty lty y with Some t' => same_ty t t' | None => false end
  | _ => false
  end.

Definition instr_def (i : instr_id * instr dtyp * list (metadata dtyp)) : list (raw_id * dtyp) :=
  match i with
  | (IId x, INSTR_Op (OP_ICmp _ _ _ _ _), _) => [(x, DTYPE_Base (DTYPE_I 1))]
  | (IId x, INSTR_Op (OP_IBinop _ t _ _), _) => [(x, t)]
  | (IId x, INSTR_Op (OP_Conversion _ _ _ t), _) => [(x, t)]
  | (IId x, INSTR_Alloca _ _, _) => [(x, DTYPE_Base DTYPE_Pointer)]
  | (IId x, INSTR_Load t _ _, _) => [(x, t)]
  | (IId x, INSTR_Call (t, _) _ _ _, _) => [(x, t)]
  | (IId x, _, _) => [(x, DTYPE_Base (DTYPE_I 64))]
  | (IVoid _, _, _) => []
  end.

(** Locals defined by the body (φs and instructions), with their types. *)
Definition body_tys (c : cfg dtyp) : list (raw_id * dtyp) :=
  flat_map (fun b => map (fun '(x, Phi _ t _, _) => (x, t)) (blk_phis b) ++
                     flat_map instr_def (blk_code b)) (blks c).

(** Parameters take their types from the first call site; uncalled functions (e.g. [main])
    type a parameter [i64] if it is used as one, else [ptr] (which accepts any entry argument). *)
Definition local_tys (ptys : list dtyp) (args : list raw_id) (c : cfg dtyp) : list (raw_id * dtyp) :=
  combine args ptys ++ body_tys c.

Definition real_sites (p : CFG.mcfg dtyp) : list (function_id * list dtyp) :=
  flat_map (fun d => flat_map (fun b => flat_map (fun '(_, i, _) =>
    match i with
    | INSTR_Call (_, EXP_Ident (ID_Global f)) args _ _ => [(f, map (fun '((t, _), _) => t) args)]
    | _ => []
    end) (blk_code b)) (blks (df_instrs d))) (m_definitions p).

(** Locals used as integer operands, with their types. *)
Definition int_ops (t : dtyp) (es : list (exp dtyp)) : list (raw_id * dtyp) :=
  if is_int t then flat_map (fun e => match e with EXP_Ident (ID_Local y) => [(y, t)] | _ => [] end) es else [].

Definition int_uses (c : cfg dtyp) : list (raw_id * dtyp) :=
  flat_map (fun b =>
    flat_map (fun '(_, Phi _ t args, _) => int_ops t (map snd args)) (blk_phis b) ++
    flat_map (fun '(_, i, _) =>
      match i with
      | INSTR_Op (OP_IBinop _ t e1 e2) | INSTR_Op (OP_ICmp _ _ t e1 e2) => int_ops t [e1; e2]
      | INSTR_Op (OP_Conversion _ t e _) => int_ops t [e]
      | INSTR_Store (t, v) _ _ => int_ops t [v]
      | INSTR_Call _ args _ _ => flat_map (fun '((t, e), _) => int_ops t [e]) args
      | _ => []
      end) (blk_code b) ++
    match blk_term b with (_, TERM_Ret (t, e), _) => int_ops t [e] | _ => [] end) (blks c).

Definition infer_tys (d : definition dtyp (cfg dtyp)) : list dtyp :=
  let us := int_uses (df_instrs d) in
  map (fun x => match find_ty us x with Some t => t | None => DTYPE_Base DTYPE_Pointer end) (df_args d).

(** Call sites first, so [param_tys] falls back on [infer_tys] only for uncalled functions. *)
Definition call_sites (p : CFG.mcfg dtyp) : list (function_id * list dtyp) :=
  real_sites p ++ map (fun d => (dc_name (df_prototype d), infer_tys d)) (m_definitions p).

Definition param_tys (sites : list (function_id * list dtyp)) (f : function_id) : list dtyp :=
  match find (fun '(g, _) => raw_eqb f g) sites with Some (_, ts) => ts | None => [] end.

Fixpoint same_tys (ts us : list dtyp) : bool :=
  match ts, us with
  | [], [] => true
  | t :: ts, u :: us => same_ty t u && same_tys ts us
  | _, _ => false
  end.

Definition sup_align (anns : list (annotation dtyp)) : bool :=
  forallb (fun a => match a with
                    | ANN_align n => Z.leb (Z.of_num_int n) 16
                    | _ => false
                    end) anns.

(** The type of a function's first [ret]; [i64] if it has none. *)
Definition ret_ty (d : definition dtyp (cfg dtyp)) : dtyp :=
  match flat_map (fun b => match blk_term b with (_, TERM_Ret (t, _), _) => [t] | _ => [] end)
                 (blks (df_instrs d)) with
  | t :: _ => t | [] => DTYPE_Base (DTYPE_I 64)
  end.
Definition rets_of (p : CFG.mcfg dtyp) : list (function_id * dtyp) :=
  map (fun d => (dc_name (df_prototype d), ret_ty d)) (m_definitions p).

(** [trunc] narrows, [zext]/[sext] widen. *)
Definition sup_conv (c : pure_conversion) (t1 t2 : dtyp) : bool :=
  match int_bits t1, int_bits t2 with
  | Some a, Some b =>
      match c with Trunc _ _ => Z.ltb b a | Zext _ | Sext => Z.ltb a b | _ => false end
  | _, _ => false
  end.

Section Sup.
  Context (defs : list (function_id * nat)) (* function name, arity *)
          (rets : list (function_id * dtyp)) (* function name, return type *).

  Definition arity_of (f : function_id) : option nat :=
    option_map snd (find (fun '(g, _) => raw_eqb f g) defs).

  Definition sup_instr (lty : list (raw_id * dtyp)) (entry : bool)
    (i : instr_id * instr dtyp * list (metadata dtyp)) : bool :=
    match i with
    | (IId _, INSTR_Op (OP_IBinop _ t e1 e2), _) =>
        (* every [ibinop] is supported *)
        is_int t && op_is lty t e1 && op_is lty t e2
    | (IId _, INSTR_Op (OP_ICmp _ _ t e1 e2), _) => is_int t && op_is lty t e1 && op_is lty t e2
    | (IId _, INSTR_Op (OP_Conversion (CONV_Pure c) t1 e t2), _) => sup_conv c t1 t2 && op_is lty t1 e
    | (IId _, INSTR_Alloca t anns, _) => entry && is_slot t && sup_align anns
    | (IId _, INSTR_Load t (tp, p) anns, _) =>
        is_i64 t && is_ptr tp && op_is lty tp p && sup_align anns
    | (IVoid _, INSTR_Store (t, v) (tp, p) anns, _) =>
        is_i64 t && is_ptr tp && op_is lty t v && op_is lty tp p && sup_align anns
    | (IVoid _, INSTR_Comment _, _) => true
    | (_, INSTR_Call (t, EXP_Ident (ID_Global f)) args anns [], _) =>
        is_int t && match find_ty rets f with Some rt => same_ty t rt | None => false end &&
        Nat.leb (List.length args) 8 &&
        match arity_of f with Some n => Nat.eqb n (List.length args) | None => false end &&
        forallb (fun '((ta, ea), attrs) => is_word ta && op_is lty ta ea &&
                                           match attrs with [] => true | _ => false end) args &&
        forallb (fun a => match a with ANN_tail _ => true | _ => false end) anns
    | _ => false
    end.

  (** Every [ret] of a function returns its [rt]. *)
  Definition sup_term (rt : dtyp) (lty : list (raw_id * dtyp)) (bids : list block_id) (t : terminator dtyp) : bool :=
    match t with
    | TERM_Ret (t, e) => same_ty t rt && is_int t && op_is lty t e
    | TERM_Br (t, e) b1 b2 => is_i1 t && op_is lty t e && mem_raw b1 bids && mem_raw b2 bids
    | TERM_Br_1 b => mem_raw b bids
    | _ => false
    end.

  Definition succs (b : block dtyp) : list block_id :=
    match blk_term b with
    | (_, TERM_Br _ b1 b2, _) => [b1; b2]
    | (_, TERM_Br_1 b1, _) => [b1]
    | _ => []
    end.

  Fixpoint nodup_raw (l : list raw_id) : bool :=
    match l with [] => true | x :: l => negb (mem_raw x l) && nodup_raw l end.

  Definition sup_cfg (ptys : list dtyp) (args : list raw_id) (rt : dtyp) (c : cfg dtyp) : bool :=
    let bids := map blk_id (blks c) in
    let preds b := map blk_id (filter (fun p => mem_raw b (succs p)) (blks c)) in
    let lty := local_tys ptys args c in
    nodup_raw bids && mem_raw (init c) bids &&
    nodup_raw (args ++ map fst (body_tys c)) &&
    match preds (init c) with [] => true | _ => false end &&
    forallb (fun b =>
      let entry := raw_eqb (blk_id b) (init c) in
      (negb entry || match blk_phis b with [] => true | _ => false end) &&
      forallb (sup_instr lty entry) (blk_code b) &&
      (let '(_, t, _) := blk_term b in sup_term rt lty bids t) &&
      forallb (fun '(_, Phi _ t args, _) =>
        is_word t &&
        forallb (fun '(p, e) => mem_raw p (preds (blk_id b)) && op_is lty t e) args &&
        forallb (fun p => existsb (fun '(q, _) => raw_eqb p q) args) (preds (blk_id b)))
        (blk_phis b)) (blks c).
End Sup.

Definition supported (p : CFG.mcfg dtyp) : bool :=
  let defs := map (fun d => (dc_name (df_prototype d), List.length (df_args d))) (m_definitions p) in
  let sites := call_sites p in
  match m_globals p with [] => true | _ => false end &&
  match m_declarations p with [] => true | _ => false end &&
  match m_type_defs p with [] => true | _ => false end &&
  nodup_raw (map fst defs) &&
  (* VeLLVM runs its builtin, not the definition, for a call to an intrinsic's name. *)
  forallb (fun '(f, _) => negb (IntrinsicsDefinitions.is_intrinsic f)) defs &&
  forallb (fun '(f, ts) => same_tys ts (param_tys sites f)) (real_sites p) &&
  forallb (fun d =>
    let pr := df_prototype d in
    Nat.leb (List.length (df_args d)) 8 &&
    match dc_attrs pr with [] => true | _ => false end &&
    forallb (fun l => match l with [] => true | _ => false end)
            (fst (dc_param_attrs pr) :: snd (dc_param_attrs pr)) &&
    sup_cfg defs (rets_of p) (param_tys sites (dc_name pr)) (df_args d) (ret_ty d) (df_instrs d))
    (m_definitions p).

(** ** The entry call's premises, decidably *)
Definition entry_arity_ok {A} (p : CFG.mcfg dtyp) (entry : raw_id) (args : list A) : bool :=
  forallb (fun d => negb (raw_eqb (dc_name (df_prototype d)) entry) ||
                    Nat.eqb (List.length (df_args d)) (List.length args)) (m_definitions p).

Fixpoint tys_ok {A} (ts : list dtyp) (args : list (dtyp * A)) : bool :=
  match ts, args with
  | t :: ts, a :: args => (negb (is_int t) || same_ty t (fst a)) && tys_ok ts args
  | _, _ => true
  end.

Definition entry_tys_ok {A} (p : CFG.mcfg dtyp) (entry : raw_id) (args : list (dtyp * A)) : bool :=
  tys_ok (param_tys (call_sites p) entry) args.

(** [main] returns [rt]. *)
Definition entry_ret_ok (p : CFG.mcfg dtyp) (entry : raw_id) (rt : dtyp) : bool :=
  is_int rt && forallb (fun d => negb (raw_eqb (dc_name (df_prototype d)) entry) || same_ty rt (ret_ty d))
                       (m_definitions p).
