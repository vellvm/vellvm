(** * Initial SelectionDAG construction from the VeLLVM AST. *)

From Stdlib Require Import ZArith List String Bool PArith.
From Stdlib Require Import FSets.FMapPositive.
From Vellvm Require Import Syntax.LLVMAst Syntax.AstLib Syntax.CFG Syntax.DynamicTypes
  Semantics.Attributes Utils.StringUtil.
From Vellvm.Codegen Require Import Lib.Res Sem.FunSem IR.SDag Source.Supported.
Import ListNotations.
Open Scope positive_scope.
Open Scope list_scope.

(** Names kept for the printer: function names, and per function its block names. *)
Record names := { nm_funs : list (fname * string); nm_blocks : list (fname * list (bid * string)) }.

Definition raw_name (r : raw_id) : string :=
  match r with
  | Name s => s
  | Anon n => "_" ++ show_Z n
  | Raw n => "_r" ++ show_Z n
  end%string.

Definition lookup_raw {A} (r : raw_id) (l : list (raw_id * A)) : option A :=
  option_map snd (find (fun '(x, _) => raw_eqb r x) l).

Definition number {A} (start : positive) (l : list A) : list (A * positive) :=
  snd (fold_left (fun '(n, acc) x => (Pos.succ n, acc ++ [(x, n)])) l (start, [])).

Definition cmp_of (c : icmp) : scond :=
  match c with
  | Eq => CEq | Ne => CNe | Ugt => CUgt | Uge => CUge | Ult => CUlt | Ule => CUle
  | Sgt => CSgt | Sge => CSge | Slt => CSlt | Sle => CSle
  end.

Definition binop_of (o : ibinop) : sbinop :=
  match o with
  | Add _ _ => SAdd | Sub _ _ => SSub | Mul _ _ => SMul
  | Shl _ _ => SShl | LShr _ => SSrl | AShr _ => SSra
  | And => SAnd | Or _ => SOr | Xor => SXor
  | UDiv _ => SUDiv | SDiv _ => SSDiv | URem => SURem | SRem => SSRem
  end.

(** Bits of a register value of type [t]: the integer's width, else 64. *)
Definition wbits (t : dtyp) : Z := match int_bits t with Some w => w | None => 64%Z end.

(** A value of [w < 64] bits lives zero-extended in its 64-bit register.  An operation
    sign-extends operand 1 and operand 2 as these flags say, and truncates its result. *)
Definition bin_ext (o : sbinop) : bool * bool :=
  match o with
  | SSra => (true, false)
  | SSDiv | SSRem => (true, true)
  | _ => (false, false)
  end.

Definition cond_signed (c : scond) : bool :=
  match c with CSlt | CSle | CSgt | CSge => true | _ => false end.

(** Width of a memory access of type [t]. *)
Definition mvt_of (t : dtyp) : mvt :=
  match int_bits t with Some 8%Z => I8 | Some 16%Z => I16 | Some 32%Z => I32 | _ => I64 end.

Section Build.
  Context {opc : Type}.
  Context (funs : list (raw_id * fname)) (vr : list (raw_id * vreg)) (blks : list (raw_id * bid)).

  (** DAG under construction: nodes, order (reversed), next id, locals defined in this block. *)
  Record bst := { b_nodes : PositiveMap.tree (snode opc); b_rorder : list nid; b_next : nid;
                  b_defs : list (raw_id * nid) }.

  Definition emit (s : bst) (n : snode opc) : bst * nid :=
    ({| b_nodes := PositiveMap.add (b_next s) n (b_nodes s); b_rorder := b_next s :: b_rorder s;
        b_next := Pos.succ (b_next s); b_defs := b_defs s |}, b_next s).

  Definition define (s : bst) (x : raw_id) (n : nid) : bst :=
    {| b_nodes := b_nodes s; b_rorder := b_rorder s; b_next := b_next s;
       b_defs := (x, n) :: b_defs s |}.

  Definition vreg_of (x : raw_id) : res vreg :=
    match lookup_raw x vr with Some r => OK r | None => Error "build: unknown local" end.
  Definition bid_of (b : raw_id) : res bid :=
    match lookup_raw b blks with Some r => OK r | None => Error "build: unknown block" end.

  Definition emit_bin (s : bst) (o : sbinop) (a b : nid) : bst * nid :=
    emit s (mkNode (SBin o) [a; b] I64).

  (** [n] with its low [w] bits extended to 64 bits: by [SSrl] (zero) or [SSra] (sign). *)
  Definition ext_in (o : sbinop) (s : bst) (w : Z) (n : nid) : bst * nid :=
    if Z.eqb w 64 then (s, n) else
    let '(s, k) := emit s (mkNode (SConst (64 - w)) [] I64) in
    let '(s, a) := emit_bin s SShl n k in emit_bin s o a k.

  Definition ext_if (c : bool) (o : sbinop) (s : bst) (w : Z) (n : nid) : bst * nid :=
    if c then ext_in o s w n else (s, n).

  (** Operand of [w] bits. *)
  Definition operand (s : bst) (w : Z) (e : exp dtyp) : res (bst * nid) :=
    match e with
    | EXP_Ident (ID_Local y) =>
        match lookup_raw y (b_defs s) with
        | Some n => OK (s, n)
        | None => do r <- vreg_of y; OK (emit s (mkNode (SCopyFromReg r) [] I64))
        end
    (* Constants are emitted in [0, 2^w): VeLLVM's value, zero-extended. *)
    | EXP_Integer n => OK (emit s (mkNode (SConst (Z.modulo (denote_int_syntax n) (Z.pow 2 w))) [] I64))
    | _ => Error "build: unsupported operand"
    end.

  Fixpoint operands (s : bst) (es : list (Z * exp dtyp)) : res (bst * list nid) :=
    match es with
    | [] => OK (s, [])
    | (w, e) :: es => do '(s, n) <- operand s w e; do '(s, ns) <- operands s es; OK (s, n :: ns)
    end.

  (** Define local [x] as node [n]: record it and copy it to its vreg. *)
  Definition def_local (s : bst) (x : raw_id) (n : nid) : res bst :=
    do r <- vreg_of x;
    let '(s, _) := emit (define s x n) (mkNode (SCopyToReg r) [n] I64) in OK s.

  (** Instruction; [nobj] is the index of the next alloca. *)
  Definition build_instr (s : bst) (nobj : nat) (i : instr_id * instr dtyp * list (metadata dtyp))
    : res (bst * nat) :=
    match i with
    | (IId x, INSTR_Op (OP_IBinop op t e1 e2), _) =>
        let o := binop_of op in let w := wbits t in let '(s1, s2) := bin_ext o in
        do '(s, a) <- operand s w e1; do '(s, b) <- operand s w e2;
        let '(s, a) := ext_if s1 SSra s w a in
        let '(s, b) := ext_if s2 SSra s w b in
        let '(s, n) := emit_bin s o a b in
        let '(s, n) := ext_in SSrl s w n in
        do s <- def_local s x n; OK (s, nobj)
    | (IId x, INSTR_Op (OP_ICmp _ c t e1 e2), _) =>
        let w := wbits t in let sg := cond_signed (cmp_of c) in
        do '(s, a) <- operand s w e1; do '(s, b) <- operand s w e2;
        let '(s, a) := ext_if sg SSra s w a in
        let '(s, b) := ext_if sg SSra s w b in
        let '(s, n) := emit s (mkNode (SSetcc (cmp_of c)) [a; b] I1) in
        do s <- def_local s x n; OK (s, nobj)
    | (IId x, INSTR_Op (OP_Conversion (CONV_Pure c) t1 e t2), _) =>
        do '(s, n) <- operand s (wbits t1) e;
        let '(s, n) := match c with
                       | Sext => let '(s, n) := ext_in SSra s (wbits t1) n in ext_in SSrl s (wbits t2) n
                       | Trunc _ _ => ext_in SSrl s (wbits t2) n
                       | _ => (s, n)
                       end in
        do s <- def_local s x n; OK (s, nobj)
    | (IId x, INSTR_Alloca _ _, _) =>
        let '(s, n) := emit s (mkNode (SFrameIndex nobj) [] I64) in
        do s <- def_local s x n; OK (s, S nobj)
    | (IId x, INSTR_Load t (_, p) _, _) =>
        do '(s, a) <- operand s 64 p;
        let '(s, n) := emit s (mkNode (SLoad (mvt_of t)) [a] I64) in
        do s <- def_local s x n; OK (s, nobj)
    | (IVoid _, INSTR_Store (t, v) (_, p) _, _) =>
        do '(s, ns) <- operands s [(wbits t, v); (64%Z, p)];
        let '(s, _) := emit s (mkNode (SStore (mvt_of t)) ns I64) in OK (s, nobj)
    | (IVoid _, INSTR_Comment _, _) => OK (s, nobj)
    | (iid, INSTR_Call (_, EXP_Ident (ID_Global f)) args _ _, _) =>
        match lookup_raw f funs with
        | Some fn =>
            do '(s, ns) <- operands s (map (fun '((t, e), _) => (wbits t, e)) args);
            let '(s, n) := emit s (mkNode (SCall fn) ns I64) in
            match iid with
            | IId x => do s <- def_local s x n; OK (s, nobj)
            | IVoid _ => OK (s, nobj)
            end
        | None => Error "build: unknown callee"
        end
    | _ => Error "build: unsupported instruction"
    end.

  Fixpoint build_code (s : bst) (nobj : nat) (c : code dtyp) : res (bst * nat) :=
    match c with
    | [] => OK (s, nobj)
    | i :: c => do '(s, nobj) <- build_instr s nobj i; build_code s nobj c
    end.

  Definition build_term (s : bst) (t : terminator dtyp) : res (bst * sterm opc) :=
    match t with
    | TERM_Ret (t, e) => do '(s, n) <- operand s (wbits t) e; OK (s, STRet n)
    | TERM_Br (_, e) b1 b2 =>
        do '(s, n) <- operand s 64 e; do x <- bid_of b1; do y <- bid_of b2; OK (s, STBrCond n x y)
    | TERM_Br_1 b => do x <- bid_of b; OK (s, STBr x)
    | _ => Error "build: unsupported terminator"
    end.

  (** Constant phi operands: (predecessor, fresh vreg, constant). *)
  Definition const_copies (consts : list (bid * vreg * Z)) (me : bid) (s : bst) : bst :=
    fold_left (fun s '(p, r, c) =>
      if Pos.eqb p me then
        let '(s, n) := emit s (mkNode (SConst (Z.modulo c (Z.pow 2 64))) [] I64) in
        fst (emit s (mkNode (SCopyToReg r) [n] I64))
      else s) consts s.

  Definition build_block (consts : list (bid * vreg * Z)) (phis : list (vreg * list (bid * vreg)))
    (nobj : nat) (b : block dtyp) : res (sblock opc * nat) :=
    do me <- bid_of (blk_id b);
    let s0 := {| b_nodes := PositiveMap.empty _; b_rorder := []; b_next := 1; b_defs := [] |} in
    do '(s, nobj) <- build_code s0 nobj (blk_code b);
    let s := const_copies consts me s in
    let '(_, t, _) := blk_term b in
    do '(s, t) <- build_term s t;
    OK (mkSBlock phis (mkDag (b_nodes s) (rev (b_rorder s)) t (b_next s)), nobj).
End Build.

(** All locals of a function, in definition order. *)
Definition locals_of (args : list raw_id) (c : cfg dtyp) : list raw_id :=
  args ++ flat_map (fun b =>
    map (fun '(x, _, _) => x) (blk_phis b) ++
    flat_map (fun '(i, _, _) => match i with IId x => [x] | IVoid _ => [] end) (blk_code b)) (blks c).

Definition count_allocas (c : cfg dtyp) : nat :=
  List.length (filter (fun '(_, i, _) => match i with INSTR_Alloca _ _ => true | _ => false end)
            (flat_map blk_code (blks c))).

(** Phi entries of one block, allocating vregs for constant operands from [next]. *)
Definition build_phis (vr : list (raw_id * vreg)) (blks : list (raw_id * bid)) (next : vreg)
  (b : block dtyp) : res (list (vreg * list (bid * vreg)) * list (bid * vreg * Z) * vreg) :=
  fold_left (fun acc '(x, Phi _ t args, _) =>
    do '(phis, consts, next) <- acc;
    do r <- vreg_of vr x;
    do '(ents, consts, next) <- fold_left (fun acc '(p, e) =>
         do '(ents, consts, next) <- acc;
         do pb <- bid_of blks p;
         match e with
         | EXP_Ident (ID_Local y) => do ry <- vreg_of vr y; OK (ents ++ [(pb, ry)], consts, next)
         | EXP_Integer n =>
             let c := Z.modulo (denote_int_syntax n) (Z.pow 2 (wbits t)) in
             OK (ents ++ [(pb, next)], consts ++ [(pb, next, c)], Pos.succ next)
         | _ => Error "build: unsupported phi operand"
         end) args (OK ([], consts, next));
    OK (phis ++ [(r, ents)], consts, next)) (blk_phis b) (OK ([], [], next)).

Definition build_fun {opc} (funs : list (raw_id * fname)) (d : definition dtyp (cfg dtyp))
  : res (sfun opc * list (bid * string)) :=
  let c := df_instrs d in
  let vr := number 1 (locals_of (df_args d) c) in
  let blks := number 1 (map blk_id (blks c)) in
  let next := Pos.of_nat (S (List.length vr)) in
  do '(phis, consts, next) <- fold_left (fun acc b =>
       do '(phis, consts, next) <- acc;
       do '(ps, cs, next) <- build_phis vr blks next b;
       OK (phis ++ [ps], consts ++ cs, next)) (CFG.blks c) (OK ([], [], next));
  do '(bs, _) <- fold_left (fun acc '(b, ps) =>
       do '(bs, nobj) <- acc;
       do me <- bid_of blks (blk_id b);
       do '(sb, nobj) <- build_block funs vr blks consts ps nobj b;
       OK (PositiveMap.add me sb bs, nobj)) (combine (CFG.blks c) phis) (OK (PositiveMap.empty _, O));
  do params <- res_map (vreg_of vr) (df_args d);
  do entry <- bid_of blks (init c);
  let vty := fold_left (fun m '(_, r) => PositiveMap.add r I64 m) vr (PositiveMap.empty _) in
  let vty := fold_left (fun m '(_, r, _) => PositiveMap.add r I64 m) consts vty in
  (* icmp results are i1 *)
  let vty := fold_left (fun m '(i, ins, _) =>
               match i, ins with
               | IId x, INSTR_Op (OP_ICmp _ _ _ _ _) =>
                   match lookup_raw x vr with Some r => PositiveMap.add r I1 m | None => m end
               | _, _ => m
               end) (flat_map blk_code (CFG.blks c)) vty in
  let objs := repeat {| fo_size := 8; fo_align := 8 |} (count_allocas c) in
  OK (mkSFun params vty objs entry bs, map (fun '(r, n) => (n, raw_name r)) blks).

Definition build {opc} (p : CFG.mcfg dtyp) : res (sprog opc * names) :=
  if negb (supported p) then Error "unsupported program" else
  let funs := number 1 (map (fun d => dc_name (df_prototype d)) (m_definitions p)) in
  do fs <- res_map (build_fun funs) (m_definitions p);
  let prog := fold_left (fun m '((_, fn), (f, _)) => PositiveMap.add fn f m)
                (combine funs fs) (PositiveMap.empty _) in
  OK (prog, {| nm_funs := map (fun '(r, n) => (n, raw_name r)) funs;
              nm_blocks := map (fun '((_, fn), (_, bn)) => (fn, bn)) (combine funs fs) |}).

Definition fname_of (p : CFG.mcfg dtyp) (f : raw_id) : option fname :=
  lookup_raw f (number 1 (map (fun d => dc_name (df_prototype d)) (m_definitions p))).
