(** * Soundness obligations of DAG rewrite rules, and the proof obligations of a target. *)

From Stdlib Require Import ZArith List String Bool PArith.
From Stdlib Require Import FSets.FMapPositive.
From ITree Require Import ITree Eq.
From Vellvm Require Import Numeric.Integers.
From Vellvm.Codegen Require Import Sem.Events Sem.Word Sem.CMem Sem.FunSem IR.SDag IR.SDagSem
  ISel.Rewrite Target.Desc.
Import ListNotations ITreeNotations.
Local Open Scope itree_scope.
Open Scope Z_scope.

Section Defs.
  Context (T : TargetData).
  Abbreviation node := (snode (opc T)).
  Abbreviation dag := (sdag (opc T)).
  Abbreviation term := (sterm (opc T)).

  (** Nodes whose value depends only on their operands, the frame and the vregs read. *)
  Definition stable (n : node) : bool :=
    match n_op n with
    | SConst _ | SFrameIndex _ | SCopyFromReg _ | SBin _ | SSetcc _ | SCast _ => true
    | SMach o => pure_mach T o
    | _ => false
    end.

  Definition first_ty (d : dag) (n : node) : mvt :=
    match n_args n with a :: _ => node_ty T d a | [] => I64 end.

  (** The value of a stable node (what [eval_node] returns for it). *)
  Definition sval (objs : list fobj) (sp : Z) (d : dag) (ne regs : PositiveMap.tree Z) (n : node)
    : option Z :=
    match opt_all (map (fun a => PositiveMap.find a ne) (n_args n)) with
    | None => None
    | Some args =>
        match n_op n, args with
        | SFrameIndex i, [] => Some (norm 64 (sp - fo_off objs i))
        | SCopyFromReg r, [] => PositiveMap.find r regs
        | SMach o, _ => option_map unsigned (op_sem T o (map u64 args))
        | _, _ => sd_pure (first_ty d n) n args
        end
    end.

  (** Static well-formedness of one node: arities, normalised constants, and types for which
      every value the node produces is normalised. Removable nodes are total. *)
  Definition node_ok (n : node) : Prop :=
    match n_op n with
    | SConst c => n_args n = [] /\ 0 <= c < 2 ^ bits (n_ty n)
    | SFrameIndex _ => n_args n = [] /\ n_ty n = I64
    | SBin _ | SSetcc _ => List.length (n_args n) = 2%nat
    | SCast _ => List.length (n_args n) = 1%nat
    | SLoad m => 8 * Z.of_nat (mvt_bytes m) <= bits (n_ty n)
    | SCall _ => n_ty n = I64
    | SMach o =>
        n_ty n = I64 /\ (forall k sx off, ld_spec T o = Some (k, sx, off) -> (k <= 8)%nat) /\
        (pure_mach T o = true ->
         forall xs, List.length xs = List.length (n_args n) -> op_sem T o xs <> None)
    | SCopyFromReg _ | SCopyToReg _ | SStore _ => True
    end.

  (** Node environment [ne] consistent with [d] on the evaluated ids [S]: values present,
      normalised to the node type, and equal to [sval] for stable nodes. *)
  Definition inv (objs : list fobj) (sp : Z) (d : dag) (S : nid -> Prop)
    (ne regs : PositiveMap.tree Z) : Prop :=
    forall j, S j -> exists nj v,
      PositiveMap.find j (d_nodes d) = Some nj /\ PositiveMap.find j ne = Some v /\
      0 <= v < 2 ^ bits (n_ty nj) /\ (stable nj = true -> sval objs sp d ne regs nj = Some v).

  Definition closed (A : nid -> Prop) (look : nid -> option node) : Prop :=
    forall j nj a, A j -> look j = Some nj -> In a (n_args nj) -> A a.

  Fixpoint aux_ids (next : nid) (k : nat) : list nid :=
    match k with O => [] | S k => next :: aux_ids (Pos.succ next) k end.

  (** Auxiliary nodes: removable, well-formed, operands among [A] and earlier auxiliaries. *)
  Fixpoint aux_ok (P : node -> Prop) (A : nid -> Prop) (next : nid) (aux : list node) : Prop :=
    match aux with
    | [] => True
    | m :: aux =>
        (forall a, In a (n_args m) -> A a) /\ removable (pure_mach T) m = true /\
        node_ok m /\ P m /\ aux_ok P (fun j => A j \/ j = next) (Pos.succ next) aux
    end.

  Fixpoint aux_at (look : nid -> option node) (next : nid) (aux : list node) : Prop :=
    match aux with
    | [] => True
    | m :: aux => look next = Some m /\ aux_at look (Pos.succ next) aux
    end.

  (** The terminator of a block, as in [sd_block], after its nodes were evaluated. *)
  Definition eval_term (objs : list fobj) (sp : Z) (d : dag) (t : term) (ne : PositiveMap.tree Z)
    (st : sstate) : itree (CallC +' CgE) ((bid * sstate) + (i64 * cmem)) :=
    match t with
    | STRet v => x <- get ne v;; Ret (inr (u64 x, unmark_objs objs sp (s_mem st)))
    | STBr b => Ret (inl (b, st))
    | STBrCond c bt bf => x <- get ne c;; Ret (inl (if x =? 0 then bf else bt, st))
    | STBrCC c a b' bt bf =>
        x <- get ne a;; y <- get ne b';;
        Ret (inl (if eval_cond c (bits (node_ty T d a)) x y then bt else bf, st))
    | STMach o args bt bf =>
        xs <- of_opt "missing operand" (opt_all (map (fun a => PositiveMap.find a ne) args));;
        c <- of_opt "br_sem" (br_sem T o (map u64 xs));;
        Ret (inl (if c then bt else bf, st))
    end.

  (** The block tree of a DAG: its nodes in order, then its terminator. *)
  Definition dag_tree (e : env) (fcur : fname) (objs : list fobj) (sp : Z) (d : dag) (st : sstate)
    : itree (CallC +' CgE) ((bid * sstate) + (i64 * cmem)) :=
    '(ne, st') <- eval_nodes T e fcur objs sp d (d_order d) (PositiveMap.empty _) st;;
    eval_term objs sp d (d_term d) ne st'.

  (** [rule_sound T P r]: under the node invariant [P], a firing of [r] on node [n] whose
      operands [A] were already evaluated yields pure, total auxiliary nodes and a node [n']
      that, under any node environment consistent with the lookup, has the same tree as [n]
      (for a pure [n], the same value; for an effect node, the same effect). *)
  Definition rule_sound (P : node -> Prop) (r : rule (opc T)) : Prop :=
    forall look next n aux n' (A : nid -> Prop),
      r_fire r look next n = Some (aux, n') ->
      closed A look -> (forall j, A j -> (j < next)%positive) ->
      (forall j nj, A j -> look j = Some nj -> node_ok nj /\ P nj) ->
      (forall a, In a (n_args n) -> A a) -> node_ok n -> P n ->
      aux_ok P A next aux /\
      (forall a, In a (n_args n') -> A a \/ In a (aux_ids next (List.length aux))) /\
      node_ok n' /\ P n' /\ n_ty n' = n_ty n /\
      (forall r, n_op n' = SCopyFromReg r -> n' = n \/ exists j, A j /\ look j = Some n') /\
      (forall r, n_op n' = SCopyToReg r -> n' = n) /\
      (forall e fcur objs sp (d : dag) ne st,
         (forall j, A j -> PositiveMap.find j (d_nodes d) = look j) ->
         aux_at (fun j => PositiveMap.find j (d_nodes d)) next aux ->
         inv objs sp d (fun j => A j \/ In j (aux_ids next (List.length aux))) ne (s_regs st) ->
         eval_node T e fcur objs sp d ne st n' ≈ eval_node T e fcur objs sp d ne st n).

  (** The same for terminator rules, with a terminator invariant [PT]. *)
  Definition trule_sound (P : node -> Prop) (PT : term -> Prop) (tr : trule (opc T)) : Prop :=
    forall look next t aux t' (A : nid -> Prop),
      t_fire tr look next t = Some (aux, t') ->
      closed A look -> (forall j, A j -> (j < next)%positive) ->
      (forall j nj, A j -> look j = Some nj -> node_ok nj /\ P nj) ->
      (forall a, In a (term_args t) -> A a) -> PT t ->
      aux_ok P A next aux /\
      (forall a, In a (term_args t') -> A a \/ In a (aux_ids next (List.length aux))) /\
      PT t' /\
      (forall objs sp (d : dag) ne st,
         (forall j, A j -> PositiveMap.find j (d_nodes d) = look j) ->
         aux_at (fun j => PositiveMap.find j (d_nodes d)) next aux ->
         inv objs sp d (fun j => A j \/ In j (aux_ids next (List.length aux))) ne (s_regs st) ->
         eval_term objs sp d t' ne st ≈ eval_term objs sp d t ne st).

  (** No vreg is both read and written in a DAG. *)
  Definition rd_disjoint (d : dag) : Prop :=
    forall j k nj nk r, In j (d_order d) -> In k (d_order d) ->
      PositiveMap.find j (d_nodes d) = Some nj -> PositiveMap.find k (d_nodes d) = Some nk ->
      n_op nj = SCopyFromReg r -> n_op nk <> SCopyToReg r.

  (** The vregs a DAG reads hold values normalised to the reading node's type. *)
  Definition regs_ok (d : dag) (regs : PositiveMap.tree Z) : Prop :=
    forall j nj r v, In j (d_order d) -> PositiveMap.find j (d_nodes d) = Some nj ->
      n_op nj = SCopyFromReg r -> PositiveMap.find r regs = Some v -> 0 <= v < 2 ^ bits (n_ty nj).

  Definition dag_wf (P : node -> Prop) (PT : term -> Prop) (d : dag) : Prop :=
    wf_dag d = true /\
    (forall j n, In j (d_order d) -> PositiveMap.find j (d_nodes d) = Some n -> node_ok n /\ P n) /\
    PT (d_term d) /\ rd_disjoint d.

  (** The invariants under which the target's rules are sound: legal types, and only
      conditional branches the target legalizes. *)
  Definition P_legal (n : node) : Prop := legal_ty T (n_ty n) = true.
  Definition PT_legal (t : term) : Prop :=
    forall c a b bt bf, t = STBrCC c a b bt bf ->
      ops_legal T (mkDag (PositiveMap.empty _) [] t 1%positive) = true.

  Definition special_regs : list (preg T) := [sp T; ra T; zero T; tmp0 T; tmp1 T; tmp2 T].
End Defs.

(** What the generic proofs require of a target. *)
Record TargetProofs (T : TargetData) := {
  tp_lops_rules : Forall (rule_sound T (P_legal T)) (lops_rules T);
  tp_select_rules : Forall (rule_sound T (P_legal T)) (select_rules T);
  tp_lops_term : trule_sound T (P_legal T) (PT_legal T) (lops_term T);
  tp_select_term : trule_sound T (P_legal T) (PT_legal T) (select_term T);
  tp_alloc_nodup : NoDup (alloc_regs T);
  tp_alloc_saved : incl (alloc_regs T) (callee_saved T);
  tp_alloc_args : forall r, In r (alloc_regs T) -> ~ In r (arg_regs T);
  tp_saved_special : forall r, In r (callee_saved T) -> ~ In r (special_regs T);
  tp_args_special : forall r, In r (arg_regs T) -> ~ In r (special_regs T);
  tp_special_nodup : NoDup (special_regs T);
  tp_li_sem : forall o c, li_imm T o = Some c -> op_sem T o [] = Some (repr c);
  tp_li_imm : forall c, li_imm T (mk_li T c) = Some c;
  tp_addi : forall c o x, mk_addi T c = Some o -> op_sem T o [x] = Some (add x (repr c));
  tp_slli : forall n x, op_sem T (mk_slli T n) [x] = Some (shl x (repr n));
  tp_ld : forall c o, mk_ld T c = Some o -> ld_spec T o = Some (8%nat, false, c);
  tp_sd : forall c o, mk_sd T c = Some o -> st_spec T o = Some (8%nat, c);
  tp_bltu : forall x y, br_sem T (mk_bltu T) [x; y] = Some (ltu x y);
  tp_args_nodup : NoDup (arg_regs T);
  tp_ret_special : ~ In (ret_reg T) (special_regs T);
  tp_ret_saved : ~ In (ret_reg T) (callee_saved T);
  (* shortcut: only zero-extending loads of at most 8 bytes (RV64 has only [ld]); lift when
     sign-extending or narrow loads are selected. *)
  tp_ld_spec : forall o n sx off, ld_spec T o = Some (n, sx, off) -> sx = false /\ (0 < n <= 8)%nat;
  tp_st_pos : forall o n off, st_spec T o = Some (n, off) -> (0 < n)%nat }.

Lemma tp_alloc_special T (TP : TargetProofs T) r : In r (alloc_regs T) -> ~ In r (special_regs T).
Proof. intros H. apply (tp_saved_special T TP), (tp_alloc_saved T TP), H. Qed.

Lemma tp_li T (TP : TargetProofs T) c : op_sem T (mk_li T c) [] = Some (repr c).
Proof. apply (tp_li_sem T TP), (tp_li_imm T TP). Qed.
