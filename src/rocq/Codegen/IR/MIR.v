(** * Machine IR: per-block instruction lists over registers [R] (vregs, then pregs). *)

From Stdlib Require Import ZArith List String Bool PArith.
From Stdlib Require Import FSets.FMapPositive.
From ITree Require Import ITree Eq.
From Vellvm Require Import Numeric.Integers.
From Vellvm.Codegen Require Import Sem.Events Sem.Word Sem.CMem Sem.FunSem Target.Desc.
Import ListNotations ITreeNotations.
Local Open Scope itree_scope.
Open Scope Z_scope.

Inductive minstr (opc R : Type) :=
| MOp (o : opc) (d : R) (ss : list R) | MCopy (d s : R) | MFrameAddr (d : R) (i : nat)
| MLoad (o : opc) (d base : R) | MStore (o : opc) (s base : R)
| MSlotLoad (d : R) (slot : nat) | MSlotStore (s : R) (slot : nat)
| MCall (d : R) (f : fname) (args : list R)
| MCallP (f : fname) (site : positive).
Arguments MOp {opc R}. Arguments MCopy {opc R}. Arguments MFrameAddr {opc R}.
Arguments MLoad {opc R}. Arguments MStore {opc R}. Arguments MSlotLoad {opc R}.
Arguments MSlotStore {opc R}. Arguments MCall {opc R}. Arguments MCallP {opc R}.

Inductive mterm (opc R : Type) :=
| MRet (r : R) | MJmp (b : bid) | MBr (o : opc) (ss : list R) (bt bf : bid) | MRetP | MOom.
Arguments MRet {opc R}. Arguments MJmp {opc R}. Arguments MBr {opc R}.
Arguments MRetP {opc R}. Arguments MOom {opc R}.

Record mblock opc R := mkMBlock {
  mb_phis : list (R * list (bid * R)); mb_body : list (minstr opc R); mb_term : mterm opc R }.
Arguments mkMBlock {opc R}. Arguments mb_phis {opc R}. Arguments mb_body {opc R}. Arguments mb_term {opc R}.

Record mfun opc R := mkMFun {
  mf_params : list R; mf_objs : list fobj; mf_nslots : nat;
  mf_entry : bid; mf_blocks : PositiveMap.tree (mblock opc R) }.
Arguments mkMFun {opc R}. Arguments mf_params {opc R}. Arguments mf_objs {opc R}.
Arguments mf_nslots {opc R}. Arguments mf_entry {opc R}. Arguments mf_blocks {opc R}.

Definition mprog opc R := PositiveMap.tree (mfun opc R).

Section Syntax.
  Context {opc R : Type}.

  Definition instr_defs (i : minstr opc R) : list R :=
    match i with
    | MOp _ d _ | MCopy d _ | MFrameAddr d _ | MLoad _ d _ | MSlotLoad d _ | MCall d _ _ => [d]
    | _ => []
    end.

  Definition instr_uses (i : minstr opc R) : list R :=
    match i with
    | MOp _ _ ss => ss | MCopy _ s => [s] | MLoad _ _ b => [b] | MStore _ s b => [s; b]
    | MSlotStore s _ => [s] | MCall _ _ args => args
    | _ => []
    end.

  Definition term_uses (t : mterm opc R) : list R :=
    match t with MRet r => [r] | MBr _ ss _ _ => ss | _ => [] end.

  Definition mterm_succs (t : mterm opc R) : list bid :=
    match t with MJmp b => [b] | MBr _ _ bt bf => [bt; bf] | _ => [] end.

  Definition map_instr {R'} (s : R -> R') (i : minstr opc R) : minstr opc R' :=
    match i with
    | MOp o d ss => MOp o (s d) (map s ss) | MCopy d x => MCopy (s d) (s x)
    | MFrameAddr d k => MFrameAddr (s d) k | MLoad o d b => MLoad o (s d) (s b)
    | MStore o x b => MStore o (s x) (s b) | MSlotLoad d k => MSlotLoad (s d) k
    | MSlotStore x k => MSlotStore (s x) k | MCall d f args => MCall (s d) f (map s args)
    | MCallP f site => MCallP f site
    end.

  Definition map_term {R'} (s : R -> R') (t : mterm opc R) : mterm opc R' :=
    match t with
    | MRet r => MRet (s r) | MJmp b => MJmp b | MBr o ss bt bf => MBr o (map s ss) bt bf
    | MRetP => MRetP | MOom => MOom
    end.

  Definition map_block {R'} (s : R -> R') (b : mblock opc R) : mblock opc R' :=
    mkMBlock (map (fun '(d, args) => (s d, map (fun '(p, r) => (p, s r)) args)) (mb_phis b))
             (map (map_instr s) (mb_body b)) (map_term s (mb_term b)).

  Definition map_fun {R'} (s : R -> R') (f : mfun opc R) : mfun opc R' :=
    mkMFun (map s (mf_params f)) (mf_objs f) (mf_nslots f) (mf_entry f)
           (PositiveMap.map (map_block s) (mf_blocks f)).

  Definition fun_blocks (f : mfun opc R) : list (bid * mblock opc R) := PositiveMap.elements (mf_blocks f).

  Definition max_bid (f : mfun opc R) : bid := fold_left Pos.max (map fst (fun_blocks f)) 1%positive.

  Definition preds (f : mfun opc R) (b : bid) : list bid :=
    map fst (filter (fun '(_, blk) => existsb (Pos.eqb b) (mterm_succs (mb_term blk))) (fun_blocks f)).
End Syntax.

(** ** Semantics before the calling convention (abstract call convention, abstract slots). *)
Section Sem.
  Context (T : TargetData) (e : env).
  Context {R : Type} (Reqb : R -> R -> bool).

  Record mstate := mkMS { ms_regs : R -> option i64; ms_slots : nat -> option i64; ms_mem : cmem }.

  Definition upd (rs : R -> option i64) (r : R) (v : i64) : R -> option i64 :=
    fun x => if Reqb x r then Some v else rs x.
  Definition set_reg (st : mstate) r v := mkMS (upd (ms_regs st) r v) (ms_slots st) (ms_mem st).

  Definition rd (st : mstate) (r : R) : itree (CallC +' CgE) i64 :=
    of_opt "unset register" (ms_regs st r).
  Lemma rd_some st r w : ms_regs st r = Some w -> rd st r = Ret w.
  Proof. unfold rd. now intros ->. Qed.

  Fixpoint rds (st : mstate) (rs : list R) : itree (CallC +' CgE) (list i64) :=
    match rs with [] => Ret [] | r :: rs => v <- rd st r;; vs <- rds st rs;; Ret (v :: vs) end.

  Definition exec_instr (fn : fname) (f : mfun (opc T) R) (sp : Z) (st : mstate) (i : minstr (opc T) R)
    : itree (CallC +' CgE) mstate :=
    match i with
    | MOp o d ss =>
        vs <- rds st ss;; v <- of_opt "op_sem" (op_sem T o vs);; Ret (set_reg st d v)
    | MCopy d s => v <- rd st s;; Ret (set_reg st d v)
    | MFrameAddr d k => Ret (set_reg st d (repr (sp - fo_off (mf_objs f) k)))
    | MLoad o d b =>
        a <- rd st b;;
        match ld_spec T o with
        | Some (n, sx, off) =>
            x <- of_opt_ub "load" (load (ms_mem st) (unsigned (add a (repr off))) n);;
            Ret (set_reg st d (if sx then sign_ext (8 * Z.of_nat n) (repr x) else repr x))
        | None => fail "not a load"
        end
    | MStore o s b =>
        x <- rd st s;; a <- rd st b;;
        match st_spec T o with
        | Some (n, off) =>
            m' <- of_opt_ub "store" (store (ms_mem st) (unsigned (add a (repr off))) n (unsigned x));;
            Ret (mkMS (ms_regs st) (ms_slots st) m')
        | None => fail "not a store"
        end
    | MSlotLoad d k => v <- of_opt "unset slot" (ms_slots st k);; Ret (set_reg st d v)
    | MSlotStore s k =>
        v <- rd st s;;
        Ret (mkMS (ms_regs st) (fun j => if Nat.eqb j k then Some v else ms_slots st j) (ms_mem st))
    | MCall d g args =>
        vs <- rds st args;;
        '(r, m') <- trigger (CCall g vs (ms_mem st) (sp - fsz e fn));;
        Ret (set_reg (mkMS (ms_regs st) (ms_slots st) m') d r)
    | MCallP _ _ => fail "MCallP before call lowering"
    end.

  Fixpoint exec_body fn f sp (st : mstate) (l : list (minstr (opc T) R)) : itree (CallC +' CgE) mstate :=
    match l with
    | [] => Ret st
    | i :: l => st' <- exec_instr fn f sp st i;; exec_body fn f sp st' l
    end.

  Lemma exec_body_app fn f sp l1 l2 : forall st,
    exec_body fn f sp st (l1 ++ l2) ≅ ITree.bind (exec_body fn f sp st l1) (fun st' => exec_body fn f sp st' l2).
  Proof.
    induction l1 as [|i l1 IH]; intros st; cbn [exec_body app]; [now rewrite bind_ret_l|].
    rewrite bind_bind. eapply eqit_bind'; [reflexivity|]. intros ? ? <-; apply IH.
  Qed.

  Definition phi_move (pred : bid) (phis : list (R * list (bid * R))) (st : mstate)
    : itree (CallC +' CgE) mstate :=
    vs <- ITree.map (@rev _) (fold_left (fun acc '(d, args) =>
            l <- acc;;
            match find (fun '(p, _) => Pos.eqb p pred) args with
            | Some (_, r) => v <- rd st r;; Ret ((d, v) :: l)
            | None => fail "phi: no argument for predecessor"
            end) phis (Ret []));;
    Ret (fold_left (fun st '(d, v) => set_reg st d v) vs st).

  Definition mir_block (fn : fname) (f : mfun (opc T) R) (sp : Z) (pred cur : bid) (st : mstate)
    : itree (CallC +' CgE) ((bid * mstate) + (i64 * cmem)) :=
    b <- of_opt "missing block" (PositiveMap.find cur (mf_blocks f));;
    st <- phi_move pred (mb_phis b) st;;
    st <- exec_body fn f sp st (mb_body b);;
    match mb_term b with
    | MRet r => v <- rd st r;; Ret (inr (v, unmark_objs (mf_objs f) sp (ms_mem st)))
    | MJmp b => Ret (inl (b, st))
    | MBr o ss bt bf =>
        vs <- rds st ss;; c <- of_opt "br_sem" (br_sem T o vs);; Ret (inl (if c then bt else bf, st))
    | MRetP | MOom => fail "unexpected terminator"
    end.

  Fixpoint bind_regs (ps : list R) (vs : list i64) (rs : R -> option i64) : option (R -> option i64) :=
    match ps, vs with
    | [], [] => Some rs
    | p :: ps, v :: vs => bind_regs ps vs (upd rs p v)
    | _, _ => None
    end.

  Definition mir_fun (fn : fname) (f : mfun (opc T) R) (args : list i64) (m : cmem) (sp : Z)
    : itree (CallC +' CgE) (i64 * cmem) :=
    m1 <- enter e fn (mf_objs f) sp m;;
    rs <- of_opt "arity" (bind_regs (mf_params f) args (fun _ => None));;
    run_cfg (mir_block fn f sp) (mf_entry f) (mkMS rs (fun _ => None) m1).

  Definition mir_prog (p : mprog (opc T) R) : CallC ~> itree CgE :=
    link (fun fn args m sp =>
            f <- of_opt "unknown function" (PositiveMap.find fn p);; mir_fun fn f args m sp).
End Sem.
