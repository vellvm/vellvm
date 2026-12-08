(** * Semantics after the calling convention ([MAbi], pass 15) and after frame lowering
    ([MFrame], passes 16-17): a total register file is passed across calls. *)

From Stdlib Require Import ZArith List String Bool PArith.
From Stdlib Require Import FSets.FMapPositive.
From ITree Require Import ITree Eq.
From Vellvm Require Import Numeric.Integers.
From Vellvm.Codegen Require Import Sem.Events Sem.Word Sem.CMem Sem.FunSem IR.MIR Target.Desc.
Import ListNotations ITreeNotations.
Local Open Scope itree_scope.
Open Scope Z_scope.

Section Abi.
  Context (T : TargetData) (e : env).
  Abbreviation regfile := (preg T -> i64).
  Abbreviation mf := (mfun (opc T) (preg T)).
  Abbreviation mi := (minstr (opc T) (preg T)).

  Variant CallA : Type -> Type :=
  | AbiCall (f : fname) (rs : regfile) (m : cmem) : CallA (regfile * cmem).

  Definition rupd (rs : regfile) (r : preg T) (v : i64) : regfile :=
    fun x => if preg_eqb T x r then v else rs x.

  Definition is_callee_saved (r : preg T) : bool :=
    preg_eqb T r (sp T) || existsb (preg_eqb T r) (callee_saved T).

  (** Reads of the [zero] register give 0, as on the hardware. *)
  Definition rd (rs : regfile) (r : preg T) : i64 := if preg_eqb T r (zero T) then repr 0 else rs r.
  Lemma rd_nz rs r : r <> zero T -> rd rs r = rs r.
  Proof. unfold rd, preg_eqb. destruct (preg_eq T _ _); congruence. Qed.
  Definition rget_all (rs : regfile) (l : list (preg T)) : list i64 := map (rd rs) l.

  (** Pure, load and store instructions, shared by both levels; memory access is a parameter. *)
  Definition exec_op (rs : regfile) (o : opc T) (d : preg T) (ss : list (preg T))
    : itree (CallA +' CgE) regfile :=
    v <- of_opt "op_sem" (op_sem T o (rget_all rs ss));; Ret (rupd rs d v).

  Definition branch (rs : regfile) (t : mterm (opc T) (preg T)) : itree (CallA +' CgE) bid :=
    match t with
    | MJmp b => Ret b
    | MBr o ss bt bf => c <- of_opt "br_sem" (br_sem T o (rget_all rs ss));; Ret (if c then bt else bf)
    | _ => fail "not a branch"
    end.

  (** ** [MAbi]: abstract slots, [cm_acc]-checked memory, [enter] at function entry. *)
  Record astate := mkAS { as_regs : regfile; as_slots : nat -> option i64; as_mem : cmem }.

  Definition abi_instr (fn : fname) (f : mf) (sp0 : Z) (st : astate) (i : mi)
    : itree (CallA +' CgE) astate :=
    let rs := as_regs st in
    match i with
    | MOp o d ss => rs' <- exec_op rs o d ss;; Ret (mkAS rs' (as_slots st) (as_mem st))
    | MCopy d s => Ret (mkAS (rupd rs d (rd rs s)) (as_slots st) (as_mem st))
    | MFrameAddr d k => Ret (mkAS (rupd rs d (repr (sp0 - fo_off (mf_objs f) k))) (as_slots st) (as_mem st))
    | MLoad o d b =>
        match ld_spec T o with
        | Some (n, sx, off) =>
            x <- of_opt_ub "load" (load (as_mem st) (unsigned (add (rd rs b) (repr off))) n);;
            Ret (mkAS (rupd rs d (if sx then sign_ext (8 * Z.of_nat n) (repr x) else repr x))
                      (as_slots st) (as_mem st))
        | None => fail "not a load"
        end
    | MStore o s b =>
        match st_spec T o with
        | Some (n, off) =>
            m' <- of_opt_ub "store" (store (as_mem st) (unsigned (add (rd rs b) (repr off))) n (unsigned (rd rs s)));;
            Ret (mkAS rs (as_slots st) m')
        | None => fail "not a store"
        end
    | MSlotLoad d k => v <- of_opt "unset slot" (as_slots st k);; Ret (mkAS (rupd rs d v) (as_slots st) (as_mem st))
    | MSlotStore s k =>
        Ret (mkAS rs (fun j => if Nat.eqb j k then Some (rd rs s) else as_slots st j) (as_mem st))
    | MCallP g site =>
        let rs1 := rupd (rupd rs (sp T) (repr (sp0 - fsz e fn))) (ra T) (ra_of e fn site) in
        '(rs', m') <- trigger (AbiCall g rs1 (as_mem st));;
        Ret (mkAS (fun r => if is_callee_saved r then rs r else rs' r) (as_slots st) m')
    | MCall _ _ _ => fail "MCall after call lowering"
    end.

  Fixpoint abi_body fn f sp0 (st : astate) (l : list mi) : itree (CallA +' CgE) astate :=
    match l with [] => Ret st | i :: l => st' <- abi_instr fn f sp0 st i;; abi_body fn f sp0 st' l end.

  Definition abi_block (fn : fname) (f : mf) (sp0 : Z) (_ cur : bid) (st : astate)
    : itree (CallA +' CgE) ((bid * astate) + (regfile * cmem)) :=
    b <- of_opt "missing block" (PositiveMap.find cur (mf_blocks f));;
    match mb_phis b with [] => Ret tt | _ => fail "phi after phi elimination" end;;
    st <- abi_body fn f sp0 st (mb_body b);;
    match mb_term b with
    | MRetP => Ret (inr (as_regs st, unmark_objs (mf_objs f) sp0 (as_mem st)))
    | MOom => oom "out of stack"
    | t => nxt <- branch (as_regs st) t;; Ret (inl (nxt, st))
    end.

  Definition abi_fun (fn : fname) (f : mf) (rs : regfile) (m : cmem)
    : itree (CallA +' CgE) (regfile * cmem) :=
    let sp0 := unsigned (rs (sp T)) in
    m1 <- enter e fn (mf_objs f) sp0 m;;
    run_cfg (abi_block fn f sp0) (mf_entry f) (mkAS rs (fun _ => None) m1).

  Definition link_abi (body : fname -> regfile -> cmem -> itree (CallA +' CgE) (regfile * cmem))
    : CallA ~> itree CgE :=
    mrec (fun _ c => match c with AbiCall g rs m => body g rs m end).

  Definition abi_prog (p : PositiveMap.tree mf) : CallA ~> itree CgE :=
    link_abi (fun fn rs m => f <- of_opt "unknown function" (PositiveMap.find fn p);; abi_fun fn f rs m).

  (** ** [MFrame]: registers and memory bytes only; accesses must stay inside the stack. *)
  Definition in_stack (a : Z) (n : nat) : bool := (stk_limit e <=? a) && (a + Z.of_nat n <=? stk_top e).

  Record fstate := mkFS { fs_regs : regfile; fs_mem : cmem }.

  Definition frm_instr (fn : fname) (st : fstate) (i : mi) : itree (CallA +' CgE) fstate :=
    let rs := fs_regs st in
    match i with
    | MOp o d ss => rs' <- exec_op rs o d ss;; Ret (mkFS rs' (fs_mem st))
    | MCopy d s => Ret (mkFS (rupd rs d (rd rs s)) (fs_mem st))
    | MLoad o d b =>
        match ld_spec T o with
        | Some (n, sx, off) =>
            let a := unsigned (add (rd rs b) (repr off)) in
            if in_stack a n then
              let x := peek (fs_mem st) a n in
              Ret (mkFS (rupd rs d (if sx then sign_ext (8 * Z.of_nat n) (repr x) else repr x)) (fs_mem st))
            else fail "load outside the stack"
        | None => fail "not a load"
        end
    | MStore o s b =>
        match st_spec T o with
        | Some (n, off) =>
            let a := unsigned (add (rd rs b) (repr off)) in
            if in_stack a n then Ret (mkFS rs (poke (fs_mem st) a n (unsigned (rd rs s))))
            else fail "store outside the stack"
        | None => fail "not a store"
        end
    | MCallP g site =>
        '(rs', m') <- trigger (AbiCall g (rupd rs (ra T) (ra_of e fn site)) (fs_mem st));;
        Ret (mkFS rs' m')
    | _ => fail "pseudo instruction after frame lowering"
    end.

  Fixpoint frm_body fn (st : fstate) (l : list mi) : itree (CallA +' CgE) fstate :=
    match l with [] => Ret st | i :: l => st' <- frm_instr fn st i;; frm_body fn st' l end.

  Lemma frm_body_app fn l1 l2 : forall st,
    frm_body fn st (l1 ++ l2) ≅ ITree.bind (frm_body fn st l1) (fun st' => frm_body fn st' l2).
  Proof.
    induction l1 as [|i l1 IH]; intros st; cbn [frm_body app]; [now rewrite bind_ret_l|].
    rewrite bind_bind. eapply eqit_bind'; [reflexivity|]. intros ? ? <-; apply IH.
  Qed.

  (** [ra0], [sp0]: the values of [ra] and [sp] at entry, which a return must restore. *)
  Definition frm_block (fn : fname) (f : mf) (ra0 sp0 : i64) (_ cur : bid) (st : fstate)
    : itree (CallA +' CgE) ((bid * fstate) + (regfile * cmem)) :=
    b <- of_opt "missing block" (PositiveMap.find cur (mf_blocks f));;
    match mb_phis b with [] => Ret tt | _ => fail "phi after phi elimination" end;;
    st <- frm_body fn st (mb_body b);;
    match mb_term b with
    | MRetP =>
        if eq (fs_regs st (ra T)) ra0 && eq (fs_regs st (sp T)) sp0
        then Ret (inr (fs_regs st, fs_mem st)) else fail "return with a clobbered ra or sp"
    | MOom => oom "out of stack"
    | t => nxt <- branch (fs_regs st) t;; Ret (inl (nxt, st))
    end.

  Definition frm_fun (fn : fname) (f : mf) (rs : regfile) (m : cmem) : itree (CallA +' CgE) (regfile * cmem) :=
    run_cfg (frm_block fn f (rs (ra T)) (rs (sp T))) (mf_entry f) (mkFS rs m).

  Definition frm_prog (p : PositiveMap.tree mf) : CallA ~> itree CgE :=
    link_abi (fun fn rs m => f <- of_opt "unknown function" (PositiveMap.find fn p);; frm_fun fn f rs m).
End Abi.
