(** * Semantics of SelectionDAG functions. *)

From Stdlib Require Import ZArith List String Bool PArith.
From Stdlib Require Import FSets.FMapPositive.
From ITree Require Import ITree Eq.
From Vellvm Require Import Numeric.Integers.
From Vellvm.Codegen Require Import Sem.Events Sem.Word Sem.CMem Sem.FunSem IR.SDag Target.Desc.
Import ListNotations ITreeNotations.
Local Open Scope itree_scope.
Open Scope Z_scope.

Definition eval_bin (o : sbinop) (w a b : Z) : Z :=
  norm w match o with
  | SAdd => a + b | SSub => a - b | SMul => a * b
  | SAnd => Z.land a b | SOr => Z.lor a b | SXor => Z.lxor a b
  | SShl => Z.shiftl a (b mod w) | SSrl => Z.shiftr a (b mod w)
  | SSra => Z.shiftr (sgn w a) (b mod w)
  | SUDiv => if b =? 0 then -1 else a / b
  | SSDiv => if b =? 0 then -1 else Z.quot (sgn w a) (sgn w b)
  | SURem => if b =? 0 then a else a mod b
  | SSRem => if b =? 0 then sgn w a else Z.rem (sgn w a) (sgn w b)
  end.

Definition eval_cond (c : scond) (w a b : Z) : bool :=
  match c with
  | CEq => a =? b | CNe => negb (a =? b)
  | CSlt => sgn w a <? sgn w b | CSle => sgn w a <=? sgn w b
  | CSgt => sgn w b <? sgn w a | CSge => sgn w b <=? sgn w a
  | CUlt => a <? b | CUle => a <=? b | CUgt => b <? a | CUge => b <=? a
  end.

Definition b2z (b : bool) : Z := if b then 1 else 0.

Definition eval_cast (k : scast) (from to : Z) (a : Z) : Z :=
  match k with
  | CZext => norm to a
  | CSext => norm to (sgn from a)
  | CTrunc => norm to a
  end.

(** Total, environment-free nodes. [tya] is the type of the first operand. *)
Definition sd_pure {opc} (tya : mvt) (n : snode opc) (args : list Z) : option Z :=
  match n_op n, args with
  | SConst c, [] => Some (norm (bits (n_ty n)) c)
  | SBin o, [a; b] => Some (eval_bin o (bits (n_ty n)) a b)
  | SSetcc c, [a; b] => Some (b2z (eval_cond c (bits tya) a b))
  | SCast k, [a] => Some (eval_cast k (bits tya) (bits (n_ty n)) a)
  | _, _ => None
  end.

Fixpoint opt_all {A} (l : list (option A)) : option (list A) :=
  match l with
  | [] => Some []
  | Some x :: l => option_map (cons x) (opt_all l)
  | None :: _ => None
  end.

Definition u64 (x : Z) : i64 := repr x.

Section Sem.
  Context (T : TargetData) (e : env).
  Abbreviation sdag := (sdag (opc T)).
  Abbreviation snode := (snode (opc T)).

  Record sstate := mkSt { s_regs : PositiveMap.tree Z; s_mem : cmem }.

  Definition node_ty (d : sdag) (i : nid) : mvt :=
    match PositiveMap.find i (d_nodes d) with Some n => n_ty n | None => I64 end.

  Definition mach_eval (o : opc T) (args : list Z) (m : cmem) : itree (CallC +' CgE) (Z * cmem) :=
    match ld_spec T o, st_spec T o, args with
    | Some (n, sx, off), _, [a] =>
        v <- of_opt_ub "load" (load m (unsigned (add (u64 a) (repr off))) n);;
        Ret (if sx then norm 64 (sgn (8 * Z.of_nat n) v) else v, m)
    | None, Some (n, off), [v; a] =>
        m' <- of_opt_ub "store" (store m (unsigned (add (u64 a) (repr off))) n v);;
        Ret (0, m')
    | None, None, _ =>
        r <- of_opt "op_sem" (op_sem T o (map u64 args));;
        Ret (unsigned r, m)
    | _, _, _ => fail "mach_eval: bad operands"
    end.

  (** One node: returns its value and the new state. *)
  Definition eval_node (fcur : fname) (objs : list fobj) (sp : Z) (d : sdag)
    (ne : PositiveMap.tree Z) (st : sstate) (n : snode) : itree (CallC +' CgE) (Z * sstate) :=
    args <- of_opt "missing operand" (opt_all (map (fun a => PositiveMap.find a ne) (n_args n)));;
    let tya := match n_args n with a :: _ => node_ty d a | [] => I64 end in
    match n_op n, args with
    | SFrameIndex i, [] => Ret (norm 64 (sp - fo_off objs i), st)
    | SCopyFromReg r, [] =>
        v <- of_opt "unset vreg" (PositiveMap.find r (s_regs st));; Ret (v, st)
    | SCopyToReg r, [v] => Ret (0, mkSt (PositiveMap.add r v (s_regs st)) (s_mem st))
    | SLoad, [a] =>
        v <- of_opt_ub "load" (load (s_mem st) a (mvt_bytes (n_ty n)));; Ret (v, st)
    | SStore, [v; a] =>
        m' <- of_opt_ub "store" (store (s_mem st) a (mvt_bytes (node_ty d (hd 1%positive (n_args n)))) v);;
        Ret (0, mkSt (s_regs st) m')
    | SCall f, args =>
        '(r, m') <- trigger (CCall f (map u64 args) (s_mem st) (sp - fsz e fcur));;
        Ret (unsigned r, mkSt (s_regs st) m')
    | SMach o, args =>
        '(v, m') <- mach_eval o args (s_mem st);; Ret (v, mkSt (s_regs st) m')
    | _, _ =>
        v <- of_opt "ill-formed node" (sd_pure tya n args);; Ret (v, st)
    end.

  Fixpoint eval_nodes fcur objs sp (d : sdag) (l : list nid) (ne : PositiveMap.tree Z) (st : sstate)
    : itree (CallC +' CgE) (PositiveMap.tree Z * sstate) :=
    match l with
    | [] => Ret (ne, st)
    | i :: l =>
        n <- of_opt "missing node" (PositiveMap.find i (d_nodes d));;
        '(v, st') <- eval_node fcur objs sp d ne st n;;
        eval_nodes fcur objs sp d l (PositiveMap.add i v ne) st'
    end.

  Lemma eval_nodes_app fcur objs sp d l1 l2 ne st :
    eval_nodes fcur objs sp d (l1 ++ l2) ne st ≅
    ITree.bind (eval_nodes fcur objs sp d l1 ne st) (fun x => eval_nodes fcur objs sp d l2 (fst x) (snd x)).
  Proof.
    revert ne st. induction l1 as [|i l1 IH]; intros ne st; cbn [eval_nodes app].
    - now rewrite bind_ret_l.
    - rewrite bind_bind. eapply eqit_bind; [reflexivity|]. intros n.
      rewrite bind_bind. eapply eqit_bind; [reflexivity|]. intros [v st']. apply IH.
  Qed.

  Definition get (ne : PositiveMap.tree Z) (i : nid) : itree (CallC +' CgE) Z :=
    of_opt "missing operand" (PositiveMap.find i ne).

  (** Parallel phi assignment on entry from [pred]. *)
  Definition phi_assign (pred : bid) (phis : list (vreg * list (bid * vreg))) (regs : PositiveMap.tree Z)
    : option (PositiveMap.tree Z) :=
    match opt_all (map (fun '(x, args) =>
            match find (fun '(p, _) => Pos.eqb p pred) args with
            | Some (_, r) => option_map (fun v => (x, v)) (PositiveMap.find r regs)
            | None => None
            end) phis) with
    | Some vs => Some (fold_left (fun rs '(x, v) => PositiveMap.add x v rs) vs regs)
    | None => None
    end.

  Definition sd_block (fcur : fname) (f : sfun (opc T)) (sp : Z) (pred cur : bid) (st : sstate)
    : itree (CallC +' CgE) ((bid * sstate) + (i64 * cmem)) :=
    b <- of_opt "missing block" (PositiveMap.find cur (sf_blocks f));;
    regs <- of_opt "phi" (phi_assign pred (sb_phis b) (s_regs st));;
    let d := sb_dag b in
    '(ne, st) <- eval_nodes fcur (sf_objs f) sp d (d_order d) (PositiveMap.empty _) (mkSt regs (s_mem st));;
    match d_term d with
    | STRet v => x <- get ne v;; Ret (inr (u64 x, unmark_objs (sf_objs f) sp (s_mem st)))
    | STBr b => Ret (inl (b, st))
    | STBrCond c bt bf => x <- get ne c;; Ret (inl (if x =? 0 then bf else bt, st))
    | STBrCC c a b' bt bf =>
        x <- get ne a;; y <- get ne b';;
        Ret (inl (if eval_cond c (bits (node_ty d a)) x y then bt else bf, st))
    | STMach o args bt bf =>
        xs <- of_opt "missing operand" (opt_all (map (fun a => PositiveMap.find a ne) args));;
        c <- of_opt "br_sem" (br_sem T o (map u64 xs));;
        Ret (inl (if c then bt else bf, st))
    end.

  Fixpoint bind_params (ps : list vreg) (vs : list i64) (regs : PositiveMap.tree Z) : option (PositiveMap.tree Z) :=
    match ps, vs with
    | [], [] => Some regs
    | p :: ps, v :: vs => bind_params ps vs (PositiveMap.add p (unsigned v) regs)
    | _, _ => None
    end.

  Definition sd_fun (p : sprog (opc T)) : fbody :=
    fun fn args m sp =>
      f <- of_opt "unknown function" (PositiveMap.find fn p);;
      m1 <- enter e fn (sf_objs f) sp m;;
      regs <- of_opt "arity" (bind_params (sf_params f) args (PositiveMap.empty _));;
      run_cfg (sd_block fn f sp) (sf_entry f) (mkSt regs m1).

  Definition sd_prog (p : sprog (opc T)) : CallC ~> itree CgE := link (sd_fun p).

  (** One function on its own: [sd_fun] only looks its own name up. *)
  Definition sd_one (fn : fname) (f : sfun (opc T)) := sd_fun (PositiveMap.add fn f (PositiveMap.empty _)) fn.

  Lemma sd_fun_one p fn f args m s :
    PositiveMap.find fn p = Some f -> sd_fun p fn args m s = sd_one fn f args m s.
  Proof. intros H. unfold sd_one, sd_fun. now rewrite H, PositiveMap.gss. Qed.
End Sem.
