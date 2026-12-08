(** * Symbolic execution of the generated Sail RV64 model.

    [xexec] is [sail_exec] that keeps [ExtraOutcome] (exceptions and early returns) as a
    result instead of an error, so that it commutes with both [iMon_bind] and [try_catch].
    The tactic [xrun] steps [xexec m s] in the goal: weak-head reduction of [m] with
    [iMon_bind], [try_catch] and the functions in [xstop] kept folded, then one rewrite. *)

From Stdlib Require Import ZArith String.
From Ltac2 Require Ltac2.
From stdpp Require bitvector.definitions.
Require SailStdpp.ConcurrencyInterfaceV2 SailStdpp.ConcurrencyInterfaceBuiltinsV2.
Require Riscv.rv64d_types Riscv.rv64d.
From Vellvm.Codegen Require Import Sail.Run RISCV.SailInst.

Module T := Riscv.rv64d_types.
Module I := Riscv.rv64d_types.Interface.

(** stdpp seals the bitvector operations; the model computes with them on concrete data. *)
#[global] Transparent stdpp.bitvector.definitions.Z_to_bv
  stdpp.bitvector.definitions.bv_0 stdpp.bitvector.definitions.bv_succ
  stdpp.bitvector.definitions.bv_pred stdpp.bitvector.definitions.bv_add
  stdpp.bitvector.definitions.bv_sub stdpp.bitvector.definitions.bv_opp
  stdpp.bitvector.definitions.bv_mul stdpp.bitvector.definitions.bv_divu
  stdpp.bitvector.definitions.bv_modu stdpp.bitvector.definitions.bv_divs
  stdpp.bitvector.definitions.bv_quots stdpp.bitvector.definitions.bv_mods
  stdpp.bitvector.definitions.bv_rems stdpp.bitvector.definitions.bv_shiftl
  stdpp.bitvector.definitions.bv_shiftr stdpp.bitvector.definitions.bv_ashiftr
  stdpp.bitvector.definitions.bv_or stdpp.bitvector.definitions.bv_and
  stdpp.bitvector.definitions.bv_xor stdpp.bitvector.definitions.bv_not
  stdpp.bitvector.definitions.bv_zero_extend stdpp.bitvector.definitions.bv_sign_extend
  stdpp.bitvector.definitions.bv_extract stdpp.bitvector.definitions.bv_concat
  stdpp.bitvector.definitions.bv_add_Z stdpp.bitvector.definitions.bv_sub_Z
  stdpp.bitvector.definitions.bv_mul_Z stdpp.bitvector.definitions.bool_to_bv
  stdpp.bitvector.definitions.bv_to_bits.

Section X.
  Context {E : Type}.
  Local Abbreviation M R := (I.iMon (fun _ => E) R).

  Inductive xres (R : Type) := XDone (x : R) (s : RV.sstate) | XExc (e : E) (s : RV.sstate) | XErr (msg : string).
  Arguments XDone {R}. Arguments XExc {R}. Arguments XErr {R}.

  Fixpoint xexec {R} (m : M R) (s : RV.sstate) : xres R :=
    match m with
    | I.Ret x => XDone x s
    | I.Next o k =>
        match o in I.outcome _ U return (U -> M R) -> xres R with
        | I.ExtraOutcome e => fun _ => XExc e s
        | o => fun k => match RV.h_out o s with RV.SDone x s' => xexec (k x) s' | RV.SErr m => XErr m end
        end k
    end.

  Definition xbind {R U} (r : xres R) (f : R -> M U) : xres U :=
    match r with XDone x s => xexec (f x) s | XExc e s => XExc e s | XErr m => XErr m end.

  Lemma xexec_bind {R U} (m : M R) (f : R -> M U) s :
    xexec (I.iMon_bind m f) s = xbind (xexec m s) f.
  Proof.
    revert s. induction m as [x | V o k IH]; intros s; [reflexivity|].
    destruct o; cbn; try destruct (RV.h_out _ s); auto.
  Qed.

  Lemma sail_exec_xexec {R} (m : M R) s :
    RV.sail_exec m s =
    match xexec m s with XDone x s => RV.SDone x s | XExc _ _ => RV.SErr "uncaught exception" | XErr m => RV.SErr m end.
  Proof.
    revert s. induction m as [x | V o k IH]; intros s; [reflexivity|].
    destruct o; cbn; auto.
  Qed.
End X.
Arguments XDone {E R}. Arguments XExc {E R}. Arguments XErr {E R}.

Definition xcatch {E1 E2 R} (r : @xres E1 R) (h : E1 -> I.iMon (fun _ => E2) R) : @xres E2 R :=
  match r with XDone x s => XDone x s | XExc e s => xexec (h e) s | XErr m => XErr m end.

Lemma xexec_try_catch {E1 E2 R} (m : I.iMon (fun _ => E1) R) (h : E1 -> I.iMon (fun _ => E2) R) s :
  xexec (T.Defs.try_catch m h) s = xcatch (xexec m s) h.
Proof.
  revert s. induction m as [x | V o k IH]; intros s; [reflexivity|].
  destruct o; cbn; try destruct (RV.h_out _ s); auto.
Qed.

(** One outcome, for every outcome but [ExtraOutcome]. *)
Lemma xexec_regread {E R} r d (k : _ -> I.iMon (fun _ => E) R) s :
  xexec (I.Next (I.RegRead r d) k) s = xexec (k (RVRegs.reg_get r (RV.s_regs s))) s.
Proof. reflexivity. Qed.
Lemma xexec_regwrite {E R} r d v (k : _ -> I.iMon (fun _ => E) R) s :
  xexec (I.Next (I.RegWrite r d v) k) s =
  xexec (k tt) (RV.mkS (RVRegs.reg_set r v (RV.s_regs s)) (RV.s_mem s)).
Proof. reflexivity. Qed.

(** ** The stepping tactic *)

Lemma xexec_ret {E R} (x : R) s : xexec (I.Ret (eOutcome := fun _ => E) x) s = XDone x s.
Proof. reflexivity. Qed.
Lemma xexec_extra {E R U} (e : E) (k : U -> I.iMon (fun _ => E) R) s :
  xexec (I.Next (I.ExtraOutcome e) k) s = XExc e s.
Proof. reflexivity. Qed.
Lemma xexec_memread {E R} mr (k : _ -> I.iMon (fun _ => E) R) s :
  xexec (I.Next (I.MemRead mr) k) s =
  xexec (k (inl (stdpp.bitvector.definitions.Z_to_bv _
                   (RV.read_bytes (RV.s_mem s) (RV.mr_addr mr) (N.to_nat (I.MemReq.size mr))),
                 stdpp.bitvector.definitions.Z_to_bv _ 0))) s.
Proof. reflexivity. Qed.
Lemma xexec_memwrite {E R} mr v t (k : _ -> I.iMon (fun _ => E) R) s :
  xexec (I.Next (I.MemWrite mr v t) k) s =
  xexec (k (inl None)) (RV.mkS (RV.s_regs s)
    (RV.write_bytes (RV.s_mem s) (RV.mr_addr mr) (N.to_nat (I.MemReq.size mr))
       (stdpp.bitvector.definitions.bv_unsigned v))).
Proof. reflexivity. Qed.
Lemma xexec_addrann {E R} a (k : unit -> I.iMon (fun _ => E) R) s :
  xexec (I.Next (I.MemAddressAnnounce a) k) s = xexec (k tt) s.
Proof. reflexivity. Qed.
Lemma xexec_instrann {E R} a (k : unit -> I.iMon (fun _ => E) R) s :
  xexec (I.Next (I.InstrAnnounce a) k) s = xexec (k tt) s.
Proof. reflexivity. Qed.
Lemma xexec_branchann {E R} n a (k : unit -> I.iMon (fun _ => E) R) s :
  xexec (I.Next (I.BranchAnnounce n a) k) s = xexec (k tt) s.
Proof. reflexivity. Qed.
Lemma xexec_barrier {E R} a (k : unit -> I.iMon (fun _ => E) R) s :
  xexec (I.Next (I.Barrier a) k) s = xexec (k tt) s.
Proof. reflexivity. Qed.
Lemma xexec_cacheop {E R} a (k : unit -> I.iMon (fun _ => E) R) s :
  xexec (I.Next (I.CacheOp a) k) s = xexec (k tt) s.
Proof. reflexivity. Qed.
Lemma xexec_tlbop {E R} a (k : unit -> I.iMon (fun _ => E) R) s :
  xexec (I.Next (I.TlbOp a) k) s = xexec (k tt) s.
Proof. reflexivity. Qed.
Lemma xexec_takeexc {E R} a (k : unit -> I.iMon (fun _ => E) R) s :
  xexec (I.Next (I.TakeException a) k) s = xexec (k tt) s.
Proof. reflexivity. Qed.
Lemma xexec_retexc {E R}  (k : unit -> I.iMon (fun _ => E) R) s :
  xexec (I.Next (I.ReturnException) k) s = xexec (k tt) s.
Proof. reflexivity. Qed.
Lemma xexec_tstart {E R} a (k : unit -> I.iMon (fun _ => E) R) s :
  xexec (I.Next (I.TranslationStart a) k) s = xexec (k tt) s.
Proof. reflexivity. Qed.
Lemma xexec_tend {E R} a (k : unit -> I.iMon (fun _ => E) R) s :
  xexec (I.Next (I.TranslationEnd a) k) s = xexec (k tt) s.
Proof. reflexivity. Qed.
Lemma xexec_cyclecount {E R}  (k : unit -> I.iMon (fun _ => E) R) s :
  xexec (I.Next (I.CycleCount) k) s = xexec (k tt) s.
Proof. reflexivity. Qed.
Lemma xexec_message {E R} a (k : unit -> I.iMon (fun _ => E) R) s :
  xexec (I.Next (I.Message a) k) s = xexec (k tt) s.
Proof. reflexivity. Qed.
Lemma xbind_done {E R U} (x : R) s (f : R -> I.iMon (fun _ => E) U) : xbind (XDone x s) f = xexec (f x) s.
Proof. reflexivity. Qed.
Lemma xbind_exc {E R U} (e : E) s (f : R -> I.iMon (fun _ => E) U) : xbind (XExc e s) f = XExc e s.
Proof. reflexivity. Qed.
Lemma xcatch_done {E1 E2 R} (x : R) s (h : E1 -> I.iMon (fun _ => E2) R) : xcatch (XDone x s) h = XDone x s.
Proof. reflexivity. Qed.
Lemma xcatch_exc {E1 E2 R} (e : E1) s (h : E1 -> I.iMon (fun _ => E2) R) : xcatch (XExc e s) h = xexec (h e) s.
Proof. reflexivity. Qed.

(** ** The stepping tactic *)

(** Hook for functions kept folded ([XRun.stops]): rewrite [xexec (f args) s] by a lemma. *)
Ltac xspec := fail "xspec: no lemma".
(** Hook deciding a stuck boolean test [b]: proves [b = true] or [b = false]. *)
Ltac xdecide := reflexivity.
Ltac xpop := repeat first [ rewrite xbind_done | rewrite xbind_exc | rewrite xcatch_done | rewrite xcatch_exc ].

(** Step lemmas in the form [P new -> P old], so that a step costs one [refine] whose
    kernel check only unfolds [m] (no conversion between two different [xexec] calls). *)
Section XU.
  Context {E : Type}.
  Local Abbreviation M R := (I.iMon (fun _ => E) R).
  Lemma xu_unf {R} (P : xres R -> Prop) (m m' : M R) s : m = m' -> P (xexec m' s) -> P (xexec m s).
  Proof. now intros ->. Qed.
  Lemma xu_ret {R} (P : xres R -> Prop) (m : M R) x s : m = I.Ret x -> P (XDone x s) -> P (xexec m s).
  Proof. now intros ->. Qed.
  Lemma xu_bind_ret {R U} (P : xres U -> Prop) (m : M R) x (f : R -> M U) s :
    m = I.Ret x -> P (xexec (f x) s) -> P (xbind (xexec m s) f).
  Proof. now intros ->. Qed.
  Lemma xu_exc {R U} (P : xres R -> Prop) (m : M R) e (k : U -> M R) s :
    m = I.Next (I.ExtraOutcome e) k -> P (XExc e s) -> P (xexec m s).
  Proof. now intros ->. Qed.
  Lemma xu_bind_exc {R U V} (P : xres U -> Prop) (m : M R) e (k : V -> M R) (f : R -> M U) s :
    m = I.Next (I.ExtraOutcome e) k -> P (XExc e s) -> P (xbind (xexec m s) f).
  Proof. now intros ->. Qed.
  Lemma xu_regread {R} (P : xres R -> Prop) (m : M R) r d k s :
    m = I.Next (I.RegRead r d) k -> P (xexec (k (RVRegs.reg_get r (RV.s_regs s))) s) -> P (xexec m s).
  Proof. now intros ->. Qed.
  Lemma xu_regwrite {R} (P : xres R -> Prop) (m : M R) r d v k s :
    m = I.Next (I.RegWrite r d v) k ->
    P (xexec (k tt) (RV.mkS (RVRegs.reg_set r v (RV.s_regs s)) (RV.s_mem s))) -> P (xexec m s).
  Proof. now intros ->. Qed.
  Lemma xu_memread {R} (P : xres R -> Prop) (m : M R) mr k s :
    m = I.Next (I.MemRead mr) k ->
    P (xexec (k (inl (stdpp.bitvector.definitions.Z_to_bv _
                   (RV.read_bytes (RV.s_mem s) (RV.mr_addr mr) (N.to_nat (I.MemReq.size mr))),
                 stdpp.bitvector.definitions.Z_to_bv _ 0))) s) -> P (xexec m s).
  Proof. now intros ->. Qed.
  Lemma xu_memwrite {R} (P : xres R -> Prop) (m : M R) mr v t k s :
    m = I.Next (I.MemWrite mr v t) k ->
    P (xexec (k (inl None)) (RV.mkS (RV.s_regs s)
      (RV.write_bytes (RV.s_mem s) (RV.mr_addr mr) (N.to_nat (I.MemReq.size mr))
         (stdpp.bitvector.definitions.bv_unsigned v)))) -> P (xexec m s).
  Proof. now intros ->. Qed.
  Lemma xu_getcycle {R} (P : xres R -> Prop) (m : M R) k s :
    m = I.Next I.GetCycleCount k -> P (xexec (k 0%Z) s) -> P (xexec m s).
  Proof. now intros ->. Qed.
  Lemma xu_addrann {R} (P : xres R -> Prop) (m : M R) a k s :
    m = I.Next (I.MemAddressAnnounce a) k -> P (xexec (k tt) s) -> P (xexec m s).
  Proof. now intros ->. Qed.
  Lemma xu_instrann {R} (P : xres R -> Prop) (m : M R) a k s :
    m = I.Next (I.InstrAnnounce a) k -> P (xexec (k tt) s) -> P (xexec m s).
  Proof. now intros ->. Qed.
  Lemma xu_branchann {R} (P : xres R -> Prop) (m : M R) n a k s :
    m = I.Next (I.BranchAnnounce n a) k -> P (xexec (k tt) s) -> P (xexec m s).
  Proof. now intros ->. Qed.
  Lemma xu_barrier {R} (P : xres R -> Prop) (m : M R) a k s :
    m = I.Next (I.Barrier a) k -> P (xexec (k tt) s) -> P (xexec m s).
  Proof. now intros ->. Qed.
  Lemma xu_cacheop {R} (P : xres R -> Prop) (m : M R) a k s :
    m = I.Next (I.CacheOp a) k -> P (xexec (k tt) s) -> P (xexec m s).
  Proof. now intros ->. Qed.
  Lemma xu_tlbop {R} (P : xres R -> Prop) (m : M R) a k s :
    m = I.Next (I.TlbOp a) k -> P (xexec (k tt) s) -> P (xexec m s).
  Proof. now intros ->. Qed.
  Lemma xu_takeexc {R} (P : xres R -> Prop) (m : M R) a k s :
    m = I.Next (I.TakeException a) k -> P (xexec (k tt) s) -> P (xexec m s).
  Proof. now intros ->. Qed.
  Lemma xu_retexc {R} (P : xres R -> Prop) (m : M R)  k s :
    m = I.Next (I.ReturnException) k -> P (xexec (k tt) s) -> P (xexec m s).
  Proof. now intros ->. Qed.
  Lemma xu_tstart {R} (P : xres R -> Prop) (m : M R) a k s :
    m = I.Next (I.TranslationStart a) k -> P (xexec (k tt) s) -> P (xexec m s).
  Proof. now intros ->. Qed.
  Lemma xu_tend {R} (P : xres R -> Prop) (m : M R) a k s :
    m = I.Next (I.TranslationEnd a) k -> P (xexec (k tt) s) -> P (xexec m s).
  Proof. now intros ->. Qed.
  Lemma xu_cyclecount {R} (P : xres R -> Prop) (m : M R)  k s :
    m = I.Next (I.CycleCount) k -> P (xexec (k tt) s) -> P (xexec m s).
  Proof. now intros ->. Qed.
  Lemma xu_message {R} (P : xres R -> Prop) (m : M R) a k s :
    m = I.Next (I.Message a) k -> P (xexec (k tt) s) -> P (xexec m s).
  Proof. now intros ->. Qed.
  Lemma xu_bind {R U} (P : xres U -> Prop) (m : M U) (a : M R) f s :
    m = I.iMon_bind a f -> P (xbind (xexec a s) f) -> P (xexec m s).
  Proof. intros ->. now rewrite xexec_bind. Qed.
  Lemma xu_if_t {R} (P : xres R -> Prop) (m : M R) (b : bool) (A B : M R) s :
    b = true -> m = (if b then A else B) -> P (xexec A s) -> P (xexec m s).
  Proof. now intros -> ->. Qed.
  Lemma xu_if_f {R} (P : xres R -> Prop) (m : M R) (b : bool) (A B : M R) s :
    b = false -> m = (if b then A else B) -> P (xexec B s) -> P (xexec m s).
  Proof. now intros -> ->. Qed.
End XU.
Lemma xu_catch_ret {E1 E2 R} (P : @xres E2 R -> Prop) (m : I.iMon (fun _ => E1) R) x h s :
  m = I.Ret x -> P (XDone x s) -> P (xcatch (xexec m s) h).
Proof. now intros ->. Qed.
Lemma xu_catch_exc {E1 E2 R U} (P : @xres E2 R -> Prop) (m : I.iMon (fun _ => E1) R) e
    (k : U -> I.iMon (fun _ => E1) R) (h : E1 -> I.iMon (fun _ => E2) R) s :
  m = I.Next (I.ExtraOutcome e) k -> P (xexec (h e) s) -> P (xcatch (xexec m s) h).
Proof. now intros ->. Qed.
Lemma xu_catch {E1 E2 R} (P : @xres E2 R -> Prop) (m : I.iMon (fun _ => E2) R)
    (a : I.iMon (fun _ => E1) R) h s :
  m = T.Defs.try_catch a h -> P (xcatch (xexec a s) h) -> P (xexec m s).
Proof. intros ->. now rewrite xexec_try_catch. Qed.

Module XRun.
  Import Ltac2.Ltac2.
  Ltac2 mutable stops () : Std.reference list := [].
  Ltac2 whd_with (l : Std.reference list) (c : constr) : constr :=
    Std.eval_lazy {
      Std.rStrength := Std.Head; Std.rBeta := true; Std.rMatch := true; Std.rFix := true;
      Std.rCofix := true; Std.rZeta := true; Std.rDelta := true; Std.rConst := l } c.
  (** Full: binds are run by reduction. Structured: binds stay folded, for a stuck spine. *)
  Ltac2 whd_full (c : constr) : constr :=
    Std.eval_cbn {
      Std.rStrength := Std.Head; Std.rBeta := true; Std.rMatch := true; Std.rFix := true;
      Std.rCofix := true; Std.rZeta := true; Std.rDelta := true; Std.rConst := stops () } c.
  Ltac2 whd (c : constr) : constr :=
    whd_with (List.append [reference:(I.iMon_bind); reference:(T.Defs.try_catch)] (stops ())) c.

  Ltac2 mutable conv () := false.
  Ltac2 Type frame := [ FNone | FBind (constr) | FCatch (constr) ].

  Ltac2 mutable verbose () := false.
  Ltac2 stuck (m : constr) :=
    (if verbose () then Message.print (Message.concat (Message.of_string "xrun stuck: ") (Message.of_constr m)) else ());
    Control.zero (Tactic_failure (Some (Message.concat
      (Message.of_string "xrun stuck: ") (Message.of_constr m)))).

  (** [h] with its argument [x] replaced by [y] ([h] itself when [h = x]). *)
  Ltac2 subst_arg (h : constr) (x : constr) (y : constr) : constr :=
    if Constr.equal h x then y else
    match Constr.Unsafe.kind h with
    | Constr.Unsafe.App f args =>
        Constr.Unsafe.make (Constr.Unsafe.App f (Array.map (fun a => if Constr.equal a x then y else a) args))
    | _ => Control.zero Not_found
    end.

  (** Goal [ctx[h]], [x] is [h] or an argument of [h]; [mk P : P new -> P x]. *)
  Ltac2 use (ctx : Pattern.context) (h : constr) (x : constr) (mk : constr -> constr) (new : constr) :=
    let z := Constr.Unsafe.make (Constr.Unsafe.Rel 1) in
    let p := Constr.Unsafe.make (Constr.Unsafe.Lambda (Constr.Binder.make None (Constr.type x))
               (Pattern.instantiate ctx (subst_arg h x z))) in
    let g := Pattern.instantiate ctx (subst_arg h x new) in
    if conv () then ltac1:(g |- change_no_check g) (Ltac1.of_constr g) else
    let pf := mk p in
    ltac1:(pf g |- refine (pf (_ : g))) (Ltac1.of_constr pf) (Ltac1.of_constr g).

  (** One step on the hole [h] of context [ctx]; [h] is [xexec m s] under frame [fr]. *)
  Ltac2 step_at (ctx : Pattern.context) (h : constr) (fr : frame) (m : constr) (s : constr) :=
    let x := constr:(xexec $m $s) in
    let kept mk new := use ctx h x mk new in
    let whole mk new := use ctx h h mk new in
    let m' := let m1 := whd_full m in
      lazy_match! m1 with I.Ret _ => m1 | I.Next _ _ => m1 | _ => whd m end in
    lazy_match! m' with
    | I.Ret ?v =>
        match fr with
        | FNone => let ty := Constr.type x in
            kept (fun p => constr:(xu_ret $p $m $v $s eq_refl)) constr:(XDone $v $s : $ty)
        | FBind f => whole (fun p => constr:(xu_bind_ret $p $m $v $f $s eq_refl)) constr:(xexec ($f $v) $s)
        | FCatch hd => let ty := Constr.type h in
            whole (fun p => constr:(xu_catch_ret $p $m $v $hd $s eq_refl)) constr:(XDone $v $s : $ty)
        end
    | I.Next (I.ExtraOutcome ?e) ?k =>
        match fr with
        | FNone => let ty := Constr.type x in
            kept (fun p => constr:(xu_exc $p $m $e $k $s eq_refl)) constr:(XExc $e $s : $ty)
        | FBind f => let ty := Constr.type h in
            whole (fun p => constr:(xu_bind_exc $p $m $e $k $f $s eq_refl)) constr:(XExc $e $s : $ty)
        | FCatch hd => whole (fun p => constr:(xu_catch_exc $p $m $e $k $hd $s eq_refl)) constr:(xexec ($hd $e) $s)
        end
    | I.Next (I.RegRead ?r ?d) ?k =>
        kept (fun p => constr:(xu_regread $p $m $r $d $k $s eq_refl))
          constr:(xexec ($k (RVRegs.reg_get $r (RV.s_regs $s))) $s)
    | I.Next (I.RegWrite ?r ?d ?v) ?k =>
        kept (fun p => constr:(xu_regwrite $p $m $r $d $v $k $s eq_refl))
          constr:(xexec ($k tt) (RV.mkS (RVRegs.reg_set $r $v (RV.s_regs $s)) (RV.s_mem $s)))
    | I.Next (I.MemRead ?mr) ?k =>
        let pf p := constr:(xu_memread $p $m $mr $k $s eq_refl) in
        let ty0 := Constr.type x in
        let ty := Constr.type (pf constr:(fun (_ : $ty0) => True)) in
        let new := lazy_match! ty with (fun _ => True) ?n -> _ => n end in
        kept pf new
    | I.Next (I.MemWrite ?mr ?v ?t) ?k =>
        kept (fun p => constr:(xu_memwrite $p $m $mr $v $t $k $s eq_refl))
          constr:(xexec ($k (inl None)) (RV.mkS (RV.s_regs $s)
            (RV.write_bytes (RV.s_mem $s) (RV.mr_addr $mr) (N.to_nat (I.MemReq.size $mr))
               (stdpp.bitvector.definitions.bv_unsigned $v))))
    | I.Next I.GetCycleCount ?k =>
        kept (fun p => constr:(xu_getcycle $p $m $k $s eq_refl)) constr:(xexec ($k 0%Z) $s)
    | I.Next (I.MemAddressAnnounce ?a) ?k => kept (fun p => constr:(xu_addrann $p $m $a $k $s eq_refl)) constr:(xexec ($k tt) $s)
    | I.Next (I.InstrAnnounce ?a) ?k => kept (fun p => constr:(xu_instrann $p $m $a $k $s eq_refl)) constr:(xexec ($k tt) $s)
    | I.Next (I.BranchAnnounce ?n ?a) ?k => kept (fun p => constr:(xu_branchann $p $m $n $a $k $s eq_refl)) constr:(xexec ($k tt) $s)
    | I.Next (I.Barrier ?a) ?k => kept (fun p => constr:(xu_barrier $p $m $a $k $s eq_refl)) constr:(xexec ($k tt) $s)
    | I.Next (I.CacheOp ?a) ?k => kept (fun p => constr:(xu_cacheop $p $m $a $k $s eq_refl)) constr:(xexec ($k tt) $s)
    | I.Next (I.TlbOp ?a) ?k => kept (fun p => constr:(xu_tlbop $p $m $a $k $s eq_refl)) constr:(xexec ($k tt) $s)
    | I.Next (I.TakeException ?a) ?k => kept (fun p => constr:(xu_takeexc $p $m $a $k $s eq_refl)) constr:(xexec ($k tt) $s)
    | I.Next (I.ReturnException) ?k => kept (fun p => constr:(xu_retexc $p $m  $k $s eq_refl)) constr:(xexec ($k tt) $s)
    | I.Next (I.TranslationStart ?a) ?k => kept (fun p => constr:(xu_tstart $p $m $a $k $s eq_refl)) constr:(xexec ($k tt) $s)
    | I.Next (I.TranslationEnd ?a) ?k => kept (fun p => constr:(xu_tend $p $m $a $k $s eq_refl)) constr:(xexec ($k tt) $s)
    | I.Next (I.CycleCount) ?k => kept (fun p => constr:(xu_cyclecount $p $m  $k $s eq_refl)) constr:(xexec ($k tt) $s)
    | I.Next (I.Message ?a) ?k => kept (fun p => constr:(xu_message $p $m $a $k $s eq_refl)) constr:(xexec ($k tt) $s)
    | I.Next _ _ => stuck m'
    | I.iMon_bind ?a ?f =>
        kept (fun p => constr:(xu_bind $p $m $a $f $s eq_refl)) constr:(xbind (xexec $a $s) $f)
    | T.Defs.try_catch ?a ?hd =>
        kept (fun p => constr:(xu_catch $p $m $a $hd $s eq_refl)) constr:(xcatch (xexec $a $s) $hd)
    | (if ?b then ?a else ?c) =>
        first [ let hb := constr:(ltac2:(ltac1:(xdecide)) : $b = true) in
                kept (fun p => constr:(xu_if_t $p $m $b $a $c $s $hb eq_refl)) constr:(xexec $a $s)
              | let hb := constr:(ltac2:(ltac1:(xdecide)) : $b = false) in
                kept (fun p => constr:(xu_if_f $p $m $b $a $c $s $hb eq_refl)) constr:(xexec $c $s)
              | stuck m' ]
    | _ =>
        first [ kept (fun p => constr:(xu_unf $p $m $m' $s eq_refl)) constr:(xexec $m' $s);
                ltac1:(xspec; xpop) | stuck m' ]
    end.

  Ltac2 step () :=
    lazy_match! goal with
    | [ |- context c [ xbind (xexec ?m ?s) ?f ] ] => step_at c constr:(xbind (xexec $m $s) $f) (FBind f) m s
    | [ |- context c [ xcatch (xexec ?m ?s) ?h ] ] => step_at c constr:(xcatch (xexec $m $s) $h) (FCatch h) m s
    | [ |- context c [ xexec ?m ?s ] ] => step_at c constr:(xexec $m $s) FNone m s
    end.

  Ltac2 rec run () := match Control.case step with Val _ => run () | Err _ => () end.
End XRun.

Ltac xstep := ltac2:(XRun.step ()).
Ltac xrun := ltac2:(XRun.run ()).
