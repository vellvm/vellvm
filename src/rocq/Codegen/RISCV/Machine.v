(** * RVM: the RV64IM subset the compiler emits, executing an [image]. *)

From Stdlib Require Import ZArith NArith List String PArith Bool.
From Stdlib Require Import FSets.FMapPositive.
From ITree Require Import ITree.
From Vellvm Require Import Numeric.Integers.
From Vellvm.Codegen Require Import Sem.Events Sem.Word Sem.CMem RISCV.Target RISCV.Instr
  RISCV.Image.
Import ListNotations ITreeNotations.
Local Open Scope itree_scope.
Open Scope Z_scope.

Record rvm_state := mkRVM { pc : Z; regs : PositiveMap.tree i64; bytes : cmem }.

Definition rget (ms : rvm_state) (r : N) : i64 :=
  match PositiveMap.find (N.succ_pos r) (regs ms) with Some v => v | None => zero end.
Definition rset (r : N) (v : i64) (rs : PositiveMap.tree i64) : PositiveMap.tree i64 :=
  if (r =? 0)%N then rs else PositiveMap.add (N.succ_pos r) v rs.

Definition rr_sem (f : rfun) (x y : i64) : i64 :=
  let s := and y (repr 63) in
  match f with
  | FADD => add x y | FSUB => sub x y | FSLL => shl x s | FSLT => b64 (lt x y)
  | FSLTU => b64 (ltu x y) | FXOR => xor x y | FSRL => shru x s | FSRA => shr x s
  | FOR => or x y | FAND => and x y | FMUL => mul x y
  | FDIV => rv_div x y | FDIVU => rv_divu x y | FREM => rv_rem x y | FREMU => rv_remu x y
  end.

Definition ri_sem (f : ifun) (x : i64) (i : Z) : i64 :=
  match f with
  | FADDI => add x (repr i) | FSLTI => b64 (lt x (repr i)) | FSLTIU => b64 (ltu x (repr i))
  | FXORI => xor x (repr i) | FORI => or x (repr i) | FANDI => and x (repr i)
  | FSLLI => shl x (repr i) | FSRLI => shru x (repr i) | FSRAI => shr x (repr i)
  end.

Definition br_sem (f : bfun) (x y : i64) : bool :=
  match f with
  | FBEQ => eq x y | FBNE => negb (eq x y) | FBLT => lt x y | FBGE => negb (lt x y)
  | FBLTU => ltu x y | FBGEU => negb (ltu x y)
  end.

Variant rvm_out := RNext (ms : rvm_state) | RHalt (v : i64) | ROom | RFail (msg : string).

Definition in_stack (img : image) (a : Z) (n : nat) : bool :=
  (img_stk_limit img <=? a) && (a + Z.of_nat n <=? img_stk_top img).

Definition fetch (img : image) (p : Z) : option rv_instr :=
  let k := p - img_base img in
  if (0 <=? k) && (k mod 4 =? 0) then nth_error (img_code img) (Z.to_nat (k / 4)) else None.

Definition rvm_step (img : image) (ms : rvm_state) : rvm_out :=
  let p := pc ms in
  if p =? img_halt img then RHalt (rget ms 10) else
  if p =? img_oom img then ROom else
  let nxt := p + 4 in
  match fetch img p with
  | None => RFail "no instruction"
  | Some i =>
      match i with
      | RR f rd a b => RNext (mkRVM nxt (rset rd (rr_sem f (rget ms a) (rget ms b)) (regs ms)) (bytes ms))
      | RI f rd a imm => RNext (mkRVM nxt (rset rd (ri_sem f (rget ms a) imm) (regs ms)) (bytes ms))
      | LOAD m rd a off =>
          let ad := unsigned (add (rget ms a) (repr off)) in let n := msz_bytes m in
          if in_stack img ad n then RNext (mkRVM nxt (rset rd (repr (peek (bytes ms) ad n)) (regs ms)) (bytes ms))
          else RFail "load outside the stack"
      | STORE m s a off =>
          let ad := unsigned (add (rget ms a) (repr off)) in let n := msz_bytes m in
          if in_stack img ad n then RNext (mkRVM nxt (regs ms) (poke (bytes ms) ad n (unsigned (rget ms s))))
          else RFail "store outside the stack"
      | BR f a b off => RNext (mkRVM (if br_sem f (rget ms a) (rget ms b) then p + off else nxt) (regs ms) (bytes ms))
      | JAL rd off => RNext (mkRVM (p + off) (rset rd (repr nxt) (regs ms)) (bytes ms))
      | JALR rd a off =>
          let t := Z.land (unsigned (add (rget ms a) (repr off))) (-2) in
          RNext (mkRVM t (rset rd (repr nxt) (regs ms)) (bytes ms))
      end
  end.

Definition rvm_init (img : image) (args : list i64) : rvm_state :=
  let rs := fold_left (fun rs '(r, v) => rset r v rs) (combine [10; 11; 12; 13; 14; 15; 16; 17]%N args)
              (rset 2 (repr (img_stk_top img)) (PositiveMap.empty _)) in
  mkRVM (img_base img) rs cmem_empty.

Definition rvm (img : image) (args : list i64) : itree CgE i64 :=
  ITree.iter (fun ms =>
    match rvm_step img ms with
    | RNext ms' => Ret (inl ms')
    | RHalt v => Ret (inr v)
    | ROom => oom "out of stack"
    | RFail m => fail m
    end) (rvm_init img args).

Definition rvm_body (img : image) (ms : rvm_state) : itree CgE (rvm_state + i64) :=
  match rvm_step img ms with
  | RNext ms' => Ret (inl ms')
  | RHalt v => Ret (inr v)
  | ROom => oom "out of stack"
  | RFail m => fail m
  end.

Lemma rvm_iter img args : rvm img args = ITree.iter (rvm_body img) (rvm_init img args).
Proof. reflexivity. Qed.

(** Fuelled executable version: the halting value of [a0] as a signed integer. *)
Fixpoint rvm_loop (fuel : nat) (img : image) (ms : rvm_state) : option Z :=
  match fuel with
  | O => None
  | S fuel =>
      match rvm_step img ms with
      | RNext ms' => rvm_loop fuel img ms'
      | RHalt v => Some (signed v)
      | _ => None
      end
  end.

Definition rvm_run (fuel : nat) (img : image) (args : list i64) : option Z := rvm_loop fuel img (rvm_init img args).
