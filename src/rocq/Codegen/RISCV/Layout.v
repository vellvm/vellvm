(** * Layout: every [ainstr] but a label is one [rv_instr] at [base + 4 * index]. *)

From Stdlib Require Import ZArith List String PArith Bool.
From Vellvm.Codegen Require Import Lib.Res Sem.FunSem IR.SDag IR.Asm RISCV.Target RISCV.Instr
  RISCV.Image.
Import ListNotations.
Open Scope Z_scope.

Abbreviation ai := (ainstr ropc rreg).

Definition rv_rfun (o : ropc) : option rfun :=
  match o with
  | RADD => Some FADD | RSUB => Some FSUB | RMUL => Some FMUL | RAND => Some FAND | ROR => Some FOR
  | RXOR => Some FXOR | RSLL => Some FSLL | RSRL => Some FSRL | RSRA => Some FSRA
  | RSLT => Some FSLT | RSLTU => Some FSLTU
  | RDIV => Some FDIV | RDIVU => Some FDIVU | RREM => Some FREM | RREMU => Some FREMU | _ => None
  end.

Definition rv_ifun (o : ropc) : option (ifun * Z) :=
  match o with
  | RADDI i => Some (FADDI, i) | RSLTI i => Some (FSLTI, i) | RSLTIU i => Some (FSLTIU, i)
  | RXORI i => Some (FXORI, i) | RORI i => Some (FORI, i) | RANDI i => Some (FANDI, i)
  | RSLLI i => Some (FSLLI, i) | RSRLI i => Some (FSRLI, i) | RSRAI i => Some (FSRAI, i)
  | _ => None
  end.

Definition rv_bfun (c : scond) : option bfun :=
  match c with
  | CEq => Some FBEQ | CNe => Some FBNE | CSlt => Some FBLT | CSge => Some FBGE
  | CUlt => Some FBLTU | CUge => Some FBGEU | _ => None
  end.

Definition label_eqb (a b : label) : bool :=
  match a, b with
  | LFun f, LFun g => Pos.eqb f g
  | LBlock f x, LBlock g y => Pos.eqb f g && Pos.eqb x y
  | LOom, LOom => true
  | _, _ => false
  end.

Definition addr_of (labs : list (Z * label)) (l : label) : res Z :=
  match find (fun '(_, l') => label_eqb l l') labs with
  | Some (a, _) => OK a | None => Error "layout: unknown label"
  end.

(** Labels of one function starting at [pc]; returns the address after it. *)
Fixpoint fun_labels (f : fname) (pc : Z) (code : list ai) (acc : list (Z * label)) : Z * list (Z * label) :=
  match code with
  | [] => (pc, acc)
  | ALabel b :: code => fun_labels f pc code ((pc, LBlock f b) :: acc)
  | _ :: code => fun_labels f (pc + 4) code acc
  end.

Definition all_labels (start : Z) (fs : list (fname * afun ropc rreg)) : list (Z * label) :=
  snd (fold_left (fun '(pc, acc) '(f, a) => fun_labels f pc (af_code a) ((pc, LFun f) :: acc))
                 fs (start, [])).

Definition enc_ok (i : rv_instr) : res rv_instr :=
  match rv_encode i with Some _ => OK i | None => Error "out of range" end.

Definition reg2 (ss : list rreg) : res (rreg * rreg) :=
  match ss with [a; b] => OK (a, b) | _ => Error "layout: arity" end.
Definition reg1 (ss : list rreg) : res rreg :=
  match ss with [a] => OK a | _ => Error "layout: arity" end.

Definition lower_ai (labs : list (Z * label)) (f : fname) (pc : Z) (i : ai) : res rv_instr :=
  match i with
  | AOp o d ss =>
      match rv_rfun o, rv_ifun o with
      | Some rf, _ => do '(a, b) <- reg2 ss; enc_ok (RR rf (rnum d) (rnum a) (rnum b))
      | None, Some (fi, imm) => do a <- reg1 ss; enc_ok (RI fi (rnum d) (rnum a) imm)
      | None, None => Error "layout: pseudo or branch opcode in AOp"
      end
  | ALoad (RLD m off) d b => enc_ok (LOAD m (rnum d) (rnum b) off)
  | AStore (RSD m off) s b => enc_ok (STORE m (rnum s) (rnum b) off)
  | ABr (RBcc c) ss l =>
      do bf <- match rv_bfun c with Some bf => OK bf | None => Error "layout: condition" end;
      do '(a, b) <- reg2 ss; do t <- addr_of labs (LBlock f l); enc_ok (BR bf (rnum a) (rnum b) (t - pc))
  | ACall g _ => do t <- addr_of labs (LFun g); enc_ok (JAL 1 (t - pc))
  | AJmp l => do t <- addr_of labs (LBlock f l); enc_ok (JAL 0 (t - pc))
  | ARet => OK (JALR 0 1 0)
  | AOom => do t <- addr_of labs LOom; enc_ok (JAL 0 (t - pc))
  | _ => Error "layout: ill-formed instruction"
  end.

(** Instructions of one function (labels dropped) and the return address of every call site. *)
Fixpoint lower_fun (labs : list (Z * label)) (f : fname) (pc : Z) (code : list ai)
  : res (list rv_instr * list ((fname * positive) * Z)) :=
  match code with
  | [] => OK ([], [])
  | ALabel _ :: code => lower_fun labs f pc code
  | i :: code =>
      do r <- lower_ai labs f pc i;
      do '(rs, ras) <- lower_fun labs f (pc + 4) code;
      OK (r :: rs, match i with ACall _ site => ((f, site), pc + 4) :: ras | _ => ras end)
  end.

Definition layout (ap : aprog ropc rreg) (main : fname) (base limit top : Z) : res image :=
  let fs := ap_funs ap in
  let labs := (base + 8, LOom) :: all_labels (base + 12) fs in
  do tm <- addr_of labs (LFun main);
  do stub <- res_map enc_ok [JAL 1 (tm - base); JAL 0 0; JAL 0 0];
  do '(code, ras, _) <- fold_left (fun acc '(f, a) =>
       do '(code, ras, pc) <- acc;
       do '(c, r) <- lower_fun labs f pc (af_code a);
       OK (code ++ c, ras ++ r, pc + 4 * Z.of_nat (List.length c))) fs (OK (stub, [], base + 12));
  OK {| img_base := base; img_code := code; img_halt := base + 4; img_oom := base + 8;
        img_stk_top := top; img_stk_limit := limit;
        img_fsz_l := map (fun '(f, a) => (f, af_frame a)) fs; img_ra_l := ras; img_labels := labs |}.
