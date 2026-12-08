(** * Linear assembly: labelled instruction lists, one per function. *)

From Stdlib Require Import ZArith List String PArith.
From Vellvm.Codegen Require Import Sem.FunSem.

Inductive ainstr (opc R : Type) :=
| AOp (o : opc) (d : R) (ss : list R)
| ALoad (o : opc) (d base : R) | AStore (o : opc) (s base : R)
| ACall (f : fname) (site : positive)
| ALabel (b : bid) | AJmp (b : bid) | ABr (o : opc) (ss : list R) (b : bid)
| ARet | AOom.
Arguments AOp {opc R}. Arguments ALoad {opc R}. Arguments AStore {opc R}. Arguments ACall {opc R}.
Arguments ALabel {opc R}. Arguments AJmp {opc R}. Arguments ABr {opc R}.
Arguments ARet {opc R}. Arguments AOom {opc R}.

Record afun opc R := mkAFun { af_frame : Z; af_code : list (ainstr opc R) }.
Arguments mkAFun {opc R}. Arguments af_frame {opc R}. Arguments af_code {opc R}.

(** Functions by number, with the symbol names of the source program. *)
Record aprog opc R := mkAProg { ap_funs : list (fname * afun opc R); ap_names : list (fname * string) }.
Arguments mkAProg {opc R}. Arguments ap_funs {opc R}. Arguments ap_names {opc R}.

(** ** Semantics: [ITree.iter] over an index into the code; calls and returns as in [frm_fun]. *)
From Stdlib Require Import ZArith Bool.
From Stdlib Require Import FSets.FMapPositive.
From ITree Require Import ITree.
From Vellvm Require Import Numeric.Integers.
From Vellvm.Codegen Require Import Sem.Events Sem.Word Sem.CMem Target.Desc IR.MIR IR.MAbi.
Import ListNotations ITreeNotations.
Local Open Scope itree_scope.

Section AsmSem.
  Context (T : TargetData) (e : env).
  Abbreviation ai := (ainstr (opc T) (preg T)).
  Abbreviation regfile := (preg T -> i64).

  Fixpoint find_label (b : bid) (k : nat) (code : list ai) : option nat :=
    match code with
    | [] => None
    | ALabel b' :: code => if Pos.eqb b b' then Some k else find_label b (S k) code
    | _ :: code => find_label b (S k) code
    end.

  Definition goto (code : list ai) (b : bid) : itree (CallA T +' CgE) nat :=
    of_opt "unknown label" (find_label b 0 code).

  (** One instruction at index [k]: the next index, or the function's result. *)
  Definition asm_step (fn : fname) (code : list ai) (ra0 sp0 : i64) '((k, st) : nat * fstate T)
    : itree (CallA T +' CgE) ((nat * fstate T) + (regfile * cmem)) :=
    let rs := fs_regs T st in
    i <- of_opt "fell off the code" (nth_error code k);;
    match i with
    | ALabel _ => Ret (inl (S k, st))
    | AOp o d ss => st' <- frm_instr T e fn st (MOp o d ss);; Ret (inl (S k, st'))
    | ALoad o d b => st' <- frm_instr T e fn st (MLoad o d b);; Ret (inl (S k, st'))
    | AStore o s b => st' <- frm_instr T e fn st (MStore o s b);; Ret (inl (S k, st'))
    | ACall g site => st' <- frm_instr T e fn st (MCallP g site);; Ret (inl (S k, st'))
    | AJmp b => k' <- goto code b;; Ret (inl (k', st))
    | ABr o ss b =>
        c <- of_opt "br_sem" (br_sem T o (rget_all T rs ss));;
        if c then k' <- goto code b;; Ret (inl (k', st)) else Ret (inl (S k, st))
    | ARet =>
        if eq (rs (ra T)) ra0 && eq (rs (sp T)) sp0
        then Ret (inr (rs, fs_mem T st)) else fail "return with a clobbered ra or sp"
    | AOom => oom "out of stack"
    end.

  Definition asm_fun (fn : fname) (a : afun (opc T) (preg T)) (rs : regfile) (m : cmem)
    : itree (CallA T +' CgE) (regfile * cmem) :=
    ITree.iter (asm_step fn (af_code a) (rs (ra T)) (rs (sp T))) (0%nat, mkFS T rs m).

  Definition asm_prog (p : aprog (opc T) (preg T)) : CallA T ~> itree CgE :=
    link_abi T (fun fn rs m =>
      a <- of_opt "unknown function" (option_map snd (find (fun '(g, _) => Pos.eqb fn g) (ap_funs p)));;
      asm_fun fn a rs m).
End AsmSem.

(** ** Decidable well-formedness used by the flattening proof:
    distinct function names; per function, distinct labels and distinct call-site ids. *)
Fixpoint nodup_pos (l : list positive) : bool :=
  match l with [] => true | x :: l => negb (existsb (Pos.eqb x) l) && nodup_pos l end.

Definition code_labels {opc R} (code : list (ainstr opc R)) : list positive :=
  flat_map (fun i => match i with ALabel l => [l] | _ => [] end) code.
Definition code_sites {opc R} (code : list (ainstr opc R)) : list positive :=
  flat_map (fun i => match i with ACall _ s => [s] | _ => [] end) code.

Definition wf_aprog_b {opc R} (ap : aprog opc R) : bool :=
  nodup_pos (map fst (ap_funs ap)) &&
  forallb (fun '(_, a) => nodup_pos (code_labels (af_code a)) && nodup_pos (code_sites (af_code a)))
    (ap_funs ap).
