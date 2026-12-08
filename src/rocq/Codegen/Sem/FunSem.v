(** * Shared pieces of the function-level semantics of every Codegen IR. *)

From Stdlib Require Import ZArith List String Lia.
From ITree Require Import ITree.
From Vellvm Require Import Numeric.Integers.
From Vellvm.Codegen Require Import Sem.Events Sem.Word Sem.CMem.
Import ListNotations ITreeNotations.
Local Open Scope itree_scope.
Open Scope Z_scope.

Definition fname := positive.
Definition bid := positive.
Definition vreg := positive.

Record env := {
  fsz : fname -> Z;
  stk_limit : Z;
  stk_top : Z;
  (* return address of a call site, used from the calling convention on *)
  ra_of : fname -> positive -> i64 }.

(** The stack lies in the unsigned range, above the largest frame; frame sizes are non-negative. *)
Record env_ok (e : env) : Prop := {
  eo_lo : 2032 <= stk_limit e; eo_le : stk_limit e <= stk_top e; eo_hi : stk_top e <= @max_unsigned 64;
  eo_fsz : forall g, 0 <= fsz e g }.

Variant CallC : Type -> Type :=
| CCall (f : fname) (args : list i64) (m : cmem) (sp : Z) : CallC (i64 * cmem).

(** Stack objects ([alloca]s). *)
Record fobj := { fo_size : Z; fo_align : Z }.

Definition align_up (x a : Z) : Z := if a <=? 0 then x else ((x + a - 1) / a) * a.

Lemma align_up_ge x a : x <= align_up x a.
Proof.
  unfold align_up. destruct (a <=? 0) eqn:E; [lia|]. apply Z.leb_gt in E.
  pose proof (Z.div_mod (x + a - 1) a ltac:(lia)). pose proof (Z.mod_pos_bound (x + a - 1) a E). nia.
Qed.

(** Offsets (distance below the frame top) of each object, objects stacked downward. *)
Fixpoint fo_offs (acc : Z) (objs : list fobj) : list Z :=
  match objs with
  | [] => []
  | o :: os => let a := align_up (acc + fo_size o) (fo_align o) in a :: fo_offs a os
  end.

Definition fo_off (objs : list fobj) (i : nat) : Z := nth i (fo_offs 0 objs) 0.

Definition objs_size (objs : list fobj) : Z := last (fo_offs 0 objs) 0.

(** Spill slot [k] lies below the objects; the save area lies below the slots. *)
Definition slot_off (objs : list fobj) (k : nat) : Z := objs_size objs + 8 * Z.of_nat (S k).
Definition save_off (objs : list fobj) (nslots : nat) (j : nat) : Z :=
  objs_size objs + 8 * Z.of_nat (nslots + S j).

Definition frame_need (objs : list fobj) (nslots nsave : nat) : Z :=
  align_up (objs_size objs + 8 * Z.of_nat (nslots + nsave)) 16.

Definition obj_bytes (o : fobj) : nat := Z.to_nat (fo_size o).

(** Function entry: check the stack limit, zero the frame's objects and make them accessible
    (zeroing keeps a callee's stale spill bytes out of fresh objects; Frame emits the stores). *)
Definition mark_objs (objs : list fobj) (sp : Z) (m : cmem) : cmem :=
  fold_left (fun m '(o, off) => mark (poke m (sp - off) (obj_bytes o) 0) (sp - off) (obj_bytes o))
    (combine objs (fo_offs 0 objs)) m.
Definition unmark_objs (objs : list fobj) (sp : Z) (m : cmem) : cmem :=
  fold_left (fun m '(o, off) => unmark m (sp - off) (obj_bytes o)) (combine objs (fo_offs 0 objs)) m.

Definition enter {E} `{CgE -< E} (e : env) (f : fname) (objs : list fobj) (sp : Z) (m : cmem)
  : itree E cmem :=
  if sp - fsz e f <? stk_limit e then oom "stack overflow" else Ret (mark_objs objs sp m).

(** Block-structured control flow: iterate [exec_block pred cur st]. *)
Definition run_cfg {E S R} (exec_block : bid -> bid -> S -> itree E ((bid * S) + R))
  (entry : bid) (s : S) : itree E R :=
  ITree.iter (fun '(p, c, st) =>
    r <- exec_block p c st;;
    match r with
    | inl (nxt, st') => Ret (inl (c, nxt, st'))
    | inr x => Ret (inr x)
    end) (entry, entry, s).

Definition fbody := fname -> list i64 -> cmem -> Z -> itree (CallC +' CgE) (i64 * cmem).

Definition link (body : fbody) : CallC ~> itree CgE :=
  mrec (fun _ c => match c with CCall f a m sp => body f a m sp end).
