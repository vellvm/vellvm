(** * Values at the top level: the entry arguments, their machine words, and the result relation.
    Shared by the statements of [Correctness.v] and the open hypotheses it composes (P1, P2). *)

From Stdlib Require Import ZArith List.
From Vellvm Require Import Utils Syntax Params Semantics.DynamicValues Numeric.Integers.
From Vellvm.Codegen Require Import Sem.Word.

Section TopDefs.
  Context {Pa : Params}.

  (** An entry argument: an [i64] or the null pointer. *)
  Definition int_or_null (a : dtyp * dvalue) : Prop :=
    match a with
    | (DTYPE_Base (DTYPE_I 64), DVALUE_Base (DVALUE_I sz _)) => sz = 64%positive
    | (DTYPE_Base DTYPE_Pointer, DVALUE_Base (DVALUE_Pointer p)) => ptr_to_int p = 0%Z
    | _ => False
    end.

  (** Its machine word (a null pointer is 0). *)
  Definition arg_word (a : dtyp * dvalue) : i64 :=
    match snd a with
    | DVALUE_Base (DVALUE_I _ x) => repr (unsigned x)
    | _ => Integers.zero
    end.

  (** The returned [i64] against the machine's unsigned word; poison matches anything. *)
  Definition vrel_ret (v : dvalue) (w : Z) : Prop :=
    match v with
    | DVALUE_Base (DVALUE_I _ x) => w = unsigned x
    | DVALUE_Base DVALUE_Poison => True
    | _ => False
    end.
End TopDefs.
