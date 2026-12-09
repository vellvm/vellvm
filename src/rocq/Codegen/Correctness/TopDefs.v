(** * Values at the top level: the entry arguments, their machine words, and the result relation.
    Shared by the statements of [Correctness.v], [RISCV/Correct.v] and the passes they compose. *)

From Stdlib Require Import ZArith List.
From Vellvm Require Import Utils Syntax Params Semantics.DynamicValues Numeric.Integers.
From Vellvm.Codegen Require Import Sem.Word Source.Supported.
Import ListNotations.

Section TopDefs.
  Context {Pa : Params}.

  (** An entry argument: an integer of a supported width or the null pointer. *)
  Definition int_or_null (a : dtyp * dvalue) : Prop :=
    match a with
    | (DTYPE_Base (DTYPE_I w), DVALUE_Base (DVALUE_I sz _)) => sz = w /\ In w [8; 16; 32; 64]%positive
    | (DTYPE_Base DTYPE_Pointer, DVALUE_Base (DVALUE_Pointer p)) => ptr_to_int p = 0%Z
    | _ => False
    end.

  (** Its machine word (a null pointer is 0). *)
  Definition arg_word (a : dtyp * dvalue) : i64 :=
    match snd a with
    | DVALUE_Base (DVALUE_I _ x) => repr (unsigned x)
    | _ => Integers.zero
    end.

  (** The returned integer against the machine's unsigned word; poison matches anything. *)
  Definition vrel_ret (v : dvalue) (w : Z) : Prop :=
    match v with
    | DVALUE_Base (DVALUE_I _ x) => w = unsigned x
    | DVALUE_Base DVALUE_Poison => True
    | _ => False
    end.

  (** The entry call the theorems cover: integer or null arguments, as many and of the types the
      entry function declares, and a return type [rt] that every [ret] of the entry function has. *)
  Definition entry_ok (p : CFG.mcfg dtyp) (entry : raw_id) (rt : dtyp) (args : list (dtyp * dvalue)) : Prop :=
    Forall int_or_null args /\ entry_arity_ok p entry args = true /\ entry_tys_ok p entry args = true /\
    entry_ret_ok p entry rt = true.
End TopDefs.
