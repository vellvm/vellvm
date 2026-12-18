(** * The value relation: anything refines poison

    [dvalue_refine RP v' v]: the target [v'] refines the source [v].
    The target comes first, as in every refinement relation here.  The
    target is the source, except that it may have anything where the
    source has poison, and its pointers are related to the source's by
    [RP].

    [RP] is the relation on pointers, target first.  At [eq] this is
    the poison refinement of decision 8 (C6).  For the theorem that the
    interpreter refines the model (C36), [RP] is the clause for
    provenance, under the answers given to the angel so far.

    The relation is syntactic and has no types.  [dvalue_refine_at] is
    the relation at a type: both values are also values of that type. *)

From Stdlib Require Import List ZArith.

From Vellvm Require Import
  Utils
  Syntax
  Params
  DynamicValues
  MemoryBytes.

Import ListNotations.

Section ValueRefinement.
  Context {Pa : Params}.
  Variable RP : ptr -> ptr -> Prop.

  (** ** Bits and byte values *)

  (* Any bit refines a poison bit, a pointer bit included: poison may
     be replaced by any value of the type, a pointer among them, and
     the bytes that [store] writes must follow. *)
  Variant bit_refine : memory_bit -> memory_bit -> Prop :=
  | bit_refine_psn b' : bit_refine b' Bit_psn
  | bit_refine_ptr p' p idx : RP p' p -> bit_refine (Bit_ptr p' idx) (Bit_ptr p idx)
  | bit_refine_bit b : bit_refine (Bit_bit b) (Bit_bit b).

  (* Byte values are compared through their bits, whatever constructor
     represents them: bytes in memory need not be canonical, so a
     [BYTE_I] may refine a [BYTE_Mixed] and the other way round. *)
  Definition bv_refine {sz : positive} (bv' bv : dvalue_bv sz) : Prop :=
    Forall2 bit_refine (dvalue_bv_to_memory_bits bv') (dvalue_bv_to_memory_bits bv).

  (* A byte of memory.  Every byte of eight bits refines an
     uninitialized byte, which is [BYTE_Mixed] of eight poison bits. *)
  Definition byte_refine : memory_byte -> memory_byte -> Prop := @bv_refine 8.

  (** ** Values *)

  Variant base_refine : dvalue_base -> dvalue_base -> Prop :=
  | base_refine_Poison b' : base_refine b' DVALUE_Poison
  | base_refine_Pointer p' p : RP p' p -> base_refine (DVALUE_Pointer p') (DVALUE_Pointer p)
  | base_refine_I sz x : base_refine (DVALUE_I sz x) (DVALUE_I sz x)
  | base_refine_Iptr x : base_refine (DVALUE_Iptr x) (DVALUE_Iptr x)
  | base_refine_Double x : base_refine (DVALUE_Double x) (DVALUE_Double x)
  | base_refine_Float x : base_refine (DVALUE_Float x) (DVALUE_Float x)
  | base_refine_None : base_refine DVALUE_None DVALUE_None
  | base_refine_B sz bv' bv : bv_refine bv' bv -> base_refine (DVALUE_B sz bv') (DVALUE_B sz bv).

  (* Every value refines poison, an aggregate included: an aggregate
     whose fields are all poison is [DVALUE_Poison]. *)
  Unset Elimination Schemes.
  Inductive dvalue_refine : dvalue -> dvalue -> Prop :=
  | dvalue_refine_Poison v' : dvalue_refine v' (DVALUE_Base DVALUE_Poison)
  | dvalue_refine_Base b' b : base_refine b' b -> dvalue_refine (DVALUE_Base b') (DVALUE_Base b)
  | dvalue_refine_Struct p s' s :
    Forall2 dvalue_refine s' s -> dvalue_refine (DVALUE_Struct p s') (DVALUE_Struct p s)
  | dvalue_refine_Array v s' s :
    Forall2 dvalue_refine s' s -> dvalue_refine (DVALUE_Array v s') (DVALUE_Array v s).
  Set Elimination Schemes.

  (** ** The relation at a type *)

  Definition dvalue_refine_at (dt : dtyp) (v' v : dvalue) : Prop :=
    dvalue_refine v' v /\ dvalue_has_dtyp v' dt /\ dvalue_has_dtyp v dt.

End ValueRefinement.
