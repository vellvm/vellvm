(* begin hide *)
From CTree Require Import
  CTree.

From Vellvm Require Import
  Numeric
  Utils
  Syntax
  Params
  VellvmIntegers
  DynamicValues
  MemoryBytes
  EOU
  LLVMEvents.

Open Scope N_scope.
(* end hide *)

(** * Freeze

    Semantics of the [freeze] instruction: poison is replaced by an
    arbitrary-but-fixed value obtained from a [draw] choice (a branching
    node of the tree), and byte values are frozen bit by bit. *)

Section Freeze.
  Context {Pa : Params}.

  (** ** Freezing a byte value

      LangRef ('freeze'): "Values of the byte type are frozen on a per-bit
      basis."  Poison bit [i] becomes bit [i] of [fill], the bits of an
      arbitrary-but-fixed byte value; integer and pointer bits are left
      alone, provenance included.

      The replacement is a bit of a byte value and not of an integer, so
      that it may be a pointer bit: where the source of a refinement has
      a poison bit the target may have a pointer bit, which [freeze]
      leaves alone, and the source has to be able to choose the bit of
      the pointer without provenance at that address
      (notes/langref-questions.md, question 6). *)
  Fixpoint freeze_bits (fill bits : list memory_bit) : list memory_bit :=
    match bits with
    | [] => []
    | b :: rest =>
        (match b, fill with
         | Bit_psn, f :: _ => f
         | _, _ => b
         end) :: freeze_bits (tl fill) rest
    end.

  (* The frozen bits, re-canonicalised: once the poison is gone the byte is
     a [BYTE_I] if every bit is an integer bit, a [BYTE_Pointer] if the
     bits are one chunk of one pointer, and otherwise stays a
     [BYTE_Mixed]. *)
  Definition freeze_mixed_bits sz (fill bits : list memory_bit) : dvalue_bv sz :=
    let bits' := freeze_bits fill bits in
    if forallb is_int_bit bits' then BYTE_I (repr (int_bits_to_Z bits'))
    else match bits' with
         | Bit_ptr p j :: _ =>
             if is_pointer_chunk sz bits'
             then BYTE_Pointer sz p (j / Npos sz)
             else BYTE_Mixed sz bits'
         | _ => BYTE_Mixed sz bits'
         end.

  (** ** The values [freeze] may choose

      The [Draw] branch ranges over every [dvalue].  [draw_ok dt v] says
      which of them [freeze] may produce at type [dt]; the others are
      pruned ([Stuck]: a branch with no behaviour).  This predicate is the
      one place that fixes the answer set of the choice:

      - [v] is a value of type [dt] in canonical form;
      - [v] is well defined: no poison, no poison bit (LangRef, 'freeze':
        "returns an arbitrary, but fixed, value of type ty");
      - [v] carries no provenance (LangRef: freezing a poison pointer
        gives "a non-dereferenceable pointer"): each pointer in it, whole
        or as bits of a byte value, is the pointer with [nil_prov] at its
        address.

      The executable semantics chooses [default_dvalue_of_dtyp dt]. *)

  (* [p] is the pointer without provenance at its address.  [prov] has no
     decidable equality, so this goes through [int_to_ptr]. *)
  Definition ptr_no_provenance (p : ptr) : bool :=
    match int_to_ptr (ptr_to_int p) nil_prov with
    | raise_ret q => if eq_dec_ptr p q then true else false
    | _ => false
    end.

  Definition memory_bit_no_provenance (b : memory_bit) : bool :=
    match b with
    | Bit_ptr p _ => ptr_no_provenance p
    | _ => true
    end.

  Definition dvalue_base_no_provenance (v : dvalue_base) : bool :=
    match v with
    | DVALUE_Pointer p => ptr_no_provenance p
    | DVALUE_B _ (BYTE_Pointer p _) => ptr_no_provenance p
    | DVALUE_B _ (BYTE_Mixed bits) => forallb memory_bit_no_provenance bits
    | _ => true
    end.

  Fixpoint dvalue_no_provenance (dv : dvalue) : bool :=
    match dv with
    | DVALUE_Base v => dvalue_base_no_provenance v
    | DVALUE_Struct _ fields => forallb dvalue_no_provenance fields
    | DVALUE_Array _ elts => forallb dvalue_no_provenance elts
    end.

  Definition draw_ok (dt : dtyp) (v : dvalue) : bool :=
    dvalue_is_canonical dt v && dvalue_well_defined v && dvalue_no_provenance v.

  (* An arbitrary acceptable value of type [dt].

     A type with no default value ([void], [label], [token], [metadata],
     [x86_mmx], opaque types, and the floating-point kinds that are not
     implemented) has no acceptable value at all: [freeze] at such a type is
     an error, raised before any choice is made.  So the scheduler of the
     executable semantics, which answers with the default, always has an
     answer, and the [Stuck] below is never reached by it
     (Theory/FreezeFacts.v, Theory/Progress/ExecProgress.v). *)
  Definition draw_value {E B} `{DrawB -< B} `{FailureE -< E} (dt : dtyp) : ctree E B dvalue :=
    match default_dvalue_of_dtyp dt with
    | raise_ret _ =>
        v <- draw dt ;;
        if draw_ok dt v then ret v else Stuck
    | _ => raise FK_unclassified "freeze: the type has no value to give to poison"
    end.

  (** ** Freezing a [dvalue] *)

  Definition freeze_base {E B} `{DrawB -< B} `{FailureE -< E} `{OOME -< E} `{UBE -< E} (dt:dtyp) (dv : dvalue_base) : ctree E B dvalue :=
    match dv with
    | DVALUE_Poison => draw_value dt
    (* bytes freeze per bit: draw the replacement bits as a byte value of
       the same width ([draw_value] only gives byte values there; the
       other case of the match is unreachable) *)
    | DVALUE_B sz (BYTE_Mixed bits) =>
        if existsb is_poison_bit bits then
          x <- draw_value (DTYPE_B sz) ;;
          let fill := match x with
                      | DVALUE_Base (DVALUE_B _ bv) => dvalue_bv_to_memory_bits bv
                      | _ => []
                      end in
          ret (DVALUE_Base (DVALUE_B sz (freeze_mixed_bits sz fill bits)))
        else DVALUE_Base <$> ret dv
    | _ => DVALUE_Base <$> ret dv
    end.


  Definition freeze {E B} `{DrawB -< B} `{FailureE -< E} `{OOME -< E} `{UBE -< E} (dt:dtyp) (dv:dvalue) : ctree E B dvalue :=
    let f := fix freeze_h dv : dtyp -> ctree E B dvalue :=
        let freeze_fields : list dvalue -> list dtyp -> list dvalue -> ctree E B (list dvalue) :=
          fix loop (dvs:list dvalue) (dts:list dtyp)  (acc : list dvalue) : ctree E B (list dvalue) :=
            match dts, dvs with
            | [], [] => ret (rev_append acc [])
            | t::ts, v::vs =>
                v <- freeze_h v t ;;
                loop vs ts (v :: acc)
            | _, _ => raise FK_unclassified "freeze_fields: mismatched field types and values"
            end
        in
      match dv with
      | DVALUE_Base v => fun dt => freeze_base dt v
      | DVALUE_Struct _ fields =>
          fun dt =>
          match dt with
          | DTYPE_Struct p dts =>
              val <- freeze_fields fields dts [] ;;
              ret (DVALUE_Struct p val)
          | _ => raise FK_unclassified "freeze: type mismatch non-struct type"
          end
      | DVALUE_Array _ elts =>
          fun dt =>
            match dt with
            | DTYPE_Array v sz t =>
                let freeze_elts : list dvalue -> list dvalue -> ctree E B (list dvalue) :=
                  fix loop (dvs:list dvalue) (acc:list dvalue) : ctree E B (list dvalue) :=
                    match dvs with
                    | [] => ret (rev_append acc [])
                    | v::vs =>
                        v <- freeze_h v t ;;
                        loop vs (v::acc)
                    end
                in
                val <- freeze_elts elts [];;
                ret (DVALUE_Array v val)
            | _ => raise FK_unclassified "freeze: type mismatch non-array type"
            end
      end
    in f dv dt.

End Freeze.
