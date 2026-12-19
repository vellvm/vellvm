(* begin hide *)
From Stdlib Require Import
  Relations
  DecidableClass
  Program.Wf
  Numbers.HexadecimalString
  Lists.List. 

From Stdlib Require Import ZArith.BinInt.

From Flocq.IEEE754 Require Import
  Bits
  BinarySingleNaN
  Binary.

From ExtLib Require Import
  Core.RelDec
  Programming.Eqv
  Structures.Monads
  Data.Monads.EitherMonad
  Structures.Functor
  Data.Nat
  Data.List.

From Vellvm Require Import
  Numeric
  Utils
  Syntax
  Params
  EOU
  VellvmIntegers.

Import DList.

Require Import Stdlib.Program.Equality.

(* Import EqvNotation. *)
Import Logic.

Open Scope N_scope.
(* end hide *)

(** * Dynamic values
    Definition of the dynamic values manipulated by VIR.

  map_to {X} : (forall (n:N), fin n -> X)


 *)

#[global] Instance Eqv_nat : Eqv nat := (@eq nat).

(* Floating-point rounding mode *)
Definition FT_Rounding:mode := mode_NE.

Definition inttyp (x:N) : Type :=
  match x with
  | 1 => int1
  | 8 => int8
  | 16 => int16
  | 32 => int32
  | 64 => int64
  | _ => False
  end.

(* TODO: This probably should live somewhere else... *)
#[refine]#[local] Instance Decidable_eq_N : forall (x y : N), Decidable (eq x y) := {
    Decidable_witness := N.eqb x y
  }.
Proof.
apply N.eqb_eq.
Qed.

(* SAZ: TODO make this into typeclasses the way we did with bitint? *)
Definition ll_float  := Floats.float32.
Definition ll_double := Floats.float.

(* Sizeof is needed for for ConcatBytes case *)
Create HintDb dvalue.

Section DValue.
  Context {Pa : Params}.

  (* SAZ: TODO - move [memory_bit] and [dvalue_bv] to the memory model? *)
  Variant memory_bit :=
  | Bit_ptr (p:ptr) (idx : N)  (* idx'th bit of pointer p *)
  | Bit_psn                    (* poison *)
  | Bit_bit (b:@bit_int 1)     (* actual bit *)
  .    

  Definition Z_to_memory_bit (z:Z) :=
    Bit_bit (repr z).
  
  (** ** Byte values

      A [dvalue_bv bit_sz] is [bit_sz] bits of raw memory data, least
      significant first, each bit an integer bit, a bit of a pointer, or
      poison (LangRef, "Byte Type").  It is the carrier of [DVALUE_B], and at
      [bit_sz = 8] it is also a byte of memory ([memory_byte] in
      MemoryBytes.v).  There are three representations; which one a given
      bit pattern must use is fixed by [dvalue_bv_canonical] below:

      - [BYTE_Pointer]: a whole, aligned chunk of one pointer.
      - [BYTE_I]: only integer bits.
      - [BYTE_Mixed]: everything else, as an explicit list of bits.

      The canonicity invariants hold for values (e.g. inside a [DVALUE_B]).
      In the memory model a [BYTE_Mixed 8] may also be all poison: that is
      how an uninitialized byte is stored. *)
  Variant dvalue_bv (bit_sz:positive) :=
    (* Chunk number [idx] of pointer [p], when the pointer's bits are cut
       into consecutive [bit_sz]-bit chunks: bits
       [bit_sz * idx, ..., bit_sz * idx + bit_sz - 1] of [p].  None of the
       bits is poison.

       For example, with 8-byte pointers: at [bit_sz = 8] the chunks are the
       eight bytes of [p], [0 <= idx < 8]; at [bit_sz = 64] there is a single
       chunk, the whole pointer, at [idx = 0]; at [bit_sz = 32],
       [BYTE_Pointer p 1] is bytes 4..7.

       Canonical only when [bit_sz] is a whole number of bytes.  A run of
       pointer bits that is not a whole chunk -- an odd width, or a slice
       that does not start on a chunk boundary (bytes 1..2 of [p] at
       [bit_sz = 16]) -- has no index here, and is a [BYTE_Mixed]. *)
    | BYTE_Pointer (p:ptr) (idx:N)

    (* [bit_sz] integer bits, the value [x].  None of the bits is poison or
       part of a pointer. *)
    | BYTE_I (x:@bit_int bit_sz)

    (* [bit_sz] bits given one by one.  Canonical when:
       - [length bits = bit_sz];
       - the bits are not a whole aligned pointer chunk
         (else [BYTE_Pointer] is canonical) -- see [is_pointer_chunk];
       - not every bit is an integer bit (else [BYTE_I] is canonical), so
         some bit is poison or part of a pointer: pointer and integer bits
         may be mixed with no poison at all, and the pointer bits keep their
         provenance;
       - not every bit is poison (else [DVALUE_Poison] is canonical).
       The last invariant is about values only: in memory, an all-poison
       [BYTE_Mixed 8] is an uninitialized byte. *)
    | BYTE_Mixed (bits : list memory_bit)
  .
               
  Variant dvalue_base : Set :=
  | DVALUE_Pointer (p:ptr)
  | DVALUE_I (sz : positive) (x:@bit_int sz)
  | DVALUE_Iptr (x:iptr)
    (* TODO - this version | DVALUE_FP (fp:floating_point_variant) (x:@float_val fp) *)
  | DVALUE_Double (x:ll_double)
  | DVALUE_Float (x:ll_float)

  (* DESIGN CHOICE:
     - There is only one canonical representation of poison values.
     - It is a dvalue_base because it has no substructure
     - DVALUE_Poison has any (non-empty) type it needs to; its size can be
       calculated only given a type
     - An aggregate whose fields are all poison is DVALUE_Poison, not an
       aggregate of poisons: see "Canonical forms of dvalues" below.
   *)                   
  | DVALUE_Poison 
  | DVALUE_None
    (* Byte type carrier.  Invariant: length bits = sz  *)
  | DVALUE_B (sz : positive) (bv : dvalue_bv sz)
  .

  (* [Set Implicit Arguments] is in force (exported by [Utils]) and would
     make the size implicit, since it can be read off the payload's type.
     Keep it explicit: it is the index one actually matches on. *)
  Arguments DVALUE_I : clear implicits.
  Arguments DVALUE_B : clear implicits.

  
  (* The set of dynamic values manipulated by an LLVM program. *)
  Unset Elimination Schemes.
  Inductive dvalue : Set :=
  | DVALUE_Base (db : dvalue_base)      
  | DVALUE_Struct (packed:bool) (fields: list dvalue)
  | DVALUE_Array (vector:bool) (elts: list dvalue)
  .
  Set Elimination Schemes.


  Coercion DVALUE_Base : dvalue_base >-> dvalue.

  (* Partial coercion in the other direction *)
  Definition dvalue_to_dvalue_base (dv : dvalue) : EOU dvalue_base :=
    match dv with
    | DVALUE_Base d => ret d
    | _ => raise_error "dvalue_to_dvalue_base: got non-base value"
    end.

  Definition is_poison_bit (b : memory_bit) : bool :=
    match b with
    | Bit_psn => true
    | _ => false
    end.

  Definition is_int_bit (b : memory_bit) : bool :=
    match b with
    | Bit_bit _ => true
    | _ => false
    end.

  Definition is_ptr_bit (b : memory_bit) : bool :=
    match b with
    | Bit_ptr _ _ => true
    | _ => false
    end.

  (* The integer denoted by a list of bits, least significant first.  Only
     meaningful when every bit is an integer bit; other bits count as 0. *)
  Fixpoint int_bits_to_Z (bits : list memory_bit) : Z :=
    match bits with
    | [] => 0
    | Bit_bit b :: rest => unsigned b + Z.shiftl (int_bits_to_Z rest) 1
    | _ :: rest => Z.shiftl (int_bits_to_Z rest) 1
    end.

  (** ** Canonical [dvalue_bv]s

      Each bit pattern has exactly one canonical representation, the one
      the reader [memory_bytes_to_byte_value] produces:

      1. every bit poison: [DVALUE_Poison] (not a [dvalue_bv] at all);
      2. a whole, aligned chunk of one pointer ([is_pointer_chunk]):
         [BYTE_Pointer];
      3. every bit an integer bit: [BYTE_I];
      4. otherwise: [BYTE_Mixed].

      [dvalue_bv_canonical] states the conditions under which each
      constructor is the right one (the invariants in the comments on
      [dvalue_bv] above), and [dvalue_has_dtyp] demands them of every
      [DVALUE_B].  Canonicity is what makes serializing and then
      deserializing a value the identity. *)

  (* [bits] are the consecutive bits [j], [j+1], ... of the one pointer [p] *)
  Fixpoint all_pointer_bits_from (p : ptr) (j : N) (bits : list memory_bit) : bool :=
    match bits with
    | [] => true
    | Bit_ptr q i :: rest =>
        (if eq_dec_ptr p q then true else false)
        && N.eqb i j && all_pointer_bits_from p (1 + j) rest
    | _ => false
    end.

  (* [BYTE_Pointer]'s domain: [bit_sz] divides into bytes, and a run of
     [p]'s bits starting at bit [j] is chunk [j / bit_sz] exactly when it
     starts on a chunk boundary.  The reader applies the same test to the
     pointer slices it finds ([pointer_chunk_aligned], stated there on the
     slice's starting byte). *)
  Definition is_pointer_chunk (bit_sz : positive) (bits : list memory_bit) : bool :=
    match bits with
    | Bit_ptr p j :: _ =>
        N.eqb (Npos bit_sz mod 8) 0 && N.eqb (j mod Npos bit_sz) 0
        && all_pointer_bits_from p j bits
    | _ => false
    end.

  (* only a [BYTE_Mixed] can be all poison; such a value is [DVALUE_Poison] *)
  Definition dvalue_bv_all_poison {sz : positive} (bv : dvalue_bv sz) : bool :=
    match bv with
    | BYTE_Mixed bits => forallb is_poison_bit bits
    | _ => false
    end.

  Definition dvalue_bv_canonical {sz : positive} (bv : dvalue_bv sz) : bool :=
    match bv with
    | BYTE_I _ => true
    (* [memory_byte_of_dvalue_bv] starts chunk [i] at byte [(sz * i) / 8] and
       the reader inverts that with [(k * 8) / sz]; the two agree exactly when
       [sz] is a whole number of bytes.  Pointer bits at any other width are
       a [BYTE_Mixed]. *)
    | BYTE_Pointer _ _ => N.eqb ((Npos sz) mod 8) 0
    | BYTE_Mixed bits =>
        N.eqb (N.of_nat (List.length bits)) (Npos sz)
        && negb (is_pointer_chunk sz bits)    (* else [BYTE_Pointer] is canonical *)
        && negb (forallb is_int_bit bits)     (* else [BYTE_I] is canonical *)
        && negb (forallb is_poison_bit bits)  (* else [DVALUE_Poison] is canonical *)
    end.

  Definition dvalue_base_canonical (v : dvalue_base) : bool :=
    match v with
    | DVALUE_B _ bv => dvalue_bv_canonical bv
    | _ => true
    end.

  Definition dvalue_base_has_dtyp_base (v:dvalue_base) (dt:dtyp_base) : bool :=
    match v, dt with
    | DVALUE_Pointer a, DTYPE_Pointer => true
    | DVALUE_I sz _, DTYPE_I sz' => Pos.eqb sz sz'
    | DVALUE_Iptr _, DTYPE_Iptr => true
    | DVALUE_Double _, DTYPE_FP FP_double => true
    | DVALUE_Float _, DTYPE_FP FP_float => true
    | DVALUE_Poison, _ => true  (* poison has any type! (maybe non-void?) *)
    | DVALUE_None, DTYPE_Void => true (* maybe DVALUE_None has no type? *)
    (* the placeholder of a metadata operand: see [EXP_Metadata] *)
    | DVALUE_None, DTYPE_Metadata => true
    | DVALUE_B sz _, DTYPE_B sz' => Pos.eqb sz sz'
    | _, _ => false
    end.
  

  (* A dvalue does not determine its type: poison has every (non-empty)
     type, and an empty array says nothing about its element type.  Code that
     needs the type of a value must be given it (see, e.g., the typed
     arguments of [Call] in LLVMEvents.v). *)

  Definition double_to_hex_string (f : float) : string
    := "0x" ++ NilEmpty.string_of_uint (N.to_hex_uint (Z.to_N (unsigned (Float.to_bits f)))).

  Definition float_to_hex_string (f : float32) : string
    := double_to_hex_string (Float32.to_double f).

  #[global] Instance showFloat : Show float
    := {| show := double_to_hex_string |}.

  #[global] Instance showFloat32 : Show float32
    := {| show := float_to_hex_string |}.

  Definition show_memory_bit (mb : memory_bit) : string :=
    match mb with
    | Bit_ptr ptr n => show_ptr ptr ++ "[" ++ show n ++ "]"
    | Bit_psn => "p"
    | Bit_bit i => show (unsigned i)
    end.

  #[global] Instance showMemoryBit : Show memory_bit
    := {| show := show_memory_bit |}.                                          

  Definition show_dvalue_bv {sz:positive} (bv : dvalue_bv sz) : string :=
    match bv with
    | BYTE_Pointer p idx => show_ptr p ++ "[" ++ show idx ++ "]"
    | BYTE_I x => show (Zpos sz) ++ " " ++ show (unsigned x)
    (* Invariant: Byte_mixed _must_ not have all pointer / all poison / all bit values
       otherwise one of the three representations above would work
     *)        
    | BYTE_Mixed bits => "[" ++ show bits ++ "]"
    end.

  #[global] Instance showDvalueBV {sz : positive } : Show (dvalue_bv sz) :=
    {| show := show_dvalue_bv |}.                                          
  
  Definition show_dvalue_base (dv : dvalue_base) : string :=
    match dv with
    | DVALUE_Pointer a => "addr " ++ show_ptr a
    | DVALUE_I sz x => "i" ++ show (Zpos sz) ++ " " ++ show (unsigned x)
    | DVALUE_Iptr x => "intptr " ++ show (to_Z x)
    | DVALUE_Double x => "double " ++ show x
    | DVALUE_Float x => "float " ++ show x
    | DVALUE_Poison => "poison"
    | DVALUE_None => "none"
    | DVALUE_B sz x => "b" ++ show (Zpos sz) ++ " " ++ show x
    end.      

  #[global] Instance showDvalueBase : Show dvalue_base
    := {| show := show_dvalue_base |}.
  
  Fixpoint show_dvalue (dv : dvalue) : string :=
    match dv with
    | DVALUE_Base db => show db
    | DVALUE_Struct p fields =>
        if p then
          "<{" ++ String.concat ", " (map show_dvalue fields) ++ "}>"
        else "{" ++ String.concat ", " (map show_dvalue fields) ++ "}"
    | DVALUE_Array false elts => "[" ++ String.concat ", " (map show_dvalue elts) ++ "]"
    | DVALUE_Array true elts => "< " ++ String.concat ", " (map show_dvalue elts) ++ ">"
    end.

  #[global] Instance showDValue : Show dvalue
   := {| show := show_dvalue |}.                                       


  Section DvalueInd.
  (* Induction principles ----------------------------------------------------- *)
    
    Variable P : dvalue -> Prop.
    Hypothesis IH_Base : forall dv, P (DVALUE_Base dv).
    Hypothesis IH_Struct        : forall p (fields: list dvalue) (IH : Forall P fields), P (DVALUE_Struct p fields).
    Hypothesis IH_Array         : forall v (elts: list dvalue) (IH : Forall P elts), P (DVALUE_Array v elts).
    Lemma dvalue_ind : forall (dv:dvalue), P dv.
    Proof using All.
      fix IH 1.
      remember P as P0 in IH.
      destruct dv; auto; subst.
      - apply IH_Struct.
        induction fields; eauto.
      - apply IH_Array.
        induction elts; eauto.
    Qed.
  End DvalueInd.

  Section DecidableEquality.

    Lemma memory_bit_eq_dec : forall (b1 b2 : memory_bit), {b1 = b2} + {b1 <> b2}.
    Proof.
      intros b1 b2.
      decide equality; subst.
      - destruct (N.eq_dec idx idx0); subst; auto.
      - destruct (eq_dec_ptr p p0); subst; auto.
      - destruct (Integers.eq_dec b b0); subst; auto.
    Defined.

    Lemma dvalue_bv_eq_dec : forall {sz} (bv1 bv2 : dvalue_bv sz), {bv1 = bv2} + {bv1 <> bv2}.
    Proof.
      intros *.
      destruct bv1; destruct bv2; try solve [right; intros H; inversion H].
      - destruct (eq_dec_ptr p p0); subst; auto.
        destruct (N.eq_dec idx idx0); subst; auto.
        right; intros H; inversion H; contradiction.
        right; intros H; inversion H; contradiction.
      - destruct (Integers.eq_dec x x0); subst; auto.
        right. intros H; inversion H. subst_existT. contradiction.
      - destruct (list_eq_dec memory_bit_eq_dec bits bits0); subst; auto.
         + right. intros H. inversion H. subst_existT. contradiction.
    Qed.
      
    Lemma dvalue_base_eq_dec : forall (v1 v2 : dvalue_base), {v1 = v2} + {v1 <> v2}.
    Proof.
      intros.
      destruct v1; destruct v2; try solve [right; intros H; inversion H].
      - destruct (eq_dec_ptr p p0); subst; auto. right; intros H; inversion H; contradiction.
      - destruct (Pos.eq_dec sz sz0); subst.
         + destruct (Integers.eq_dec x x0); subst; auto.
           right. intros H; inversion H. subst_existT. contradiction.
         + right. intros H. inversion H. subst_existT. contradiction.
      - destruct (eq_dec_iptr x x0); subst; auto.
        right. intros H. inversion H. subst_existT. contradiction.
      - destruct (Float.eq_dec x x0); subst; auto.
        right. intros H. inversion H. subst_existT. contradiction.
      - destruct (Float32.eq_dec x x0); subst; auto.
        right. intros H. inversion H. subst_existT. contradiction.
      - left; auto.
      - left; auto.
      - destruct (Pos.eq_dec sz sz0); subst.
        + destruct (dvalue_bv_eq_dec bv bv0); subst; auto.
          right. intros H. inversion H. subst_existT. contradiction.
        + right. intros H. inversion H. subst_existT. contradiction.
    Defined.

    Lemma dvalue_eq_dec : forall (dv1 dv2 : dvalue), {dv1 = dv2} + {dv1 <> dv2}.
    Proof.
      refine (fix f v1 v2 :=
                let lsteq_dec := list_eq_dec f in
                match v1, v2 with
                | DVALUE_Base v1, DVALUE_Base v2 => _
                | DVALUE_Struct p fields, DVALUE_Struct p' fields' => _
                | DVALUE_Array v elts, DVALUE_Array v' elts' => _
                | _, _ => _                                                                   
                end); try (ltac:(dec_dtyp); fail).
      - destruct (dvalue_base_eq_dec v1 v2).
        + left; subst; reflexivity.
        + right; intros H; inversion H. contradiction.
      - destruct (bool_dec p p').
        + destruct (lsteq_dec fields fields').
          * left; subst; reflexivity.
          * right; intros H; inversion H. contradiction.
        + right; intros H; inversion H. contradiction.
      - destruct (bool_dec v v').
        * destruct (lsteq_dec elts elts').
          --  left; subst; reflexivity.
          -- right; intros H; inversion H. contradiction.
        * right; intros H; inversion H. contradiction.
    Defined.

    Definition dvalue_eqb (dv1 dv2 : dvalue) : bool :=
      if dvalue_eq_dec dv1 dv2 then true else false.
    
    #[global] Instance eq_dec_dvalue : RelDec (@eq dvalue) := RelDec_from_dec (@eq dvalue) (@dvalue_eq_dec).
    #[global] Instance eqv_dvalue : Eqv dvalue := (@eq dvalue).
    Hint Unfold eqv_dvalue : core.
  
    Hint Unfold eqv_dvalue : core.

    Definition dvalue_is_poison (dv : dvalue) : bool :=
      match dv with
      | DVALUE_Base DVALUE_Poison => true
      | _ => false
      end.

    Lemma dvalue_is_poison_true : forall d,
        dvalue_is_poison d = true -> d = DVALUE_Base DVALUE_Poison.
    Proof. intros [db | p f | v e] H; [destruct db | |]; cbn in H; try discriminate; reflexivity. Qed.

    Lemma dvalue_is_poison_false : forall d,
        dvalue_is_poison d = false -> d <> DVALUE_Base DVALUE_Poison.
    Proof. intros d H C; subst; discriminate. Qed.

    (** The address of a pointer value. *)
    Definition dvalue_ptr_address (v : dvalue) : option Z :=
      match v with
      | DVALUE_Base (DVALUE_Pointer p) => Some (ptr_to_int p)
      | _ => None
      end.

    (** LangRef (Well-Defined Values): "a value is *well defined* if the
        value does not have an undef bit and is not poison ...  An aggregate
        value or vector is well defined if its elements are well defined."
        ([undef] is denoted as poison.)  This is what the [noundef]
        attribute and [!noundef] metadata require. *)
    Definition dvalue_base_well_defined (v : dvalue_base) : bool :=
      match v with
      | DVALUE_Poison => false
      (* a byte value with some poison bits *)
      | DVALUE_B _ (BYTE_Mixed bits) => negb (existsb is_poison_bit bits)
      | _ => true
      end.

    Fixpoint dvalue_well_defined (dv : dvalue) : bool :=
      match dv with
      | DVALUE_Base v => dvalue_base_well_defined v
      | DVALUE_Struct _ fields => forallb dvalue_well_defined fields
      | DVALUE_Array _ elts => forallb dvalue_well_defined elts
      end.
    
    Lemma ibinop_eq_dec : forall (op1 op2:ibinop), {op1 = op2} + {op1 <> op2}.
    Proof.
      intros.
      repeat decide equality.
    Qed.

    Lemma fbinop_eq_dec : forall (op1 op2:fbinop), {op1 = op2} + {op1 <> op2}.
    Proof.
      intros.
      repeat decide equality.
    Qed.

    Lemma icmp_eq_dec : forall (op1 op2:icmp), {op1 = op2} + {op1 <> op2}.
    Proof.
      intros.
      repeat decide equality.
    Qed.

    Lemma fcmp_eq_dec : forall (op1 op2:fcmp), {op1 = op2} + {op1 <> op2}.
    Proof.
      intros.
      repeat decide equality.
    Qed.

    Lemma fast_math_eq_dec : forall (op1 op2:fast_math), {op1 = op2} + {op1 <> op2}.
    Proof.
      intros.
      repeat decide equality.
    Qed.

    Lemma conversion_type_eq_dec : forall (op1 op2:conversion_type), {op1 = op2} + {op1 <> op2}.
    Proof.
      intros.
      repeat decide equality.
    Qed.

    Arguments ibinop_eq_dec: clear implicits.
    Arguments fbinop_eq_dec: clear implicits.
    Arguments icmp_eq_dec: clear implicits.
    Arguments fcmp_eq_dec: clear implicits.
    Arguments fast_math_eq_dec: clear implicits.
    Arguments conversion_type_eq_dec: clear implicits.

    Ltac __abs := right; intros H; inversion H; contradiction.
    Ltac __eq := left; subst; reflexivity.

  End DecidableEquality.

  (* SAZ: Not sure why these are needed *)
  (*
  Definition is_DVALUE_I1 (d:dvalue) : bool :=
    match d with
    | DVALUE_I 1 _ => true
    | _ => false
    end.

  Definition is_DVALUE_I8 (d:dvalue) : bool :=
    match d with
    | DVALUE_I 8 _ => true
    | _ => false
    end.

  Definition is_DVALUE_I16 (d:dvalue) : bool :=
    match d with
    | DVALUE_I 16 _ => true
    | _ => false
    end.

  Definition is_DVALUE_I32 (d:dvalue) : bool :=
    match d with
    | DVALUE_I 32 _ => true
    | _ => false
    end.

  Definition is_DVALUE_I64 (d:dvalue) : bool :=
    match d with
    | DVALUE_I 64 _ => true
    | _ => false
    end.

   *)

  Definition is_DVALUE_IX (d:dvalue_base) : bool :=
    match d with
    | DVALUE_I _ _ => true
    | _ => false
    end.
  
  Class ToDvalueBase I : Type :=
    { tdb : I -> dvalue_base;
    }.

  #[global] Existing Instance VMemInt_iptr. 

  #[global] Instance ToDvalue_iptr : ToDvalueBase iptr :=
    { tdb := DVALUE_Iptr }.

  #[global] Instance ToDvalue_Int `{sz : positive} : ToDvalueBase (@bit_int sz) :=
    { tdb := DVALUE_I sz }.

  Definition dvalue_base_int_unsigned (dv : dvalue_base) : Z
    := match dv with
       | DVALUE_I sz x => unsigned x
       | DVALUE_Iptr x => to_unsigned x
       | _ => 0
       end.

  (* SAZ: Could consider adding a typeclass to construct poison values from dtyp or dtyp_base *)
  (* SAZ: Could inline this definition since it no longer depends on t *)
  Definition dvp (t : dtyp_base) : dvalue_base := DVALUE_Poison.
  
  (* Arithmetic Operations ---------------------------------------------------- *)
  Section ARITHMETIC.

    (* Evaluate integer opererations to get a dvalue.

     These operations are between VInts, which are "vellvm"
     integers. This is a typeclass that wraps all of the integer
     operations that we use for integer types with different bitwidths.

     *)

    Definition eval_int_op {Int} `{VMemInt Int} `{ToDvalueBase Int} (iop:ibinop) (x y: Int) : EOU dvalue_base :=
      match iop with
      | Add nuw nsw =>
          if orb (andb nuw (mequ (madd_carry x y mzero) mone))
               (andb nsw (mequ (madd_overflow x y mzero) mone))
          then ret (dvp mdtyp_of_int)
          else tdb <$> madd x y
                         
      | Sub nuw nsw =>
          if orb (andb nuw (mequ (msub_borrow x y mzero) mone))
               (andb nsw (mequ (msub_overflow x y mzero) mone))
          then ret (dvp mdtyp_of_int)
          else tdb <$> (msub x y)
                         
      | Mul nuw nsw =>
          res <- mmul x y;;

          let res_u' := ((munsigned x) * (munsigned y))%Z in
          let res_s' := ((msigned x) * (msigned y))%Z in

          let min_s_bound := match fmap (fun m => m >? res_s') mmin_signed with
                             | None => false
                             | Some x => x
                             end in
          let max_s_bound := match fmap (fun m => res_s' >? m) mmax_signed with
                             | None => false
                             | Some x => x
                             end in

          if dtyp_base_eq_dec mdtyp_of_int DTYPE_Iptr
          then
            if (res_u' >? munsigned res)
            then raise_oom "Multiplication overflow on iptr."
            else ret (tdb res)
          else
            if orb (andb nuw (res_u' >? munsigned res))
                 (andb nsw (orb min_s_bound max_s_bound))
            then ret (dvp mdtyp_of_int)
            else ret (tdb res)

      | Shl nuw nsw =>
          if dtyp_base_eq_dec (@mdtyp_of_int Int _) DTYPE_Iptr
          then
            res <- mshl x y;;
            let res_u := munsigned res in
            let res_u' := Z.shiftl (munsigned x) (munsigned y) in
            (* TODO: Do we need to check for the unsigned case? Return result anyway? *)
            if (res_u' >? res_u)
            then raise_oom "Shl unsigned overflow on iptr."
            else
              ret (tdb res)
          else
            (* Check the shift amount before computing anything: both [mshl]
               and [Z.shiftl] build the full unbounded shifted value, so
               e.g. [shl i64 1, -1] would otherwise construct a 2^64-bit
               integer. *)
            if option_pred (fun bw => munsigned y >=? Zpos bw) mbitwidth
            then ret (dvp mdtyp_of_int)
            else
              res <- mshl x y;;
              let res_u := munsigned res in
              let res_u' := Z.shiftl (munsigned x) (munsigned y) in

              (* Unsigned shift x right by bitwidth - y. If shifted x != sign bit * (2^y - 1),
                 then there is overflow. *)
              if andb nuw (res_u' >? res_u)
              then ret (dvp mdtyp_of_int)
              else
                (* Need to separate this out because mnegative can OOM *)
                if nsw
                then
                  match mbitwidth with
                  | None =>
                      ret (tdb res)
                  | Some bw =>
                      (* TODO: should this OOM here? *)
                      nres <- mnegative res;;
                      if (negb (Z.shiftr (munsigned x)
                                  (Zpos bw - munsigned y)
                                =? (munsigned nres)
                                   * (Z.pow 2 (munsigned y) - 1))%Z)
                      then ret (dvp mdtyp_of_int)
                      else ret (tdb res)
                  end
                else ret (tdb res)

      | UDiv ex => 
          if (munsigned y =? 0)%Z
          then raise_ub "Unsigned division by 0."
          else if andb ex (negb ((munsigned x) mod (munsigned y) =? 0))%Z
               then ret (dvp mdtyp_of_int)
               else ret (tdb (mdivu x y))

      | SDiv ex =>
          if dtyp_base_eq_dec mdtyp_of_int DTYPE_Iptr
          then raise_error "Signed division for iptr."
          else
            (* What does signed i1 mean? *)
            if (msigned y =? 0)%Z
            then raise_ub "Signed division by 0."
            else
              if (from_option false (fmap (fun min => min =? msigned x) mmin_signed) && (msigned y =? -1))%Z
              then raise_ub "Signed division overflow."
              else if andb ex (negb ((msigned x) mod (msigned y) =? 0))%Z
                   then ret (dvp mdtyp_of_int)
                   else tdb <$> mdivs x y                      
                                  
      | LShr ex =>
          if option_pred (fun bw => (munsigned y) >=? Zpos bw) mbitwidth && negb (dtyp_base_eqb mdtyp_of_int DTYPE_Iptr)
          then ret (dvp mdtyp_of_int)
          else if andb ex (negb ((munsigned x)
                                   mod (Z.pow 2 (munsigned y)) =? 0))%Z
               then ret (dvp mdtyp_of_int)
               else ret (tdb (mshru x y))
                        
      | AShr ex =>
          if dtyp_base_eq_dec mdtyp_of_int DTYPE_Iptr
          then raise_error "Arithmetic shift for iptr."
          else
            if option_pred (fun bw => (munsigned y) >=? Zpos bw) mbitwidth
            then ret (dvp mdtyp_of_int)
            else if andb ex (negb ((munsigned x)
                                     mod (Z.pow 2 (munsigned y)) =? 0))%Z
                 then ret (dvp mdtyp_of_int)
                 else ret (tdb (mshr x y))
                          
      | URem =>
          if (munsigned y =? 0)%Z
          then raise_ub "Unsigned mod 0."
          else ret (tdb (mmodu x y))

      | SRem =>
          if dtyp_base_eq_dec mdtyp_of_int DTYPE_Iptr
          then raise_error "Signed division for iptr."
          else
            if (msigned y =? 0)%Z
            then raise_ub "Signed mod 0."
            else
              (* LangRef: "Overflow also leads to undefined behavior ... by
                 taking the remainder of a 32-bit division of -2147483648 by
                 -1", even though the remainder itself does not overflow. *)
              if (from_option false (fmap (fun min => min =? msigned x) mmin_signed) && (msigned y =? -1))%Z
              then raise_ub "Signed mod overflow."
              else tdb <$> mmods x y
                           
      | And =>
          ret (tdb (mand x y))

      | Or b =>
          if b then
            (* TODO: disjoint causes poison for non-disjoint `or` inputs
               I've currently implemented the disjointness check by
               seeing whether `or` and `xor` give the same result.  
             *)
            if mequ (mor x y) (mxor x y) then
              ret (tdb (mor x y))
            else ret (dvp mdtyp_of_int)
          else 
            ret (tdb (mor x y))

      | Xor =>
          ret (tdb (mxor x y))
      end.
    Arguments eval_int_op _ _ _ : simpl nomatch.

    (* Evaluate the given iop on the given arguments according to the bitsize *)
    (* TODO: Needed? If not, delete *)
    (* Definition integer_op (bits:positive) (iop:ibinop) (x y:@bit_int bits) : EOU dvalue := *)
    (*   eval_int_op iop x y. *)
    (* Arguments integer_op _ _ _ _ : simpl nomatch. *)

  (* Convert written integer constant to corresponding integer with bitsize bits.
     Takes the integer modulo 2^bits. *)
  Definition coerce_integer_to_int (bits:option positive) (i:Z) : EOU dvalue_base :=
    match bits with
    | Some sz  => ret (DVALUE_I sz (repr i))
    | None    =>
        i' <- mrepr i;;
        ret (DVALUE_Iptr i')
    end.
  Arguments coerce_integer_to_int _ _ : simpl nomatch.

  (* Integer iop evaluation, called from eval_iop.
     Here the values must be integers. Helper defined
     in order to prevent eval_iop from being recursive. *)
  Definition eval_iop_integer_base (iop : ibinop) (v1 v2 : dvalue_base) : EOU dvalue_base.
  Proof.
    refine
      (match v1, v2 with
       | DVALUE_I sz1 i1, DVALUE_I sz2 i2 =>
           _
       | DVALUE_Iptr i1, DVALUE_Iptr i2 =>
           eval_int_op iop i1 i2
       | _, DVALUE_Poison             =>
           if iop_is_div iop
           then raise_ub "Division by poison."
           else ret DVALUE_Poison
       | DVALUE_Poison, _             =>
           (* A poison dividend does not hide a bad divisor: dividing by 0
              is UB whatever the dividend.  And the dividend could be
              INT_MIN, so for sdiv and srem a divisor of -1 is UB too.
              Otherwise the result is poison. *)
           if iop_is_div iop
           then
             y <- match v2 with
                 | DVALUE_I sz2 i2 => ret (@Integers.signed sz2 i2)
                 | DVALUE_Iptr i2 => ret (to_Z i2)
                 | _ => raise_error "ill_typed-iop: division"
                 end;;
             if (y =? 0)%Z
             then raise_ub "Division of poison by 0."
             else
               if (match iop with SDiv _ | SRem => true | _ => false end && (y =? -1))%Z
               then raise_ub "Signed division/remainder poison overflow"
               else ret DVALUE_Poison
           else ret DVALUE_Poison
       | _, _                           => raise_error "ill_typed-iop"
       end).
    destruct (Pos.eq_dec sz1 sz2); subst.
    - apply (eval_int_op iop i1 i2).
    - apply (raise_error "ill_typed-iop: integer bitwidth mismatch.").
  Defined.

  (** ** Canonical forms of dvalues

      Poison has one constructor, [DVALUE_Poison], and it has no type of its
      own.  So a value of aggregate type could be written in several ways:
      [{i32, i32}] has the candidate values [DVALUE_Poison] and
      [DVALUE_Struct [poison; poison]], which serialize to the same bytes.
      Every well-typed value has exactly one representation, the *canonical*
      one, and every operation of the semantics returns it.  Which
      representation is canonical depends on the type, not on the value
      alone, so the functions that build aggregates and poison take the type.

      - An *empty* type has no scalar leaves: [{}], [[0 x T]], and
        aggregates built only from empty types, such as [{ {} }] or
        [[3 x {}]] ([dtyp_is_empty]).  It occupies no memory and has exactly
        one value, [empty_dvalue_of_dtyp]: the aggregate of the empty values
        of its fields.  That value is not poison, and [DVALUE_Poison] is not
        a value of an empty type: there are no bits to be poison.

      - At a non-empty aggregate type, a value all of whose fields *of
        non-empty type* are poison is [DVALUE_Poison], never an aggregate of
        poisons ([agg_is_poison]).  So [{i32, i32}] with both fields poison
        is [DVALUE_Poison]; so is [{ {}, i32 }] with a poison [i32].  A
        struct with one defined field stays a [DVALUE_Struct].

      - The fields of an aggregate are themselves canonical at their types.

      - A [DVALUE_B] holds a canonical [dvalue_bv] ([dvalue_bv_canonical]).

      [dvalue_has_dtyp] states these invariants, [dvalue_is_canonical]
      checks them, and the reader
      [memory_bytes_to_dvalue] (MemoryBytes.v) produces canonical values, so
      that writing a well-typed value to memory and reading it back is the
      identity.

      Maintaining the invariant:

      - build an aggregate with [canonicalize_agg dt vs], where [dt] is the
        type of the *result*, never with [DVALUE_Struct] / [DVALUE_Array]
        directly (unless some field is known to be defined);
      - make poison at a type with [poison_of_dtyp dt], never with
        [DVALUE_Poison] directly (unless the type is known to be a scalar or
        a vector);
      - when taking a value of aggregate type apart, accept [DVALUE_Poison]
        and expand it by the type ([vector_elts], [insert_value],
        [extract_value], the writer [dvalue_to_memory_bytes]).

      Vectors are the simple case: their elements are scalars, so a vector
      type is never empty (a zero-length vector is not legal IR) and a vector
      is poison exactly when every lane is. *)

  (* A type with no scalar leaves.  It stops at the first leaf it finds. *)
  Fixpoint dtyp_is_empty (dt : dtyp) : bool :=
    match dt with
    | DTYPE_Base _ => false
    | DTYPE_Struct _ fields => forallb dtyp_is_empty fields
    | DTYPE_Array _ sz t => N.eqb sz 0 || dtyp_is_empty t
    end.

  (* The one value of an empty type.  (At a non-empty type the result is
     not meaningful: a scalar leaf is filled in with poison.) *)
  Fixpoint empty_dvalue_of_dtyp (dt : dtyp) : dvalue :=
    match dt with
    | DTYPE_Base _ => DVALUE_Base DVALUE_Poison
    | DTYPE_Struct p fields => DVALUE_Struct p (List.map empty_dvalue_of_dtyp fields)
    | DTYPE_Array v sz t => DVALUE_Array v (repeat (empty_dvalue_of_dtyp t) (N.to_nat sz))
    end.

  (* Poison at type [dt].  An empty type has no poison value; its only
     value stands in. *)
  Definition poison_of_dtyp (dt : dtyp) : dvalue :=
    if dtyp_is_empty dt then empty_dvalue_of_dtyp dt else DVALUE_Base DVALUE_Poison.

  (* Every field of non-empty type is poison.  [dts] are the fields' types;
     a length mismatch (an ill-typed value) answers [false]. *)
  Fixpoint fields_all_poison (dts : list dtyp) (vs : list dvalue) : bool :=
    match dts, vs with
    | [], [] => true
    | t :: dts', v :: vs' =>
        (dtyp_is_empty t || dvalue_is_poison v) && fields_all_poison dts' vs'
    | _, _ => false
    end.

  (* The aggregate of type [dt] with fields / elements [vs] is poison.  An
     array's elements share one type, so when the array type is not empty
     that type is not empty either and every element must be poison.  Like
     [forallb], the tests stop at the first field that is not poison: a
     vector with a defined lane 0 costs one test. *)
  Definition agg_is_poison (dt : dtyp) (vs : list dvalue) : bool :=
    negb (dtyp_is_empty dt)
    && match dt with
       | DTYPE_Struct _ dts => fields_all_poison dts vs
       | DTYPE_Array _ _ _ => forallb dvalue_is_poison vs
       | DTYPE_Base _ => true
       end.

  (* The canonicalising constructor for aggregates: the value of aggregate
     type [dt] whose fields / elements are [vs], each canonical at its own
     type.  The [packed] / [vector] flag comes from the type.  ([dt] must be
     an aggregate type; at a base type the answer is poison.) *)
  Definition canonicalize_agg (dt : dtyp) (vs : list dvalue) : dvalue :=
    if agg_is_poison dt vs then DVALUE_Base DVALUE_Poison
    else match dt with
         | DTYPE_Struct p _ => DVALUE_Struct p vs
         | DTYPE_Array v _ _ => DVALUE_Array v vs
         | DTYPE_Base _ => DVALUE_Base DVALUE_Poison
         end.

  (** [dvalue_is_canonical dt dv]: the executable statement of the
      invariants above -- [dv] is a value of type [dt] in canonical form.
      It decides [dvalue_has_dtyp] ([dvalue_is_canonical_iff], below).

      - Poison is canonical at every non-empty type, and at no empty one.
      - Any other base value must have the base type, and a byte value must
        hold a canonical [dvalue_bv].
      - A struct must carry the type's [packed] flag, must not be a struct
        that should have been written as poison ([agg_is_poison]), and must
        have one canonical field per field type.
      - An array or vector must carry the type's [vector] flag, have the
        type's length and a non-void element type, must not be one that
        should have been written as poison, and must have canonical
        elements.  (At an empty array type -- length 0, or elements of empty
        type -- nothing is poison.)

      The one value of an empty type is canonical there
      ([empty_dvalue_of_dtyp]): none of its fields is poison, and
      [agg_is_poison] is false at an empty type. *)
  Fixpoint dvalue_is_canonical (dt : dtyp) (dv : dvalue) {struct dv} : bool :=
    match dv, dt with
    | DVALUE_Base DVALUE_Poison, _ => negb (dtyp_is_empty dt)
    | DVALUE_Base b, DTYPE_Base tb =>
        dvalue_base_has_dtyp_base b tb && dvalue_base_canonical b
    | DVALUE_Struct p fields, DTYPE_Struct q dts =>
        let fix go (ts : list dtyp) (vs : list dvalue) {struct vs} : bool :=
          match ts, vs with
          | [], [] => true
          | t :: ts', v :: vs' => dvalue_is_canonical t v && go ts' vs'
          | _, _ => false
          end in
        Bool.eqb p q
        && negb (agg_is_poison dt fields)
        && go dts fields
    | DVALUE_Array v elts, DTYPE_Array w sz t =>
        Bool.eqb v w
        && (if NO_VOID_dec t then true else false)
        && N.eqb (N.of_nat (List.length elts)) sz
        && negb (agg_is_poison dt elts)
        && forallb (dvalue_is_canonical t) elts
    | _, _ => false
    end.

  (** ** Poison at vector type

      A vector value is a [DVALUE_Array true] of its lanes, or the scalar
      [DVALUE_Poison] when every lane is poison (see "Canonical forms"
      above); the constant [<N x T> poison] denotes the latter too.  The
      value alone does not say which type a [DVALUE_Poison] has, so the
      element-wise operations below take the instruction's type: at a vector
      type [vector_elts] expands either representation to its list of lanes.
      They build their results with [canonicalize_agg] at the result's
      type. *)
  Definition vector_elts sz (v : dvalue) : option (list dvalue) :=
    match v with
    | DVALUE_Array true elts => Some elts
    | DVALUE_Base DVALUE_Poison =>
        Some (repeat (DVALUE_Base DVALUE_Poison) (N.to_nat sz))
    | _ => None
    end.

  (** ** A value is of the type it is used at

      A value that an event answers with (a read of a local or of a
      global, a conversion through the memory, the bounds check of an
      address) is tested against the type it is used at before an
      operation sees it.  The operations test the type of the
      instruction, not that their operands have it. *)
  Definition assert_typed (top : option dtyp) (v : dvalue) : EOU dvalue :=
    match top with
    | Some t =>
        if dvalue_is_canonical t v then ret v
        else raise_error "a value is not of the type it is used at"
    | None => ret v
    end.

  (* The type of one lane: the element type of a vector type, and the
     type itself otherwise. *)
  Definition lane_dtyp (dt : dtyp) : dtyp :=
    match dt with
    | DTYPE_Array true _ t => t
    | _ => dt
    end.

  (** ** Is an operation supported at a type?

      Each operation first tests the type of its operands: that it is a
      type the operation applies to, and one at which Vellvm supports it.
      The test is on the operation and the type, before the operands are
      looked at.  So an operation that is ill typed or not supported
      fails on every operand, a poison one included: if it gave poison
      there, a value that refines the poison would fail where the poison
      did not. *)

  (* A vector type has a lane at least, of a base type that is not
     [void] (LangRef: "Vector of N elements of a primitive type; N must
     be greater than 0").  The operations that make a poison lane, or
     poison at the vector type, ask for it: [<0 x i32>] and [<2 x {}>]
     have no poison. *)
  Definition vector_dtyp_ok (dt : dtyp) : bool :=
    match dt with
    | DTYPE_Array true sz (DTYPE_Base t) =>
        negb (N.eqb sz 0) && (if NO_VOID_base_dec t then true else false)
    | _ => false
    end.

  (* An aggregate type that [extractvalue] and [insertvalue] walk has no
     [void] in it: on a poison aggregate they go on with [poison_of_dtyp]
     of the field, which is a value of the field's type only then. *)
  Definition agg_supported (dt : dtyp) : bool :=
    if NO_VOID_dec dt then true else false.

  (* Integer arithmetic applies to the integer types and to vectors of
     them.  [iptr] has no sign in the infinite model, so the operations
     that read a sign are not supported there. *)
  Definition iop_supported (iop : ibinop) (dt : dtyp) : bool :=
    match lane_dtyp dt with
    | DTYPE_Base (DTYPE_I _) => true
    | DTYPE_Base DTYPE_Iptr =>
        match iop with
        | SDiv _ | SRem | AShr _ => false
        | _ => true
        end
    | _ => false
    end.

  (* The floating-point types that have values: [float] and [double],
     and vectors of them. *)
  Definition fp_supported (dt : dtyp) : bool :=
    match lane_dtyp dt with
    | DTYPE_Base (DTYPE_FP (FP_float | FP_double)) => true
    | _ => false
    end.

  (* [frem] is not implemented: the library of floating-point numbers
     has no remainder. *)
  Definition fop_supported (fop : fbinop) (dt : dtyp) : bool :=
    match fop with
    | FRem => false
    | _ => fp_supported dt
    end.

  (* [dt] is the operands' type.  The vector case is split off from the
     scalar dispatcher [eval_iop_integer_base] because otherwise eval_iop
     would have to be recursive to allow for vector calculations, but rocq
     can't find a fixpoint. *)
  Definition eval_iop iop (dt : dtyp) v1 v2 : EOU dvalue :=
    if negb (iop_supported iop dt)
    then raise_error ("iop: " ++ (show iop) ++ " is not supported at type " ++ (show dt))
    else
    match dt with
    | DTYPE_Array true sz _ =>
        match vector_elts sz v1, vector_elts sz v2 with
        | Some elts1, Some elts2 =>
            let n := N.length elts1 in
            let m := N.length elts2 in
            if n =? m  then
              elts1' <- map_monad dvalue_to_dvalue_base elts1 ;;
              elts2' <- map_monad dvalue_to_dvalue_base elts2 ;;
              ans <- vec_loop (eval_iop_integer_base iop) (List.combine elts1' elts2') ;;
              ret (canonicalize_agg dt (List.map DVALUE_Base ans))
            else
              raise_ub ("iop: " ++ (show iop) ++  " of different-length vectors")
        | _, _ => raise_error "eval_iop called on illegal dvalue"
        end
    | _ =>
        match v1, v2 with
        | (DVALUE_Base v1), (DVALUE_Base v2) =>
            DVALUE_Base <$> (eval_iop_integer_base iop v1 v2)
        | _, _ => raise_error "eval_iop called on illegal dvalue"
        end
    end.
  Arguments eval_iop _ _ _ _ : simpl nomatch.

  Definition eval_int_icmp {Int} `{VMI : VMemInt Int} (samesign:bool) icmp (x y : Int) : EOU dvalue_base :=
    c <- match icmp with
        | Eq => ret (mcmpu Ceq x y)
        | Ne => ret (mcmpu Cne x y)
        | Ugt => ret (mcmpu Cgt x y)
        | Uge => ret (mcmpu Cge x y)
        | Ult => ret (mcmpu Clt x y)
        | Ule => ret (mcmpu Cle x y)
        | Sgt =>
            if dtyp_base_eq_dec (@mdtyp_of_int Int VMI) DTYPE_Iptr
            then raise_error "Signed '>' comparison on iptr type."
            else ret (mcmp Cgt x y)
        | Sge =>
            if dtyp_base_eq_dec (@mdtyp_of_int Int VMI) DTYPE_Iptr
            then raise_error "Signed '>=' comparison on iptr type."
            else ret (mcmp Cge x y)
        | Slt =>
            if dtyp_base_eq_dec (@mdtyp_of_int Int VMI) DTYPE_Iptr
            then raise_error "Signed '<' comparison on iptr type."
            else ret (mcmp Clt x y)
        | Sle =>
            if dtyp_base_eq_dec (@mdtyp_of_int Int VMI) DTYPE_Iptr
            then raise_error "Signed '>' comparison on iptr type."
            else ret (mcmp Cle x y)
        end;;
    ret ((* Check for sign *)
        if samesign && negb (msamesign x y) then
          (dvp  (DTYPE_I 1))
        else if c
             then DVALUE_I 1 (Integers.one)
             else DVALUE_I 1 (Integers.zero)).
  Arguments eval_int_icmp _ _ _ _ : simpl nomatch.

  Definition double_op (fop:fbinop) (v1:ll_double) (v2:ll_double) : EOU dvalue_base :=
    match fop with
    | FAdd => ret (DVALUE_Double (b64_plus FT_Rounding v1 v2))
    | FSub => ret (DVALUE_Double (b64_minus FT_Rounding v1 v2))
    | FMul => ret (DVALUE_Double (b64_mult FT_Rounding v1 v2))
    | FDiv => ret (DVALUE_Double (b64_div FT_Rounding v1 v2))
    | FRem => raise_error "unimplemented double operation"
    end.

  Definition float_op (fop:fbinop) (v1:ll_float) (v2:ll_float) : EOU dvalue_base :=
    match fop with
    | FAdd => ret (DVALUE_Float (b32_plus FT_Rounding v1 v2))
    | FSub => ret (DVALUE_Float (b32_minus FT_Rounding v1 v2))
    | FMul => ret (DVALUE_Float (b32_mult FT_Rounding v1 v2))
    | FDiv => ret (DVALUE_Float (b32_div FT_Rounding v1 v2))
    | FRem => raise_error "unimplemented float operation"
    end.

  Definition eval_fop_base (fop:fbinop) (v1:dvalue_base) (v2:dvalue_base) : EOU dvalue_base :=
    match v1, v2 with
    | DVALUE_Float f1, DVALUE_Float f2   => float_op fop f1 f2
    | DVALUE_Double d1, DVALUE_Double d2 => double_op fop d1 d2
    | DVALUE_Poison, _                 => ret DVALUE_Poison
    (* Unlike integer division, floating-point division (and remainder) by
       poison is not UB: LangRef gives fdiv/frem no undefined behavior, so
       the result is just poison. *)
    | DVALUE_Float _, DVALUE_Poison
    | DVALUE_Double _, DVALUE_Poison
      => ret DVALUE_Poison
    | _, _                               =>
        raise_error ("ill_typed-fop: " ++ (show fop) ++ " " ++ (show v1) ++ " " ++ (show v2))
    end.

  (* [dt] is the operands' type; see [vector_elts]. *)
  Definition eval_fop (fop:fbinop) (dt : dtyp) (v1:dvalue) (v2:dvalue) : EOU dvalue :=
    if negb (fop_supported fop dt)
    then raise_error ("fop: " ++ (show fop) ++ " is not supported at type " ++ (show dt))
    else
    match dt with
    | DTYPE_Array true sz _ =>
        match vector_elts sz v1, vector_elts sz v2 with
        | Some elts1, Some elts2 =>
            let n := N.length elts1 in
            let m := N.length elts2 in
            if n =? m  then
              elts1' <- map_monad dvalue_to_dvalue_base elts1 ;;
              elts2' <- map_monad dvalue_to_dvalue_base elts2 ;;
              ans <- vec_loop (eval_fop_base fop) (List.combine elts1' elts2') ;;
              ret (canonicalize_agg dt (List.map DVALUE_Base ans))
            else
              raise_ub ("fop: " ++ (show fop) ++  " different-length vectors of type "
                        ++ "v1 = " ++ (show v1) ++ "v2 = " ++ (show v2)
                )
        | _, _ => raise_error "eval_fop got illegal value"
        end
    | _ =>
        match v1, v2 with
        | (DVALUE_Base dv1), (DVALUE_Base dv2) =>
            DVALUE_Base <$> (eval_fop_base fop dv1 dv2)
        | _, _ => raise_error "eval_fop got illegal value"
        end
    end.
  
  Definition eval_fneg_base (v:dvalue_base) : EOU dvalue_base :=
    match v with
    | DVALUE_Float f  => ret (DVALUE_Float (Float32.neg f))
    | DVALUE_Double f => ret (DVALUE_Double (Float.neg f))
    | DVALUE_Poison => ret DVALUE_Poison
    | _ => raise_error "ill_typed-fneg "
    end.

  (* [dt] is the operand's (and the result's) type. *)
  Definition eval_fneg (dt : dtyp) (v:dvalue) : EOU dvalue :=
    if negb (fp_supported dt)
    then raise_error ("fneg is not supported at type " ++ (show dt))
    else
    match v with
    | DVALUE_Base db =>
        DVALUE_Base <$> (eval_fneg_base db)
                    
    | DVALUE_Array true elts =>
        elts' <- map_monad dvalue_to_dvalue_base elts ;;        
        ans <- map_monad (eval_fneg_base) elts' ;;
        ret (canonicalize_agg dt (List.map DVALUE_Base ans))
    | _ => raise_error "eval_fneg got illegal value"
    end.
  
  Definition not_nan32 (f:ll_float) : bool :=
    negb (Flocq.IEEE754.Binary.is_nan _ _ f).

  Definition ordered32 (f1 f2:ll_float) : bool :=
    andb (not_nan32 f1) (not_nan32 f2).

  Definition not_nan64 (f:ll_double) : bool :=
    negb (Flocq.IEEE754.Binary.is_nan _ _ f).

  Definition ordered64 (f1 f2:ll_double) : bool :=
    andb (not_nan64 f1) (not_nan64 f2).

  Definition float_cmp (fcmp:fcmp) (x:ll_float) (y:ll_float) : dvalue_base :=
    if match fcmp with
       | FFalse => false
       | FOeq => andb (ordered32 x y) (Float32.cmp Ceq x y)
       | FOgt => andb (ordered32 x y) (Float32.cmp Cgt x y)
       | FOge => andb (ordered32 x y) (Float32.cmp Cge x y)
       | FOlt => andb (ordered32 x y) (Float32.cmp Clt x y)
       | FOle => andb (ordered32 x y) (Float32.cmp Cle x y)
       | FOne => andb (ordered32 x y) (Float32.cmp Cne x y)
       | FOrd => ordered32 x y
       | FUno => negb (ordered32 x y)
       | FUeq => orb (negb (ordered32 x y)) (Float32.cmp Ceq x y)
       | FUgt => orb (negb (ordered32 x y)) (Float32.cmp Cgt x y)
       | FUge => orb (negb (ordered32 x y)) (Float32.cmp Cge x y)
       | FUlt => orb (negb (ordered32 x y)) (Float32.cmp Clt x y)
       | FUle => orb (negb (ordered32 x y)) (Float32.cmp Cle x y)
       | FUne => orb (negb (ordered32 x y)) (Float32.cmp Cne x y)
       | FTrue => true
       end
    then DVALUE_I 1 Integers.one else DVALUE_I 1 Integers.zero.
  Arguments float_cmp _ _ _ : simpl nomatch.

  Definition double_cmp (fcmp:fcmp) (x:ll_double) (y:ll_double) : dvalue_base :=
    if match fcmp with
       | FFalse => false
       | FOeq => andb (ordered64 x y) (Float.cmp Ceq x y)
       | FOgt => andb (ordered64 x y) (Float.cmp Cgt x y)
       | FOge => andb (ordered64 x y) (Float.cmp Cge x y)
       | FOlt => andb (ordered64 x y) (Float.cmp Clt x y)
       | FOle => andb (ordered64 x y) (Float.cmp Cle x y)
       | FOne => andb (ordered64 x y) (Float.cmp Cne x y)
       | FOrd => ordered64 x y
       | FUno => negb (ordered64 x y)
       | FUeq => orb (negb (ordered64 x y)) (Float.cmp Ceq x y)
       | FUgt => orb (negb (ordered64 x y)) (Float.cmp Cgt x y)
       | FUge => orb (negb (ordered64 x y)) (Float.cmp Cge x y)
       | FUlt => orb (negb (ordered64 x y)) (Float.cmp Clt x y)
       | FUle => orb (negb (ordered64 x y)) (Float.cmp Cle x y)
       | FUne => orb (negb (ordered64 x y)) (Float.cmp Cne x y)
       | FTrue => true
       end
    then DVALUE_I 1 Integers.one else DVALUE_I 1 Integers.zero.
    Arguments double_cmp _ _ _ : simpl nomatch.

  Definition eval_fcmp_base (fcmp:fcmp) (v1:dvalue_base) (v2:dvalue_base) : EOU dvalue_base :=
    match v1, v2 with
    | DVALUE_Float f1, DVALUE_Float f2 => ret (float_cmp fcmp f1 f2)
    | DVALUE_Double f1, DVALUE_Double f2 => ret (double_cmp fcmp f1 f2)
    | DVALUE_Poison, DVALUE_Poison => ret DVALUE_Poison 
    | DVALUE_Poison, DVALUE_Double _ => ret DVALUE_Poison 
    | DVALUE_Poison, DVALUE_Float _ => ret DVALUE_Poison 
    | DVALUE_Double _, DVALUE_Poison => ret DVALUE_Poison 
    | DVALUE_Float _, DVALUE_Poison => ret DVALUE_Poison 
    | _, _ => raise_error "ill_typed-fcmp"
    end.

  (* [dt] is the operands' type; see [vector_elts]. *)
  Definition eval_fcmp (fcmp:fcmp) (dt : dtyp) (v1:dvalue) (v2:dvalue) : EOU dvalue :=
    if negb (fp_supported dt)
    then raise_error ("fcmp is not supported at type " ++ (show dt))
    else
    match dt with
    | DTYPE_Array true sz _ =>
        match vector_elts sz v1, vector_elts sz v2 with
        | Some elts1, Some elts2 =>
            let n := N.length elts1 in
            let m := N.length elts2 in
            if n =? m  then
              elts1' <- map_monad dvalue_to_dvalue_base elts1 ;;
              elts2' <- map_monad dvalue_to_dvalue_base elts2 ;;
              ans <- vec_loop (eval_fcmp_base fcmp) (List.combine elts1' elts2') ;;
              (* the result is a vector of [i1] *)
              ret (canonicalize_agg (DTYPE_Array true sz (DTYPE_I 1)) (List.map DVALUE_Base ans))
            else
              raise_ub "fcmp of different-length vectors"
        | _, _ => raise_error "eval_fcmp got illegal value"
        end
    | _ =>
        match v1, v2 with
        | (DVALUE_Base dv1), (DVALUE_Base dv2) =>
            DVALUE_Base <$> (eval_fcmp_base fcmp dv1 dv2)
        | _, _ => raise_error "eval_fcmp got illegal value"
        end
    end.

  End ARITHMETIC.

  (* monadically split a list into a prefix, an element, and a tail

      Should satisfy: [split err pre idx l] = [Some (xs, x, tl)] then (pre ++ l) = (xs ++ [x] ++ tl)
      and ((length pre) + idx) = (length xs)  so if pre = [] then idx = length xs
   *)
  Fixpoint split_h {A} (pre:list A) (idx:Z) (l : list A) : option (list A * A * list A) :=
    match l with
    | [] => None
    | h::tl =>
        (if idx =? 0 then Some (pre, h, tl)
         else split_h (pre ++ [h]) (idx-1) tl)%Z
    end%list.

  Definition split {A} (pre:list A) (idx:Z) (l : list A) : option (list A * A * list A) :=
    if (idx <? 0)%Z then
      None
    else
      split_h pre idx l.

  (* Tail-safe analogue of [split]: [split_h]'s accumulator grows via
     [pre ++ [h]], an append, making it quadratic in [idx] *)
  Fixpoint split_acc_go {A} (rev_pre : list A) (idx : Z) (l : list A)
    : option (list A * A * list A) :=
    match l with
    | [] => None
    | h :: tl =>
        (if idx =? 0 then Some (rev_append rev_pre [], h, tl)
         else split_acc_go (h :: rev_pre) (idx - 1) tl)%Z
    end.

  Definition split_acc {A} (idx : Z) (l : list A) : option (list A * A * list A) :=
    if (idx <? 0)%Z then None else split_acc_go [] idx l.

  Lemma split_acc_go_eq {A} : forall (l : list A) idx rev_pre,
      split_acc_go rev_pre idx l = split_h (rev_append rev_pre []) idx l.
  Proof.
    induction l as [| h l IH]; intros idx rev_pre; cbn [split_acc_go split_h].
    - reflexivity.
    - destruct (idx =? 0)%Z eqn:EQ.
      + reflexivity.
      + rewrite IH; f_equal.
        cbn [rev_append].
        rewrite rev_append_rev, rev_append_rev, app_nil_r.
        reflexivity.
  Qed.

  Lemma split_acc_eq {A} (idx : Z) (l : list A) :
    split_acc idx l = split [] idx l.
  Proof.
    unfold split_acc, split.
    destruct (idx <? 0)%Z; auto.
    rewrite split_acc_go_eq; reflexivity.
  Qed.

  (* [split]/[split_h] of related lists produce related pieces. *)
  Lemma Forall2_split_h {A B} (R : A -> B -> Prop) :
    forall i (l1 : list A) (l2 : list B),
      Forall2 R l1 l2 ->
      forall pre1 pre2, Forall2 R pre1 pre2 ->
                   match split_h pre1 i l1, split_h pre2 i l2 with
                   | Some (p1, x1, q1), Some (p2, x2, q2) =>
                       Forall2 R p1 p2 /\ R x1 x2 /\ Forall2 R q1 q2
                   | None, None => True
                   | _, _ => False
                   end.
  Proof.
    intros i l1 l2 F; revert i; induction F; intros i pre1 pre2 FP; cbn; auto.
    destruct (i =? 0)%Z; cbn.
    - repeat split; auto.
    - apply IHF, Forall2_app; auto.
  Qed.

  Lemma Forall2_split {A B} (R : A -> B -> Prop) :
    forall i (l1 : list A) (l2 : list B),
      Forall2 R l1 l2 ->
      match split [] i l1, split [] i l2 with
      | Some (p1, x1, q1), Some (p2, x2, q2) =>
          Forall2 R p1 p2 /\ R x1 x2 /\ Forall2 R q1 q2
      | None, None => True
      | _, _ => False
      end.
  Proof.
    intros i l1 l2 F; unfold split.
    destruct (i <? 0)%Z; cbn; auto.
    apply Forall2_split_h; auto.
  Qed.

  Definition split_indices (idx:Z) (sz:N) : option (N * N) :=
    if (idx <? 0)%Z then None else
      let szZ := Z.of_N sz in
      if (idx <? szZ)%Z then
        Some (Z.to_N idx, (Z.to_N (szZ - (idx + 1))))
      else
        None.
      

  (* [str_t] is the type of [str].  A poison [str] is expanded by that type
     ([poison_of_dtyp] field by field), and each level of the result is
     rebuilt in canonical form: inserting poison over the only defined field
     gives poison. *)
  Fixpoint insert_value (str_t:dtyp) (str : dvalue) (elt : dvalue) (idxs : list Z) : EOU dvalue :=
    match idxs with
    | [] => ret elt
    | i::tl => 
        match str_t with
        | DTYPE_Struct p ts =>
            '(pre_t, sub_t, post_t) <- option_ub "insertvalue: struct type size inconsistency" (split [] i ts) ;;
            match str with
            | DVALUE_Struct q elts =>
                '(pre,sub,post) <- option_ub "insertvalue: struct dynamic index out of bounds" (split [] i elts) ;;
                modified_subfield <- insert_value sub_t sub elt tl ;;
                ret (canonicalize_agg str_t (pre ++ [modified_subfield] ++ post)%list)
                    
            | DVALUE_Base DVALUE_Poison =>
                let pre_dv := List.map poison_of_dtyp pre_t in
                let post_dv := List.map poison_of_dtyp post_t in
                modified_subfield <- insert_value sub_t (poison_of_dtyp sub_t) elt tl ;;
                ret (canonicalize_agg str_t (pre_dv ++ [modified_subfield] ++ post_dv))
                    
            | _ => raise_error "insertvalue: type mismatch, found non-struct value"
            end
              
        | DTYPE_Array false sz t =>
            match str with
            | DVALUE_Array false elts =>
                '(pre,sub,post) <- option_ub "insertvalue array index out of bounds" (split [] i elts) ;;
                modified_element <- insert_value t sub elt tl ;;
                ret (canonicalize_agg str_t (pre ++ [modified_element] ++ post))
                    
            | DVALUE_Base DVALUE_Poison =>
                '(pre, post) <- option_ub "insertvalue: array type size inconsistency" (split_indices i sz) ;;
                modified_element <- insert_value t (poison_of_dtyp t) elt tl ;;
                ret (canonicalize_agg str_t ((repeatN pre (poison_of_dtyp t)) ++ [modified_element] ++ (repeatN post (poison_of_dtyp t))))
            | _ => raise_error "insertvalue: type mismatch, found non-array value"            
            end
        | DTYPE_Array true _ _ => raise_error "insertvalue: type mismatch, found vector type"
        | DTYPE_Base _ => raise_error "insertvalue: type mismatch, found base type"
        end
    end.

  Fixpoint extract_value (str_t: dtyp) (str : dvalue) (idxs : list Z) : EOU dvalue :=
    match idxs with
    | [] => ret str
    | i::tl => 
        match str_t with
        | DTYPE_Struct p ts =>
            '(pre_t, sub_t, post_t) <- option_ub "extractvalue: struct type size inconsistency" (split [] i ts) ;;
            match str with
            | DVALUE_Struct q elts =>
                '(pre,sub,post) <- option_ub "extractvalue: struct dynamic index out of bounds" (split [] i elts) ;;
                extract_value sub_t sub tl
                
            | DVALUE_Base DVALUE_Poison =>
                extract_value sub_t (poison_of_dtyp sub_t) tl
                
            | _ => raise_error "extractvalue: type mismatch, found non-struct value"
            end
              
        | DTYPE_Array false sz t =>
            match str with
            | DVALUE_Array false elts =>
                '(pre,sub,post) <- option_ub "extractvalue array index out of bounds" (split [] i elts) ;;
                extract_value t sub tl
                
            | DVALUE_Base DVALUE_Poison =>
                (* the index is checked against the type, as [insert_value]
                   does: out of bounds is undefined for poison too *)
                _ <- option_ub "extractvalue array index out of bounds" (split_indices i sz) ;;
                extract_value t (poison_of_dtyp t) tl
                
            | _ => raise_error "extractvalue: type mismatch, found non-array value"            
            end
        | DTYPE_Array true _ _ => raise_error "extractvalue: type mismatch, found vector type"
        | DTYPE_Base _ => raise_error "extractvalue: type mismatch, found base type"
        end
    end.

  (* The two walks as the instructions run them: the type is tested
     first, before the operands are looked at. *)
  Definition eval_extract_value (str_t : dtyp) (str : dvalue) (idxs : list Z) : EOU dvalue :=
    if negb (agg_supported str_t)
    then raise_error ("extractvalue is not supported at type " ++ (show str_t))
    else extract_value str_t str idxs.

  Definition eval_insert_value (str_t : dtyp) (str elt : dvalue) (idxs : list Z) : EOU dvalue :=
    if negb (agg_supported str_t)
    then raise_error ("insertvalue is not supported at type " ++ (show str_t))
    else insert_value str_t str elt idxs.

  (* An index into a vector, for extractelement, insertelement, and the
     shufflevector mask.  LangRef (extractelement, insertelement): "The index
     may be a variable of any integer type, and will be treated as an
     unsigned integer."  So [i1 true] is element 1 and [i8 -1] element 255.
     (Contrast getelementptr, whose indices are signed: [Gep.gep_index].) *)
  Definition vector_index (dv : dvalue) : option Z :=
    match dv with
    | DVALUE_Base (DVALUE_I _ i) => Some (unsigned i)
    | _ => None
    end.
  
  (* [extractelement] and [insertelement] take a vector and an index of an
     integer type [iN].  ([vector_index] reads no [iptr].)  As for
     [iop_supported], this is decided by the types, before the operands are
     looked at: at other types the instruction fails on every operand, a
     poison one included. *)
  Definition vector_index_supported (vec_t idx_t : dtyp) : bool :=
    vector_dtyp_ok vec_t &&
    match idx_t with
    | DTYPE_Base (DTYPE_I _) => true
    | _ => false
    end.

  (* get the idx'th element of a vector, return [poison] if not in bounds. *)
  (* LANGREF? : What is the behavior if [vec] is poison?  UB or return poison?
     For now we return poison if the [vec] is poison.
     A poison index gives poison, as an out-of-range one does (LangRef:
     "If idx exceeds the length of val ... the result is a poison value";
     a poison index may be any value, out of range included).
     [vec_t] and [idx_t] are the types of [vec] and [idx].
   *)
  Definition extract_element (vec_t idx_t : dtyp) (vec:dvalue) (idx:dvalue) : EOU dvalue :=
    if negb (vector_index_supported vec_t idx_t)
    then raise_error ("extractelement is not supported at types " ++ (show vec_t) ++ ", " ++ (show idx_t))
    else
    match vec with
    | DVALUE_Array true [] =>
        ret (DVALUE_Base DVALUE_Poison)
    (* 0-size vector, always return poison *)
    | DVALUE_Array true elts =>
        match vector_index idx with
        | Some i =>
            match split_acc i elts with
            | None => ret (DVALUE_Base DVALUE_Poison)
            | Some (pre, elt, post) =>  ret elt
            end
        | None =>
            match idx with
            | DVALUE_Base DVALUE_Poison => ret (DVALUE_Base DVALUE_Poison)
            | _ => raise_error "extractelemnt: non-integer index"
            end
        end
    | DVALUE_Base DVALUE_Poison =>
        ret (DVALUE_Base DVALUE_Poison)
    | _ => raise_error "extractelement: non-vector value"
    end.

  (* Insert element needs to know the type of the vector do determine its size when the value is poison.
     An out-of-range or poison index makes the whole result poison (see
     [extract_element]).  [idx_t] is the type of [idx]. *)
  Definition insert_element (vec_t idx_t:dtyp) (vec : dvalue) (elt : dvalue) (idx : dvalue) : EOU dvalue :=
    if negb (vector_index_supported vec_t idx_t)
    then raise_error ("insertelement is not supported at types " ++ (show vec_t) ++ ", " ++ (show idx_t))
    else
    match vec_t with
    | DTYPE_Array true sz t =>
        match vec with
        | DVALUE_Array true elts =>
            match vector_index idx with
            | Some i =>
                match split_acc i elts with
                | None => ret (DVALUE_Base DVALUE_Poison)
                | Some (pre, _, post) =>  ret (canonicalize_agg vec_t (pre ++ [elt] ++ post))
                end
            | None =>
                match idx with
                | DVALUE_Base DVALUE_Poison => ret (DVALUE_Base DVALUE_Poison)
                | _ => raise_error "insertelement: non-integer index"
                end
            end
        | DVALUE_Base DVALUE_Poison =>
            let elts : list dvalue := repeat (DVALUE_Base DVALUE_Poison) (N.to_nat sz) in
            match vector_index idx with
            | Some i =>
                match split_acc i elts with
                | None => ret (DVALUE_Base DVALUE_Poison)
                | Some (pre, _, post) =>  ret (canonicalize_agg vec_t (pre ++ [elt] ++ post))
                end
            | None =>
                match idx with
                | DVALUE_Base DVALUE_Poison => ret (DVALUE_Base DVALUE_Poison)
                | _ => raise_error "insertelement: non-integer index"
                end
            end
        | _ => raise_error ("insertelement: non-vector value " ++ (show vec))%string
        end
    | _ => raise_error ("insertelemnt: non-vector type" ++ (show vec_t))%string
    end.

  (* [shufflevector] takes two vectors of one type and a mask that is a
     vector of [i32] (LangRef: "a shuffle mask vector constant whose
     elements have type i32").  This is decided by the types, before the
     operands are looked at. *)
  Definition shuffle_supported (vec_t1 vec_t2 mask_t : dtyp) : bool :=
    dtyp_eqb vec_t1 vec_t2 && vector_dtyp_ok vec_t1 &&
    match mask_t with
    | DTYPE_Array true _ (DTYPE_Base (DTYPE_I 32)) => true
    | _ => false
    end.

  (* [vec_t] and [vec_t2] are the types of [vec1] and [vec2], and [mask_t]
     that of [mask].
     A mask element that isn't a resolvable integer or is out of range of
     [elts1 ++ elts2] yields poison *)
  Definition shuffle_vector (vec_t vec_t2 mask_t:dtyp) (vec1 vec2 mask : dvalue) : EOU dvalue :=
    if negb (shuffle_supported vec_t vec_t2 mask_t)
    then raise_error ("shufflevector is not supported at types " ++ (show vec_t) ++ ", "
                        ++ (show vec_t2) ++ ", " ++ (show mask_t))
    else
    match vec_t with
      (* only vector types are allowed *)
    | DTYPE_Array true sz t =>
        match vector_elts sz vec1, vector_elts sz vec2, mask with
        | Some elts1, Some elts2, DVALUE_Array true idxs =>
            let combined := elts1 ++ elts2 in
            let lane (idxv : dvalue) : dvalue :=
              match vector_index idxv with
              | Some i =>
                  match nth_error combined (Z.to_nat i) with
                  | Some v => v
                  | None => DVALUE_Base DVALUE_Poison
                  end
              | None => DVALUE_Base DVALUE_Poison
              end
            in
            (* the result has one lane per mask element *)
            ret (canonicalize_agg (DTYPE_Array true (N.of_nat (List.length idxs)) t)
                   (List.map lane idxs))
        | _, _, DVALUE_Base DVALUE_Poison =>
        (* entirely poison mask *)
            ret (DVALUE_Base DVALUE_Poison)
        | _, _, _ => raise_error "shufflevector: non-vector operand value"
        end
    | _ => raise_error "shufflevector: non-vector operand type"
    end.

(*  ------------------------------------------------------------------------- *)

  Variant dvalue_bv_has_sz {sz : positive} : positive -> dvalue_bv sz -> Prop :=
    | BYTE_Pointer_sz : forall x idx, dvalue_bv_has_sz sz (BYTE_Pointer sz x idx)
    | BYTE_Int_sz : forall sz' (x: @bit_int sz), sz = sz' -> dvalue_bv_has_sz sz' (BYTE_I x)
    | BYTE_Mixed_sz bits : forall sz', length bits = (Pos.to_nat sz') -> sz = sz' -> dvalue_bv_has_sz sz' (BYTE_Mixed sz bits).

  
  (** [dvalue_has_dtyp v dt]: [v] is a value of type [dt], *in canonical
      form* (see "Canonical forms of dvalues" above):
      - poison is a value of every non-empty type, and of no empty type;
      - an aggregate is well typed only if it is not poison
        ([agg_is_poison] is false), with well-typed fields;
      - a byte value holds a canonical [dvalue_bv]. *)
  Unset Elimination Schemes.
  Inductive dvalue_has_dtyp : dvalue -> dtyp -> Prop :=
  | DVALUE_Base_typ :
    forall dv t,
      dvalue_base_has_dtyp_base dv t = true ->
      dvalue_base_canonical dv = true ->
      dvalue_has_dtyp (DVALUE_Base dv) (DTYPE_Base t)

  | DVALUE_Poison_typ_agg :
    forall t,
      dtyp_is_empty t = false ->
      dvalue_has_dtyp (DVALUE_Base DVALUE_Poison) t
                                                       
  | DVALUE_Struct_typ :
    forall p fields dts,
      agg_is_poison (DTYPE_Struct p dts) fields = false ->
      List.Forall2 dvalue_has_dtyp fields dts ->
      dvalue_has_dtyp (DVALUE_Struct p fields) (DTYPE_Struct p dts)

  (* Do we have to exclude mmx? "There are no arrays, vectors or constants of this type" *)
  | DVALUE_Array_typ :
    forall v xs sz dt,
      NO_VOID dt ->
      agg_is_poison (DTYPE_Array v sz dt) xs = false ->
      Forall (fun x => dvalue_has_dtyp x dt) xs ->
      length xs = (N.to_nat sz) ->
      dvalue_has_dtyp (DVALUE_Array v xs) (DTYPE_Array v sz dt) 
  .
  Set Elimination Schemes.

  Hint Constructors dvalue_has_dtyp : dvalue.

  (** [dvalue_is_canonical] decides [dvalue_has_dtyp]. *)

  (* the struct case of [dvalue_is_canonical], field by field *)
  Fixpoint fields_canonical (ts : list dtyp) (vs : list dvalue) {struct vs} : bool :=
    match ts, vs with
    | [], [] => true
    | t :: ts', v :: vs' => dvalue_is_canonical t v && fields_canonical ts' vs'
    | _, _ => false
    end.

  Lemma dvalue_is_canonical_struct : forall p fields q dts,
      dvalue_is_canonical (DTYPE_Struct q dts) (DVALUE_Struct p fields)
      = Bool.eqb p q
        && negb (agg_is_poison (DTYPE_Struct q dts) fields)
        && fields_canonical dts fields.
  Proof.
    (* the local loop of [dvalue_is_canonical] is [fields_canonical] itself *)
    intros p fields q dts; cbn [dvalue_is_canonical]; f_equal.
  Qed.

  Lemma dvalue_is_canonical_sound : forall dv dt,
      dvalue_is_canonical dt dv = true -> dvalue_has_dtyp dv dt.
  Proof.
    induction dv as [b | p fields IH | v elts IH] using dvalue_ind; intros dt H.
    - destruct b;
        try (destruct dt as [tb | |]; cbn in H; try discriminate;
             apply andb_true_iff in H as [H1 H2]; constructor; assumption).
      apply DVALUE_Poison_typ_agg.
      cbn in H; apply negb_true_iff in H; exact H.
    - destruct dt as [| q dts |]; try discriminate.
      rewrite dvalue_is_canonical_struct in H.
      apply andb_true_iff in H as [H H3]; apply andb_true_iff in H as [H1 H2].
      apply Bool.eqb_prop in H1; subst q.
      apply negb_true_iff in H2.
      apply DVALUE_Struct_typ; [exact H2 |].
      clear H2; revert dts H3; induction IH as [| f fs Hf _ IHl]; intros [| t ts] H3;
        cbn in H3; try discriminate; constructor.
      + apply andb_true_iff in H3 as [H3 _]; apply Hf, H3.
      + apply andb_true_iff in H3 as [_ H3]; apply IHl, H3.
    - destruct dt as [| | w sz t]; try discriminate.
      cbn [dvalue_is_canonical] in H.
      apply andb_true_iff in H as [H H5]; apply andb_true_iff in H as [H H4];
        apply andb_true_iff in H as [H H3]; apply andb_true_iff in H as [H1 H2].
      apply Bool.eqb_prop in H1; subst w.
      destruct (NO_VOID_dec t) as [HNV |]; [| discriminate].
      apply N.eqb_eq in H3; apply negb_true_iff in H4.
      apply DVALUE_Array_typ; [exact HNV | exact H4 | | subst sz; symmetry; apply Nnat.Nat2N.id].
      clear H4 H3; induction IH as [| e es He _ IHl]; constructor.
      + cbn [forallb] in H5; apply andb_true_iff in H5 as [H5 _]; apply He, H5.
      + cbn [forallb] in H5; apply andb_true_iff in H5 as [_ H5]; apply IHl, H5.
  Qed.

  Lemma dvalue_is_canonical_complete : forall dv dt,
      dvalue_has_dtyp dv dt -> dvalue_is_canonical dt dv = true.
  Proof.
    induction dv as [b | p fields IH | v elts IH] using dvalue_ind; intros dt H.
    - inversion H as [b' tb HB HC | t HNE | |]; subst.
      + destruct b; cbn [dvalue_is_canonical];
          first [rewrite HB, HC; reflexivity | reflexivity].
      + cbn; rewrite HNE; reflexivity.
    - inversion H as [| | p' fs dts HNP HF2 |]; subst.
      rewrite dvalue_is_canonical_struct, Bool.eqb_reflx, HNP; cbn [negb andb].
      clear H HNP; revert dts HF2; induction IH as [| f fs Hf _ IHl]; intros dts HF2;
        inversion HF2; subst; cbn; [reflexivity |].
      rewrite Hf by assumption; apply IHl; assumption.
    - inversion H as [| | | v' xs sz t HNV HNP HF HL]; subst.
      cbn [dvalue_is_canonical].
      rewrite Bool.eqb_reflx, HNP, HL, Nnat.N2Nat.id, N.eqb_refl.
      destruct (NO_VOID_dec t) as [| NNV]; [| contradiction]; cbn [negb andb].
      clear H HNP HL; induction IH as [| e es He _ IHl]; [reflexivity |].
      inversion HF; subst; cbn [forallb].
      rewrite He by assumption; apply IHl; assumption.
  Qed.

  Theorem dvalue_is_canonical_iff : forall dv dt,
      dvalue_is_canonical dt dv = true <-> dvalue_has_dtyp dv dt.
  Proof.
    intros dv dt; split;
      [apply dvalue_is_canonical_sound | apply dvalue_is_canonical_complete].
  Qed.

  Definition default_dvalue_of_dtyp_i (sz : positive) : dvalue_base :=
    DVALUE_I sz (repr 0).

  Definition default_dvalue_base_of_dtyp_base (dt : dtyp_base) : EOU dvalue_base :=
    match dt with
    | DTYPE_I sz => ret (default_dvalue_of_dtyp_i sz)
    | DTYPE_Iptr => ret (@DVALUE_Iptr zero_iptr)
    | DTYPE_Pointer => ret (DVALUE_Pointer null)
    | DTYPE_Void => raise_error "DTYPE_Void is not a true LLVM value"
    | DTYPE_FP FP_float => ret (DVALUE_Float Float32.zero)
    | DTYPE_FP FP_double => ret (DVALUE_Double (Float32.to_double Float32.zero))
    | DTYPE_FP fp => raise_error ("Unimplemented default type: floating point " ++ show fp)
    | DTYPE_Label => raise_error "Unimplemented default type: label"
    | DTYPE_Token => raise_error "Unimplemented default type: token"                             
    | DTYPE_Metadata => raise_error "Unimplemented default type: metadata"
    | DTYPE_X86_mmx => raise_error "Unimplemented default type: x86_mmx"
    | DTYPE_Opaque => raise_error "Unimplemented default type: opaque"
    | DTYPE_B sz => ret (DVALUE_B sz (BYTE_I zero))
    end.
  
  (* Handler for PickE which concretizes everything to 0 *)
  (* If this succeeds the dvalue returned should agree with
     dvalue_has_dtyp for the sake of the dvalue_default lemma. *)
  Fixpoint default_dvalue_of_dtyp (dt : dtyp) : EOU dvalue :=
    match dt with
    | DTYPE_Base dt => DVALUE_Base <$> (default_dvalue_base_of_dtyp_base dt)
    | DTYPE_Struct p fields =>
        v <- map_monad default_dvalue_of_dtyp fields;;
        ret (DVALUE_Struct p v)
    | DTYPE_Array v sz t =>
        dv <- default_dvalue_of_dtyp t ;;
        ret (DVALUE_Array v (repeat_acc dv (N_to_nat_safe sz)))
    end.

  Lemma dvalue_default_base_NO_VOID :
    forall t v, default_dvalue_base_of_dtyp_base t = raise_ret v -> NO_VOID_base t.
  Proof.
    destruct t; intros; cbn; auto.
    simpl in H. inversion H.
  Qed.    
    
  Lemma dvalue_default_NO_VOID :
    forall t v, default_dvalue_of_dtyp t = raise_ret v -> NO_VOID t.
  Proof using.
    induction t; intros; cbn; auto.
    -  simpl in H.
       destruct (default_dvalue_base_of_dtyp_base t) eqn:HEQ; inversion H.
       eapply dvalue_default_base_NO_VOID. eapply HEQ.
    - cbn in H0.
      break_match_hyp_inv.
      rewrite FORALL_forall.
      rewrite Forall_forall.
      intros.
      edestruct map_monad_EOU_success; eauto.
    - cbn in H.
      break_match_hyp_inv.
      eapply IHt. reflexivity.
  Qed.
  
End DValue.

(* As in the section: the size stays explicit. *)
Arguments DVALUE_I {Pa} sz x.
Arguments DVALUE_B {Pa} sz bv.
#[global] Hint Constructors dvalue_has_dtyp : dvalue.
Create HintDb DVALUE_HAS_DTYP.
Create Rewrite HintDb DVALUE_HAS_DTYP.
#[global] Hint Resolve forall_repeat_true : DVALUE_HAS_DTYP.
#[global] Hint Constructors dvalue_has_dtyp : DVALUE_HAS_DTYP.
#[global] Hint Rewrite Nnat.Nat2N.id : DVALUE_HAS_DTYP.
#[global] Hint Resolve List.repeat_length : DVALUE_HAS_DTYP.

