(** * Data layouts

    The sizes and alignments of types are those of the module's
    [target datalayout] string (LangRef, "Data Layout").  This file has the
    layout as a record, LLVM's default layout, and the parser from the
    string.

    What is used:
    - the size, alignment and index size of pointers in address space 0;
    - the alignment tables of integers, floats and vectors;
    - the alignment of aggregates.

    Limits:
    - little-endian only: a layout with [E] is rejected;
    - pointer specifications for other address spaces are read and ignored
      (there is one pointer type);
    - mangling ([m]), native widths ([n], [ni]), stack alignment ([S]),
      the address-space selectors ([A], [P], [G]) and function pointer
      alignment ([F]) are read and ignored. *)

From Stdlib Require Import
  ZArith
  List
  String
  Ascii
  Bool.

From Vellvm.Semantics Require Import
  Interfaces.Sizeof.

Import ListNotations.
Local Open Scope string_scope.
Local Open Scope N_scope.

(** An alignment table: bit widths, in increasing order, with the alignment
    (in bytes) of the type of that width. *)
Definition align_table := list (N * alignment).

Record data_layout : Set :=
  mkDataLayout
    { (* pointers (address space 0): store size and index size in bytes *)
      dl_ptr_size : positive;
      dl_ptr_align : alignment;
      dl_idx_size : positive;
      dl_int_aligns : align_table;
      dl_float_aligns : align_table;
      dl_vec_aligns : align_table;
      (* an ABI alignment of 0 means "none": 1 byte *)
      dl_agg_align : alignment;
    }.

Definition al (abi pref : N) : alignment := Build_alignment abi pref.

(** LLVM's default: what a module with no [target datalayout], or with
    specifications that leave an item out, starts from.
    [e-p:64:64:64-i1:8:8-i8:8:8-i16:16:16-i32:32:32-i64:32:64-f16:16:16-
     f32:32:32-f64:64:64-f128:128:128-v64:64:64-v128:128:128-a:0:64] *)
Definition default_layout : data_layout :=
  {| dl_ptr_size := 8;
     dl_ptr_align := al 8 8;
     dl_idx_size := 8;
     dl_int_aligns := [(1, al 1 1); (8, al 1 1); (16, al 2 2); (32, al 4 4); (64, al 4 8)];
     dl_float_aligns := [(16, al 2 2); (32, al 4 4); (64, al 8 8); (128, al 16 16)];
     dl_vec_aligns := [(64, al 8 8); (128, al 16 16)];
     dl_agg_align := al 0 8;
  |}.

(** ** Lookup *)

Fixpoint table_find (bits : N) (t : align_table) : option alignment :=
  match t with
  | [] => None
  | (w, a) :: t' => if w =? bits then Some a else table_find bits t'
  end.

(* The entry of the first width that is at least [bits], or else the last
   entry. *)
Fixpoint table_find_ge (bits : N) (t : align_table) : option alignment :=
  match t with
  | [] => None
  | [(_, a)] => Some a
  | (w, a) :: t' => if bits <=? w then Some a else table_find_ge bits t'
  end.

(* The natural alignment of something of [bytes] bytes: the next power of
   two.  [N.log2_up 0 = 0], so size 0 gives 1. *)
Definition natural_alignment (bytes : N) : alignment :=
  let a := 2 ^ N.log2_up bytes in al a a.

(** Integers: "If no match is found, and the type sought is an integer
    type, then the smallest integer type that is larger than the bitwidth of
    the sought type is used.  If none of the specifications are larger than
    the bitwidth then the largest integer type is used." *)
Definition int_alignment (dl : data_layout) (bits : N) : alignment :=
  match table_find_ge bits dl.(dl_int_aligns) with
  | Some a => a
  | None => al 1 1
  end.

(** Floats and vectors: an exact match, or else the natural alignment of
    the size (as LLVM's [DataLayout::getAlignment] does). *)
Definition float_alignment (dl : data_layout) (bits : N) : alignment :=
  match table_find bits dl.(dl_float_aligns) with
  | Some a => a
  | None => natural_alignment ((bits + 7) / 8)
  end.

Definition vector_alignment (dl : data_layout) (bits : N) : alignment :=
  match table_find bits dl.(dl_vec_aligns) with
  | Some a => a
  | None => natural_alignment ((bits + 7) / 8)
  end.

(** ** Equality *)

Definition alignment_eqb (a b : alignment) : bool :=
  (abi_alignment a =? abi_alignment b) && (preferred_alignment a =? preferred_alignment b).

Fixpoint table_eqb (s t : align_table) : bool :=
  match s, t with
  | [], [] => true
  | (w, a) :: s', (w', a') :: t' => (w =? w') && alignment_eqb a a' && table_eqb s' t'
  | _, _ => false
  end.

Definition data_layout_eqb (a b : data_layout) : bool :=
  Pos.eqb a.(dl_ptr_size) b.(dl_ptr_size)
  && alignment_eqb a.(dl_ptr_align) b.(dl_ptr_align)
  && Pos.eqb a.(dl_idx_size) b.(dl_idx_size)
  && table_eqb a.(dl_int_aligns) b.(dl_int_aligns)
  && table_eqb a.(dl_float_aligns) b.(dl_float_aligns)
  && table_eqb a.(dl_vec_aligns) b.(dl_vec_aligns)
  && alignment_eqb a.(dl_agg_align) b.(dl_agg_align).

(** ** Parsing *)

(* Insert, or replace, the entry for a width, keeping the order. *)
Fixpoint table_set (bits : N) (a : alignment) (t : align_table) : align_table :=
  match t with
  | [] => [(bits, a)]
  | (w, a') :: t' =>
      if bits =? w then (bits, a) :: t'
      else if bits <? w then (bits, a) :: t
           else (w, a') :: table_set bits a t'
  end.

(* [split_on c s]: the pieces of [s] between occurrences of [c] *)
Fixpoint split_on_aux (c : ascii) (s : string) (cur : string -> string) : list string :=
  match s with
  | EmptyString => [cur EmptyString]
  | String x s' =>
      if Ascii.eqb x c
      then cur EmptyString :: split_on_aux c s' (fun r => r)
      else split_on_aux c s' (fun r => cur (String x r))
  end.

Definition split_on (c : ascii) (s : string) : list string :=
  split_on_aux c s (fun r => r).

Definition digit_of (c : ascii) : option N :=
  let n := N_of_ascii c in
  if (48 <=? n) && (n <=? 57) then Some (n - 48) else None.

Fixpoint parse_N_aux (s : string) (acc : N) : option N :=
  match s with
  | EmptyString => Some acc
  | String c s' =>
      match digit_of c with
      | Some d => parse_N_aux s' (10 * acc + d)
      | None => None
      end
  end.

(* A decimal number; the empty string is not one. *)
Definition parse_N (s : string) : option N :=
  match s with
  | EmptyString => None
  | _ => parse_N_aux s 0
  end.

Definition err {A} (item msg : string) : string + A :=
  inl ("datalayout: " ++ msg ++ " in '" ++ item ++ "'").

Definition is_pow2 (n : N) : bool :=
  negb (n =? 0) && (2 ^ N.log2 n =? n).

(* A number of bits that is a whole number of bytes, in bytes *)
Definition parse_bits_as_bytes (item s : string) : string + N :=
  match parse_N s with
  | None => err item ("'" ++ s ++ "' is not a number")
  | Some bits =>
      if bits mod 8 =? 0 then inr (bits / 8)
      else err item ("'" ++ s ++ "' is not a whole number of bytes")
  end.

(* [<abi>[:<pref>]], in bits.  [zero_ok]: the ABI alignment may be 0 (for
   aggregates). *)
Definition parse_alignment (item : string) (zero_ok : bool) (fields : list string)
  : string + alignment :=
  let check (n : N) := is_pow2 n || (zero_ok && (n =? 0)) in
  match fields with
  | [abi] =>
      match parse_bits_as_bytes item abi with
      | inl e => inl e
      | inr a =>
          if check a then inr (al a (if a =? 0 then 1 else a))
          else err item "the alignment is not a power of two"
      end
  | [abi; pref] =>
      match parse_bits_as_bytes item abi, parse_bits_as_bytes item pref with
      | inl e, _ | _, inl e => inl e
      | inr a, inr p =>
          if negb (check a && is_pow2 p) then err item "an alignment is not a power of two"
          else if p <? a then err item "the preferred alignment is less than the ABI alignment"
               else inr (al a p)
      end
  | _ => err item "expected <abi>[:<pref>]"
  end.

Definition with_ptr (dl : data_layout) (size : positive) (a : alignment) (idx : positive)
  : data_layout :=
  {| dl_ptr_size := size; dl_ptr_align := a; dl_idx_size := idx;
     dl_int_aligns := dl.(dl_int_aligns);
     dl_float_aligns := dl.(dl_float_aligns);
     dl_vec_aligns := dl.(dl_vec_aligns);
     dl_agg_align := dl.(dl_agg_align) |}.

Definition with_tables (dl : data_layout) (ints floats vecs : align_table) (agg : alignment)
  : data_layout :=
  {| dl_ptr_size := dl.(dl_ptr_size); dl_ptr_align := dl.(dl_ptr_align);
     dl_idx_size := dl.(dl_idx_size);
     dl_int_aligns := ints; dl_float_aligns := floats; dl_vec_aligns := vecs;
     dl_agg_align := agg |}.

(* [p[n]:<size>:<abi>[:<pref>[:<idx>]]]; [asid] is the [n]. *)
Definition parse_pointer (item asid : string) (fields : list string) (dl : data_layout)
  : string + data_layout :=
  let go (size : string) (aligns : list string) (idx : option string) :=
    match parse_bits_as_bytes item size, parse_alignment item false aligns with
    | inl e, _ | _, inl e => inl e
    | inr sz, inr a =>
        let idx_bytes :=
          match idx with
          | None => inr sz
          | Some i => parse_bits_as_bytes item i
          end in
        match sz, idx_bytes with
        | _, inl e => inl e
        | N0, _ => err item "the pointer size is zero"
        | _, inr N0 => err item "the index size is zero"
        | Npos s, inr (Npos i) =>
            if (s <? i)%positive then err item "the index size is larger than the pointer size"
            else inr (with_ptr dl s a i)
        end
    end in
  let parsed :=
    match fields with
    | [size; abi] => go size [abi] None
    | [size; abi; pref] => go size [abi; pref] None
    | [size; abi; pref; idx] => go size [abi; pref] (Some idx)
    | _ => err item "expected p[n]:<size>:<abi>[:<pref>[:<idx>]]"
    end in
  match asid with
  | "" | "0" => parsed
  | _ =>
      match parse_N asid with
      (* another address space: check it, then ignore it *)
      | Some _ => match parsed with inl e => inl e | inr _ => inr dl end
      | None => err item "unsupported pointer specification"
      end
  end.

Definition parse_item (item : string) (dl : data_layout) : string + data_layout :=
  match item with
  | EmptyString => inr dl
  | String c rest =>
      match split_on ":" rest with
      | [] => inr dl
      | head :: fields =>
          let table_item (set : align_table -> alignment -> N -> data_layout) (t : align_table) :=
            match parse_N head, parse_alignment item false fields with
            | None, _ => err item "expected a size"
            | _, inl e => inl e
            | Some bits, inr a => inr (set t a bits)
            end in
          let ints := dl.(dl_int_aligns) in
          let floats := dl.(dl_float_aligns) in
          let vecs := dl.(dl_vec_aligns) in
          let agg := dl.(dl_agg_align) in
          match c with
          | "e"%char => inr dl
          | "E"%char => err item "big-endian layouts are not supported"
          | "p"%char => parse_pointer item head fields dl
          | "i"%char =>
              table_item (fun t a bits => with_tables dl (table_set bits a t) floats vecs agg) ints
          | "f"%char =>
              table_item (fun t a bits => with_tables dl ints (table_set bits a t) vecs agg) floats
          | "v"%char =>
              table_item (fun t a bits => with_tables dl ints floats (table_set bits a t) agg) vecs
          | "a"%char =>
              (* [a:<abi>[:<pref>]]; an older form has a size, [a0:...] *)
              match parse_alignment item true fields with
              | inl e => inl e
              | inr a => inr (with_tables dl ints floats vecs a)
              end
          | "m"%char | "n"%char | "S"%char | "A"%char | "P"%char | "G"%char | "F"%char =>
              inr dl
          | _ => err item "unknown specification"
          end
      end
  end.

Fixpoint parse_items (items : list string) (dl : data_layout) : string + data_layout :=
  match items with
  | [] => inr dl
  | i :: items' =>
      match parse_item i dl with
      | inl e => inl e
      | inr dl' => parse_items items' dl'
      end
  end.

(** The layout a [target datalayout] string describes: its specifications,
    in order, over LLVM's default. *)
Definition parse_data_layout (s : string) : string + data_layout :=
  parse_items (split_on "-" s) default_layout.

(** The layout of a module: that of its string, the default with none. *)
Definition layout_of_string (s : option string) : string + data_layout :=
  match s with
  | None => inr default_layout
  | Some s => parse_data_layout s
  end.

(** ** Examples *)

Example parse_empty : parse_data_layout "" = inr default_layout.
Proof. reflexivity. Qed.

(* x86-64 Linux *)
Example parse_x86_64 :
  parse_data_layout
    "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
  = inr {| dl_ptr_size := 8; dl_ptr_align := al 8 8; dl_idx_size := 8;
           dl_int_aligns := [(1, al 1 1); (8, al 1 1); (16, al 2 2); (32, al 4 4);
                             (64, al 8 8); (128, al 16 16)];
           dl_float_aligns := [(16, al 2 2); (32, al 4 4); (64, al 8 8); (80, al 16 16);
                               (128, al 16 16)];
           dl_vec_aligns := [(64, al 8 8); (128, al 16 16)];
           dl_agg_align := al 0 8 |}.
Proof. reflexivity. Qed.

Example parse_p32 :
  option_map (fun dl => (dl.(dl_ptr_size), dl.(dl_ptr_align), dl.(dl_idx_size)))
    (match parse_data_layout "e-p:32:32" with inr dl => Some dl | inl _ => None end)
  = Some (4%positive, al 4 4, 4%positive).
Proof. reflexivity. Qed.

Example parse_big_endian :
  match parse_data_layout "E-p:32:32" with inl _ => true | inr _ => false end = true.
Proof. reflexivity. Qed.

Example int_alignment_default :
  List.map (fun b => abi_alignment (int_alignment default_layout b)) [1; 7; 8; 24; 32; 64; 128]
  = [1; 1; 1; 4; 4; 4; 4].
Proof. reflexivity. Qed.
