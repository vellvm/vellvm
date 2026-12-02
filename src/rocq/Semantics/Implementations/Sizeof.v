(** * Sizes and alignments of types, from a data layout

    [SizeofV dl] is the [Sizeof] instance of the layout [dl]
    ([DataLayout.v]): pointer size, and the alignment of integers, floats,
    vectors and aggregates, are the layout's.  The rules that combine them
    (struct layout, array stride, vector packing) are LLVM's and do not
    depend on the layout. *)

From Vellvm Require Import
  Utils
  Syntax.

From Vellvm.Semantics Require Import
  DynamicValues
  Interfaces.Sizeof
  Implementations.DataLayout.

Definition byte_sizeof_floating_point_variant (fp : floating_point_variant) : N :=
  match fp with
  | FP_half => 2
  | FP_bfloat => 2
  | FP_float => 4
  | FP_double => 8
  | FP_x86_fp80 => 10
  | FP_fp128 => 16
  | FP_ppc_fp128 => 16
  end.

Definition bit_sizeof_floating_point_variant (fp : floating_point_variant) : N :=
  8 * (byte_sizeof_floating_point_variant fp).

Definition round_up_to_eight (n : N) : N :=
  if N.eqb 0 n
  then 0
  else (((n - 1) / 8) + 1) * 8.

Section withLayout.
  Variable dl : data_layout.

  Definition ptr_bytes : N := Npos dl.(dl_ptr_size).
  (* [iptr], the integer of the width of a pointer index *)
  Definition iptr_bytes : N := Npos dl.(dl_idx_size).

  Definition Bit_sizeof_dtyp_base (ty : dtyp_base) : N :=
    match ty with
    | DTYPE_I sz => Npos sz
    | DTYPE_Iptr => 8 * iptr_bytes
    | DTYPE_Pointer => 8 * ptr_bytes
    | DTYPE_Void => 0
    | DTYPE_FP fp => bit_sizeof_floating_point_variant fp
    (* labels and tokens: as pointers *)
    | DTYPE_Label => 8 * ptr_bytes
    | DTYPE_Token => 8 * ptr_bytes
    | DTYPE_Metadata => 0
    | DTYPE_X86_mmx => 64
    | DTYPE_Opaque => 0
    | DTYPE_B sz => Npos sz
    end.

  Definition Dtyp_base_alignment (dt : dtyp_base) : alignment :=
    match dt with
    | DTYPE_I sz => int_alignment dl (Npos sz)
    (* [iptr] is an integer of the index width *)
    | DTYPE_Iptr => int_alignment dl (8 * iptr_bytes)
    | DTYPE_Pointer => dl.(dl_ptr_align)
    | DTYPE_Void => Build_alignment 1 1
    | DTYPE_FP fp => float_alignment dl (bit_sizeof_floating_point_variant fp)
    | DTYPE_Label => dl.(dl_ptr_align)
    | DTYPE_Token => dl.(dl_ptr_align)
    | DTYPE_Metadata => Build_alignment 1 1
    | DTYPE_X86_mmx => Build_alignment 8 8
    | DTYPE_Opaque => Build_alignment 1 1
    (* a byte type is aligned as the integer of its width *)
    | DTYPE_B sz => int_alignment dl (Npos sz)
    end.

  (* The alignment of a vector of [n] elements: that of its size in bits,
     [n] times the element's.  With no entry in the layout it is the natural
     alignment of its size in bytes: <4 x i32> and <2 x double> are 16-byte
     aligned, <3 x i32> (12 bytes) too, and <8 x i1> (1 byte) is 1-byte
     aligned. *)
  Definition Vector_alignment (n : N) (elt : dtyp_base) : alignment :=
    vector_alignment dl (n * Bit_sizeof_dtyp_base elt).

  (* The ABI alignment of a struct with no field: 1, or the layout's
     aggregate alignment. *)
  Definition agg_abi : N := N.max 1 (abi_alignment dl.(dl_agg_align)).

  Fixpoint Dtyp_alignment (dt : dtyp) : alignment :=
    match dt with
    | DTYPE_Base t => Dtyp_base_alignment t
    (* "Structures may optionally be “packed” structures, which indicate that
       the alignment of the struct is one byte, and that there is no padding
       between the elements."  As in LLVM, the preferred alignment of any
       struct is at least the layout's preferred aggregate alignment. *)
    | DTYPE_Struct true fields =>
        Build_alignment 1 (N.max (preferred_alignment dl.(dl_agg_align)) 1)
    (* "Structures and unions assume the alignment of their most strictly
       aligned component." *)
    | DTYPE_Struct false fields =>
        let abi := fold_left (fun acc f => N.max acc (abi_alignment (Dtyp_alignment f)))
                     fields agg_abi in
        Build_alignment abi (N.max (preferred_alignment dl.(dl_agg_align)) abi)
    (* Vectors: see [Vector_alignment]. *)
    | DTYPE_Array true sz (DTYPE_Base t) => Vector_alignment sz t
    (* An array has the alignment of its elements.  Vector elements are
       scalars in well-formed IR; a vector of anything else also keeps its
       element's alignment. *)
    | DTYPE_Array _v _sz t => Dtyp_alignment t
    end.

  Fixpoint Bit_sizeof_dtyp (ty : dtyp) : N :=
    match ty with
    | DTYPE_Base t => Bit_sizeof_dtyp_base t
    | DTYPE_Struct false fields =>
        let sz := fold_left (fun acc x => pad_to_align_bitwise (Dtyp_alignment x) acc + (Bit_sizeof_dtyp x)%N) fields 0%N in
        pad_to (8 * abi_alignment (Dtyp_alignment ty)) sz
    | DTYPE_Struct true fields =>
        fold_left (fun acc x => (acc + round_up_to_eight (Bit_sizeof_dtyp x))%N) fields 0%N
    | DTYPE_Array false sz t => sz * (round_up_to_eight (Bit_sizeof_dtyp t))
    | DTYPE_Array true sz t => sz * Bit_sizeof_dtyp t
    end.

  Definition Sizeof_dtyp_base (ty:dtyp_base) : N :=
    match ty with
    | DTYPE_Void         => 0
    | DTYPE_I sz         => N.div (round_up_to_eight (Npos sz)) 8
    | DTYPE_Iptr         => iptr_bytes
    | DTYPE_Pointer      => ptr_bytes
    | DTYPE_FP fp        => byte_sizeof_floating_point_variant fp
    | DTYPE_Label        => ptr_bytes
    | DTYPE_Token        => ptr_bytes
    | DTYPE_Metadata     => 0
    | DTYPE_X86_mmx      => 8 (* TODO: Unsupported *)
    | DTYPE_Opaque       => 0 (* TODO: Unsupported *)
    | DTYPE_B sz         => N.div (round_up_to_eight (Npos sz)) 8
    end.

  (* The store size.  At each recursive position the *alloc* size is what a
     layout advances by, so [pad_to_align (Dtyp_alignment t) (Store_size_dtyp t)]
     is inlined here -- that is exactly [alloc_size_dtyp t] once [SizeofV] is in
     scope, which [Store_size_alloc_size] below records. *)
  Fixpoint Store_size_dtyp (ty:dtyp) : N :=
    let Alloc_size_dtyp t := pad_to_align (Dtyp_alignment t) (Store_size_dtyp t) in
    match ty with
    | DTYPE_Base t => Sizeof_dtyp_base t
    | DTYPE_Struct true l =>
        (* packed: no offset alignment and no tail padding, but fields still
           advance by their alloc size (cf. LLVM's StructLayout) *)
        fold_left (fun acc x => (acc + Alloc_size_dtyp x)%N) l 0%N
    | DTYPE_Struct false l =>
        let sz := fold_left (fun acc x => pad_to_align (Dtyp_alignment x) acc + (Alloc_size_dtyp x)%N) l 0%N in
        pad_to (abi_alignment (Dtyp_alignment (DTYPE_Struct false l))) sz
    | DTYPE_Array false sz ty' =>
        sz * (Alloc_size_dtyp ty')
    | DTYPE_Array true sz (DTYPE_Base t) =>
        (* LangRef (vector type, "Memory Layout"): a vector is laid out as the
           bitcast to an integer of [sz * M] bits, i.e. its elements are packed
           together without padding, so it occupies [ceil (sz * M / 8)] bytes.
           For a byte-sized element this is [sz * Sizeof_dtyp_base t]; it
           differs only for non-byte-sized [iM] / [bM] elements, e.g.
           <8 x i1> is 1 byte and <2 x i12> is 3. *)
        (sz * Bit_sizeof_dtyp_base t + 7) / 8
    | DTYPE_Array true sz ty' =>
        (* a vector of a non-scalar is ill-formed IR; keep the elements
           contiguous *)
        sz * (Store_size_dtyp ty')
    end.

  Definition SizeofV : Sizeof :=
    {|
      bit_sizeof_dtyp := Bit_sizeof_dtyp ;
      store_size_dtyp := Store_size_dtyp ;
      dtyp_alignment := Dtyp_alignment
    |}.

  (* [alloc_size_dtyp] at [SizeofV] is the [Alloc_size_dtyp] inlined above. *)
  Lemma Store_size_alloc_size : forall t,
      @alloc_size_dtyp SizeofV t = pad_to_align (Dtyp_alignment t) (Store_size_dtyp t).
  Proof. reflexivity. Qed.

  Lemma struct_fields_extent_V : forall packed l,
      @struct_fields_extent SizeofV packed l =
        fold_left (fun acc x =>
                     N.add (if packed then acc else pad_to_align (Dtyp_alignment x) acc)
                           (pad_to_align (Dtyp_alignment x) (Store_size_dtyp x))) l 0%N.
  Proof. reflexivity. Qed.

  (* [round_up_to_eight n / 8] is ceiling division by 8, which is how the
     interface states a base type's byte count. *)
  Lemma round_up_to_eight_div : forall n,
      (0 < n)%N -> (round_up_to_eight n / 8 = (n + 7) / 8)%N.
  Proof.
    intros n H; unfold round_up_to_eight.
    destruct (N.eqb_spec 0 n); [lia |].
    rewrite N.div_mul by lia.
    replace (n + 7)%N with ((n - 1) + 1 * 8)%N by lia.
    rewrite N.div_add by lia; reflexivity.
  Qed.

  Lemma SizeofTheoryV : @SizeofTheory SizeofV.
  Proof.
    (* the size laws hold by computation: [struct_fields_extent] and
       [alloc_size_dtyp] at [SizeofV] are exactly the forms inlined in
       [Store_size_dtyp] *)
    constructor; try reflexivity.
    - lia.
    - (* a vector of anything but [iM] / [bM]: every such base type is a whole
         number of bytes, so the packed size is [sz] times the element's *)
      intros sz t HI HB.
      destruct t as [b | |]; [| reflexivity | reflexivity].
      assert (E : forall k b', b' = (8 * k)%N -> ((sz * b' + 7) / 8 = sz * k)%N).
      { intros k b' ->.
        replace (sz * (8 * k) + 7)%N with (7 + (sz * k) * 8)%N by lia.
        rewrite N.div_add by lia; reflexivity. }
      destruct b; try (exfalso; eapply HI; reflexivity); try (exfalso; eapply HB; reflexivity);
        cbn [store_size_dtyp SizeofV Store_size_dtyp Sizeof_dtyp_base];
        apply E; reflexivity.
    - (* [DTYPE_I sz] occupies ceil(sz/8) bytes *)
      intros sz; cbn [store_size_dtyp SizeofV Store_size_dtyp Sizeof_dtyp_base].
      apply round_up_to_eight_div; lia.
    - (* likewise [DTYPE_B sz] *)
      intros sz; cbn [store_size_dtyp SizeofV Store_size_dtyp Sizeof_dtyp_base].
      apply round_up_to_eight_div; lia.
    - (* a non-packed struct is self-aligned: its store size already ends in
         [pad_to] its own alignment *)
      intros dts.
      unfold alloc_size_dtyp, pad_to_align.
      cbn [dtyp_alignment store_size_dtyp SizeofV Store_size_dtyp]; apply pad_to_idem.
  Qed.

End withLayout.
