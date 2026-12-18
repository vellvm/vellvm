From Vellvm Require Import
  Utils
  Syntax
  EOU
  DynamicValues
  Params.

Section Compare.
  Context {Pa : Params}.

  (* The scalar operands [icmp] accepts (LangRef: "integer or pointer
     typed"): comparing poison with any of them yields poison. *)
  Definition is_icmp_operand (d : dvalue_base) : bool :=
    match d with
    | DVALUE_I _ _ | DVALUE_Iptr _ | DVALUE_Pointer _ => true
    | _ => false
    end.

  (* [icmp] on integers (and poison). *)
  Definition eval_icmp_int_base (samesign:bool) (icmp : icmp) (v1 v2 : dvalue_base) : EOU dvalue_base.
  Proof.
    refine
      (match v1, v2 with
       | DVALUE_I sz1 i1, DVALUE_I sz2 i2 =>
           _
       | DVALUE_Iptr i1, DVALUE_Iptr i2 => eval_int_icmp samesign icmp i1 i2
       | DVALUE_Poison, DVALUE_Poison => ret DVALUE_Poison
       | DVALUE_Poison, _ => if is_icmp_operand v2 then ret DVALUE_Poison else raise_error "ill_typed-iop"
       | _, DVALUE_Poison => if is_icmp_operand v1 then ret DVALUE_Poison else raise_error "ill_typed-iop"
       | _, _ => raise_error ("eval_icmp_base: ill_typed-icmp: " ++ show v1 ++ ", " ++ show v2)
       end).
    destruct (Pos.eq_dec sz1 sz2); subst.
    - exact (eval_int_icmp samesign icmp i1 i2).
    - exact (raise_error ("eval_icmp_base: ill_typed-icmp: " ++ show v1 ++ ", " ++ show v2)).
  Defined.
  Arguments eval_icmp_int_base _ _ _ _ : simpl nomatch.

  (* The address of a pointer, as [ptrtoaddr] gives it: an integer of the
     pointer's address width (LangRef: "the address type"), which here is
     the pointer's whole width, [bit_sizeof_dtyp] of the pointer type.  That
     is a fixed-width [iN], not [iptr]: the address is reduced modulo 2^N
     whatever the pointer representation, so the signed predicates and
     [samesign] have a sign bit to look at. *)
  Definition ptr_to_addr (a : ptr) : EOU dvalue_base :=
    match bit_sizeof_dtyp (DTYPE_Base DTYPE_Pointer) with
    | Npos sz => coerce_integer_to_int (Some sz) (ptr_to_int a)
    | N0 => raise_error "ptr_to_addr: pointers have no address bits"
    end.

  (* LangRef ('icmp'): "If the operands are pointer typed, the pointer
     values are compared as if they were integers", i.e. as their
     [ptrtoaddr]s.  So a pointer comparison is literally that: convert both
     operands, then compare the integers.  (Poison against a pointer needs
     no conversion: [eval_icmp_int_base] already gives poison.) *)
  Definition eval_icmp_base (samesign:bool) (icmp : icmp) (v1 v2 : dvalue_base) : EOU dvalue_base :=
    match v1, v2 with
    | DVALUE_Pointer a1, DVALUE_Pointer a2 =>
        i1 <- ptr_to_addr a1 ;;
        i2 <- ptr_to_addr a2 ;;
        eval_icmp_int_base samesign icmp i1 i2
    | _, _ => eval_icmp_int_base samesign icmp v1 v2
    end.
  Arguments eval_icmp_base _ _ _ _ : simpl nomatch.

  (* [icmp] applies to the integer types, to pointers, and to vectors of
     them.  [iptr] has no sign in the infinite model, so the signed
     predicates are not supported there.  Pointers are compared by their
     addresses ([ptr_to_addr]), which needs a pointer to have address
     bits.  As for [iop_supported], the test is on the type, before the
     operands are looked at. *)
  Definition icmp_supported (icmp : icmp) (dt : dtyp) : bool :=
    match lane_dtyp dt with
    | DTYPE_Base (DTYPE_I _) => true
    | DTYPE_Base DTYPE_Iptr =>
        match icmp with
        | Sgt | Sge | Slt | Sle => false
        | _ => true
        end
    | DTYPE_Base DTYPE_Pointer =>
        negb (N.eqb (bit_sizeof_dtyp (DTYPE_Base DTYPE_Pointer)) 0)
    | _ => false
    end.

  (* [dt] is the operands' type; at a vector type [vector_elts] expands the
     scalar [DVALUE_Poison] to all-poison lanes. *)
  Definition eval_icmp (samesign:bool) (icmp : icmp) (dt : dtyp) (v1 v2 : dvalue) : EOU dvalue :=
    if negb (icmp_supported icmp dt)
    then raise_error ("icmp: " ++ (show icmp) ++ " is not supported at type " ++ (show dt))
    else
    match dt with
    | DTYPE_Array true sz _ =>
        match vector_elts sz v1, vector_elts sz v2 with
        | Some elts1, Some elts2 =>
            let n := N.length elts1 in
            let m := N.length elts2 in
            if (n =? m)%N  then
              elts1' <- map_monad dvalue_to_dvalue_base elts1 ;;
              elts2' <- map_monad dvalue_to_dvalue_base elts2 ;;
              val <- vec_loop (eval_icmp_base samesign icmp) (List.combine elts1' elts2') ;;
              (* the result is a vector of [i1] *)
              ret (canonicalize_agg (DTYPE_Array true sz (DTYPE_I 1)) (List.map DVALUE_Base val))
            else
              raise_ub "icmp of different-length vectors"
        | _, _ => raise_error "eval_icmp_base: ill-typed icmp"
        end
    | _ =>
        match v1, v2 with
        | DVALUE_Base v1, DVALUE_Base v2 => DVALUE_Base <$> (eval_icmp_base samesign icmp v1 v2)
        | _, _ => raise_error "eval_icmp_base: ill-typed icmp"
        end
    end.

  Arguments eval_icmp _ _ _ _ _ : simpl nomatch.
    
End Compare.
