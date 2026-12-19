From Vellvm Require Import
  Utils
  Syntax
  EOU
  DynamicValues
  Params.

Section Select.
  Context {Pa : Params}.

  Definition eval_select_base (cnd : dvalue_base) (v1 v2 : dvalue_base) : EOU dvalue_base :=
    match cnd with
    | DVALUE_Poison => ret DVALUE_Poison
    | DVALUE_I 1 i =>
        if (@Integers.unsigned 1 i =? 1)%Z
        then ret v1
        else ret v2
    | _ => raise_error "eval_select_base: ill-typed select."
    end.
    
  Definition eval_select_base_dvalue (cnd : dvalue_base) (v1 v2 : dvalue) : EOU dvalue :=
    match cnd with
    | DVALUE_Poison => ret (DVALUE_Base DVALUE_Poison)
    | DVALUE_I 1 i =>
        if (@Integers.unsigned 1 i =? 1)%Z
        then ret v1
        else ret v2
    | _ => raise_error "eval_select_base_dvalue: ill-typed select."
    end.



  (** ** Is the instruction well typed?

      [c_t] is the type of the condition, [v_t1] and [v_t2] those of the
      arms.  The arms have one type.  The condition is an [i1], or a
      vector of [i1] with as many lanes as the arms, which are then
      vectors.

      As for [iop_supported], this is decided by the types, before the
      operands are looked at: a select that is not well typed fails on
      every operand, a poison one included. *)
  Definition select_supported (c_t v_t1 v_t2 : dtyp) : bool :=
    dtyp_eqb v_t1 v_t2 &&
    match c_t with
    | DTYPE_Base (DTYPE_I 1) => true
    | DTYPE_Array true n (DTYPE_Base (DTYPE_I 1)) =>
        match v_t1 with
        | DTYPE_Array true m _ => N.eqb n m && vector_dtyp_ok v_t1
        | _ => false
        end
    | _ => false
    end.

  (* At a scalar condition a poison condition gives poison *at the type of
     the arms* ([poison_of_dtyp]), which matters when the arms are
     aggregates.  At a vector condition [vector_elts] expands the
     condition and the arms to their lanes, as for the arithmetic
     operations: the scalar [DVALUE_Poison] is a vector of poison lanes. *)
  Definition eval_select (c_t : dtyp) (cnd : dvalue) (v_t1 v_t2 : dtyp) (v1 v2 : dvalue) : EOU dvalue :=
    if select_supported c_t v_t1 v_t2
    then
      match c_t with
      | DTYPE_Array true sz _ =>
          match vector_elts sz cnd, vector_elts sz v1, vector_elts sz v2 with
          | Some conds, Some elts1, Some elts2 =>
              conds' <- map_monad dvalue_to_dvalue_base conds ;;
              (canonicalize_agg v_t1) <$>
                (vec_loop (fun c => fun '(v1, v2) => eval_select_base_dvalue c v1 v2)
                   (List.combine conds' (List.combine elts1 elts2)))
          | _, _, _ => raise_error "eval_select: non-vector operand value"
          end
      | _ =>
          match cnd with
          | DVALUE_Base DVALUE_Poison => ret (poison_of_dtyp v_t1)
          | DVALUE_Base cnd' => eval_select_base_dvalue cnd' v1 v2
          | _ => raise_error "eval_select: the condition is not a base value"
          end
      end
    else raise_error "eval_select: ill-typed select".

End Select.
