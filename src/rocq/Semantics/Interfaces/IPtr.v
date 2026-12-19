(* begin hide *)
From Vellvm Require Import
  Utils
  Syntax
  EOU
  VellvmIntegers.
(* end hide *)

Class IPtr : Type :=
  {
    iptr : Set;
    zero_iptr : iptr;

    VMemInt_iptr : VMemInt iptr;

    eq_dec_iptr : forall (a b : iptr), {a = b} + {a <> b};
    eqb_iptr : forall (a b : iptr), bool;

    to_Z : forall (a : iptr), Z;
    to_unsigned : forall (a : iptr), Z;
    from_Z : Z -> EOU iptr;

    show_iptr : iptr -> string;
    
  }.

Class IPtrTheory {IP : IPtr} :=
  {
    from_Z_to_Z :
    forall (z : Z) (i : iptr),
      from_Z z = ret i ->
      to_Z i = z;

    from_Z_injective :
    forall (z1 z2 : Z) (i : iptr),
      from_Z z1 = ret i ->
      from_Z z2 = ret i ->
      z1 = z2;

    to_Z_from_Z :
    forall (i : iptr),
      from_Z (to_Z i) = ret i;

    from_Z_0 :
    from_Z 0 = ret zero_iptr;

    to_Z_0 :
    to_Z zero_iptr = 0%Z;

    to_Z_inj :
    forall x y,
      to_Z x = to_Z y ->
      x = y;

    VMemInt_iptr_dtyp :
    @mdtyp_of_int iptr VMemInt_iptr = DTYPE_Iptr;

    VMemInt_iptr_mrepr_from_Z :
    forall x,
      @mrepr iptr VMemInt_iptr x = from_Z x;

    to_Z_to_unsigned :
    forall x,
      to_Z x = to_unsigned x;

    (* The representable integers are an interval. *)
    from_Z_between :
    forall (z1 z2 z : Z) (i1 i2 : iptr),
      from_Z z1 = ret i1 ->
      from_Z z2 = ret i2 ->
      (z1 <= z <= z2)%Z ->
      exists i, from_Z z = ret i;

    (* Arithmetic at [iptr] may run out of memory (a bounded [iptr]) but
       is never undefined by itself: undefined behaviour is decided by
       the operations of the language, from [munsigned] and [msigned].
       Used for "anything refines poison" (Theory/ValueRefinement.v):
       an operation that gives poison for a poison argument must not be
       undefined for any value of that argument. *)
    VMemInt_iptr_no_ub :
    forall x y : iptr,
      no_ub (@madd iptr VMemInt_iptr x y)
      /\ no_ub (@msub iptr VMemInt_iptr x y)
      /\ no_ub (@mmul iptr VMemInt_iptr x y)
      /\ no_ub (@mshl iptr VMemInt_iptr x y)
      /\ no_ub (@mnegative iptr VMemInt_iptr x);

    VMemInt_iptr_munsigned :
    forall x, @munsigned iptr VMemInt_iptr x = to_Z x;

    (* Nor does arithmetic at [iptr] fail.  With the law above: it
       returns, or it runs out of memory. *)
    VMemInt_iptr_not_err :
    forall x y : iptr,
      ~ is_err (@madd iptr VMemInt_iptr x y)
      /\ ~ is_err (@msub iptr VMemInt_iptr x y)
      /\ ~ is_err (@mmul iptr VMemInt_iptr x y)
      /\ ~ is_err (@mshl iptr VMemInt_iptr x y)
      /\ ~ is_err (@mnegative iptr VMemInt_iptr x);

    (* Nor is the [iptr] of an integer undefined or a failure: there is
       one, or the integer is out of range and it runs out of memory. *)
    from_Z_no_ub_err :
    forall z : Z, no_ub (from_Z z) /\ ~ is_err (from_Z z);
  }.

From Stdlib Require Import Basics.
Open Scope program_scope.

Definition intptr_seq {IP : IPtr} (start size : N) : EOU (list iptr)
  := ListUtil.seq_map_monad_acc (from_Z ∘ Z.of_N) start (ListUtil.N_to_nat_safe size).

