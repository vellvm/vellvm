From Vellvm Require Import
  Utils
  Syntax.

From Vellvm Require Import
  Rocqlib
  EOU
  Interfaces.IPtr
  Interfaces.Pointer
  Interfaces.Provenance
  Implementations.Provenance
  VellvmIntegers.


Section withIPtr.
  Context {IP : IPtr}.
  Context {IPT : @IPtrTheory IP}.
  
  (* TODO: move this *)
  Instance showIptr {IP : IPtr} : Show iptr := {| show := show_iptr |}.

  #[refine] Instance PointerV {IP : IPtr} : @Pointer ProvenanceV :=
    {|
      ptr := (iptr * prov);
      null := (zero_iptr, nil_prov)%Z;
      ptr_provenance := snd;
      show_ptr a := show a;
    |}.
  Proof.
    intros [a1 a2] [b1 b2].
    destruct (eq_dec_iptr a1 b1); destruct (option_eq (list_eq_dec N.eq_dec) a2 b2); subst.
    - left; reflexivity.
    - right. intros H. inversion H; subst. apply n. reflexivity.
    - right. intros H. inversion H; subst. apply n. reflexivity.
    - right. intros H. inversion H; subst. apply n. reflexivity.
  Defined.

  Instance PIV : @PI ProvenanceV PointerV :=
    {|
      ptr_to_int p := to_Z (fst p);
      int_to_ptr i pr := a <- from_Z i ;; ret (a, pr) 
    |}
  .

  Instance PITheoryV : @PITheory ProvenanceV PointerV PIV.
  Proof.
    constructor.
    - reflexivity.
    - cbn; intros * EQ.
      repeat break_match; abs_eq.
      destruct a; abs_eq.
      now inv EQ.
    - intros [a p'] * <-; cbn.
      now rewrite to_Z_from_Z.
    - intros [i p'] p; exists (i,p).
      cbn; now rewrite to_Z_from_Z.
    - intros ?? [i p'].
      cbn.
      intros ?; break_match; abs_eq.
      inv H.
      now apply from_Z_to_Z.
    - intros x1 x2 x p1 p2 p a1 a2 H1 H2 R; cbn in *.
      destruct (from_Z x1) eqn:F1; cbn in H1; try discriminate.
      destruct (from_Z x2) eqn:F2; cbn in H2; try discriminate.
      edestruct from_Z_between as [i Hi]; [exact F1 | exact F2 | exact R |].
      rewrite Hi; eexists; reflexivity.
    - intros x p; cbn. destruct (from_Z_no_ub_err x) as [U E].
      destruct (from_Z x); cbn; auto.
  Qed.
  
  Existing Instance overlaps_ptoi.

End withIPtr.
