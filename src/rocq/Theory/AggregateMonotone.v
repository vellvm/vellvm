(** * The aggregate operations and getelementptr are monotone

    As for the scalar operations (Theory/OperationMonotone.v): an
    operation on operands that refine those of the source refines the
    operation of the source.  For the three vector operations that test
    their types first, failure is decided by the types, as in
    Theory/OperationFailure.v. *)

From Stdlib Require Import List ZArith String Lia.

From ExtLib Require Import Structures.Monads Structures.Functor.

From ITree Require Import Basics.HeterogeneousRelations.

From Vellvm Require Import
  Utils
  Syntax
  Params
  EOU
  Integers
  VellvmIntegers
  DynamicValues
  Operations.

From Vellvm.Theory Require Import EOURel ValueRefinement OperationFailure OperationMonotone.

Import ListNotations.
Import MonadNotation.
Open Scope monad_scope.

Section Aggregates.
  Context {Pa : Params}.
  Variable RP : ptr -> ptr -> Prop.

  Abbreviation base_refine := (base_refine RP).
  Abbreviation dvalue_refine := (dvalue_refine RP).
  Abbreviation dvalue_refine_at := (dvalue_refine_at RP).

  (** ** The vector operations: failure is decided by the types *)

  Lemma extract_element_err vt it v i :
    dvalue_has_dtyp v vt -> dvalue_has_dtyp i it ->
    (is_err (extract_element vt it v i) <-> vector_index_supported vt it = false).
  Proof.
    intros Tv Ti. unfold extract_element. apply err_iff_unsupported. intros S.
    destruct vt as [| | [|] sz t]; try discriminate S.
    destruct it as [[] | |]; try discriminate S.
    apply has_dtyp_base_inv in Ti as (b & -> & Hb). unfold base_typed in Hb.
    destruct b; try discriminate Hb;
      inversion Tv; subst; cbn; repeat break_match_goal; intros [].
  Qed.

  Lemma insert_element_err vt it v e i :
    dvalue_has_dtyp v vt -> dvalue_has_dtyp i it ->
    (is_err (insert_element vt it v e i) <-> vector_index_supported vt it = false).
  Proof.
    intros Tv Ti. unfold insert_element. apply err_iff_unsupported. intros S.
    destruct vt as [| | [|] sz t]; try discriminate S.
    destruct it as [[] | |]; try discriminate S.
    apply has_dtyp_base_inv in Ti as (b & -> & Hb). unfold base_typed in Hb.
    destruct b; try discriminate Hb;
      inversion Tv; subst; cbn; repeat break_match_goal; intros [].
  Qed.

  Lemma shuffle_vector_err vt vt2 mt v1 v2 m :
    dvalue_has_dtyp v1 vt -> dvalue_has_dtyp v2 vt2 -> dvalue_has_dtyp m mt ->
    (is_err (shuffle_vector vt vt2 mt v1 v2 m) <-> shuffle_supported vt vt2 mt = false).
  Proof.
    intros T1 T2 Tm. unfold shuffle_vector. apply err_iff_unsupported. intros S.
    unfold shuffle_supported in S. apply andb_prop in S as [EQ S].
    apply dtyp_eqb_eq in EQ. subst vt2.
    destruct vt as [| | [|] sz t]; try discriminate S.
    destruct mt as [| | [|] n mt]; try discriminate S.
    apply vector_elts_typed in T1 as (l1 & ->), T2 as (l2 & ->).
    inversion Tm; subst; cbn; intros [].
  Qed.

  Lemma extract_element_no_ub vt it v i : no_ub (extract_element vt it v i).
  Proof. unfold extract_element. repeat break_match_goal; exact I. Qed.

  Lemma insert_element_no_ub vt it v e i : no_ub (insert_element vt it v e i).
  Proof. unfold insert_element. repeat break_match_goal; exact I. Qed.

  Lemma shuffle_vector_no_ub vt vt2 mt v1 v2 m : no_ub (shuffle_vector vt vt2 mt v1 v2 m).
  Proof. unfold shuffle_vector. repeat break_match_goal; exact I. Qed.
End Aggregates.
