(** * Intersection of a family of [ruttc] relations on the same pair of trees.

    If [t1] and [t2] are related for every member [RR i] of a non-empty family of result
    relations, they are related by the intersection, provided both cut predicates are
    decidable.  Used when a call's post-relation quantifies over the caller's view. *)

From Stdlib Require Import Program.
From Coinduction Require Import all.
From ITree Require Import ITree Eq HeterogeneousRelations.
From Vellvm Require Import Utils.rutt_cutoff.
From Vellvm.Codegen Require Import Lib.RuttcFacts.

Section Inter.
  Context {E1 E2 : Type -> Type} {R1 R2 : Type}.
  Context (cl : pred1 E1) (cr : pred1 E2) (RE : prerel E1 E2) (RA : postrel E1 E2).
  Context {I : Type} (RR : I -> R1 -> R2 -> Prop).
  Hypothesis cl_dec : forall A (e : E1 A), cl A e \/ ~ cl A e.
  Hypothesis cr_dec : forall B (e : E2 B), cr B e \/ ~ cr B e.

  Local Abbreviation G i := (ruttc cl cr RE RA (RR i)).
  Local Abbreviation RI := (fun a b => forall i, RR i a b).
  Local Abbreviation M := (ruttc_mon cl cr RE RA RI).

  Section Step.
    Variable c : Chain M.
    Hypothesis CIH : forall t1 t2, (forall i, G i t1 t2) -> elem c t1 t2.

    Lemma inter_F (i0 : I) ot1 ot2 :
      ruttcF cl cr RE RA (RR i0) (G i0) ot1 ot2 ->
      (forall i, ruttcF cl cr RE RA (RR i) (G i) ot1 ot2) ->
      ruttcF cl cr RE RA RI (elem c) ot1 ot2.
    Proof.
      intros H0. induction H0; intros Hall.
      - apply EqRet. intros i. specialize (Hall i). inversion Hall. auto.
      - apply EqTau, CIH. intros i. apply ruttc_inv_Tau. rcstep. apply Hall.
      - destruct (cl_dec _ e1) as [Hc|Hc]; [now apply EqCutL|].
        destruct (cr_dec _ e2) as [Hd|Hd]; [now apply EqCutR|].
        apply EqVis; auto. intros a b HA. apply CIH. intros i. specialize (Hall i).
        apply ruttcF_inv_Vis in Hall. destruct Hall as [[_ Hk] | [Hk | Hk]]; [now apply Hk | contradiction | contradiction].
      - apply EqTauL, IHruttcF. intros i. now apply ruttcF_inv_TauL.
      - apply EqTauR, IHruttcF. intros i. now apply ruttcF_inv_TauR.
      - now apply EqCutL.
      - now apply EqCutR.
    Qed.
  End Step.

  Theorem ruttc_inter (i0 : I) t1 t2 :
    (forall i, G i t1 t2) -> ruttc cl cr RE RA RI t1 t2.
  Proof.
    revert t1 t2. unfold ruttc at 2. coinduction c CIH. intros t1 t2 H.
    rccbn. apply (inter_F c CIH i0).
    - specialize (H i0). rcstep in H. exact H.
    - intros i. specialize (H i). rcstep in H. exact H.
  Qed.
End Inter.
