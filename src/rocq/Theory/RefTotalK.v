(** Every value of the target answers for one of
    the source.

    The tree layer asks, at every event that is left in the tree, that
    an answer to the target has a related answer to the source in a
    later world.  That was a hypothesis of each of its files
    ([ref_total]).  It is a theorem here ([ref_totalK]), from the law of
    the world on pointers ([RG_total], World.v). *)

From Stdlib Require Import Program.Equality List String ZArith Lia.

From CTree Require Import
  CTree Eq Eq.WSim Interp.Fold Interp.Recursion Interp.WSimInterp Interp.WSimTranslate
  Interp.WSimRec.

From ITree Require Import Basics.Basics.

From Vellvm Require Import
  Theory.EOURel
  Utils Syntax Params EOU
  Semantics.DynamicValues Semantics.LLVMEvents Semantics.Handlers
  Semantics.Operations Semantics.Denotation Semantics.InterpretationStack
  Theory.Refinement.InterpRefinement
  Theory.ValueRefinement Theory.DenotationRelations.

From Vellvm Require Import Theory.FreezeFacts Theory.MemoryBytesFacts Semantics.MemoryBytes.

From Vellvm Require Import Theory.WSimK.WSimK Theory.WSimK.WSimKTranslate.
From Vellvm Require Import Theory.World Theory.DenotationRelationsK.

Import ListNotations.
From Vellvm Require Import Theory.DenotationRulesK.
Section RefTotal.
  Context {Pa : Params}.
  Variable K : world.
  Context {KL : world_laws K}.

  (** ** Every value of the target answers for one of the source

      From the law of the world on pointers ([RG_total]), by induction
      on the value.  A pointer has the one the law gives.  A byte value
      has the byte of the same width whose bits are all poison: any bit
      refines a poison bit, and that byte is in no canonical form, so
      it is of no type.  Every other base value answers for itself.  The
      worlds are chained along the fields of an aggregate. *)

  (* the source's value is poison where the target's is, and of a type
     only if the target's is *)
  Definition tot_ok (v' v : dvalue) : Prop :=
    dvalue_is_poison v = dvalue_is_poison v'
    /\ forall t, dvalue_has_dtyp v t -> dvalue_has_dtyp v' t.

  Definition tot (v' : dvalue) : Prop :=
    forall w : K, exists w' v, ext K w w' /\ vref (RP K w') v' v /\ tot_ok v' v.

  Lemma tot_list l :
    Forall tot l ->
    forall w : K, exists w' l2, ext K w w' /\ Forall2 (vref (RP K w')) l l2 /\ Forall2 tot_ok l l2.
  Proof.
    induction 1 as [| v' l Hv _ IH]; intros w.
    - exists w, []. split; [apply (ext_refl KL) | split; constructor].
    - destruct (Hv w) as (w1 & v & EX1 & R & O).
      destruct (IH w1) as (w2 & l2 & EX2 & Rs & Os).
      exists w2, (v :: l2). split; [eapply (ext_trans KL); eauto |].
      split; constructor; auto. eapply vref_later; eauto.
  Qed.

  Lemma tot_ok_fields l l2 : Forall2 tot_ok l l2 ->
    forall dts, fields_all_poison dts l2 = fields_all_poison dts l.
  Proof.
    induction 1 as [| v' v l l2 [P _] _ IH]; intros [| t dts]; cbn; auto.
    now rewrite P, IH.
  Qed.

  Lemma tot_ok_forallb l l2 : Forall2 tot_ok l l2 ->
    forallb dvalue_is_poison l2 = forallb dvalue_is_poison l.
  Proof. induction 1 as [| v' v l l2 [P _] _ IH]; cbn; [reflexivity | now rewrite P, IH]. Qed.

  Lemma tot_ok_agg dt l l2 : Forall2 tot_ok l l2 -> agg_is_poison dt l2 = agg_is_poison dt l.
  Proof.
    intros F. unfold agg_is_poison. destruct dt; auto.
    - now rewrite (tot_ok_fields F).
    - now rewrite (tot_ok_forallb F).
  Qed.

  Lemma tot_all v' : tot v'.
  Proof.
    induction v' as [b | p fields IH | vec elts IH] using dvalue_ind; intros w.
    - assert (SAME : base_refine (RP K w) b b ->
                     exists w' v, ext K w w' /\ vref (RP K w') (DVALUE_Base b) v
                                  /\ tot_ok (DVALUE_Base b) v).
      { intros R. exists w, (DVALUE_Base b). split; [apply (ext_refl KL) |].
        split; [now constructor | split; auto]. }
      destruct b as [p' | sz x | x | x | x | | | sz bv]; try (apply SAME; now constructor).
      + destruct (RG_total KL w p') as (w1 & p & EX & _ & R).
        exists w1, (DVALUE_Base (DVALUE_Pointer p)). split; [exact EX |].
        split; [now repeat constructor |]. split; [reflexivity |].
        intros t H. inversion H as [dv t0 HT HC | | |]; subst.
        destruct t0; cbn in HT; try discriminate HT. now constructor.
      + exists w, (DVALUE_Base (DVALUE_B sz
                     (BYTE_Mixed sz (List.map (fun _ => Bit_psn) (dvalue_bv_to_memory_bits bv))))).
        split; [apply (ext_refl KL) |]. split; [| split; [reflexivity |]].
        * constructor. constructor. unfold bv_refine. cbn.
          induction (dvalue_bv_to_memory_bits bv); constructor; [constructor | assumption].
        * intros t H. exfalso. inversion H as [dv t0 HT HC | | |]; subst.
          assert (AP : forall l : list memory_bit,
                     forallb is_poison_bit (List.map (fun _ => Bit_psn) l) = true)
            by (induction l; cbn; auto).
          cbn in HC. rewrite AP in HC. rewrite !andb_false_r in HC. discriminate HC.
    - destruct (tot_list IH w) as (w' & l2 & EX & Rs & Os).
      exists w', (DVALUE_Struct p l2). split; [exact EX |].
      split; [now constructor |]. split; [reflexivity |].
      intros t H. inversion H as [| | p0 fs dts AP F2 |]; subst.
      constructor; [now rewrite <- (tot_ok_agg _ Os) |].
      clear -Os F2. revert dts F2. induction Os as [| v' v l l2 [_ T] _ IHl]; intros dts F2;
        inversion F2; subst; constructor; auto.
    - destruct (tot_list IH w) as (w' & l2 & EX & Rs & Os).
      exists w', (DVALUE_Array vec l2). split; [exact EX |].
      split; [now constructor |]. split; [reflexivity |].
      intros t H. inversion H as [| | | v0 xs sz dt NV AP FA LEN]; subst.
      constructor; [exact NV | now rewrite <- (tot_ok_agg _ Os) | |].
      + clear -Os FA. induction Os as [| v' v l l2 [_ T] _ IHl]; inversion FA; subst;
          constructor; auto.
      + rewrite <- LEN. eapply Forall2_length; eauto.
  Qed.

  Theorem ref_totalK : forall (w : K) t v',
      exists w' v, ext K w w' /\ ref_to (RP K w') t v' v.
  Proof.
    intros w t v'. destruct (tot_all v' w) as (w' & v & EX & R & _ & T).
    exists w', v. split; [exact EX |]. split; [exact R | apply T].
  Qed.
End RefTotal.
