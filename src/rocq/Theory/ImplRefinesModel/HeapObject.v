(** * The heap object under a key

    The first use of the invariant of the model's memory
    (Theory/MemoryInvariant.v) that needs [block_at] of the
    implementation by late binding: the heap object that a pointer is
    based on is the block found at the object's address
    ([mem_inv_heap_wf]), which [free] of the implementation needs
    (notes/series-x-design-log.md, entries 19 and 20). *)

From Stdlib Require Import List ZArith String Lia Bool.
From Vellvm Require Import
  Utils Syntax Params EOU DynamicValues MemoryBytes IntMaps
  Semantics.LLVMEvents Semantics.Interfaces.Memory
  Semantics.Implementations.Memory Semantics.Handlers.Memory Semantics.Handlers.MemoryLate
  Semantics.IntrinsicsDefinitions.
From Vellvm Require Export Theory.MemoryInvariant.

Import ListNotations.

Existing Instance MemoryModelStateV.
Existing Instance MemoryModelPrimitivesV.

Section HeapObject.
  Context {Pa : Params}.

  (** ** The heap object under a key is the block at its address *)

  Definition heap_wf (σ : State) : Prop :=
    forall o r, IM.find o (state_allocs σ) = Some r -> ar_kind r = AK_Heap ->
           exists pr, block_at σ (ar_base r) = Some (pr, o).

  Lemma mem_inv_heap_wf σ : mem_inv σ -> heap_wf σ.
  Proof.
    intros [HB HE HU] o r F Kd. unfold block_at, object_at, read_byte_raw_mem.
    destruct (N.eq_dec (ar_size r) 0) as [Sz | Sz].
    - destruct (HE o r F Kd Sz) as [N _]. rewrite N. cbn [option_map].
      unfold empty_heap_block_at.
      destruct (find _ (IM.elements (state_allocs σ))) as [[k rk] |] eqn:Fd; cbn [option_map fst].
      + apply find_some in Fd as [IN P].
        assert (Fk : IM.find k (state_allocs σ) = Some rk).
        { apply IM.find_1, IM.elements_2. apply SetoidList.In_InA; [apply IP.eqke_equiv | exact IN]. }
        destruct (ar_kind rk) eqn:Kk; try discriminate P.
        apply andb_prop in P as [P1 P2]. apply N.eqb_eq in P1. apply Z.eqb_eq in P2.
        rewrite (HU k rk o r Fk F Kk P1 Kd Sz P2). eauto.
      + exfalso. apply IM.find_2, IM.elements_1 in F.
        apply SetoidList.InA_alt in F as ([k0 r0] & [K R0] & H). cbn in K, R0. subst.
        pose proof (find_none _ _ Fd _ H) as P. cbn in P.
        rewrite Kd, Sz, Z.eqb_refl in P. cbn in P. discriminate P.
    - destruct (HB o r F 0%Z) as (b & aid & Fm & K); [lia |]. rewrite Z.add_0_r in Fm.
      rewrite Fm, K. cbn. eauto.
  Qed.
End HeapObject.
