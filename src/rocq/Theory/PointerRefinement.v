(** * The relation on pointers

    [ptr_refine p' p]: the pointer [p'] of the target refines the pointer
    [p] of the source.  The two have one address, and the same
    provenance unless the source has none: a pointer refines itself and
    the pointer without provenance at its address.  The second is what
    [freeze] asks for, which gives a pointer without provenance where
    the source has poison and the target may have any pointer.

    This is the relation on pointers of the value refinement
    ([dvalue_refine]) within one model.  It is an order, and it has what
    the monotonicity of expressions asks of the relation
    ([Theory/ExpMonotone.v]). *)

From Stdlib Require Import List ZArith String Lia Bool.

From ExtLib Require Import Structures.Monads Structures.Functor.

From Vellvm Require Import
  Utils Syntax Params EOU Integers VellvmIntegers DynamicValues MemoryBytes.

From Vellvm.Theory Require Import
  EOURel ValueRefinement MemoryBytesFacts BytesMonotone.

Import ListNotations.
Import MonadNotation.
Open Scope monad_scope.

Section PointerRefinement.
  Context {Pa : Params}.

  (** ** The definition *)

  (* the source has no provenance, or the two are the same *)
  Definition prov_refine (pr' pr : prov) : Prop :=
    pr = nil_prov \/ pr' = pr.

  (* one address, and provenances that refine *)
  Definition ptr_refine (p' p : ptr) : Prop :=
    ptr_to_int p' = ptr_to_int p /\ prov_refine (ptr_provenance p') (ptr_provenance p).

  (** ** An order *)

  Lemma prov_refine_refl pr : prov_refine pr pr.
  Proof. now right. Qed.

  Lemma prov_refine_trans p3 p2 p1 : prov_refine p3 p2 -> prov_refine p2 p1 -> prov_refine p3 p1.
  Proof. unfold prov_refine. intros [E | E] [E' | E']; subst; auto. Qed.

  Lemma ptr_refine_refl p : ptr_refine p p.
  Proof. split; [reflexivity | apply prov_refine_refl]. Qed.

  Lemma ptr_refine_trans p3 p2 p1 : ptr_refine p3 p2 -> ptr_refine p2 p1 -> ptr_refine p3 p1.
  Proof. intros [A H] [A' H']. split; [congruence | eapply prov_refine_trans; eassumption]. Qed.

  (* a pointer is its address and its provenance *)
  Lemma ptr_ext p q :
    ptr_to_int p = ptr_to_int q -> ptr_provenance p = ptr_provenance q -> p = q.
  Proof.
    intros A P. pose proof (int_to_ptr_ptr_to_int p eq_refl) as Hp.
    pose proof (int_to_ptr_ptr_to_int q eq_refl) as Hq.
    rewrite A, P, Hq in Hp. now inversion Hp.
  Qed.

  (* a source with provenance is refined by itself only *)
  Lemma ptr_refine_inv p' p : ptr_refine p' p -> ptr_provenance p <> nil_prov -> p' = p.
  Proof. intros [A [N | E]] H; [contradiction | now apply ptr_ext]. Qed.

  (** ** What the monotonicity of the denotation asks of the relation *)

  Lemma ptr_refine_addr p' p : ptr_refine p' p -> ptr_to_int p' = ptr_to_int p.
  Proof. now intros []. Qed.

  Lemma int_to_ptr_refine z pr' pr :
    prov_refine pr' pr -> eou_rel ptr_refine (int_to_ptr z pr') (int_to_ptr z pr).
  Proof.
    intros H. destruct (int_to_ptr_no_ub_err z pr') as [U' N'].
    destruct (int_to_ptr z pr') as [| | | a'] eqn:E'; cbn in U', N'; try tauto; try (constructor; fail).
    edestruct int_to_ptr_between with (x := z) (p := pr) as [a Ea]; [exact E' | exact E' | lia |].
    rewrite Ea. constructor. split.
    - now rewrite (ptr_to_int_int_to_ptr _ _ E'), (ptr_to_int_int_to_ptr _ _ Ea).
    - now rewrite (int_to_ptr_provenance _ _ E'), (int_to_ptr_provenance _ _ Ea).
  Qed.

  Lemma ptr_refine_int_to_ptr p' p z :
    ptr_refine p' p ->
    eou_rel ptr_refine (int_to_ptr z (ptr_provenance p')) (int_to_ptr z (ptr_provenance p)).
  Proof. intros [_ H]. now apply int_to_ptr_refine. Qed.

  Lemma ptr_refine_strip p :
    exists q, int_to_ptr (ptr_to_int p) nil_prov = raise_ret q /\ ptr_refine p q.
  Proof.
    destruct (int_to_ptr_ptr_to_int_exists p nil_prov) as (q & E & A & P).
    exists q. split; [exact E |]. split; [now symmetry | now left].
  Qed.

  (** ** Pointers put together from bytes *)

  (* the provenance of a byte is that of its bits *)
  Lemma byte_prov_bits (mb : memory_byte) pr :
    byte_prov mb pr = fold_right bit_prov pr (memory_byte_to_memory_bits mb).
  Proof.
    destruct mb as [q i | y | bits]; [| | reflexivity].
    - rewrite BYTE_Pointer_bits. cbn [byte_prov].
      change (Nseq (8 * i) 8) with ((8 * i)%N :: Nseq (N.succ (8 * i)) 7).
      generalize (N.succ (8 * i)). generalize 7%nat. cbn [List.map fold_right bit_prov].
      induction n as [| n IH]; intros s; cbn [Nseq List.map fold_right bit_prov]; [reflexivity |].
      rewrite <- IH. symmetry. apply prov_join_rep.
    - rewrite BYTE_I_bits. cbn [byte_prov]. generalize (Nseq 0 8).
      induction l; cbn; auto.
  Qed.

  Definition bits_of (dbs : list memory_byte) : list memory_bit :=
    flat_map memory_byte_to_memory_bits dbs.

  Lemma bytes_prov_bits p dbs :
    bytes_prov p dbs = fold_right bit_prov (ptr_provenance p) (bits_of dbs).
  Proof.
    unfold bytes_prov, bits_of. induction dbs as [| b dbs IH]; cbn; [reflexivity |].
    now rewrite fold_right_app, <- IH, byte_prov_bits.
  Qed.

  Definition is_ptr_bit (b : memory_bit) : Prop :=
    match b with Bit_ptr _ _ => True | _ => False end.

  (* bits that refine pointer bits have a provenance that refines *)
  Lemma bits_prov_refine bits' bits :
    Forall2 (bit_refine ptr_refine) bits' bits -> Forall is_ptr_bit bits ->
    forall pr' pr, prov_refine pr' pr ->
    prov_refine (fold_right bit_prov pr' bits') (fold_right bit_prov pr bits).
  Proof.
    induction 1 as [| b' b bits' bits Hb _ IH]; intros F pr' pr H; [exact H |].
    inversion F as [| ? ? Fb F']; subst. specialize (IH F' _ _ H).
    destruct Hb as [b' | q' q j [_ Hq] | x]; cbn in Fb; try contradiction.
    cbn [fold_right bit_prov].
    destruct IH as [-> | ->]; [left; apply prov_join_nil_absorb_r |].
    destruct Hq as [-> | ->]; [left; apply prov_join_nil_absorb_l | now right].
  Qed.

  (* the bytes of a pointer have pointer bits only *)
  Lemma valid_bits_ptr p : forall bits base off,
      valid_pointer_bits p base off (List.map (rebase_bit p) bits) = raise_ret (NoPois true) ->
      Forall is_ptr_bit bits.
  Proof.
    induction bits as [| b bits IH]; intros base off H; [constructor |].
    destruct b as [q j | | x]; cbn [List.map rebase_bit valid_pointer_bits] in H;
      try discriminate H.
    constructor; [exact I |].
    destruct (same_address p q); cbn [valid_pointer_bits] in H.
    - destruct (eq_dec_ptr p p); [| discriminate H].
      destruct (N.eqb j (base + off)); [eapply IH; exact H | discriminate H].
    - destruct (eq_dec_ptr p q); [| discriminate H].
      destruct (N.eqb j (base + off)); [eapply IH; exact H | discriminate H].
  Qed.

  Lemma valid_bytes_ptr p : forall dbs idx,
      valid_pointer_bytes p idx (List.map (rebase_byte p) dbs) = raise_ret (NoPois true) ->
      Forall is_ptr_bit (bits_of dbs).
  Proof.
    induction dbs as [| b dbs IH]; intros idx H; [constructor |].
    cbn [List.map] in H.
    change (valid_pointer_bytes p idx (rebase_byte p b :: List.map (rebase_byte p) dbs))
      with (w <- valid_pointer_byte p idx (rebase_byte p b) ;;
            if w then valid_pointer_bytes p (1 + idx) (List.map (rebase_byte p) dbs) else ret false) in H.
    destruct (valid_pointer_byte_ret p idx (rebase_byte p b)) as [[[] |] E]; rewrite E in H;
      try discriminate H.
    unfold bits_of. cbn [flat_map]. apply Forall_app. split.
    - rewrite valid_pointer_byte_bits in E. eapply valid_bits_ptr, E.
    - eapply IH, H.
  Qed.

  (* the pointers put together from related bytes are related, where the
     bytes of the source are those of a pointer *)
  Lemma ptr_refine_bytes p' p dbs' dbs :
    ptr_refine p' p -> Forall2 (byte_refine ptr_refine) dbs' dbs ->
    valid_pointer_bytes p 0 (List.map (rebase_byte p) dbs) = raise_ret (NoPois true) ->
    eou_rel ptr_refine (int_to_ptr (ptr_to_int p') (bytes_prov p' dbs'))
                       (int_to_ptr (ptr_to_int p) (bytes_prov p dbs)).
  Proof.
    intros [A H] F V. rewrite A. apply int_to_ptr_refine. rewrite !bytes_prov_bits.
    apply bits_prov_refine; [| eapply valid_bytes_ptr, V | exact H].
    clear V. unfold bits_of. induction F as [| b' b dbs' dbs Hb _ IH]; cbn [flat_map]; [constructor |].
    apply Forall2_app; [| exact IH]. now apply byte_refine_bits.
  Qed.

End PointerRefinement.
