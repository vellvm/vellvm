(** * Reading and writing bytes are monotone

    The bytes that a value of the target is written as refine those of
    the source, and a value read from bytes that refine those of the
    source refines the value the source reads.  Failure of a read is
    decided by the type. *)

From Stdlib Require Import List ZArith String Lia Bool.

From ExtLib Require Import Structures.Monads Structures.Functor.

From Vellvm Require Import
  Utils
  Syntax
  Params
  EOU
  Integers
  VellvmIntegers
  DynamicValues
  MemoryBytes.

From Vellvm.Theory Require Import
  EOURel ValueRefinement OperationFailure OperationMonotone AggregateMonotone MemoryBytesFacts.

Import ListNotations.
Import MonadNotation.
Open Scope monad_scope.

(* The computation is not undefined and does not fail: it returns or
   runs out of memory. *)
Definition ok {A} (c : EOU A) : Prop := no_ub c /\ ~ is_err c.

Lemma ok_ret {A} (a : A) : ok (raise_ret a).
Proof. split; cbn; auto. Qed.

Lemma ok_bind {A B} (c : EOU A) (k : A -> EOU B) :
  ok c -> (forall a, ok (k a)) -> ok (bind c k).
Proof. destruct c; cbn; unfold ok; cbn; auto; tauto. Qed.

Lemma ok_fmap {A B} (f : A -> B) (c : EOU A) : ok c -> ok (f <$> c).
Proof. destruct c; cbn; unfold ok; cbn; auto. Qed.

Lemma ok_returns {A} (c : EOU A) : (exists r, c = raise_ret r) -> ok c.
Proof. intros [r ->]; apply ok_ret. Qed.

Section Read.
  Context {Pa : Params}.

  (** ** The readers of numbers return *)

  Lemma memory_byte_to_Z_ret (b : memory_byte) : exists r, memory_byte_to_Z b = raise_ret r.
  Proof.
    destruct b; cbn [memory_byte_to_Z]; try (eexists; reflexivity).
    destruct (memory_bits_to_Z_total bits) as [-> | [z ->]]; eexists; reflexivity.
  Qed.

  Lemma map_monad_byte_to_Z_ret (dbs : list memory_byte) :
    exists r, map_monad memory_byte_to_Z dbs = raise_ret r.
  Proof.
    induction dbs as [| b dbs [r IH]]; [eexists; reflexivity |].
    rewrite map_monad_cons_EOUP, IH. destruct (memory_byte_to_Z_ret b) as [[] ->]; cbn;
      destruct r; eexists; reflexivity.
  Qed.

  Lemma concat_bytes_Z_mixed_ret extra (dbs : list memory_byte) :
    exists r, concat_bytes_Z_mixed extra dbs = raise_ret r.
  Proof.
    induction dbs as [| b dbs [r IH]]; [eexists; reflexivity |].
    destruct dbs as [| b2 dbs].
    - destruct b; cbn [concat_bytes_Z_mixed]; try (eexists; reflexivity);
        match goal with |- context [memory_bits_to_Z ?l] =>
          destruct (memory_bits_to_Z_total l) as [-> | [z ->]] end; eexists; reflexivity.
    - rewrite concat_bytes_Z_mixed_cons2, IH. destruct (memory_byte_to_Z_ret b) as [[] ->]; cbn;
        destruct r; eexists; reflexivity.
  Qed.

  Lemma memory_bytes_to_int_ret sz (dbs : list memory_byte) :
    exists r, memory_bytes_to_int sz dbs = raise_ret r.
  Proof.
    unfold memory_bytes_to_int. destruct (negb _); [apply concat_bytes_Z_mixed_ret |].
    destruct (map_monad_byte_to_Z_ret dbs) as [[] E]; cbn; rewrite E; eexists; reflexivity.
  Qed.

  Lemma valid_pointer_bits_ret p base (bits : list memory_bit) : forall off,
      exists r, valid_pointer_bits p base off bits = raise_ret r.
  Proof.
    induction bits as [| b bits IH]; intros off; cbn; [eexists; reflexivity |].
    destruct b; try (eexists; reflexivity).
    repeat break_match_goal; auto; eexists; reflexivity.
  Qed.

  Lemma valid_pointer_byte_ret p idx (b : memory_byte) :
    exists r, valid_pointer_byte p idx b = raise_ret r.
  Proof.
    destruct b; cbn; [break_match_goal; eexists; reflexivity | eexists; reflexivity |].
    apply valid_pointer_bits_ret.
  Qed.

  Lemma valid_pointer_bytes_ret p (dbs : list memory_byte) : forall idx,
      exists r, valid_pointer_bytes p idx dbs = raise_ret r.
  Proof.
    induction dbs as [| b dbs IH]; intros idx; [eexists; reflexivity |].
    change (valid_pointer_bytes p idx (b :: dbs))
      with (v <- valid_pointer_byte p idx b ;;
            if v then valid_pointer_bytes p (1 + idx) dbs else ret false).
    destruct (valid_pointer_byte_ret p idx b) as [[[] |] ->]; cbn; auto; eexists; reflexivity.
  Qed.

  Lemma memory_bytes_to_address_ptr_ok (dbs : list memory_byte) :
    ok (memory_bytes_to_address_ptr dbs).
  Proof.
    unfold memory_bytes_to_address_ptr.
    destruct (map_monad_byte_to_Z_ret dbs) as [[zs |] E]; cbn; rewrite E; cbn; [| apply ok_ret].
    apply ok_fmap. destruct (int_to_ptr_no_ub_err (concat_bytes_Z zs) nil_prov). now split.
  Qed.

  Lemma memory_bytes_to_pointer_ok (dbs : list memory_byte) : ok (memory_bytes_to_pointer dbs).
  Proof.
    assert (V : forall p,
               ok (v <- valid_pointer_bytes p 0 (List.map (rebase_byte p) dbs) ;;
                   if v then NoPois <$> int_to_ptr (ptr_to_int p) (bytes_prov p dbs)
                   else memory_bytes_to_address_ptr dbs)).
    { intros p. destruct (valid_pointer_bytes_ret p (List.map (rebase_byte p) dbs) 0) as [[[] |] E];
        cbn; rewrite E; cbn; [| apply memory_bytes_to_address_ptr_ok | apply ok_ret].
      apply ok_fmap. destruct (int_to_ptr_no_ub_err (ptr_to_int p) (bytes_prov p dbs)). now split. }
    unfold memory_bytes_to_pointer.
    destruct dbs as [| [| | [| []]] ?]; auto using memory_bytes_to_address_ptr_ok.
  Qed.

  Lemma absorb_pois_ok {A} (c : EOUP A) k :
    ok c -> (forall a, ok (k a)) -> ok (absorb_pois c k).
  Proof.
    intros Hc Hk. unfold absorb_pois, catch_pois. apply ok_bind; [exact Hc |].
    intros []; [apply Hk | apply ok_ret].
  Qed.

  (** ** Reading: failure is decided by the type *)

  Lemma memory_bytes_to_dvalue_base_ok dbs t :
    dtyp_base_readable t = true -> ok (memory_bytes_to_dvalue_base dbs t).
  Proof.
    destruct t as [sz | | | | [] | | | | | | sz]; try discriminate; intros _;
      cbn [memory_bytes_to_dvalue_base].
    - apply absorb_pois_ok; [apply ok_returns, memory_bytes_to_int_ret | intros; apply ok_ret].
    - apply absorb_pois_ok; [apply ok_returns, map_monad_byte_to_Z_ret |].
      intros zs. apply ok_fmap. destruct (from_Z_no_ub_err (concat_bytes_Z zs)). now split.
    - apply absorb_pois_ok; [apply memory_bytes_to_pointer_ok | intros; apply ok_ret].
    - apply absorb_pois_ok; [apply ok_returns, map_monad_byte_to_Z_ret | intros; apply ok_ret].
    - apply absorb_pois_ok; [apply ok_returns, map_monad_byte_to_Z_ret | intros; apply ok_ret].
    - destruct (all_poison_bytes dbs); [apply ok_ret |].
      unfold memory_bytes_to_byte_value. repeat break_match_goal; cbn; repeat break_match_goal; apply ok_ret.
  Qed.

  Lemma read_struct_loop_ok rd np pad : forall dts off dbs,
      (forall t bs, In t dts -> ok (rd bs t)) ->
      ok (read_struct_loop rd np pad off dts dbs).
  Proof.
    induction dts as [| t dts IH]; intros off dbs H; [apply ok_ret |].
    rewrite read_struct_loop_cons. cbv zeta. apply ok_bind.
    - destruct (N.leb _ _); [apply ok_ret | apply H; now left].
    - intros f. apply ok_bind; [apply IH; intros; apply H; now right | intros; apply ok_ret].
  Qed.

  Lemma read_array_loop_ok rd np stride t : forall n off dbs,
      (forall bs, ok (rd bs t)) ->
      ok (read_array_loop rd np stride t n off dbs).
  Proof.
    induction n as [| n IH]; intros off dbs H; [apply ok_ret |].
    rewrite read_array_loop_cons. apply ok_bind.
    - destruct (N.leb _ _); [apply ok_ret | apply H].
    - intros f. apply ok_bind; [now apply IH | intros; apply ok_ret].
  Qed.

  Lemma memory_bytes_to_dvalue_ok dt : forall dbs,
      dtyp_readable dt = true -> ok (memory_bytes_to_dvalue dbs dt).
  Proof.
    induction dt as [t | p fields IH | vf sz t IH]; intros dbs R.
    - cbn [memory_bytes_to_dvalue]. apply ok_fmap. now apply memory_bytes_to_dvalue_base_ok.
    - rewrite read_struct_unfold. destruct (poison_split dbs) as [np [|]]; [apply ok_ret |].
      apply ok_fmap, read_struct_loop_ok. intros t bs Ht. apply IH; [exact Ht |].
      cbn in R. rewrite forallb_forall in R. now apply R.
    - rewrite read_array_unfold. destruct (poison_split dbs) as [np [|]]; [apply ok_ret |].
      destruct (packed_vector_type _) as [[tb pm] |]; [apply ok_ret |].
      apply ok_bind; [| intros; apply ok_ret].
      apply read_array_loop_ok. intros bs. now apply IH.
  Qed.

  Lemma read_memory_bytes_err dbs dt :
    is_err (read_memory_bytes dbs dt) <-> dtyp_readable dt = false.
  Proof.
    unfold read_memory_bytes. destruct (dtyp_readable dt) eqn:R; cbn [negb].
    - split; [| discriminate]. intros E. now destruct (memory_bytes_to_dvalue_ok dt dbs R).
    - cbn. tauto.
  Qed.

  Lemma read_memory_bytes_no_ub dbs dt : no_ub (read_memory_bytes dbs dt).
  Proof.
    unfold read_memory_bytes. destruct (dtyp_readable dt) eqn:R; cbn [negb]; [| exact I].
    now destruct (memory_bytes_to_dvalue_ok dt dbs R).
  Qed.
End Read.
