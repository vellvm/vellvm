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

Section Write.
  Context {Pa : Params}.

  (** ** Writing: a value of the type has bytes

      The bytes are pushed onto the accumulator, and do not depend on it. *)

  Definition wspec (v : dvalue) : Prop :=
    forall dt, dvalue_has_dtyp v dt ->
    forall ta, exists o w, forall acc,
      acc_dvalue_to_memory_bytes_h dt v 0%N ta acc = raise_ret (o, w ++ acc).

  Lemma poison_bytes_wspec n ta :
    exists o w, forall acc : list memory_byte,
      (let '(o1, bs) := accumulate_padding_bytes 0%N n acc in
       ret (accumulate_padding o1 ta bs) : EOU _) = raise_ret (o, w ++ acc).
  Proof.
    do 2 eexists. intros acc.
    rewrite accumulate_padding_bytes_shape, accumulate_padding_shape, app_assoc. reflexivity.
  Qed.

  Lemma struct_bytes_loop_wspec ta pad : forall fs ts,
      Forall2 dvalue_has_dtyp fs ts -> Forall wspec fs ->
      forall off, exists o w, forall acc,
        struct_bytes_loop acc_dvalue_to_memory_bytes_h ta pad fs ts off acc = raise_ret (o, w ++ acc).
  Proof.
    induction 1 as [| f t fs ts Hf _ IH]; intros W off.
    - do 2 eexists. intros acc. rewrite struct_bytes_loop_nil.
      rewrite !accumulate_padding_shape, app_assoc. reflexivity.
    - inversion W as [| ? ? Wf Wfs]; subst.
      destruct (Wf t Hf None) as (o1 & w1 & E1).
      destruct (IH Wfs (tapad (if pad is Some _ then Some (abi_alignment (dtyp_alignment t)) else None) off
                        + o1 + (alloc_size_dtyp t - store_size_dtyp t))%N) as (o2 & w2 & E2).
      do 2 eexists. intros acc. rewrite struct_bytes_loop_cons.
      rewrite accumulate_padding_shape, E1.
      cbn -[accumulate_padding_bytes struct_bytes_loop tapad].
      rewrite accumulate_padding_bytes_shape, E2, !app_assoc. reflexivity.
  Qed.

  Lemma array_bytes_loop_wspec ta t ep : forall es,
      Forall (fun x => dvalue_has_dtyp x t) es -> Forall wspec es ->
      forall off, exists o w, forall acc,
        array_bytes_loop acc_dvalue_to_memory_bytes_h ta t ep es off acc = raise_ret (o, w ++ acc).
  Proof.
    induction 1 as [| e es He _ IH]; intros W off.
    - do 2 eexists. intros acc. rewrite array_bytes_loop_nil, accumulate_padding_shape. reflexivity.
    - inversion W as [| ? ? We Wes]; subst.
      destruct (We t He None) as (o1 & w1 & E1).
      destruct (IH Wes (off + o1 + ep)%N) as (o2 & w2 & E2).
      do 2 eexists. intros acc. rewrite array_bytes_loop_cons, E1.
      cbn -[accumulate_padding_bytes array_bytes_loop tapad].
      rewrite accumulate_padding_bytes_shape, E2, !app_assoc. reflexivity.
  Qed.

  Lemma packed_elts_bits m t : forall es,
      (t = DTYPE_I m \/ t = DTYPE_B m) ->
      Forall (fun x => dvalue_has_dtyp x (DTYPE_Base t)) es ->
      exists bits, map_monad (packed_elt_bits m) es = raise_ret bits.
  Proof.
    intros es Ht. induction 1 as [| e es He _ [bits IH]]; [eexists; reflexivity |].
    cbn. rewrite IH.
    apply has_dtyp_base_inv in He as (b & -> & Hb). unfold base_typed in Hb.
    destruct Ht as [-> | ->]; destruct b; try discriminate Hb; cbn; eexists; reflexivity.
  Qed.

  Lemma dvalue_wspec v : wspec v.
  Proof.
    induction v as [b | p fields IH | a elts IH] using dvalue_ind; intros dt T ta.
    - inversion T as [? t Hb Hc | t Ht | |]; subst.
      + do 2 eexists. intros acc. rewrite ser_base_unfold, acc_base_unfold.
        rewrite accumulate_padding_shape, rev_loop_acc_app, app_assoc. reflexivity.
      + destruct dt as [t | pk ts | vf sz t].
        * do 2 eexists. intros acc. rewrite ser_base_unfold, acc_base_unfold.
          rewrite accumulate_padding_shape, rev_loop_acc_app, app_assoc. reflexivity.
        * destruct (poison_bytes_wspec (store_size_dtyp (DTYPE_Struct pk ts)) ta) as (o & w & E).
          exists o, w. intros acc. rewrite ser_struct_poison_unfold. apply E.
        * destruct (poison_bytes_wspec (store_size_dtyp (DTYPE_Array vf sz t)) ta) as (o & w & E).
          exists o, w. intros acc. rewrite ser_array_poison_unfold. apply E.
    - inversion T as [| | ? ? dts _ F |]; subst.
      destruct (@struct_bytes_loop_wspec ta (if p then None else Some (struct_alignment dts))
                  fields dts F IH 0%N) as (o & w & E).
      exists o, w. intros acc. rewrite ser_struct_unfold. apply E.
    - inversion T as [| | | ? ? sz t NV _ F L]; subst.
      destruct (packed_vector_type (DTYPE_Array a sz t)) as [[tb m] |] eqn:PV.
      + pose proof (packed_vector_type_Some _ PV) as (sz0 & EQ & Hm & _).
        inversion EQ; subst.
        destruct (packed_elts_bits Hm F) as [bits Eb].
        do 2 eexists. intros acc. rewrite ser_array_unfold, PV.
        unfold packed_vector_bytes. rewrite Eb. cbn.
        rewrite acc_packed_bits_fwd, accumulate_padding_shape, app_assoc. reflexivity.
      + destruct (@array_bytes_loop_wspec ta t
                    (if a then 0%N else (alloc_size_dtyp t - store_size_dtyp t)%N)
                    elts F IH 0%N) as (o & w & E).
        exists o, w. intros acc. rewrite ser_array_unfold, PV. apply E.
  Qed.

  (** ** Writing is monotone *)

  Variable RP : ptr -> ptr -> Prop.

  Abbreviation bit_refine := (bit_refine RP).
  Abbreviation byte_refine := (byte_refine RP).
  Abbreviation dvalue_refine := (dvalue_refine RP).

  Lemma byte_bits (b : memory_byte) :
    @dvalue_bv_to_memory_bits Pa 8 b = memory_byte_to_memory_bits b.
  Proof. destruct b; reflexivity. Qed.

  Lemma bits_refine_psn (l : list memory_bit) :
    Forall2 bit_refine l (repeat Bit_psn (length l)).
  Proof. induction l; cbn; constructor; auto. constructor. Qed.

  Lemma byte_refine_poison b' : memory_byte_wf b' -> byte_refine b' poison_memory_byte.
  Proof.
    intros W. unfold ValueRefinement.byte_refine, bv_refine. rewrite byte_bits.
    pose proof (memory_byte_bits_length _ W) as L.
    change (dvalue_bv_to_memory_bits poison_memory_byte) with (repeat (@Bit_psn Pa) 8).
    rewrite <- L. apply bits_refine_psn.
  Qed.

  Lemma poison_memory_byte_wf' : memory_byte_wf poison_memory_byte.
  Proof. reflexivity. Qed.

  Lemma bytes_refine_poison : forall ws' ws : list memory_byte,
      Forall memory_byte_wf ws' -> Forall (Logic.eq poison_memory_byte) ws ->
      length ws' = length ws -> Forall2 byte_refine ws' ws.
  Proof.
    induction ws' as [| b' ws' IH]; intros [| b ws] W P L; try discriminate L; constructor.
    - inversion W; inversion P; subst. now apply byte_refine_poison.
    - inversion W; inversion P; subst. apply IH; auto.
  Qed.

  Lemma poison_bytes_refl k :
    Forall2 byte_refine (repeat poison_memory_byte k) (repeat poison_memory_byte k).
  Proof.
    apply bytes_refine_poison; auto.
    - apply Forall_forall. intros x Hx. apply repeat_spec in Hx. subst. reflexivity.
    - apply Forall_forall. intros x Hx. apply repeat_spec in Hx. now subst.
  Qed.

  Definition acc_rel (r' r : N * list memory_byte) : Prop :=
    fst r' = fst r /\ Forall2 byte_refine (snd r') (snd r).

  (* poison of the source: its bytes are poison, as many as the target writes *)
  Lemma poison_bytes dt ta :
    dvalue_has_dtyp (DVALUE_Base DVALUE_Poison) dt ->
    exists o w, Forall (Logic.eq poison_memory_byte) w
           /\ forall acc, acc_dvalue_to_memory_bytes_h dt (DVALUE_Base DVALUE_Poison) 0%N ta acc
                    = raise_ret (o, w ++ acc).
  Proof.
    intros T.
    assert (R : forall k, Forall (Logic.eq poison_memory_byte) (repeat poison_memory_byte k)).
    { intros k. apply Forall_forall. intros x Hx. apply repeat_spec in Hx. now subst. }
    destruct dt as [t | pk ts | vf sz t].
    - do 2 eexists. split; [| intros acc; rewrite ser_base_unfold, acc_base_unfold;
        rewrite accumulate_padding_shape, rev_loop_acc_app, app_assoc; reflexivity].
      apply Forall_app. split; [apply R |]. apply Forall_rev, Forall_forall.
      intros x Hx. apply in_map_iff in Hx as (i & <- & _). reflexivity.
    - do 2 eexists. split; [| intros acc; rewrite ser_struct_poison_unfold;
        rewrite accumulate_padding_bytes_shape, accumulate_padding_shape, app_assoc; reflexivity].
      apply Forall_app. split; apply R.
    - do 2 eexists. split; [| intros acc; rewrite ser_array_poison_unfold;
        rewrite accumulate_padding_bytes_shape, accumulate_padding_shape, app_assoc; reflexivity].
      apply Forall_app. split; apply R.
  Qed.

  Lemma ser_poison_src v' dt ta acc' acc :
    dvalue_has_dtyp v' dt -> dvalue_has_dtyp (DVALUE_Base DVALUE_Poison) dt ->
    Forall2 byte_refine acc' acc ->
    eou_rel acc_rel (acc_dvalue_to_memory_bytes_h dt v' 0%N ta acc')
                    (acc_dvalue_to_memory_bytes_h dt (DVALUE_Base DVALUE_Poison) 0%N ta acc).
  Proof.
    intros T' T A.
    destruct (dvalue_wspec T' ta) as (o' & w' & E').
    destruct (poison_bytes ta T) as (o & w & P & E).
    rewrite E', E. constructor.
    destruct (acc_dvalue_to_memory_bytes_h_spec T' _ _ (E' [])) as [-> L'].
    destruct (acc_dvalue_to_memory_bytes_h_spec T _ _ (E [])) as [-> L].
    split; [reflexivity |]. cbn. apply Forall2_app; [| exact A].
    apply bytes_refine_poison; [| exact P | rewrite !app_nil_r in *; cbn in *; lia].
    pose proof (acc_dvalue_to_memory_bytes_h_wf _ _ _ _ (Forall_nil _) (E' [])) as W.
    cbn in W. now rewrite app_nil_r in W.
  Qed.

  Lemma Forall2_map_In {A B C} (R : B -> C -> Prop) (f : A -> B) (g : A -> C) l :
    (forall x, In x l -> R (f x) (g x)) -> Forall2 R (List.map f l) (List.map g l).
  Proof. induction l; intros H; cbn; constructor; [apply H; now left | apply IHl; intros; apply H; now right]. Qed.

  Lemma Forall2_rev' {A B} (R : A -> B -> Prop) l' l :
    Forall2 R l' l -> Forall2 R (rev l') (rev l).
  Proof. induction 1; cbn; [constructor |]. apply Forall2_app; auto. Qed.

  Lemma byte_refine_I (x : @bit_int 8) : byte_refine (BYTE_I x) (BYTE_I x).
  Proof.
    unfold ValueRefinement.byte_refine, bv_refine. cbn [dvalue_bv_to_memory_bits].
    rewrite memory_bits_from_map. apply Forall2_map_In. intros; constructor.
  Qed.

  Lemma byte_refine_Pointer p' p idx :
    RP p' p -> byte_refine (BYTE_Pointer 8 p' idx) (BYTE_Pointer 8 p idx).
  Proof.
    intros H. unfold ValueRefinement.byte_refine, bv_refine. cbn [dvalue_bv_to_memory_bits].
    rewrite !memory_bits_from_map. apply Forall2_map_In. intros; now constructor.
  Qed.

  (** The bytes of a byte value.  Byte [idx] holds bits [8 * idx] to
      [8 * idx + 7] of the value, whatever represents it; past the width
      a [BYTE_I] is extended with zeros and the others with poison. *)

  Definition bv_pad {sz} (bv : dvalue_bv sz) : memory_bit :=
    match bv with
    | BYTE_I _ => Bit_bit (repr 0)
    | _ => Bit_psn
    end.

  Definition bit_at {sz} (bv : dvalue_bv sz) (j : N) : memory_bit :=
    nth (N.to_nat j) (dvalue_bv_to_memory_bits bv) (bv_pad bv).

  Lemma take8_nth {A} (l : list A) d :
    take 8 l ++ (if negb (N.of_nat (length (take 8 l)) =? 8)%N
                 then repeat d (8 - length (take 8 l)) else [])
    = List.map (fun i => nth (N.to_nat i) l d) (Nseq 0 8).
  Proof. do 8 (destruct l as [| ? l]; [reflexivity |]). destruct l; reflexivity. Qed.

  Lemma nth_drop {A} (l : list A) d : forall a i,
      nth (N.to_nat i) (drop a l) d = nth (N.to_nat (a + i)) l d.
  Proof.
    induction l as [| x l IH]; intros a i; cbn [drop].
    - now destruct (N.to_nat i), (N.to_nat (a + i)).
    - destruct (N.eqb_spec 0 a) as [<- | NE]; [reflexivity |].
      rewrite IH. replace (N.to_nat (a + i)) with (S (N.to_nat (N.pred a + i))) by lia.
      reflexivity.
  Qed.

  Lemma nth_map_Nseq {A} (f : N -> A) d : forall n s j,
      (j < n)%nat -> nth j (List.map f (Nseq s n)) d = f (s + N.of_nat j)%N.
  Proof.
    induction n as [| n IH]; intros s j H; [lia |]. cbn [Nseq List.map].
    destruct j as [| j]; cbn [nth]; [f_equal; lia |].
    rewrite IH by lia. f_equal. lia.
  Qed.

  Lemma Zbit_div (b k : Z) : (0 <= k)%Z -> ((b / 2 ^ k) mod 2)%Z = Z.b2z (Z.testbit b k).
  Proof.
    intros H. rewrite <- Z.shiftr_div_pow2, <- Z.bit0_mod, Z.shiftr_spec by lia. reflexivity.
  Qed.

  Lemma I_byte_bit sz (x : @bit_int sz) idx i :
    (8 * idx < Npos sz)%N -> (i < 8)%N ->
    (extract_bit_vint (repr (extract_byte_vint x idx) : @bit_int 8) i
     = if (8 * idx + i <? Npos sz)%N then extract_bit_vint x (8 * idx + i) else 0)%Z.
  Proof.
    intros Hx Hi.
    pose proof (unsigned_range x) as [Hlo Hhi].
    assert (Hm : (@modulus sz = 2 ^ Z.pos sz)%Z)
      by (rewrite modulus_def; apply two_power_pos_eq).
    rewrite Hm in Hhi.
    rewrite extract_bit_vint_8 by exact Hi.
    cbn [unsigned repr VInt_Bounded]. rewrite unsigned_repr_eq.
    change (@modulus 8) with 256%Z.
    rewrite extract_byte_vint_spec_lt by lia.
    rewrite Z.mod_mod by lia.
    rewrite Zbit_div by lia. change 256%Z with (2 ^ 8)%Z.
    rewrite Z.mod_pow2_bits_low by lia. rewrite Z.div_pow2_bits by lia.
    destruct (N.ltb_spec (8 * idx + i) (Npos sz)) as [L | L].
    - rewrite extract_bit_vint_spec by exact L. rewrite Zbit_div by lia.
      do 2 f_equal. lia.
    - rewrite <- (Z.mod_small (unsigned x) (2 ^ Z.pos sz)) by (cbn [unsigned VInt_Bounded]; lia).
      rewrite Z.mod_pow2_bits_high; [reflexivity | lia].
  Qed.

  Lemma byte_of_bv_bits sz (bv : dvalue_bv sz) idx :
    dvalue_bv_canonical bv = true -> (8 * idx < Npos sz)%N ->
    memory_byte_to_memory_bits (memory_byte_of_dvalue_bv bv idx)
    = List.map (fun i => bit_at bv (8 * idx + i)) (Nseq 0 8).
  Proof.
    intros C Hx. destruct bv as [p k | x | bits]; unfold bit_at;
      cbn [dvalue_bv_to_memory_bits bv_pad dvalue_bv_canonical] in *.
    - (* a pointer chunk: the width is a whole number of bytes *)
      apply N.eqb_eq in C.
      assert (E : (Npos sz = 8 * (Npos sz / 8))%N) by (apply N.Div0.div_exact; exact C).
      set (q := (Npos sz / 8)%N) in *.
      cbn [memory_byte_of_dvalue_bv]. rewrite BYTE_Pointer_bits, memory_bits_from_map.
      replace (Npos sz * k / 8)%N with (q * k)%N
        by (apply N.div_unique_exact; [lia | rewrite E; lia]).
      rewrite <- (N.add_0_r (8 * (q * k + idx))), <- map_Nseq_shift.
      apply map_ext_in. intros i Hi. apply In_Nseq in Hi.
      rewrite nth_map_Nseq by lia. f_equal. lia.
    - rewrite gen_plain, BYTE_I_bits, memory_bits_from_map.
      apply map_ext_in. intros i Hi. apply In_Nseq in Hi.
      rewrite I_byte_bit by lia.
      destruct (N.ltb_spec (8 * idx + i) (Npos sz)) as [L | L].
      + rewrite nth_map_Nseq by lia. do 3 f_equal. lia.
      + rewrite nth_overflow; [reflexivity |]. rewrite length_map, Nseq_length. lia.
    - rewrite writer_mixed_byte, memory_byte_to_memory_bits_mixed. cbv zeta.
      rewrite take8_nth. apply map_ext. intros i. apply nth_drop.
  Qed.

  Lemma int_bits_refine_inv : forall (l' l : list memory_bit),
      Forall2 bit_refine l' l -> Forall (fun b => is_int_bit b = true) l ->
      forallb is_int_bit l' = true.
  Proof.
    induction 1 as [| b' b l' l Hb _ IH]; intros I; [reflexivity |].
    inversion I; subst. cbn. rewrite IH by assumption.
    destruct Hb; cbn in *; try discriminate; reflexivity.
  Qed.

  Lemma bv_pad_refine sz (bv' bv : dvalue_bv sz) :
    bv_refine RP bv' bv -> dvalue_bv_canonical bv' = true ->
    bit_refine (bv_pad bv') (bv_pad bv).
  Proof.
    intros F C. destruct bv as [p k | x | bits]; cbn [bv_pad]; try constructor.
    unfold bv_refine in F. cbn [dvalue_bv_to_memory_bits] in F.
    rewrite memory_bits_from_map in F.
    assert (I : Forall (fun b : memory_bit => is_int_bit b = true)
                  (List.map (fun i => Bit_bit (repr (extract_bit_vint x i)))
                     (Nseq 0 (N.to_nat (N.pos sz))))).
    { apply Forall_forall. intros b Hb. apply in_map_iff in Hb as (i & <- & _). reflexivity. }
    pose proof (int_bits_refine_inv F I) as I'.
    destruct bv' as [p' k' | x' | bits']; cbn [bv_pad]; try constructor.
    - cbn [dvalue_bv_to_memory_bits] in I'. rewrite memory_bits_from_map in I'.
      destruct (N.to_nat (N.pos sz)) eqn:Q; [lia | discriminate I'].
    - cbn [dvalue_bv_to_memory_bits dvalue_bv_canonical] in *.
      rewrite I' in C. rewrite !andb_false_r, ?andb_false_l in C. cbn in C.
      repeat (rewrite ?andb_false_r in C; cbn in C). discriminate C.
  Qed.

  Lemma Forall2_nth' {A B} (R : A -> B -> Prop) d' d : forall l' l,
      Forall2 R l' l -> R d' d -> forall n, R (nth n l' d') (nth n l d).
  Proof. induction 1; intros Hd [| n]; cbn; auto. Qed.

  Lemma bv_bytes_refine sz (bv' bv : dvalue_bv sz) idx :
    bv_refine RP bv' bv ->
    dvalue_bv_canonical bv' = true -> dvalue_bv_canonical bv = true ->
    (idx < store_size_dtyp (DTYPE_Base (DTYPE_B sz)))%N ->
    byte_refine (memory_byte_of_dvalue_bv bv' idx) (memory_byte_of_dvalue_bv bv idx).
  Proof.
    intros F C' C I. rewrite store_size_dtyp_bytes in I.
    assert (Hx : (8 * idx < Npos sz)%N).
    { pose proof (N.Div0.mul_div_le (N.pos sz + 7) 8). lia. }
    unfold ValueRefinement.byte_refine, bv_refine. rewrite !byte_bits, !byte_of_bv_bits by assumption.
    apply Forall2_map_In. intros i _. unfold bit_at.
    apply Forall2_nth'; [exact F | now apply bv_pad_refine].
  Qed.

  Lemma base_gen_refine t b' b idx :
    base_refine RP b' b ->
    dvalue_has_dtyp (DVALUE_Base b') (DTYPE_Base t) -> dvalue_has_dtyp (DVALUE_Base b) (DTYPE_Base t) ->
    (idx < store_size_dtyp (DTYPE_Base t))%N ->
    byte_refine (base_byte_gen b' idx) (base_byte_gen b idx).
  Proof.
    intros R T' T I. destruct R; cbn [base_byte_gen].
    - apply byte_refine_poison. destruct b'; cbn; try exact I; try reflexivity;
        apply memory_byte_of_dvalue_bv_wf.
    - now apply byte_refine_Pointer.
    - apply byte_refine_I.
    - apply byte_refine_I.
    - apply byte_refine_I.
    - apply byte_refine_I.
    - apply byte_refine_poison, poison_memory_byte_wf'.
    - inversion T' as [? ? Hb' Hc' | | |]; inversion T as [? ? Hb Hc | | |]; subst.
      cbn in Hb, Hc, Hc'. destruct t; try discriminate Hb. apply Pos.eqb_eq in Hb. subst. now apply bv_bytes_refine.
  Qed.

  Definition ser_rel (f' f : dvalue) : Prop :=
    forall dt, dvalue_has_dtyp f' dt -> dvalue_has_dtyp f dt ->
    forall ta acc' acc, Forall2 byte_refine acc' acc ->
      eou_rel acc_rel (acc_dvalue_to_memory_bytes_h dt f' 0%N ta acc')
                      (acc_dvalue_to_memory_bytes_h dt f 0%N ta acc).

  Lemma struct_bytes_loop_mono ta pad : forall fs' fs,
      Forall2 ser_rel fs' fs ->
      forall ts, Forall2 dvalue_has_dtyp fs' ts -> Forall2 dvalue_has_dtyp fs ts ->
      forall off acc' acc, Forall2 byte_refine acc' acc ->
        eou_rel acc_rel
          (struct_bytes_loop acc_dvalue_to_memory_bytes_h ta pad fs' ts off acc')
          (struct_bytes_loop acc_dvalue_to_memory_bytes_h ta pad fs ts off acc).
  Proof.
    induction 1 as [| f' f fs' fs Hf _ IH]; intros ts T' T off acc' acc A;
      inversion T'; inversion T; subst; try discriminate.
    - rewrite !struct_bytes_loop_nil, !accumulate_padding_shape. constructor.
      split; [reflexivity |]. cbn. repeat (apply Forall2_app; [apply poison_bytes_refl |]). exact A.
    - match goal with H : _ :: _ = _ :: _ |- _ => inversion H; subst end.
      rewrite !struct_bytes_loop_cons, !accumulate_padding_shape.
      eapply (eou_rel_bind (RA := acc_rel)).
      + apply Hf; auto. apply Forall2_app; [apply poison_bytes_refl | exact A].
      + intros [o1' b1'] [o1 b1] [E F]. cbn in E, F. subst.
        rewrite !accumulate_padding_bytes_shape. apply IH; auto.
        apply Forall2_app; [apply poison_bytes_refl | exact F].
  Qed.

  Lemma array_bytes_loop_mono ta t ep : forall es' es,
      Forall2 ser_rel es' es ->
      Forall (fun x => dvalue_has_dtyp x t) es' -> Forall (fun x => dvalue_has_dtyp x t) es ->
      forall off acc' acc, Forall2 byte_refine acc' acc ->
        eou_rel acc_rel
          (array_bytes_loop acc_dvalue_to_memory_bytes_h ta t ep es' off acc')
          (array_bytes_loop acc_dvalue_to_memory_bytes_h ta t ep es off acc).
  Proof.
    induction 1 as [| e' e es' es He _ IH]; intros T' T off acc' acc A.
    - rewrite !array_bytes_loop_nil, !accumulate_padding_shape. constructor.
      split; [reflexivity |]. cbn. apply Forall2_app; [apply poison_bytes_refl | exact A].
    - inversion T'; inversion T; subst.
      rewrite !array_bytes_loop_cons.
      eapply (eou_rel_bind (RA := acc_rel)).
      + apply He; auto.
      + intros [o1' b1'] [o1 b1] [E F]. cbn in E, F. subst.
        rewrite !accumulate_padding_bytes_shape. apply IH; auto.
        apply Forall2_app; [apply poison_bytes_refl | exact F].
  Qed.

  (* a vector whose elements are not whole bytes is written bit by bit *)
  Lemma bytes_of_bits_mono : forall n l' l,
      Forall2 bit_refine l' l -> (8 * n <= length l)%nat ->
      Forall2 byte_refine (bytes_of_bits n l') (bytes_of_bits n l).
  Proof.
    induction n as [| n IH]; intros l' l F L; cbn [bytes_of_bits]; constructor.
    - pose proof (Forall2_length F) as LL.
      unfold ValueRefinement.byte_refine, bv_refine. rewrite !byte_bits.
      rewrite !memory_byte_of_bits_bits; [now apply Forall2_take | |].
      + assert (N.of_nat (length (take 8 l)) = 8%N) by (apply take_length_exact; lia). lia.
      + assert (N.of_nat (length (take 8 l')) = 8%N) by (apply take_length_exact; lia). lia.
    - apply IH; [now apply Forall2_drop |].
      pose proof (take_drop_app 8 (l := l)) as E. apply (f_equal (@length _)) in E.
      rewrite length_app in E. assert (N.of_nat (length (take 8 l)) = 8%N) by (apply take_length_exact; lia). lia.
  Qed.

  Lemma canonical_bits_length sz (bv : dvalue_bv sz) :
    dvalue_bv_canonical bv = true -> length (dvalue_bv_to_memory_bits bv) = Pos.to_nat sz.
  Proof.
    destruct bv as [p k | x | bits]; cbn [dvalue_bv_to_memory_bits dvalue_bv_canonical]; intros C.
    - rewrite memory_bits_from_map, length_map, Nseq_length. lia.
    - rewrite memory_bits_from_map, length_map, Nseq_length. lia.
    - repeat (apply andb_prop in C as [C _]). apply N.eqb_eq in C. lia.
  Qed.

  Lemma packed_elt_bits_mono m t e' e :
    (t = DTYPE_I m \/ t = DTYPE_B m) ->
    dvalue_has_dtyp e' (DTYPE_Base t) -> dvalue_has_dtyp e (DTYPE_Base t) ->
    dvalue_refine e' e ->
    exists bits' bits, packed_elt_bits m e' = raise_ret bits' /\ packed_elt_bits m e = raise_ret bits
                  /\ Forall2 bit_refine bits' bits.
  Proof.
    intros Ht T' T R.
    assert (L' : exists bits', packed_elt_bits m e' = raise_ret bits' /\ length bits' = Pos.to_nat m).
    { inversion T' as [b' ? Hb' Hc' | | |]; subst.
      - destruct Ht as [-> | ->]; destruct b'; try discriminate Hb'; cbn in Hb', Hc';
          try apply Pos.eqb_eq in Hb'; subst; cbn [packed_elt_bits]; eexists;
          (split; [reflexivity |]);
          rewrite ?repeat_length, ?memory_bits_from_map, ?length_map, ?Nseq_length; try lia;
          now apply canonical_bits_length.
      - cbn [packed_elt_bits]. eexists; split; [reflexivity | apply repeat_length]. }
    destruct L' as (bits' & E' & L').
    inversion R as [| b' b Rb | |]; subst.
    - (* poison in the source *)
      do 2 eexists. split; [exact E' |]. split; [reflexivity |]. rewrite <- L'. apply bits_refine_psn.
    - inversion T as [? ? Hb Hc | | |]; subst;
        [| do 2 eexists; split; [exact E' |]; split; [reflexivity |]; rewrite <- L'; apply bits_refine_psn].
      destruct Rb; try (destruct Ht as [-> | ->]; discriminate Hb).
      + do 2 eexists. split; [exact E' |]. split; [reflexivity |]. rewrite <- L'. apply bits_refine_psn.
      + do 2 eexists. split; [reflexivity |]. split; [reflexivity |].
        rewrite memory_bits_from_map. apply Forall2_map_In. intros; constructor.
      + do 2 eexists. split; [reflexivity |]. split; [reflexivity |]. assumption.
    - inversion T.
    - inversion T.
  Qed.

  Lemma packed_elts_bits_mono m t : forall es' es,
      (t = DTYPE_I m \/ t = DTYPE_B m) ->
      Forall (fun x => dvalue_has_dtyp x (DTYPE_Base t)) es' ->
      Forall (fun x => dvalue_has_dtyp x (DTYPE_Base t)) es ->
      Forall2 dvalue_refine es' es ->
      exists bs' bs, map_monad (packed_elt_bits m) es' = raise_ret bs'
                /\ map_monad (packed_elt_bits m) es = raise_ret bs
                /\ Forall2 bit_refine (List.concat bs') (List.concat bs).
  Proof.
    intros es' es Ht T' T R. induction R as [| e' e es' es He _ IH].
    - do 2 eexists. repeat split; constructor.
    - inversion T' as [| ? ? Te' Tes']; inversion T as [| ? ? Te Tes]; subst.
      destruct IH as (bs' & bs & E' & E & F); auto.
      destruct (packed_elt_bits_mono Ht Te' Te He)
        as (b' & b & Eb' & Eb & Fb).
      exists (b' :: bs'), (b :: bs). cbn. rewrite E', E, Eb', Eb. cbn.
      repeat split. now apply Forall2_app.
  Qed.

  Lemma ser_mono v' : forall v, dvalue_refine v' v -> ser_rel v' v.
  Proof.
    induction v' as [b' | p fields' IH | a elts' IH] using dvalue_ind;
      intros v R dt T' T ta acc' acc A.
    - inversion R as [| ? b Rb | |]; subst; [now apply ser_poison_src |].
      inversion T as [? t Hb Hc | | |]; subst; [| now apply ser_poison_src].
      rewrite !ser_base_unfold, !acc_base_unfold, !accumulate_padding_shape, !rev_loop_acc_app.
      constructor. split; [reflexivity |]. cbn.
      apply Forall2_app; [apply poison_bytes_refl |].
      apply Forall2_app; [| exact A]. apply Forall2_rev', Forall2_map_In.
      intros idx Hi. apply In_Nseq in Hi. apply (base_gen_refine Rb T' T). lia.
    - inversion R as [| | ? ? fields F |]; subst; [now apply ser_poison_src |].
      inversion T as [| | ? ? ts _ Ff |]; subst.
      inversion T' as [| | ? ? ? _ Ff' |]; subst.
      rewrite !ser_struct_unfold. apply struct_bytes_loop_mono; auto.
      clear - IH F. induction F; inversion IH; subst; constructor; auto.
    - inversion R as [| | | ? ? elts F]; subst; [now apply ser_poison_src |].
      inversion T as [| | | ? ? sz t NV _ Fe L]; subst.
      inversion T' as [| | | ? ? ? ? _ _ Fe' L']; subst.
      rewrite !ser_array_unfold.
      destruct (packed_vector_type (DTYPE_Array a sz t)) as [[tb m] |] eqn:PV.
      + pose proof (packed_vector_type_Some _ PV) as (sz0 & EQ & Hm & _).
        inversion EQ; subst.
        destruct (packed_elts_bits_mono Hm Fe' Fe F) as (bs' & bs & E' & E & Fb).
        unfold packed_vector_bytes. rewrite E', E. cbn.
        rewrite !acc_packed_bits_fwd, !accumulate_padding_shape. constructor.
        split; [reflexivity |]. cbn.
        apply Forall2_app; [apply poison_bytes_refl |].
        apply Forall2_app; [| exact A]. apply Forall2_rev'. unfold packed_fwd.
        rewrite (Forall2_length Fb). apply bytes_of_bits_mono.
        * apply Forall2_app; [exact Fb |]. clear. induction (_ - _)%nat; cbn; constructor; auto.
          constructor.
        * rewrite length_app, repeat_length. lia.
      + apply array_bytes_loop_mono; auto.
        clear - IH F. induction F; inversion IH; subst; constructor; auto.
  Qed.

  Lemma dvalue_to_memory_bytes_mono dt v' v ta :
    dvalue_refine_at RP dt v' v ->
    eou_rel (Forall2 byte_refine)
      (dvalue_to_memory_bytes dt v' ta) (dvalue_to_memory_bytes dt v ta).
  Proof.
    intros (R & T' & T). unfold dvalue_to_memory_bytes.
    eapply (eou_rel_bind (RA := acc_rel)); [apply (ser_mono R T' T); constructor |].
    intros [o' b'] [o b] [_ F]. constructor. cbn in F.
    rewrite !rev_append_rev, !app_nil_r. now apply Forall2_rev'.
  Qed.

  Lemma dvalue_to_memory_bytes_ret dt v ta :
    dvalue_has_dtyp v dt -> exists bs, dvalue_to_memory_bytes dt v ta = raise_ret bs.
  Proof.
    intros T. destruct (dvalue_wspec T ta) as (o & w & E).
    unfold dvalue_to_memory_bytes. rewrite E. cbn. eexists; reflexivity.
  Qed.
End Write.

Section ReadMono.
  Context {Pa : Params}.
  Variable RP : ptr -> ptr -> Prop.

  Abbreviation bit_refine := (bit_refine RP).
  Abbreviation byte_refine := (byte_refine RP).
  Abbreviation base_refine := (base_refine RP).
  Abbreviation dvalue_refine := (dvalue_refine RP).

  (* related pointers have one address *)
  Hypothesis RP_addr : forall p' p, RP p' p -> ptr_to_int p' = ptr_to_int p.

  (** ** Reading numbers

      A number is read from the bits, whatever represents the bytes; and
      bits that refine bits without poison have the same values. *)

  Lemma byte_refine_bits b' b :
    byte_refine b' b ->
    Forall2 bit_refine (memory_byte_to_memory_bits b') (memory_byte_to_memory_bits b).
  Proof. unfold ValueRefinement.byte_refine, bv_refine. now rewrite !byte_bits. Qed.

  Lemma byte_refine_wf b' b : byte_refine b' b -> memory_byte_wf b -> memory_byte_wf b'.
  Proof.
    intros F W. apply byte_refine_bits in F. apply Forall2_length in F.
    rewrite (memory_byte_bits_length _ W) in F. destruct b'; cbn in *; auto.
  Qed.

  Lemma bytes_refine_wf : forall dbs' dbs,
      Forall2 byte_refine dbs' dbs -> Forall memory_byte_wf dbs -> Forall memory_byte_wf dbs'.
  Proof.
    induction 1; intros W; inversion W; subst; constructor; eauto using byte_refine_wf.
  Qed.

  Lemma bits_to_bit_mono : forall bs' bs,
      Forall2 bit_refine bs' bs ->
      forall zs, map_monad memory_bit_to_bit bs = raise_ret (NoPois zs) ->
            map_monad memory_bit_to_bit bs' = raise_ret (NoPois zs).
  Proof.
    induction 1 as [| b' b bs' bs Hb _ IH]; intros zs H; [exact H |].
    rewrite map_monad_cons_EOUP in *.
    destruct (map_monad_bit_ret bs) as [[zs0 |] E]; rewrite E in H;
      [rewrite (IH _ E) |]; destruct Hb; cbn in *; try discriminate H;
      try (rewrite (RP_addr ltac:(eassumption))); exact H.
  Qed.

  Lemma memory_bits_to_Z_mono bs' bs z :
    Forall2 bit_refine bs' bs ->
    memory_bits_to_Z bs = raise_ret (NoPois z) -> memory_bits_to_Z bs' = raise_ret (NoPois z).
  Proof.
    intros F H. unfold memory_bits_to_Z in *.
    destruct (map_monad_bit_ret bs) as [[zs |] E]; cbn in H; rewrite E in H; cbn in H;
      [| discriminate H].
    cbn. rewrite (bits_to_bit_mono F E). exact H.
  Qed.

  Lemma unsigned_bit_repr (z : Z) :
    (0 <= z < 2)%Z -> unsigned (repr z : @bit_int 1) = z.
  Proof.
    intros H. cbn [unsigned repr VInt_Bounded]. rewrite unsigned_repr_eq.
    change (@modulus 1) with 2%Z. now apply Z.mod_small.
  Qed.

  (* the first [n] bits of an integer byte *)
  Lemma BYTE_I_low_bits (y : @bit_int 8) (n : nat) :
    (n <= 8)%nat ->
    memory_bits_to_Z (List.map (fun i => Bit_bit (repr (extract_bit_vint y i))) (Nseq 0 n))
    = raise_ret (NoPois (unsigned y mod 2 ^ Z.of_nat n)%Z).
  Proof.
    intros Hn.
    rewrite <- (map_map (fun i => repr (extract_bit_vint y i) : @bit_int 1) (@Bit_bit Pa)).
    rewrite memory_bits_to_Z_ints, map_map. do 2 f_equal.
    rewrite (map_ext_in _ (fun i => ((unsigned y / 2 ^ Z.of_N i) mod 2)%Z)).
    - rewrite concat_bits_Z_extract. cbn [Z.of_N]. now rewrite Z.pow_0_r, Z.div_1_r.
    - intros i Hi. apply In_Nseq in Hi. rewrite extract_bit_vint_8 by lia.
      apply unsigned_bit_repr. apply Z.mod_pos_bound. lia.
  Qed.

  Lemma bits_to_Z_of zs (bs : list memory_bit) :
    map_monad memory_bit_to_bit bs = raise_ret (NoPois zs) ->
    memory_bits_to_Z bs = raise_ret (NoPois (concat_bits_Z zs)).
  Proof. intros E. unfold memory_bits_to_Z. cbn. rewrite E. reflexivity. Qed.

  Lemma memory_byte_to_Z_bits (b : memory_byte) :
    memory_byte_to_Z b = memory_bits_to_Z (memory_byte_to_memory_bits b).
  Proof.
    destruct b as [p i | y | bits]; cbn [memory_byte_to_Z]; [| | reflexivity].
    - rewrite BYTE_Pointer_bits.
      assert (E : forall l, map_monad memory_bit_to_bit (List.map (fun t => Bit_ptr p t) l)
                       = raise_ret (NoPois (List.map (fun t => extract_bit_Z (ptr_to_int p) t) l))).
      { induction l as [| t l IH]; [reflexivity |]. cbn [List.map].
        rewrite map_monad_cons_EOUP, IH. reflexivity. }
      erewrite bits_to_Z_of by apply E. do 2 f_equal.
      rewrite (map_ext _ (fun t => ((ptr_to_int p / 2 ^ Z.of_N t) mod 2)%Z))
        by (intros t; unfold extract_bit_Z; now rewrite Z.shiftr_div_pow2 by lia).
      rewrite concat_bits_Z_extract, extract_byte_Z_spec. replace (Z.of_N (8 * i)) with (8 * Z.of_N i)%Z by lia. reflexivity.
    - rewrite BYTE_I_bits, (BYTE_I_low_bits y (n := 8)) by lia.
      pose proof (unsigned_range y) as R. change (@modulus 8) with 256%Z in R.
      change (ret (unsigned y) : EOUP Z) with (raise_ret (NoPois (unsigned y)) : EOUP Z).
      rewrite Z.mod_small; [reflexivity |]. cbn [unsigned VInt_Bounded]. cbn. lia.
  Qed.

  Lemma memory_byte_to_Z_mono b' b z :
    byte_refine b' b ->
    memory_byte_to_Z b = raise_ret (NoPois z) -> memory_byte_to_Z b' = raise_ret (NoPois z).
  Proof.
    intros F. rewrite !memory_byte_to_Z_bits. now apply memory_bits_to_Z_mono, byte_refine_bits.
  Qed.

  Lemma bytes_to_Z_mono : forall dbs' dbs,
      Forall2 byte_refine dbs' dbs ->
      forall zs, map_monad memory_byte_to_Z dbs = raise_ret (NoPois zs) ->
            map_monad memory_byte_to_Z dbs' = raise_ret (NoPois zs).
  Proof.
    induction 1 as [| b' b dbs' dbs Hb _ IH]; intros zs H; [exact H |].
    rewrite map_monad_cons_EOUP in *.
    destruct (memory_byte_to_Z_ret b) as [[z |] Eb]; rewrite Eb in H; cbn in H; [| discriminate H].
    destruct (map_monad_byte_to_Z_ret dbs) as [[zs0 |] E]; rewrite E in H; cbn in H;
      [| discriminate H].
    rewrite (memory_byte_to_Z_mono Hb Eb), (IH _ E). exact H.
  Qed.

  (* the last byte of an integer whose width is not a whole number of
     bytes: only its low bits belong to the value *)
  Lemma take_low_bits {A} (g : N -> A) (e : N) :
    (e < 8)%N -> take e (List.map g (Nseq 0 8)) = List.map g (Nseq 0 (N.to_nat e)).
  Proof.
    intros H. destruct e as [| q]; [reflexivity |].
    do 3 (destruct q as [q | q |]; try reflexivity); lia.
  Qed.

  Lemma concat_bytes_Z_mixed_last extra (b : memory_byte) :
    (extra < 8)%N ->
    concat_bytes_Z_mixed extra [b]
    = memory_bits_to_Z (take extra (memory_byte_to_memory_bits b)).
  Proof.
    intros H. destruct b as [p i | y | bits]; try reflexivity.
    cbn [concat_bytes_Z_mixed]. rewrite BYTE_I_bits, take_low_bits, BYTE_I_low_bits by lia.
    rewrite N_nat_Z. reflexivity.
  Qed.

  Lemma concat_bytes_Z_mixed_mono extra : (extra < 8)%N ->
    forall dbs' dbs, Forall2 byte_refine dbs' dbs ->
    forall z, concat_bytes_Z_mixed extra dbs = raise_ret (NoPois z) ->
         concat_bytes_Z_mixed extra dbs' = raise_ret (NoPois z).
  Proof.
    intros He. induction 1 as [| b' b dbs' dbs Hb F IH]; intros z H; [exact H |].
    destruct F as [| b2' b2 dbs' dbs Hb2 F].
    - rewrite concat_bytes_Z_mixed_last in * by exact He.
      eapply memory_bits_to_Z_mono; [| exact H]. now apply Forall2_take, byte_refine_bits.
    - rewrite concat_bytes_Z_mixed_cons2 in *.
      destruct (memory_byte_to_Z_ret b) as [[zb |] Eb];
        destruct (concat_bytes_Z_mixed_ret extra (b2 :: dbs)) as [[zr |] Er];
        rewrite Eb, Er in H; try discriminate H.
      rewrite (memory_byte_to_Z_mono Hb Eb), (IH _ Er). exact H.
  Qed.

  Lemma memory_bytes_to_int_mono sz dbs' dbs z :
    Forall2 byte_refine dbs' dbs ->
    memory_bytes_to_int sz dbs = raise_ret (NoPois z) ->
    memory_bytes_to_int sz dbs' = raise_ret (NoPois z).
  Proof.
    intros F. unfold memory_bytes_to_int. destruct (negb _).
    - apply concat_bytes_Z_mixed_mono; [apply N.mod_lt; lia | exact F].
    - intros H. destruct (map_monad_byte_to_Z_ret dbs) as [[zs |] E]; cbn in H; rewrite E in H;
        cbn in H; [| discriminate H].
      cbn. rewrite (bytes_to_Z_mono F E). exact H.
  Qed.

  (** ** Reading a value of a base type *)

  (* poison of the source is refined by whatever the target reads *)
  Lemma read_base_top dbs' dbs t :
    dtyp_base_readable t = true ->
    memory_bytes_to_dvalue_base dbs t = raise_ret DVALUE_Poison ->
    eou_rel base_refine (memory_bytes_to_dvalue_base dbs' t) (memory_bytes_to_dvalue_base dbs t).
  Proof.
    intros R E. rewrite E. destruct (memory_bytes_to_dvalue_base_ok dbs' t R).
    apply eou_rel_top; auto. constructor.
  Qed.

  Lemma absorb_pois_pois {A} (c : EOUP A) k :
    c = raise_ret Pois -> absorb_pois c k = raise_ret DVALUE_Poison.
  Proof. intros ->. reflexivity. Qed.

  Lemma read_int_mono sz dbs' dbs :
    Forall2 byte_refine dbs' dbs ->
    eou_rel base_refine (memory_bytes_to_dvalue_base dbs' (DTYPE_I sz))
                        (memory_bytes_to_dvalue_base dbs (DTYPE_I sz)).
  Proof.
    intros F. destruct (memory_bytes_to_int_ret sz dbs) as [[z |] E].
    - cbn [memory_bytes_to_dvalue_base]. rewrite E, (memory_bytes_to_int_mono sz F E). cbn.
      repeat constructor.
    - apply read_base_top; [reflexivity |]. cbn [memory_bytes_to_dvalue_base].
      now apply absorb_pois_pois.
  Qed.

  Lemma read_bytes_Z_mono t dbs' dbs (k : list Z -> EOU dvalue_base) :
    dtyp_base_readable t = true ->
    Forall2 byte_refine dbs' dbs ->
    (forall ds, memory_bytes_to_dvalue_base ds t = absorb_pois (map_monad memory_byte_to_Z ds) k) ->
    (forall zs a, k zs = raise_ret a -> base_refine a a) ->
    eou_rel base_refine (memory_bytes_to_dvalue_base dbs' t) (memory_bytes_to_dvalue_base dbs t).
  Proof.
    intros R F U K. destruct (map_monad_byte_to_Z_ret dbs) as [[zs |] E].
    - rewrite !U, E, (bytes_to_Z_mono F E). cbn. apply eou_rel_diag. apply K.
    - apply read_base_top; [exact R |]. rewrite U. now apply absorb_pois_pois.
  Qed.

  (** ** Reading a pointer

      Whether the bytes are those of one pointer is a question about the
      bits and the addresses of the pointers in them. *)

  Lemma valid_pointer_byte_bits p idx (b : memory_byte) :
    valid_pointer_byte p idx (rebase_byte p b)
    = valid_pointer_bits p (idx * 8) 0 (List.map (rebase_bit p) (memory_byte_to_memory_bits b)).
  Proof.
    destruct b as [q i | y | bits]; [| rewrite BYTE_I_bits; reflexivity | reflexivity].
    rewrite BYTE_Pointer_bits, map_map. cbn [rebase_byte rebase_bit].
    destruct (same_address p q) eqn:SA; cbn [valid_pointer_byte].
    - destruct (eq_dec_ptr p p) as [_ | N]; [| contradiction].
      destruct (N.eqb_spec idx i) as [-> | NE].
      + symmetry. apply valid_pointer_bits_of_run; [| cbn; lia].
        replace (i * 8 + 0)%N with (8 * i)%N by lia. generalize (8 * i)%N. generalize 8%nat.
        induction n as [| n IH]; intros s; cbn [Nseq List.map all_pointer_bits_from];
          [reflexivity |].
        destruct (eq_dec_ptr p p); [| contradiction]. rewrite N.eqb_refl. cbn [andb].
        replace (1 + s)%N with (N.succ s) by lia. apply IH.
      + change (Nseq (8 * i) 8) with ((8 * i)%N :: Nseq (N.succ (8 * i)) 7).
        cbn [List.map valid_pointer_bits]. destruct (eq_dec_ptr p p); [| contradiction].
        destruct (N.eqb_spec (8 * i) (idx * 8 + 0)); [lia | reflexivity].
    - destruct (eq_dec_ptr p q) as [-> | N];
        [unfold same_address in SA; rewrite Z.eqb_refl in SA; discriminate SA |].
      change (Nseq (8 * i) 8) with ((8 * i)%N :: Nseq (N.succ (8 * i)) 7).
      cbn [List.map valid_pointer_bits]. destruct (eq_dec_ptr p q); [contradiction | reflexivity].
  Qed.

  Lemma valid_pointer_bits_mono p' p :
    ptr_to_int p' = ptr_to_int p ->
    forall bits' bits, Forall2 bit_refine bits' bits ->
    forall base off v,
      valid_pointer_bits p base off (List.map (rebase_bit p) bits) = raise_ret (NoPois v) ->
      valid_pointer_bits p' base off (List.map (rebase_bit p') bits') = raise_ret (NoPois v).
  Proof.
    intros A. induction 1 as [| b' b bits' bits Hb _ IH]; intros base off v H; [exact H |].
    destruct Hb as [b' | q' q j Hq | x]; cbn [List.map rebase_bit valid_pointer_bits] in *.
    - discriminate H.
    - assert (SA : same_address p' q' = same_address p q)
        by (unfold same_address; now rewrite A, (RP_addr Hq)).
      rewrite SA. destruct (same_address p q) eqn:Q; cbn [valid_pointer_bits] in *.
      + destruct (eq_dec_ptr p p); [| contradiction]. destruct (eq_dec_ptr p' p'); [| contradiction].
        destruct (N.eqb j (base + off)); [now apply IH | exact H].
      + destruct (eq_dec_ptr p q) as [-> | _];
          [unfold same_address in Q; rewrite Z.eqb_refl in Q; discriminate Q |].
        destruct (eq_dec_ptr p' q') as [-> | _]; [| exact H].
        unfold same_address in SA. rewrite Z.eqb_refl in SA. discriminate SA.
    - exact H.
  Qed.

  Lemma valid_pointer_bytes_mono p' p :
    ptr_to_int p' = ptr_to_int p ->
    forall dbs' dbs, Forall2 byte_refine dbs' dbs ->
    forall idx v,
      valid_pointer_bytes p idx (List.map (rebase_byte p) dbs) = raise_ret (NoPois v) ->
      valid_pointer_bytes p' idx (List.map (rebase_byte p') dbs') = raise_ret (NoPois v).
  Proof.
    intros A. induction 1 as [| b' b dbs' dbs Hb _ IH]; intros idx v H; [exact H |].
    cbn [List.map] in *.
    change (valid_pointer_bytes p idx (rebase_byte p b :: List.map (rebase_byte p) dbs))
      with (w <- valid_pointer_byte p idx (rebase_byte p b) ;;
            if w then valid_pointer_bytes p (1 + idx) (List.map (rebase_byte p) dbs) else ret false) in H.
    change (valid_pointer_bytes p' idx (rebase_byte p' b' :: List.map (rebase_byte p') dbs'))
      with (w <- valid_pointer_byte p' idx (rebase_byte p' b') ;;
            if w then valid_pointer_bytes p' (1 + idx) (List.map (rebase_byte p') dbs') else ret false).
    destruct (valid_pointer_byte_ret p idx (rebase_byte p b)) as [[w |] E]; rewrite E in H;
      [| discriminate H].
    pose proof E as E'. rewrite valid_pointer_byte_bits in E'.
    eapply (valid_pointer_bits_mono) in E'; [| exact A | exact (byte_refine_bits Hb)].
    rewrite <- valid_pointer_byte_bits in E'. rewrite E'.
    destruct w; [apply IH; exact H | exact H].
  Qed.

  (* the pointer whose bytes these may be: that of the first bit *)
  Definition first_ptr (dbs : list memory_byte) : option ptr :=
    match dbs with
    | b :: _ => match memory_byte_to_memory_bits b with
              | Bit_ptr p _ :: _ => Some p
              | _ => None
              end
    | [] => None
    end.

  Lemma memory_bytes_to_pointer_first dbs :
    memory_bytes_to_pointer dbs
    = match first_ptr dbs with
      | Some p =>
          v <- valid_pointer_bytes p 0 (List.map (rebase_byte p) dbs) ;;
          if v then NoPois <$> int_to_ptr (ptr_to_int p) (bytes_prov p dbs)
          else memory_bytes_to_address_ptr dbs
      | None => memory_bytes_to_address_ptr dbs
      end.
  Proof.
    destruct dbs as [| [p i | y | [| [] bits]] rest]; try reflexivity.
  Qed.

  (* the pointer at an address without provenance is related to itself *)
  Hypothesis RP_nil : forall z, eou_rel RP (int_to_ptr z nil_prov) (int_to_ptr z nil_prov).
  (* the pointers put together from related bytes are related, where
     the bytes of the source are those of a pointer; where they are
     not, the source reads poison or a pointer without provenance *)
  Hypothesis RP_bytes : forall p' p dbs' dbs,
      RP p' p -> Forall2 byte_refine dbs' dbs ->
      valid_pointer_bytes p 0 (List.map (rebase_byte p) dbs) = raise_ret (NoPois true) ->
      eou_rel RP (int_to_ptr (ptr_to_int p') (bytes_prov p' dbs'))
                 (int_to_ptr (ptr_to_int p) (bytes_prov p dbs)).

  Definition ptr_k (p : ptr) : EOU dvalue_base := ret (DVALUE_Pointer p).

  Lemma ptr_read_rel (c' c : EOU ptr) :
    eou_rel RP c' c ->
    eou_rel base_refine (absorb_pois (NoPois <$> c') ptr_k) (absorb_pois (NoPois <$> c) ptr_k).
  Proof. intros []; cbn; constructor. now constructor. Qed.

  Lemma read_ptr_top dbs' dbs :
    memory_bytes_to_pointer dbs = raise_ret Pois ->
    eou_rel base_refine (absorb_pois (memory_bytes_to_pointer dbs') ptr_k)
                        (absorb_pois (memory_bytes_to_pointer dbs) ptr_k).
  Proof.
    intros E. apply (read_base_top dbs' dbs DTYPE_Pointer); [reflexivity |].
    cbn [memory_bytes_to_dvalue_base]. now apply absorb_pois_pois.
  Qed.

  Lemma read_address_mono dbs' dbs :
    Forall2 byte_refine dbs' dbs ->
    map_monad memory_byte_to_Z dbs <> raise_ret Pois ->
    eou_rel base_refine (absorb_pois (memory_bytes_to_address_ptr dbs') ptr_k)
                        (absorb_pois (memory_bytes_to_address_ptr dbs) ptr_k).
  Proof.
    intros F N. unfold memory_bytes_to_address_ptr.
    destruct (map_monad_byte_to_Z_ret dbs) as [[zs |] E]; [| contradiction].
    cbn. rewrite E, (bytes_to_Z_mono F E). cbn. apply ptr_read_rel, RP_nil.
  Qed.

  Lemma address_pois dbs :
    map_monad memory_byte_to_Z dbs = raise_ret Pois ->
    memory_bytes_to_address_ptr dbs = raise_ret Pois.
  Proof. intros E. unfold memory_bytes_to_address_ptr. cbn. rewrite E. reflexivity. Qed.

  Lemma first_ptr_some dbs' dbs p :
    Forall2 byte_refine dbs' dbs -> first_ptr dbs = Some p ->
    exists p', first_ptr dbs' = Some p' /\ RP p' p.
  Proof.
    intros F H. destruct F as [| b' b dbs' dbs Hb _]; [discriminate H |].
    unfold first_ptr in *. apply byte_refine_bits in Hb.
    destruct (memory_byte_to_memory_bits b) as [| [q j | | x] l]; try discriminate H.
    inversion H; subst. inversion Hb as [| ? ? ? ? Hbit _ EQ]; subst.
    inversion Hbit; subst. eexists. split; [reflexivity | assumption].
  Qed.

  Lemma first_ptr_none dbs' dbs :
    Forall memory_byte_wf dbs -> Forall2 byte_refine dbs' dbs -> first_ptr dbs = None ->
    first_ptr dbs' = None \/ map_monad memory_byte_to_Z dbs = raise_ret Pois.
  Proof.
    intros W F H. destruct F as [| b' b dbs' dbs Hb _]; [now left |].
    inversion W as [| ? ? Wb _]; subst.
    pose proof (memory_byte_bits_length _ Wb) as L.
    pose proof (memory_byte_to_Z_bits b) as EZ.
    unfold first_ptr in *. apply byte_refine_bits in Hb.
    destruct (memory_byte_to_memory_bits b) as [| [q j | | x] l]; try discriminate.
    - right. rewrite map_monad_cons_EOUP, EZ. reflexivity.
    - left. inversion Hb as [| ? ? ? ? Hbit _ EQ]; subst. inversion Hbit; subst. reflexivity.
  Qed.

  Lemma bind_nopois {A B} (a : A) (k : A -> EOUP B) :
    (x <- (raise_ret (NoPois a) : EOUP A) ;; k x) = k a.
  Proof. reflexivity. Qed.

  Lemma bind_pois {A B} (k : A -> EOUP B) :
    (x <- (raise_ret Pois : EOUP A) ;; k x) = raise_ret Pois.
  Proof. reflexivity. Qed.

  Lemma read_address_or_top dbs' dbs :
    Forall2 byte_refine dbs' dbs ->
    memory_bytes_to_pointer dbs = memory_bytes_to_address_ptr dbs ->
    memory_bytes_to_pointer dbs' = memory_bytes_to_address_ptr dbs' ->
    eou_rel base_refine (absorb_pois (memory_bytes_to_pointer dbs') ptr_k)
                        (absorb_pois (memory_bytes_to_pointer dbs) ptr_k).
  Proof.
    intros F E E'. destruct (map_monad_byte_to_Z_ret dbs) as [[zs |] EZ].
    - rewrite E, E'. apply read_address_mono; [exact F |]. rewrite EZ. discriminate.
    - apply read_ptr_top. rewrite E. now apply address_pois.
  Qed.

  Lemma read_ptr_mono dbs' dbs :
    Forall memory_byte_wf dbs -> Forall2 byte_refine dbs' dbs ->
    eou_rel base_refine (memory_bytes_to_dvalue_base dbs' DTYPE_Pointer)
                        (memory_bytes_to_dvalue_base dbs DTYPE_Pointer).
  Proof.
    intros W F.
    change (eou_rel base_refine (absorb_pois (memory_bytes_to_pointer dbs') ptr_k)
                                (absorb_pois (memory_bytes_to_pointer dbs) ptr_k)).
    pose proof (memory_bytes_to_pointer_first dbs) as S.
    pose proof (memory_bytes_to_pointer_first dbs') as S'.
    destruct (first_ptr dbs) as [p |] eqn:FP.
    - destruct (first_ptr_some F FP) as (p' & FP' & Hp). rewrite FP' in S'.
      destruct (valid_pointer_bytes_ret p (List.map (rebase_byte p) dbs) 0) as [[v |] Ev];
        rewrite Ev in S.
      + pose proof (valid_pointer_bytes_mono p' p (RP_addr Hp) F _ Ev) as Ev'. rewrite Ev' in S'.
        rewrite bind_nopois in S, S'. destruct v.
        * rewrite S, S'. now apply ptr_read_rel, RP_bytes.
        * now apply read_address_or_top.
      + rewrite bind_pois in S. now apply read_ptr_top.
    - destruct (first_ptr_none W F FP) as [FP' | EZ].
      + rewrite FP' in S'. now apply read_address_or_top.
      + apply read_ptr_top. rewrite S. now apply address_pois.
  Qed.

  (** ** Reading a byte value

      The bits of the value read are the bits of the bytes.  For an
      integer that takes arithmetic: the integer read from the bytes has
      the integer bits of the bytes as its digits. *)

  Lemma mod_split (a K M R : Z) :
    (0 <= a < K)%Z -> (0 < M)%Z -> ((a + K * R) mod (K * M) = a + K * (R mod M))%Z.
  Proof.
    intros Ha HM. symmetry. apply (Z.mod_unique_pos _ _ (R / M)).
    - pose proof (Z.mod_pos_bound R M HM). nia.
    - pose proof (Z.div_mod R M ltac:(lia)). nia.
  Qed.

  Lemma concat_bits_Z_app (a b : list Z) :
    concat_bits_Z (a ++ b) = (concat_bits_Z a + 2 ^ Z.of_nat (length a) * concat_bits_Z b)%Z.
  Proof.
    induction a as [| x a IH]; cbn [app concat_bits_Z List.length].
    - change (Z.of_nat 0) with 0%Z. rewrite Z.pow_0_r. lia.
    - rewrite IH, !Z.shiftl_mul_pow2, Nat2Z.inj_succ, Z.pow_succ_r by lia.
      change (2 ^ 1)%Z with 2%Z. ring.
  Qed.

  Lemma bit_Z_ints : forall (bis : list (@bit_int 1)) (l : list memory_bit) zs,
      map_monad memory_bit_to_bit (List.map (@Bit_bit Pa) bis ++ l) = raise_ret (NoPois zs) ->
      exists zl, zs = List.map unsigned bis ++ zl.
  Proof.
    induction bis as [| c bis IH]; intros l zs H; [now exists zs |].
    cbn [List.map app] in H. rewrite map_monad_cons_EOUP in H.
    destruct (map_monad_bit_ret (List.map (@Bit_bit Pa) bis ++ l)) as [[zs0 |] E]; rewrite E in H;
      cbn in H; [| discriminate H].
    destruct (IH _ _ E) as [zl ->]. inversion H. now exists zl.
  Qed.

  Lemma bits_Z_prefix (bis : list (@bit_int 1)) (l : list memory_bit) z :
    memory_bits_to_Z (List.map (@Bit_bit Pa) bis ++ l) = raise_ret (NoPois z) ->
    (z mod 2 ^ Z.of_nat (length bis) = concat_bits_Z (List.map unsigned bis))%Z.
  Proof.
    intros H. unfold memory_bits_to_Z in H.
    destruct (map_monad_bit_ret (List.map (@Bit_bit Pa) bis ++ l)) as [[zs |] E]; cbn in H;
      rewrite E in H; cbn in H; [| discriminate H].
    destruct (bit_Z_ints _ _ E) as [zl ->]. inversion H; subst z.
    rewrite concat_bits_Z_app, length_map.
    rewrite Z.mul_comm, Z.mod_add by (apply Z.pow_nonzero; lia).
    apply Z.mod_small, concat_bits_Z_range.
  Qed.

  Lemma byte_Z_ints (b : memory_byte) (bis : list (@bit_int 1)) z :
    memory_byte_to_memory_bits b = List.map (@Bit_bit Pa) bis ->
    memory_byte_to_Z b = raise_ret (NoPois z) -> z = concat_bits_Z (List.map unsigned bis).
  Proof.
    intros E H. rewrite memory_byte_to_Z_bits, E, memory_bits_to_Z_ints in H. now inversion H.
  Qed.

  Lemma byte_Z_prefix (b : memory_byte) n (bis : list (@bit_int 1)) z :
    take n (memory_byte_to_memory_bits b) = List.map (@Bit_bit Pa) bis ->
    memory_byte_to_Z b = raise_ret (NoPois z) ->
    (z mod 2 ^ Z.of_nat (length bis) = concat_bits_Z (List.map unsigned bis))%Z.
  Proof.
    intros E H.
    rewrite memory_byte_to_Z_bits, <- (take_drop_app n (l := memory_byte_to_memory_bits b)), E in H.
    now apply bits_Z_prefix in H.
  Qed.

  (* one byte of the integer, the rest of it being [R] *)
  Lemma int_bits_step (b : memory_byte) bs n (bis : list (@bit_int 1)) z R :
    memory_byte_wf b ->
    memory_byte_to_Z b = raise_ret (NoPois z) ->
    get_bits_fwd n (b :: bs) = List.map (@Bit_bit Pa) bis ->
    ((8 <= n)%N -> forall bis2, get_bits_fwd (n - 8) bs = List.map (@Bit_bit Pa) bis2 ->
             (R mod 2 ^ Z.of_nat (length bis2) = concat_bits_Z (List.map unsigned bis2))%Z) ->
    ((z + Z.shiftl R 8) mod 2 ^ Z.of_nat (length bis) = concat_bits_Z (List.map unsigned bis))%Z.
  Proof.
    intros W Hz G IH. cbn [get_bits_fwd] in G. rewrite Z.shiftl_mul_pow2 by lia.
    destruct (N.ltb_spec n 8) as [L | L].
    - (* the value ends in this byte *)
      assert (Hl : (length bis <= 8)%nat).
      { rewrite <- (length_map (@Bit_bit Pa)), <- G.
        pose proof (take_length_le (memory_byte_to_memory_bits b) n). lia. }
      rewrite <- (byte_Z_prefix _ _ _ G Hz).
      set (k := Z.of_nat (length bis)) in *.
      replace (z + R * 2 ^ 8)%Z with (z + (R * 2 ^ (8 - k)) * 2 ^ k)%Z.
      2:{ rewrite <- Z.mul_assoc, <- Z.pow_add_r by lia. do 3 f_equal. lia. }
      apply Z.mod_add. apply Z.pow_nonzero; lia.
    - (* a whole byte of it *)
      symmetry in G. apply map_eq_app in G as (b1 & b2 & -> & E1 & E2).
      pose proof (byte_Z_ints _ _ (Logic.eq_sym E1) Hz) as ->.
      assert (L1 : length b1 = 8%nat).
      { pose proof (memory_byte_bits_length _ W) as HL. rewrite <- E1, length_map in HL. exact HL. }
      rewrite map_app, concat_bits_Z_app, !length_map, length_app, L1.
      replace (Z.of_nat (8 + length b2)) with (8 + Z.of_nat (length b2))%Z by lia.
      rewrite Z.pow_add_r by lia. change (Z.of_nat 8) with 8%Z.
      rewrite <- (IH L _ (Logic.eq_sym E2)), (Z.mul_comm R).
      apply mod_split; [| apply Z.pow_pos_nonneg; lia].
      pose proof (concat_bits_Z_range b1) as Rg. rewrite L1 in Rg. exact Rg.
  Qed.

  Lemma nil_bits_ints n (bis : list (@bit_int 1)) :
    get_bits_fwd n [] = List.map (@Bit_bit Pa) bis -> bis = [].
  Proof.
    cbn [get_bits_fwd]. destruct (N.to_nat n), bis; cbn; intros H;
      (reflexivity || discriminate H).
  Qed.

  Lemma bytes_Z_bits : forall dbs n zs (bis : list (@bit_int 1)),
      Forall memory_byte_wf dbs ->
      map_monad memory_byte_to_Z dbs = raise_ret (NoPois zs) ->
      get_bits_fwd n dbs = List.map (@Bit_bit Pa) bis ->
      (concat_bytes_Z zs mod 2 ^ Z.of_nat (length bis) = concat_bits_Z (List.map unsigned bis))%Z.
  Proof.
    induction dbs as [| b bs IH]; intros n zs bis W H G.
    - apply nil_bits_ints in G. subst bis. cbn. apply Z.mod_1_r.
    - inversion W as [| ? ? Wb Wbs]; subst. rewrite map_monad_cons_EOUP in H.
      destruct (memory_byte_to_Z_ret b) as [[z |] Eb]; rewrite Eb in H; cbn in H;
        [| discriminate H].
      destruct (map_monad_byte_to_Z_ret bs) as [[zs0 |] E]; rewrite E in H; cbn in H;
        [| discriminate H].
      inversion H; subst zs. cbn [concat_bytes_Z].
      eapply int_bits_step; eauto.
  Qed.

  Lemma mixed_Z_bits extra : (0 < extra < 8)%N ->
    forall dbs n x (bis : list (@bit_int 1)),
      Forall memory_byte_wf dbs -> (n mod 8 = extra)%N ->
      concat_bytes_Z_mixed extra dbs = raise_ret (NoPois x) ->
      get_bits_fwd n dbs = List.map (@Bit_bit Pa) bis ->
      (x mod 2 ^ Z.of_nat (length bis) = concat_bits_Z (List.map unsigned bis))%Z.
  Proof.
    intros He. induction dbs as [| b bs IH]; intros n x bis W Hn H G.
    - apply nil_bits_ints in G. subst bis. cbn. apply Z.mod_1_r.
    - apply Forall_cons_iff in W as [Wb Wbs]. destruct bs as [| d rest].
      + rewrite concat_bytes_Z_mixed_last in H by lia. cbn [get_bits_fwd] in G.
        destruct (N.ltb_spec n 8) as [L | L].
        * rewrite N.mod_small in Hn by lia. subst extra.
          rewrite G, memory_bits_to_Z_ints in H.
          inversion H. apply Z.mod_small, concat_bits_Z_range.
        * exfalso. symmetry in G. apply map_eq_app in G as (b1 & b2 & _ & _ & E2).
          destruct (N.to_nat (n - 8)) eqn:En.
          -- assert (n = 8)%N by lia. subst n. cbn in Hn. lia.
          -- destruct b2; discriminate E2.
      + rewrite concat_bytes_Z_mixed_cons2 in H.
        destruct (memory_byte_to_Z_ret b) as [[z |] Eb];
          destruct (concat_bytes_Z_mixed_ret extra (d :: rest)) as [[r |] Er];
          rewrite Eb, Er in H; try discriminate H.
        cbn in H. inversion H; subst x.
        eapply int_bits_step; eauto.
        intros L bis2 G2. apply (IH (n - 8)%N r bis2 Wbs); [| exact Er | exact G2].
        rewrite <- Hn, <- (N.Div0.mod_add (n - 8) 1 8). f_equal. lia.
  Qed.

  Lemma int_Z_bits sz dbs x (bis : list (@bit_int 1)) :
    Forall memory_byte_wf dbs ->
    memory_bytes_to_int sz dbs = raise_ret (NoPois x) ->
    get_bits_fwd (Npos sz) dbs = List.map (@Bit_bit Pa) bis ->
    (x mod 2 ^ Z.of_nat (length bis) = concat_bits_Z (List.map unsigned bis))%Z.
  Proof.
    intros W H G. unfold memory_bytes_to_int in H. cbv zeta in H.
    destruct (N.eqb_spec (Npos sz mod 8) 0) as [E | NE]; cbn [negb] in H.
    - destruct (map_monad_byte_to_Z_ret dbs) as [[zs |] Ez]; cbn in H; rewrite Ez in H;
        cbn in H; [| discriminate H].
      inversion H; subst x. eapply bytes_Z_bits; eauto.
    - assert (He : (0 < Npos sz mod 8 < 8)%N) by (split; [now apply N.neq_0_lt_0 | now apply N.mod_lt]).
      eapply (mixed_Z_bits He); eauto.
  Qed.

  Lemma bit_ints_eq : forall (a b : list (@bit_int 1)),
      length a = length b ->
      concat_bits_Z (List.map unsigned a) = concat_bits_Z (List.map unsigned b) -> a = b.
  Proof.
    induction a as [| x a IH]; destruct b as [| y b]; cbn [List.length]; intros L H;
      try discriminate L; [reflexivity |].
    cbn [List.map concat_bits_Z] in H. rewrite !Z.shiftl_mul_pow2 in H by lia.
    change (2 ^ 1)%Z with 2%Z in H.
    pose proof (unsigned_range x) as Rx. pose proof (unsigned_range y) as Ry.
    change (@modulus 1) with 2%Z in Rx, Ry.
    assert (Hxy : unsigned x = unsigned y
                  /\ concat_bits_Z (List.map unsigned a) = concat_bits_Z (List.map unsigned b)).
    { cbn [unsigned VInt_Bounded] in *. lia. }
    destruct Hxy as [Hx Hr]. f_equal; [| apply IH; [lia | exact Hr]].
    rewrite <- (repr_unsigned_bit x), <- (repr_unsigned_bit y). f_equal. exact Hx.
  Qed.

  Lemma BYTE_I_bits_of sz x (bis : list (@bit_int 1)) :
    length bis = Pos.to_nat sz ->
    (x mod 2 ^ Z.of_nat (length bis) = concat_bits_Z (List.map unsigned bis))%Z ->
    dvalue_bv_to_memory_bits (@BYTE_I Pa sz (repr x)) = List.map (@Bit_bit Pa) bis.
  Proof.
    intros L H. cbn [dvalue_bv_to_memory_bits]. rewrite int_elt_bits_eq. f_equal.
    apply bit_ints_eq; [rewrite int_elt_bits_length; now symmetry |].
    rewrite int_elt_bits_value, <- H, L, positive_nat_Z.
    cbn [unsigned repr VInt_Bounded]. rewrite Integers.unsigned_repr_eq. f_equal.
    rewrite modulus_def. apply two_power_pos_eq.
  Qed.

  Lemma bits_value_bits sz dbs :
    Forall memory_byte_wf dbs ->
    dvalue_bv_to_memory_bits (memory_bytes_to_bits_value sz dbs) = get_bits_fwd (Npos sz) dbs.
  Proof.
    intros W. unfold memory_bytes_to_bits_value. cbv zeta. rewrite reader_bits_fwd.
    destruct (existsb is_ptr_bit _ || existsb is_poison_bit _)%bool eqn:M; [reflexivity |].
    apply orb_false_iff in M as [M1 M2]. destruct (no_ptr_psn_bits _ M1 M2) as [bis E].
    assert (L : length bis = Pos.to_nat sz).
    { pose proof (get_bits_fwd_length (Npos sz) W) as HL. rewrite E, length_map in HL. lia. }
    rewrite E.
    destruct (memory_bytes_to_int sz dbs) as [| | | [x |]] eqn:Ei;
      try (apply BYTE_I_bits_of; [exact L |]; rewrite int_bits_to_Z_map;
           apply Z.mod_small, concat_bits_Z_range).
    apply BYTE_I_bits_of; [exact L |]. eapply int_Z_bits; eauto.
  Qed.

  Lemma Nseq_app : forall a b s, Nseq s (a + b) = Nseq s a ++ Nseq (s + N.of_nat a) b.
  Proof.
    induction a as [| a IH]; intros b s; cbn [Nseq plus app].
    - change (N.of_nat 0) with 0%N. now rewrite N.add_0_r.
    - rewrite IH. do 3 f_equal. lia.
  Qed.

  Lemma take_map_Nseq {A} (g : N -> A) m n s :
    (N.to_nat n <= m)%nat -> take n (List.map g (Nseq s m)) = List.map g (Nseq s (N.to_nat n)).
  Proof.
    intros H. replace m with (N.to_nat n + (m - N.to_nat n))%nat by lia.
    rewrite Nseq_app, map_app. apply take_app_exact. rewrite length_map, Nseq_length. lia.
  Qed.

  Lemma same_bits_concat : forall dbs dbs2 : list memory_byte,
      Forall2 same_bits dbs dbs2 ->
      List.concat (List.map memory_byte_to_memory_bits dbs)
      = List.concat (List.map memory_byte_to_memory_bits dbs2).
  Proof.
    induction 1 as [| x y l l2 H _ IH]; cbn [List.map List.concat]; [reflexivity |].
    unfold same_bits in H. now rewrite H, IH.
  Qed.

  Lemma pointer_run_bits p : forall n k,
      List.concat (List.map memory_byte_to_memory_bits
                     (List.map (@BYTE_Pointer Pa 8 p) (Nseq k n)))
      = List.map (fun t => Bit_ptr p t) (Nseq (8 * k) (8 * n)).
  Proof.
    induction n as [| n IH]; intros k; [reflexivity |].
    cbn [Nseq List.map List.concat]. rewrite IH, BYTE_Pointer_bits.
    replace (8 * S n)%nat with (8 + 8 * n)%nat by lia. rewrite Nseq_app, map_app.
    do 3 f_equal. lia.
  Qed.

  Lemma chunk_bits sz dbs p k :
    Forall memory_byte_wf dbs ->
    memory_bytes_to_pointer_slice dbs = Some (p, k) ->
    pointer_chunk_aligned sz k = true -> covers_bits sz dbs = true ->
    dvalue_bv_to_memory_bits (@BYTE_Pointer Pa sz p (k * 8 / Npos sz))
    = get_bits_fwd (Npos sz) dbs.
  Proof.
    intros W Es Ea Ec. unfold covers_bits in Ec. apply N.leb_le in Ec.
    unfold pointer_chunk_aligned in Ea. apply andb_true_iff in Ea as [_ Ea].
    apply N.eqb_eq in Ea.
    cbn [dvalue_bv_to_memory_bits]. rewrite memory_bits_from_map.
    replace (Npos sz * (k * 8 / Npos sz))%N with (8 * k)%N.
    2:{ pose proof (N.div_mod (k * 8) (Npos sz) ltac:(lia)) as D. rewrite Ea in D. lia. }
    assert (SL : pointer_slice_from p k dbs = true) by (apply pointer_slice_some; exact Es).
    assert (SB : Forall2 same_bits dbs
                   (List.map (@BYTE_Pointer Pa 8 p) (Nseq k (List.length dbs))))
      by (apply pointer_slice_from_same_bits; assumption).
    rewrite <- (app_nil_r dbs), get_bits_fwd_app by assumption.
    rewrite (same_bits_concat SB), pointer_run_bits, take_map_Nseq by lia. reflexivity.
  Qed.

  Lemma byte_value_ret sz (dbs : list memory_byte) :
    exists bv, memory_bytes_to_byte_value sz dbs = raise_ret bv.
  Proof.
    unfold memory_bytes_to_byte_value.
    destruct (memory_bytes_to_pointer_slice dbs) as [[p k] |];
      [destruct (pointer_chunk_aligned sz k && covers_bits sz dbs)%bool |];
      eexists; reflexivity.
  Qed.

  Lemma byte_value_bits sz dbs bv :
    Forall memory_byte_wf dbs ->
    memory_bytes_to_byte_value sz dbs = raise_ret bv ->
    dvalue_bv_to_memory_bits bv = get_bits_fwd (Npos sz) dbs.
  Proof.
    intros W H. unfold memory_bytes_to_byte_value in H.
    destruct (memory_bytes_to_pointer_slice dbs) as [[p k] |] eqn:Es.
    - destruct (pointer_chunk_aligned sz k && covers_bits sz dbs)%bool eqn:Ea;
        cbn in H; inversion H; subst bv.
      + apply andb_true_iff in Ea as [Ea Ec]. now apply chunk_bits.
      + now apply bits_value_bits.
    - cbn in H; inversion H; subst bv. now apply bits_value_bits.
  Qed.

  Lemma get_bits_fwd_mono : forall dbs' dbs,
      Forall2 byte_refine dbs' dbs ->
      forall n, Forall2 bit_refine (get_bits_fwd n dbs') (get_bits_fwd n dbs).
  Proof.
    induction 1 as [| b' b dbs' dbs Hb _ IH]; intros n; cbn [get_bits_fwd].
    - induction (N.to_nat n); cbn; constructor; [constructor | assumption].
    - destruct (N.ltb n 8); [apply Forall2_take | apply Forall2_app; [| apply IH]];
        now apply byte_refine_bits.
  Qed.

  (** Poison is not introduced: where the target's bits are all poison,
      so are the source's. *)

  Lemma psn_bits_mono : forall l' l : list memory_bit,
      Forall2 bit_refine l' l -> forallb is_poison_bit l' = true -> forallb is_poison_bit l = true.
  Proof.
    induction 1 as [| b' b l' l Hb _ IH]; [reflexivity |]. cbn [forallb]. intros H.
    apply andb_true_iff in H as [H1 H2]. rewrite IH by assumption.
    destruct Hb; cbn in *; try discriminate; reflexivity.
  Qed.

  Lemma poison_byte_mono (b' b : memory_byte) :
    memory_byte_wf b -> byte_refine b' b ->
    is_all_poison_byte b' = true -> is_all_poison_byte b = true.
  Proof.
    intros W F H. apply byte_refine_bits in F.
    destruct b' as [| | bits']; try discriminate H.
    cbn [is_all_poison_byte memory_byte_to_memory_bits] in H, F. unfold all_poison_bits in H.
    pose proof (psn_bits_mono F H) as P.
    destruct b as [q i | y | bits]; [| | exact P].
    - rewrite BYTE_Pointer_bits in P.
      change (Nseq (8 * i) 8) with ((8 * i)%N :: Nseq (N.succ (8 * i)) 7) in P. discriminate P.
    - rewrite BYTE_I_bits in P. change (Nseq 0 8) with (0%N :: Nseq 1 7) in P. discriminate P.
  Qed.

  Lemma all_poison_bytes_mono : forall dbs' dbs,
      Forall2 byte_refine dbs' dbs -> Forall memory_byte_wf dbs ->
      all_poison_bytes dbs' = true -> all_poison_bytes dbs = true.
  Proof.
    intros dbs' dbs F. rewrite !all_poison_bytes_forallb.
    induction F as [| b' b dbs' dbs Hb _ IH]; intros W H; [reflexivity |].
    apply Forall_cons_iff in W as [Wb Wbs]. cbn [forallb] in *.
    apply andb_true_iff in H as [Hp Hps].
    rewrite (poison_byte_mono Wb Hb Hp). now apply IH.
  Qed.

  Lemma bv_all_poison_bits sz (bv : @dvalue_bv Pa sz) :
    forallb is_poison_bit (dvalue_bv_to_memory_bits bv) = dvalue_bv_all_poison bv.
  Proof.
    destruct bv as [p k | x | bits]; cbn [dvalue_bv_to_memory_bits dvalue_bv_all_poison];
      [| | reflexivity]; rewrite memory_bits_from_map; cbn [N.to_nat];
      destruct (Pos2Nat.is_succ sz) as [m ->]; reflexivity.
  Qed.

  Lemma read_B_mono sz dbs' dbs :
    Forall memory_byte_wf dbs -> Forall2 byte_refine dbs' dbs ->
    eou_rel base_refine (memory_bytes_to_dvalue_base dbs' (DTYPE_B sz))
                        (memory_bytes_to_dvalue_base dbs (DTYPE_B sz)).
  Proof.
    intros W F. pose proof (bytes_refine_wf F W) as W'.
    pose proof (read_base_top dbs' dbs (DTYPE_B sz) Logic.eq_refl) as TOP.
    cbn [memory_bytes_to_dvalue_base] in *.
    destruct (all_poison_bytes dbs) eqn:AP; [apply TOP; reflexivity |].
    assert (AP' : all_poison_bytes dbs' = false).
    { destruct (all_poison_bytes dbs') eqn:X; [| reflexivity].
      rewrite (all_poison_bytes_mono F W X) in AP. discriminate AP. }
    rewrite AP' in *.
    destruct (byte_value_ret sz dbs) as [bv E], (byte_value_ret sz dbs') as [bv' E'].
    pose proof E as B. apply byte_value_bits in B; [| exact W].
    pose proof E' as B'. apply byte_value_bits in B'; [| exact W'].
    assert (BR : bv_refine RP bv' bv)
      by (unfold bv_refine; rewrite B, B'; now apply get_bits_fwd_mono).
    rewrite E, E' in *. cbn -[dvalue_bv_all_poison] in *.
    destruct (dvalue_bv_all_poison bv) eqn:P; [apply TOP; reflexivity |].
    assert (P' : dvalue_bv_all_poison bv' = false).
    { destruct (dvalue_bv_all_poison bv') eqn:X; [| reflexivity].
      rewrite <- bv_all_poison_bits in X, P. rewrite (psn_bits_mono BR X) in P. discriminate P. }
    rewrite P'. constructor. now constructor.
  Qed.

  (** ** Reading a value of a base type *)

  Lemma read_base_mono t dbs' dbs :
    Forall memory_byte_wf dbs -> Forall2 byte_refine dbs' dbs ->
    eou_rel base_refine (memory_bytes_to_dvalue_base dbs' t) (memory_bytes_to_dvalue_base dbs t).
  Proof.
    intros W F.
    destruct t as [| | | | f | | | | | |];
      try (now apply read_int_mono); try (now apply read_ptr_mono);
      try (now apply read_B_mono); try (apply ER_err);
      try (destruct f; try (apply ER_err));
      (eapply read_bytes_Z_mono; [reflexivity | exact F | intros ds; reflexivity |];
       intros zs a H).
    - cbn in H.
      match type of H with (match ?c with _ => _ end = _) => destruct c end;
        inversion H; constructor.
    - inversion H; constructor.
    - inversion H; constructor.
  Qed.

  (** ** Reading an aggregate

      The reader answers poison for a field that lies below the first
      byte that is not poison, without reading it.  The target has no
      more poison than the source, so it may read a field that the
      source skips; what it reads refines poison at the field's type. *)

  Lemma eou_rel_top_ret {A1 A2} (R : A1 -> A2 -> Prop) (c : EOU A1) (top : A2) :
    (forall a, c = raise_ret a -> R a top) -> ok c -> eou_rel R c (raise_ret top).
  Proof. intros H [U E]. destruct c; cbn in *; try tauto; constructor; auto. Qed.

  Lemma bind_ret_inv {A B} (c : EOU A) (k : A -> EOU B) b :
    bind c k = raise_ret b -> exists a, c = raise_ret a /\ k a = raise_ret b.
  Proof. destruct c; cbn; intros H; try discriminate H; eauto. Qed.

  Definition reads_poison (dt : dtyp) : Prop :=
    forall dbs v, memory_bytes_to_dvalue dbs dt = raise_ret v -> dvalue_refine v (poison_of_dtyp dt).

  Lemma read_struct_loop_poison np pad : forall dts off dbs fs,
      (forall t, In t dts -> reads_poison t) ->
      read_struct_loop memory_bytes_to_dvalue np pad off dts dbs = raise_ret fs ->
      Forall2 dvalue_refine fs (List.map poison_of_dtyp dts).
  Proof.
    induction dts as [| t dts IH]; intros off dbs fs HP H.
    - cbn in H. inversion H. constructor.
    - rewrite read_struct_loop_cons in H. cbv zeta in H.
      apply bind_ret_inv in H as (f & EA & H). apply bind_ret_inv in H as (rest & ER & H).
      inversion H; subst. cbn [List.map]. constructor.
      + destruct (N.leb _ _) in EA; [inversion EA; apply poison_of_dtyp_refine |].
        eapply HP; [now left | exact EA].
      + eapply IH; [| exact ER]. intros; apply HP; now right.
  Qed.

  Lemma read_array_loop_poison np stride t : forall n off dbs es,
      reads_poison t ->
      read_array_loop memory_bytes_to_dvalue np stride t n off dbs = raise_ret es ->
      Forall2 dvalue_refine es (repeat (poison_of_dtyp t) n).
  Proof.
    induction n as [| n IH]; intros off dbs es HP H.
    - cbn in H. inversion H. constructor.
    - rewrite read_array_loop_cons in H.
      apply bind_ret_inv in H as (f & EA & H). apply bind_ret_inv in H as (rest & ER & H).
      inversion H; subst. cbn [repeat]. constructor.
      + destruct (N.leb _ _) in EA; [inversion EA; apply poison_of_dtyp_refine |].
        eapply HP; exact EA.
      + eapply IH; [exact HP | exact ER].
  Qed.

  Lemma read_refines_poison dt : reads_poison dt.
  Proof.
    induction dt as [t | p fields IH | vf sz t IH]; intros dbs v H; unfold poison_of_dtyp.
    - constructor.
    - destruct (dtyp_is_empty (DTYPE_Struct p fields)) eqn:E; [| constructor].
      rewrite read_struct_unfold in H. destruct (poison_split dbs) as [np [| r rs]].
      + inversion H. unfold poison_of_dtyp. rewrite E. apply empty_dvalue_refine.
      + destruct (read_struct_loop _ _ _ _ _ _) as [| | | fs] eqn:L; cbn in H;
          try discriminate H. inversion H; subst v.
        unfold canonicalize_agg, agg_is_poison. rewrite E. cbn [negb andb empty_dvalue_of_dtyp].
        apply dvalue_refine_Struct.
        apply read_struct_loop_poison in L; [| exact IH].
        cbn [dtyp_is_empty] in E. rewrite forallb_forall in E.
        erewrite map_ext_in; [exact L |].
        intros t Ht. unfold poison_of_dtyp. now rewrite (E _ Ht).
    - destruct (dtyp_is_empty (DTYPE_Array vf sz t)) eqn:E; [| constructor].
      rewrite read_array_unfold in H. destruct (poison_split dbs) as [np [| r rs]].
      + inversion H. unfold poison_of_dtyp. rewrite E. apply empty_dvalue_refine.
      + destruct (packed_vector_type _) as [[tb m] |] eqn:PV.
        * destruct (packed_vector_type_Some _ PV) as (sz0 & EQ & _ & _).
          inversion EQ; subst. cbn in E. rewrite Bool.orb_false_r in E.
          apply N.eqb_eq in E. subst sz0. inversion H; subst v.
          unfold packed_vector_elts. cbn. constructor. constructor.
        * destruct (read_array_loop _ _ _ _ _ _ _) as [| | | es] eqn:L; cbn in H;
            try discriminate H. inversion H; subst v.
          unfold canonicalize_agg, agg_is_poison. rewrite E.
          cbn [negb andb empty_dvalue_of_dtyp]. apply dvalue_refine_Array.
          apply read_array_loop_poison in L; [| exact IH].
          cbn [dtyp_is_empty] in E. destruct (N.eqb_spec sz 0) as [-> | NE].
          -- exact L.
          -- cbn [orb] in E. unfold poison_of_dtyp in L. now rewrite E in L.
  Qed.

  (* a field that the target reads and the source skips *)
  Lemma read_field_top t dbs' :
    dtyp_readable t = true ->
    eou_rel dvalue_refine (memory_bytes_to_dvalue dbs' t) (raise_ret (poison_of_dtyp t)).
  Proof.
    intros R. apply eou_rel_top_ret; [| now apply memory_bytes_to_dvalue_ok].
    intros a E. eapply read_refines_poison; exact E.
  Qed.

  Definition reads_mono (dt : dtyp) : Prop :=
    forall dbs' dbs, Forall memory_byte_wf dbs -> Forall2 byte_refine dbs' dbs ->
      eou_rel dvalue_refine (memory_bytes_to_dvalue dbs' dt) (memory_bytes_to_dvalue dbs dt).

  Lemma read_struct_loop_mono np' np pad : (np' <= np)%N ->
    forall dts off dbs' dbs,
      Forall memory_byte_wf dbs -> Forall2 byte_refine dbs' dbs ->
      (forall t, In t dts -> reads_mono t /\ dtyp_readable t = true) ->
      eou_rel (Forall2 dvalue_refine)
        (read_struct_loop memory_bytes_to_dvalue np' pad off dts dbs')
        (read_struct_loop memory_bytes_to_dvalue np pad off dts dbs).
  Proof.
    intros LE. induction dts as [| t dts IH]; intros off dbs' dbs W F HT.
    - cbn. constructor. constructor.
    - rewrite !read_struct_loop_cons. cbv zeta.
      destruct (HT t ltac:(now left)) as [Mt Rt].
      apply eou_rel_bind with (RA := dvalue_refine).
      + destruct (N.leb _ np') eqn:L1, (N.leb _ np) eqn:L2.
        * constructor. apply poison_of_dtyp_refine.
        * apply N.leb_le in L1. apply N.leb_gt in L2. lia.
        * now apply read_field_top.
        * apply Mt; [apply Forall_take_N, Forall_drop_N; exact W |].
          apply Forall2_take, Forall2_drop; exact F.
      + intros f' f Hf. apply eou_rel_bind with (RA := Forall2 dvalue_refine).
        * apply IH; [do 2 apply Forall_drop_N; exact W | do 2 apply Forall2_drop; exact F |].
          intros; apply HT; now right.
        * intros r' r Hr. constructor. now constructor.
  Qed.

  Lemma read_array_loop_mono np' np stride t : (np' <= np)%N ->
    reads_mono t -> dtyp_readable t = true ->
    forall n off dbs' dbs,
      Forall memory_byte_wf dbs -> Forall2 byte_refine dbs' dbs ->
      eou_rel (Forall2 dvalue_refine)
        (read_array_loop memory_bytes_to_dvalue np' stride t n off dbs')
        (read_array_loop memory_bytes_to_dvalue np stride t n off dbs).
  Proof.
    intros LE Mt Rt. induction n as [| n IH]; intros off dbs' dbs W F.
    - cbn. constructor. constructor.
    - rewrite !read_array_loop_cons.
      apply eou_rel_bind with (RA := dvalue_refine).
      + destruct (N.leb _ np') eqn:L1, (N.leb _ np) eqn:L2.
        * constructor. apply poison_of_dtyp_refine.
        * apply N.leb_le in L1. apply N.leb_gt in L2. lia.
        * now apply read_field_top.
        * apply Mt; [apply Forall_take_N; exact W | apply Forall2_take; exact F].
      + intros f' f Hf. apply eou_rel_bind with (RA := Forall2 dvalue_refine).
        * apply IH; [apply Forall_drop_N; exact W | apply Forall2_drop; exact F].
        * intros r' r Hr. constructor. now constructor.
  Qed.

  (* the target has no more leading poison than the source *)
  Lemma poison_split_mono : forall dbs' dbs,
      Forall2 byte_refine dbs' dbs -> Forall memory_byte_wf dbs ->
      (fst (poison_split dbs') <= fst (poison_split dbs))%N
      /\ (snd (poison_split dbs) <> [] -> snd (poison_split dbs') <> []).
  Proof.
    induction 1 as [| b' b dbs' dbs Hb _ IH]; intros W; [split; [reflexivity | auto] |].
    apply Forall_cons_iff in W as [Wb Wbs]. specialize (IH Wbs). cbn [poison_split].
    destruct (is_all_poison_byte b') eqn:P'.
    - rewrite (poison_byte_mono Wb Hb P').
      destruct (poison_split dbs') as [k' tl'], (poison_split dbs) as [k tl]. cbn [fst snd] in *.
      split; [lia | tauto].
    - cbn [fst snd]. split; [lia | discriminate].
  Qed.

  (** *** Packed vectors *)

  Lemma int_bits_refl (bis : list (@bit_int 1)) :
    Forall2 bit_refine (List.map (@Bit_bit Pa) bis) (List.map (@Bit_bit Pa) bis).
  Proof. induction bis; cbn; constructor; [constructor | assumption]. Qed.

  Lemma int_bits_refine_eq : forall (bis : list (@bit_int 1)) bits',
      Forall2 bit_refine bits' (List.map (@Bit_bit Pa) bis) -> bits' = List.map (@Bit_bit Pa) bis.
  Proof.
    induction bis as [| c bis IH]; intros bits' F; inversion F as [| b' ? l' ? Hb Hl]; subst;
      [reflexivity |].
    cbn [List.map]. f_equal; [inversion Hb; reflexivity | now apply IH].
  Qed.

  Lemma packed_bits_to_dvalue_mono tb m bits' bits :
    Forall2 bit_refine bits' bits -> length bits = Pos.to_nat m ->
    dvalue_refine (packed_bits_to_dvalue tb m bits') (packed_bits_to_dvalue tb m bits).
  Proof.
    intros F L.
    assert (NB : dvalue_refine
                   (match memory_bits_to_Z bits' with
                    | raise_ret (NoPois z) => DVALUE_Base (DVALUE_I m (repr z))
                    | _ => DVALUE_Base DVALUE_Poison
                    end)
                   (match memory_bits_to_Z bits with
                    | raise_ret (NoPois z) => DVALUE_Base (DVALUE_I m (repr z))
                    | _ => DVALUE_Base DVALUE_Poison
                    end)).
    { destruct (memory_bits_to_Z bits) as [| | | [z |]] eqn:E; try constructor.
      rewrite (memory_bits_to_Z_mono F E). repeat constructor. }
    destruct tb; try exact NB. clear NB.
    cbn [packed_bits_to_dvalue].
    destruct (forallb is_poison_bit bits) eqn:P; [constructor |].
    assert (P' : forallb is_poison_bit bits' = false).
    { destruct (forallb is_poison_bit bits') eqn:X; [| reflexivity].
      rewrite (psn_bits_mono F X) in P. discriminate P. }
    rewrite P'.
    destruct (forallb is_int_bit bits) eqn:I.
    - destruct (all_int_bits_map _ I) as [bis ->].
      rewrite (int_bits_refine_eq _ F), I. constructor. constructor.
      unfold bv_refine. cbn [dvalue_bv_to_memory_bits]. rewrite int_elt_bits_eq.
      apply int_bits_refl.
    - destruct (forallb is_int_bit bits') eqn:I'.
      + destruct (all_int_bits_map _ I') as [bis E]. constructor. constructor.
        unfold bv_refine.
        rewrite (BYTE_I_bits_of m (int_bits_to_Z bits') bis).
        * cbn [dvalue_bv_to_memory_bits]. rewrite <- E. exact F.
        * pose proof (Forall2_length F) as LF. rewrite E, length_map in LF. lia.
        * rewrite E, int_bits_to_Z_map. apply Z.mod_small, concat_bits_Z_range.
      + constructor. constructor. exact F.
  Qed.

  Lemma packed_bits_to_elts_mono tb m : forall n bits' bits,
      Forall2 bit_refine bits' bits -> length bits = (n * Pos.to_nat m)%nat ->
      Forall2 dvalue_refine (packed_bits_to_elts tb m n bits') (packed_bits_to_elts tb m n bits).
  Proof.
    induction n as [| n IH]; intros bits' bits F L; cbn [packed_bits_to_elts]; constructor.
    - cbn [Nat.mul] in L.
      assert (LT : N.of_nat (length (take (Npos m) bits)) = Npos m) by (apply take_length_exact; lia).
      apply packed_bits_to_dvalue_mono; [now apply Forall2_take | lia].
    - cbn [Nat.mul] in L.
      assert (LT : N.of_nat (length (take (Npos m) bits)) = Npos m) by (apply take_length_exact; lia).
      pose proof (f_equal (@length _) (take_drop_app (Npos m) (l := bits))) as LA.
      rewrite length_app in LA.
      apply IH; [now apply Forall2_drop | lia].
  Qed.

  Lemma packed_vector_elts_mono tb m sz dbs' dbs :
    Forall memory_byte_wf dbs -> Forall2 byte_refine dbs' dbs ->
    Forall2 dvalue_refine (packed_vector_elts tb m sz dbs') (packed_vector_elts tb m sz dbs).
  Proof.
    intros W F. unfold packed_vector_elts. rewrite !reader_bits_fwd.
    apply packed_bits_to_elts_mono; [now apply get_bits_fwd_mono |].
    pose proof (get_bits_fwd_length (sz * Npos m) W) as HL.
    apply Nnat.Nat2N.inj. rewrite HL, Nnat.Nat2N.inj_mul, Nnat.N2Nat.id, positive_nat_N.
    reflexivity.
  Qed.

  (** *** Values of every type *)

  (* the source reads poison: whatever the target reads refines it *)
  Lemma read_agg_top dt dbs' dbs :
    dtyp_readable dt = true ->
    memory_bytes_to_dvalue dbs dt = raise_ret (poison_of_dtyp dt) ->
    eou_rel dvalue_refine (memory_bytes_to_dvalue dbs' dt) (memory_bytes_to_dvalue dbs dt).
  Proof. intros R E. rewrite E. now apply read_field_top. Qed.

  Lemma memory_bytes_to_dvalue_mono dt : dtyp_readable dt = true -> reads_mono dt.
  Proof.
    induction dt as [t | p fields IH | vf sz t IH]; intros R dbs' dbs W F.
    - cbn [memory_bytes_to_dvalue]. apply eou_rel_fmap with (RA := base_refine).
      + apply read_base_mono; [now apply Forall_take_N | now apply Forall2_take].
      + intros; now constructor.
    - pose proof (read_agg_top _ dbs' dbs R) as TOP.
      destruct (poison_split_mono F W) as [LE NE].
      rewrite !read_struct_unfold in *.
      destruct (poison_split dbs) as [np [| r rs]]; [apply TOP; reflexivity |].
      destruct (poison_split dbs') as [np' [| r' rs']];
        [exfalso; apply NE; [discriminate | reflexivity] |].
      cbn [fst] in LE. apply eou_rel_fmap with (RA := Forall2 dvalue_refine).
      + apply read_struct_loop_mono; [exact LE | exact W | exact F |].
        cbn [dtyp_readable] in R. rewrite forallb_forall in R.
        intros t Ht. split; [apply IH; [exact Ht | now apply R] | now apply R].
      + intros; now apply canonicalize_struct_mono.
    - pose proof (read_agg_top _ dbs' dbs R) as TOP.
      destruct (poison_split_mono F W) as [LE NE].
      rewrite !read_array_unfold in *.
      destruct (poison_split dbs) as [np [| r rs]]; [apply TOP; reflexivity |].
      destruct (poison_split dbs') as [np' [| r' rs']];
        [exfalso; apply NE; [discriminate | reflexivity] |].
      cbn [fst] in LE. destruct (packed_vector_type _) as [[tb m] |].
      + constructor. apply canonicalize_array_mono. now apply packed_vector_elts_mono.
      + apply eou_rel_bind with (RA := Forall2 dvalue_refine).
        * apply read_array_loop_mono; auto.
        * intros; constructor. now apply canonicalize_array_mono.
  Qed.

  (** ** The reader *)

  Theorem read_memory_bytes_mono dt dbs' dbs :
    Forall memory_byte_wf dbs -> Forall2 byte_refine dbs' dbs ->
    eou_rel dvalue_refine (read_memory_bytes dbs' dt) (read_memory_bytes dbs dt).
  Proof.
    intros W F. unfold read_memory_bytes.
    destruct (dtyp_readable dt) eqn:R; cbn [negb]; [| constructor].
    now apply memory_bytes_to_dvalue_mono.
  Qed.

  (** ** A [bitcast] through the bytes

      The value is written and the bytes are read at the other type.
      Both steps are monotone, and what is read is a value of the type
      on both sides. *)
  Theorem bitcast_mono t_from t_to v' v :
    dvalue_refine_at RP t_from v' v ->
    eou_rel (dvalue_refine_at RP t_to)
      (bytes <- dvalue_to_memory_bytes t_from v' None ;; read_memory_bytes bytes t_to)
      (bytes <- dvalue_to_memory_bytes t_from v None ;; read_memory_bytes bytes t_to).
  Proof.
    intros HV.
    pose proof (dvalue_to_memory_bytes_mono None HV) as M.
    destruct (dvalue_to_memory_bytes t_from v' None) as [| | | bs'] eqn:E',
             (dvalue_to_memory_bytes t_from v None) as [| | | bs] eqn:E;
      inversion M; subst; cbn; try constructor.
    pose proof (dvalue_to_memory_bytes_wf _ _ _ E') as W'.
    pose proof (dvalue_to_memory_bytes_wf _ _ _ E) as W.
    pose proof (read_memory_bytes_mono t_to W ltac:(eassumption)) as R.
    destruct (read_memory_bytes bs' t_to) as [| | | r'] eqn:R',
             (read_memory_bytes bs t_to) as [| | | r] eqn:Rr;
      inversion R; subst; constructor.
    split; [assumption | split].
    - exact (read_memory_bytes_has_dtyp _ W' R').
    - exact (read_memory_bytes_has_dtyp _ W Rr).
  Qed.
End ReadMono.
