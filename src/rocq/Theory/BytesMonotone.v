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
