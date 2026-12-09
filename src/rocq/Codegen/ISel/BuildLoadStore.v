(** * Correctness of [build]: [alloca], [load] and [store] against the DAG.

    Byte serialisation of [i64] values (VeLLVM's [dvalue_to_memory_bytes] and
    [memory_bytes_to_dvalue] against [encode_le]/[decode_le]), VeLLVM's choice of fresh
    addresses ([next_key_with_alignment]), and the three memory instructions as [isim2]. *)

From Stdlib Require Import ZArith List String Bool PArith Lia.
From Stdlib Require Import FSets.FMapPositive.
From ITree Require Import ITree Eq HeterogeneousRelations Events.StateFacts.
From ExtLib Require Import Structures.Maps Structures.Monads.
From Vellvm Require Import
  Utils Syntax Params EOU VellvmIntegers Operations
  Semantics.LLVMEvents Semantics.DynamicValues Semantics.Attributes Semantics.MemoryBytes
  Semantics.Denotation Semantics.InterpretationStack
  Interfaces.Memory Implementations.Memory Handlers.
From Vellvm Require Import Numeric.Integers Utils.rutt_cutoff.
From Vellvm Require Theory.I2F.Refinement.
From Vellvm.Codegen Require Import Lib.Res Sem.Events Sem.Word Sem.CMem Sem.FunSem IR.SDag
  IR.SDagSem Target.Desc Source.Supported Source.LMach ISel.Build ISel.BuildOperand ISel.BuildBlock
  ISel.BuildMem.
Import ListNotations ITreeNotations.
Import ITree.Eq.Eqit.
Local Open Scope itree_scope.
Local Open Scope Z_scope.

(** ** Fresh addresses: above every allocated key, and never 0. *)
Section NextKey.
  Context {Pa : Params}.

  Lemma next_key_gt {A} (m : IntMap A) al k v :
    IM.find k m = Some v -> k < next_key_with_alignment m al.
  Proof.
    intros Hf. unfold next_key_with_alignment, Vellvm.Semantics.Handlers.Memory.pad_to.
    destruct (IM_greatest_key m) as [gk|] eqn:G.
    - apply IM_greatest_key_lt in G.
      assert (Hin : IM.Raw.In k (IM.this m))
        by (apply IM.Raw.Proofs.find_2 in Hf; eapply IM.Raw.Proofs.MapsTo_In; eauto).
      specialize (G k Hin). change (k < 1 + gk) in G. lia.
    - apply IM_greatest_key_none'' in G. exfalso. apply (G k v). now apply IM.find_2.
  Qed.

  Lemma next_key_pos {A} (m : IntMap A) al : 1 <= next_key_with_alignment m al.
  Proof.
    unfold next_key_with_alignment, Vellvm.Semantics.Handlers.Memory.pad_to.
    destruct (IM_greatest_key m); lia.
  Qed.
End NextKey.

(** ** Target memory. *)
Lemma all_acc_true m a n : (forall i, (i < n)%nat -> accessible m (a + Z.of_nat i) = true) -> all_acc m a n = true.
Proof.
  intros H. unfold all_acc, range. apply forallb_forall. intros k Hk.
  apply in_map_iff in Hk as (i & <- & Hi). apply in_seq in Hi. apply H. lia.
Qed.

Lemma peek_eq m a n : peek m a n = decode_le (map (fun i => byte_at m (a + Z.of_nat i)) (seq 0 n)).
Proof. unfold peek, range. now rewrite List.map_map. Qed.

(** ** Lists related pointwise. *)
Lemma F2_of_nth {A B} (P : A -> B -> Prop) d1 d2 : forall l1 l2, length l1 = length l2 ->
  (forall i, (i < length l1)%nat -> P (nth i l1 d1) (nth i l2 d2)) -> Forall2 P l1 l2.
Proof.
  induction l1 as [|x l1 IH]; intros [|y l2] Hl H; cbn in Hl; try discriminate; constructor.
  - apply (H 0%nat). cbn; lia.
  - apply IH; [lia|]. intros i Hi. apply (H (S i)). cbn; lia.
Qed.

Lemma F2_nth' {A B} (P : A -> B -> Prop) d1 d2 : forall l1 l2, Forall2 P l1 l2 ->
  forall i, (i < length l1)%nat -> P (nth i l1 d1) (nth i l2 d2).
Proof.
  induction 1 as [|x y l1 l2 Hxy F IH]; intros i Hi; cbn in Hi; [lia|].
  destruct i; cbn; auto. apply IH. lia.
Qed.

(** ** Bits and bytes. *)
Lemma byte_eq_bits (u w : Z) : 0 <= u < 256 -> 0 <= w < 256 ->
  (forall n, 0 <= n < 8 -> Z.testbit u n = Z.testbit w n) -> u = w.
Proof.
  intros Hu Hw H. apply Z.bits_inj'. intros n Hn.
  destruct (Z.lt_ge_cases n 8); [apply H; lia|].
  rewrite <- (Z.mod_small u (2 ^ 8)), <- (Z.mod_small w (2 ^ 8)) by (cbn; lia).
  rewrite !Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

Lemma unsigned_bit1 (b : @bit_int 1) : unsigned b = Z.b2z (Z.odd (unsigned b)).
Proof.
  pose proof (unsigned_range b) as H. change (@modulus 1) with 2 in H.
  destruct (unsigned b) as [|[p|p|]|p]; cbn; lia.
Qed.

Lemma ebit (y : @bit_int 8) (i : N) : (i < 8)%N ->
  unsigned (repr (extract_bit_vint y i) : @bit_int 1) = Z.b2z (Z.testbit (unsigned y) (Z.of_N i)).
Proof.
  intros Hi. unfold extract_bit_vint. cbn [VellvmIntegers.unsigned VellvmIntegers.modu
    VellvmIntegers.shru VellvmIntegers.repr VInt_Bounded].
  unfold modu, shru. rewrite !unsigned_repr_eq.
  change (@modulus 8) with 256. change (@modulus 1) with 2.
  rewrite (Z.mod_small (Z.of_N i) 256) by lia. change (2 mod 256) with 2.
  rewrite Z.shiftr_div_pow2 by lia.
  pose proof (unsigned_range y) as Hy. change (@modulus 8) with 256 in Hy.
  assert (Hp : 0 < 2 ^ Z.of_N i) by (apply Z.pow_pos_nonneg; lia).
  assert (0 <= unsigned y / 2 ^ Z.of_N i < 256)
    by (split; [apply Z.div_pos; lia|apply Z.div_lt_upper_bound; nia]).
  rewrite (Z.mod_small (_ / _) 256) by lia.
  pose proof (Z.mod_pos_bound (unsigned y / 2 ^ Z.of_N i) 2 ltac:(lia)).
  rewrite (Z.mod_small (_ mod 2) 256) by lia. rewrite Z.mod_mod by lia.
  rewrite Z.testbit_spec' by lia. reflexivity.
Qed.

Lemma ebyte (w : positive) (x : @bit_int w) (k : N) : In w [8; 16; 32; 64]%positive -> (8 * k < Npos w)%N ->
  unsigned (repr (extract_byte_vint x k) : @bit_int 8) = (unsigned x / 2 ^ (8 * Z.of_N k)) mod 256.
Proof.
  intros Hw Hk. unfold extract_byte_vint. cbn [VellvmIntegers.unsigned VellvmIntegers.modu
    VellvmIntegers.shru VellvmIntegers.repr VInt_Bounded].
  unfold modu, shru. rewrite !unsigned_repr_eq. change (@modulus 8) with 256.
  pose proof (unsigned_range x) as Hx.
  assert (HM : @modulus w = 2 ^ Zpos w) by (destruct Hw as [<-|[<-|[<-|[<-|[]]]]]; reflexivity).
  rewrite HM in *.
  assert (H8 : 8 <= Zpos w) by (destruct Hw as [<-|[<-|[<-|[<-|[]]]]]; lia).
  assert (Hpw : Zpos w < 2 ^ Zpos w) by (apply Z.pow_gt_lin_r; lia).
  rewrite (Z.mod_small (Z.of_N k * 8) (2 ^ Zpos w)) by lia.
  rewrite Z.shiftr_div_pow2 by lia.
  assert (Hp : 0 < 2 ^ (Z.of_N k * 8)) by (apply Z.pow_pos_nonneg; lia).
  assert (0 <= unsigned x / 2 ^ (Z.of_N k * 8) < 2 ^ Zpos w)
    by (split; [apply Z.div_pos; lia|apply Z.div_lt_upper_bound; nia]).
  rewrite (Z.mod_small (_ / _) (2 ^ Zpos w)) by lia.
  rewrite (Z.mul_comm 8 (Z.of_N k)).
  destruct Hw as [<-|Hw].
  - assert (k = 0%N) as -> by lia. change (256 mod 2 ^ 8) with 0. rewrite Z.mod_0_r.
    change (2 ^ (Z.of_N 0 * 8)) with 1 in *. rewrite Z.div_1_r in *. now rewrite !Z.mod_mod by lia.
  - assert (H16 : 16 <= Zpos w) by (destruct Hw as [<-|[<-|[<-|[]]]]; lia).
    assert (H256 : 256 < 2 ^ Zpos w) by (apply Z.le_lt_trans with (2 ^ 8); [lia|apply Z.pow_lt_mono_r; lia]).
    rewrite (Z.mod_small 256 (2 ^ Zpos w)) by lia.
    pose proof (Z.mod_pos_bound (unsigned x / 2 ^ (Z.of_N k * 8)) 256 ltac:(lia)).
    rewrite (Z.mod_small (_ mod 256) (2 ^ Zpos w)) by lia. now rewrite Z.mod_mod by lia.
Qed.

Lemma odd_b2z b : Z.odd (Z.b2z b) = b.
Proof. now destruct b. Qed.

Lemma rr_inj {X} (a b : X) : raise_ret a = raise_ret b -> a = b.
Proof. intros H. now injection H. Qed.

Section Bytes4.
  Context {Pa : Params}.

  (** A source byte against a target byte: no pointer bits; integer bits equal. *)
  Definition brel0 (mb : memory_byte) (t : i8) : Prop :=
    Forall2 bit_rel0 (memory_byte_to_memory_bits mb) (byte_bits t).

  Lemma brel0_int (y t : i8) : unsigned y = unsigned t -> brel0 (BYTE_I y) t.
  Proof.
    intros E. unfold brel0, byte_bits. cbn -[extract_bit_vint unsigned repr Z.testbit].
    rewrite <- E. repeat constructor; cbn [bit_rel0]; rewrite ebit by lia; now destruct (Z.testbit _ _).
  Qed.

  Lemma brel0_int_inv (y t : i8) : brel0 (BYTE_I y) t -> unsigned y = unsigned t.
  Proof.
    intros H. apply byte_eq_bits; try (pose proof (unsigned_range y); pose proof (unsigned_range t);
                                      change (@modulus 8) with 256 in *; lia).
    intros n Hn. replace n with (Z.of_nat (Z.to_nat n)) by lia.
    assert (Hk : (Z.to_nat n < 8)%nat) by lia. revert Hk. generalize (Z.to_nat n). intros k Hk.
    pose proof (F2_nth' Bit_psn false H (i := k)) as Hb. unfold byte_bits in Hb.
    do 8 (destruct k as [|k]; [cbn -[extract_bit_vint repr Z.testbit unsigned] in Hb;
          specialize (Hb ltac:(lia)); cbn [bit_rel0] in Hb; rewrite ebit in Hb by lia;
          rewrite odd_b2z in Hb; exact Hb|]). lia.
  Qed.

  Lemma concat_bits_seq u n : forall k, 0 <= u ->
    concat_bits_Z (map (fun i => Z.b2z (Z.testbit u (Z.of_nat i))) (seq k n)) =
    Z.shiftr u (Z.of_nat k) mod 2 ^ Z.of_nat n.
  Proof.
    induction n as [|n IH]; intros k Hu; cbn [seq map concat_bits_Z]; [cbn; now rewrite Z.mod_1_r|].
    rewrite IH by auto. set (w := Z.shiftr u (Z.of_nat k)).
    assert (Hk : 0 < 2 ^ Z.of_nat k) by (apply Z.pow_pos_nonneg; lia).
    replace (Z.shiftr u (Z.of_nat (S k))) with (w / 2)
      by (unfold w; rewrite !Z.shiftr_div_pow2, Z.div_div by lia; f_equal;
          rewrite Nat2Z.inj_succ, Z.pow_succ_r; lia).
    replace (Z.b2z (Z.testbit u (Z.of_nat k))) with (w mod 2).
    2:{ replace (Z.testbit u (Z.of_nat k)) with (Z.testbit w 0) by (unfold w; rewrite Z.shiftr_spec by lia; f_equal).
        rewrite Z.testbit_spec' by lia. now rewrite Z.pow_0_r, Z.div_1_r. }
    rewrite Z.shiftl_mul_pow2 by lia.
    replace (2 ^ Z.of_nat (S n)) with (2 * 2 ^ Z.of_nat n) by (rewrite Nat2Z.inj_succ, Z.pow_succ_r; lia).
    rewrite Z.rem_mul_r by lia. change (2 ^ 1) with 2. lia.
  Qed.

  Lemma bits_toZ bits bs : Forall2 bit_rel0 bits bs ->
    map_monad memory_bit_to_bit bits = raise_ret None \/
    map_monad memory_bit_to_bit bits = raise_ret (Some (map Z.b2z bs)).
  Proof.
    induction 1 as [|mb b bits bs Hb F IH]; [now right|].
    rewrite map_monad_cons_EOUP.
    destruct mb as [p i| |x]; cbn in Hb; [contradiction|left; reflexivity|].
    cbn [memory_bit_to_bit]. cbn. destruct IH as [-> | ->]; [now left|right].
    cbn. rewrite <- Hb, <- unsigned_bit1. reflexivity.
  Qed.

  Lemma brel0_toZ mb t : brel0 mb t ->
    memory_byte_to_Z mb = raise_ret None \/ memory_byte_to_Z mb = raise_ret (Some (unsigned t)).
  Proof.
    intros H. destruct mb as [p idx|x|bits]; cbn [memory_byte_to_Z].
    - unfold brel0 in H. cbn in H. inversion H as [|? ? ? ? Hb]. cbn in Hb. contradiction.
    - right. cbn. now rewrite (brel0_int_inv H).
    - unfold memory_bits_to_Z. unfold brel0 in H. cbn [memory_byte_to_memory_bits] in H. apply bits_toZ in H as [-> | ->]; [now left|right].
      cbn -[concat_bits_Z byte_bits]. do 2 f_equal. unfold byte_bits. rewrite List.map_map.
      rewrite concat_bits_seq by apply unsigned_range. rewrite Z.shiftr_0_r.
      apply Z.mod_small. pose proof (unsigned_range t). change (@modulus 8) with 256 in *. change (2 ^ Z.of_nat 8) with 256. lia.
  Qed.

  Lemma bytes_toZ dbs ts : Forall2 brel0 dbs ts ->
    map_monad memory_byte_to_Z dbs = raise_ret None \/
    map_monad memory_byte_to_Z dbs = raise_ret (Some (map unsigned ts)).
  Proof.
    induction 1 as [|mb t dbs ts Hb F IH]; [now right|].
    rewrite map_monad_cons_EOUP.
    destruct (brel0_toZ Hb) as [-> | ->]; [now left|]. cbn.
    destruct IH as [-> | ->]; [now left|now right].
  Qed.

  Lemma concat_bytes_decode ts : concat_bytes_Z (map unsigned ts) = decode_le ts.
  Proof.
    induction ts as [|t ts IH]; cbn [map concat_bytes_Z decode_le]; auto.
    rewrite IH, Z.shiftl_mul_pow2 by lia. change (2 ^ 8) with 256. lia.
  Qed.

  (** Store: the bytes of an integer (or of poison) against [encode_le]. *)
  Lemma encode_le_nth n : forall x k, (k < n)%nat ->
    nth k (encode_le n x) zb = repr (x / 2 ^ (8 * Z.of_nat k)).
  Proof.
    induction n as [|n IH]; intros x [|k] Hk; cbn [encode_le nth]; try lia.
    - now rewrite Z.mul_0_r, Z.pow_0_r, Z.div_1_r.
    - rewrite IH by lia. f_equal. rewrite Z.div_div by (try apply Z.pow_pos_nonneg; lia).
      f_equal. rewrite Nat2Z.inj_succ, <- Z.add_1_r, Z.mul_add_distr_l, Z.pow_add_r by lia. lia.
  Qed.

  Hypothesis sz_int : forall t w, int_bits t = Some w -> store_size_dtyp t = Z.to_N (w / 8).

  (** Load: related bytes read as an integer of their width give poison or the target's [decode_le]. *)
  Lemma load_bytes_int (w : positive) dbs ts v : In w [8; 16; 32; 64]%positive ->
    Forall2 brel0 dbs ts -> 8 * Z.of_nat (length ts) = Zpos w ->
    memory_bytes_to_dvalue dbs (DTYPE_Base (DTYPE_I w)) = raise_ret v ->
    v = DVALUE_Base DVALUE_Poison \/ v = DVALUE_Base (DVALUE_I w (repr (decode_le ts))).
  Proof.
    intros Hw F Hl.
    assert (Hs : store_size_dtyp (DTYPE_Base (DTYPE_I w)) = N.of_nat (length ts)).
    { rewrite (@sz_int (DTYPE_Base (DTYPE_I w)) (Zpos w)) by (destruct Hw as [<-|[<-|[<-|[<-|[]]]]]; reflexivity).
      rewrite <- Hl. rewrite Z.mul_comm, Z.div_mul by lia. lia. }
    assert (Ht : take (N.of_nat (length ts)) dbs = dbs) by (apply take_all; rewrite (Forall2_length F); lia).
    cbn. rewrite Hs.
    destruct Hw as [<-|[<-|[<-|[<-|[]]]]]; cbn -[memory_byte_to_Z take]; rewrite Ht;
      (destruct (bytes_toZ F) as [-> | ->]; cbn; intros H; injection H as <-; auto);
      right; now rewrite concat_bytes_decode.
  Qed.

  Lemma store_bytes_int (w : positive) (x : @bit_int w) bs : In w [8; 16; 32; 64]%positive ->
    dvalue_to_memory_bytes (DTYPE_Base (DTYPE_I w)) (DVALUE_Base (DVALUE_I w x)) None = raise_ret bs ->
    Forall2 brel0 bs (encode_le (Z.to_nat (Zpos w / 8)) (unsigned x)).
  Proof.
    intros Hw H. pose proof Hw as Hw'. unfold dvalue_to_memory_bytes in H. cbn in H.
    unfold acc_memory_bytes_of_dvalue_base in H.
    destruct Hw as [<-|[<-|[<-|[<-|[]]]]];
      match type of H with context [store_size_dtyp ?t] => rewrite (@sz_int t _ eq_refl) in H end;
      cbn -[extract_byte_vint repr unsigned] in H; apply rr_inj in H; subst bs;
      (apply F2_of_nth with (d1 := poison_memory_byte) (d2 := zb); [now rewrite encode_le_length|]);
      intros i Hi; cbn [length] in Hi; rewrite encode_le_nth by (cbn; lia);
      match goal with |- brel0 (nth i ?l _) _ =>
        assert (E : nth i l poison_memory_byte = BYTE_I (repr (extract_byte_vint x (N.of_nat i))))
          by (repeat (destruct i as [|i]; [reflexivity|]); lia) end;
      rewrite E; apply brel0_int; rewrite ebyte by (auto; lia); rewrite unsigned_repr_eq, nat_N_Z;
      change (@modulus 8) with 256; reflexivity.
  Qed.

  Lemma store_bytes_poison (w : positive) z bs : In w [8; 16; 32; 64]%positive ->
    dvalue_to_memory_bytes (DTYPE_Base (DTYPE_I w)) (DVALUE_Base DVALUE_Poison) None = raise_ret bs ->
    Forall2 brel0 bs (encode_le (Z.to_nat (Zpos w / 8)) z).
  Proof.
    unfold dvalue_to_memory_bytes. cbn. unfold acc_memory_bytes_of_dvalue_base.
    intros Hw. destruct Hw as [<-|[<-|[<-|[<-|[]]]]];
      match goal with |- context [store_size_dtyp ?t] => rewrite (@sz_int t _ eq_refl) end;
      cbn -[encode_le]; intros H; apply rr_inj in H; subst bs; cbn -[byte_bits]; repeat constructor.
  Qed.

  Lemma brel0_poison t : brel0 poison_memory_byte t.
  Proof. unfold brel0. cbn -[byte_bits]. repeat constructor. Qed.
End Bytes4.

(** ** VeLLVM's load and store, executed. *)
Section Exec4.
  Context {Pa : Params}.
  Existing Instance MemoryModelPrimitivesV.
  Hypothesis sz_b8 : alloc_size_dtyp (DTYPE_B 8) = 1%N.

  Lemma mexec_load t p σ r :
    mexec (handle_memoryM (Load t (DVALUE_Base (DVALUE_Pointer p)))) σ = Some r ->
    fst r = σ /\ exists bytes, length bytes = N.to_nat (store_size_dtyp t) /\
      memory_bytes_to_dvalue bytes t = raise_ret (snd r) /\
      forall i, (i < N.to_nat (store_size_dtyp t))%nat -> exists aid,
        rdm σ (ptr_to_int p + Z.of_nat i) = Some (nth i bytes poison_memory_byte, aid) /\
        access_allowed (ptr_provenance p) aid = true.
  Proof.
    cbn [handle_memoryM]. unfold read_dvalue. intros H.
    apply mexec_bind_some in H as (σ1 & bytes & H1 & H2).
    destruct (mexec_read_bytes sz_b8 _ _ _ H1) as (E & Hl & Hb). cbn [fst snd] in E, Hl, Hb. subst σ1.
    apply mexec_lift in H2 as (v & Hv & ->). cbn [fst snd]. split; [reflexivity|]. eauto.
  Qed.

  Lemma mexec_store t p v σ r :
    mexec (handle_memoryM (Store t (DVALUE_Base (DVALUE_Pointer p)) v)) σ = Some r ->
    exists bytes, dvalue_to_memory_bytes t v None = raise_ret bytes /\ mexec (write_bytes p bytes) σ = Some r.
  Proof.
    cbn [handle_memoryM]. unfold write_dvalue. intros H.
    apply mexec_bind_some in H as (σ1 & bytes & H1 & H2).
    apply mexec_lift in H1 as (b & Hb & E). injection E as <- <-. eauto.
  Qed.
End Exec4.

(** ** [run_mem] on the attribute checks of the subset. *)
Section RunMem.
  Context {Pa : Params} {D2 : Type -> Type} (RC : prerel CallL D2) (RC' : postrel CallL D2).
  Existing Instance MemoryModelPrimitivesV.

  Lemma br_run_mem_ub {R1 R2 A} (RR : R1 -> R2 -> Prop) msg m (K : state * A -> itree (CallL +' CgE) R1) t :
    brefines RC RC' RR (ITree.bind (run_mem (E := CallL +' CgE) (raiseUB msg) m) K) t.
  Proof.
    unfold brefines, run_mem, raiseUB, trigger_cast'. rewrite interp_state_bind, interp_state_trigger_eqit.
    cbn. unfold State.pure_state. rewrite bind_vis, <- bind_trigger, !bind_bind.
    apply ruttc_trigger_cutl. constructor. exact I.
  Qed.

  Lemma br_run_mem_raise {R1 R2 A} (RR : R1 -> R2 -> Prop) msg m (K : state * A -> itree (CallL +' CgE) R1) t :
    brefines RC RC' RR (ITree.bind (run_mem (E := CallL +' CgE) (raise msg) m) K) t.
  Proof.
    unfold brefines, run_mem, raise, trigger_cast'. rewrite interp_state_bind, interp_state_trigger_eqit.
    cbn. unfold State.pure_state. rewrite bind_vis, <- bind_trigger, !bind_bind.
    apply ruttc_trigger_cutl. constructor. exact I.
  Qed.
End RunMem.

(** ** Value attributes on an [i64]: the value or poison. *)
Section Attrs.
  Context {Pa : Params}.

  Definition pz (v w : dvalue) : Prop := w = v \/ w = DVALUE_Base DVALUE_Poison.

  Lemma pz_trans u v w : pz u v -> pz v w -> pz u w.
  Proof. unfold pz. intros [->| ->] [->| ->]; auto. Qed.

  Lemma pz_intv w v v' : intv w v -> pz v v' -> intv w v'.
  Proof. intros H [->| ->]; cbn; auto. Qed.

  Lemma pz_vrel j v w z : vrel j v z -> pz v w -> vrel j w z.
  Proof. intros H [->| ->]; cbn; auto. Qed.

  Lemma range_int w rg dt v : intv w v -> pz v (value_metadata_range rg dt v).
  Proof.
    unfold pz. intros H. destruct v as [b| |]; [|contradiction|contradiction].
    destruct rg as [rs|]; [|auto]. cbn [value_metadata_range].
    destruct b; cbn [value_metadata_range_base]; auto.
    destruct (in_metadata_ranges _ _ _); auto.
  Qed.

  Lemma attrs_int w attrs dt v : intv w v -> pz v (value_attrs_poison attrs dt v).
  Proof.
    unfold pz. intros H. destruct v as [b| |]; [|contradiction|contradiction].
    destruct b; try contradiction; unfold value_attrs_poison, value_attr_nofpclass, value_attr_range,
      value_attr_align, value_attr_nonnull; cbn [value_nofpclass fp_class];
      repeat match goal with |- context [find_option ?f ?l] => destruct (find_option f l) as [[]|] end;
      cbn; auto; repeat match goal with |- context [if ?c then _ else _] => destruct c end; auto.
    all: destruct dt; cbn; auto.
  Qed.

  Lemma apply_attrs_int w attrs msg dt v v' : intv w v -> apply_value_attrs attrs msg dt v = raise_ret v' -> pz v v'.
  Proof.
    unfold apply_value_attrs. intros H. destruct (_ && _); [discriminate|].
    intros E. apply rr_inj in E. subst v'. now apply (attrs_int w).
  Qed.
End Attrs.

(** ** Target: frame index, load and store nodes. *)
Section Eval4.
  Context (T : TargetData) (e : env) (fc : fname) (objs : list fobj) (sp : Z) (d : sdag (opc T)).
  Abbreviation EN := (eval_nodes T e fc objs sp d).

  Lemma eval_frameidx k l ne st i :
    PositiveMap.find k (d_nodes d) = Some (mkNode (SFrameIndex i) [] I64) ->
    EN (k :: l) ne st ≅ EN l (PositiveMap.add k (norm 64 (sp - fo_off objs i)) ne) st.
  Proof.
    intros H. rewrite eval_nodes_cons by exact H. unfold eval_node. cbn [n_op n_args n_ty map].
    cbn [of_opt opt_all]. rewrite bind_ret_l, bind_ret_l. reflexivity.
  Qed.

  Lemma eval_loadnode k l ne st a za v m :
    PositiveMap.find k (d_nodes d) = Some (mkNode (SLoad m) [a] I64) ->
    PositiveMap.find a ne = Some za -> load (s_mem st) za (mvt_bytes m) = Some v ->
    EN (k :: l) ne st ≅ EN l (PositiveMap.add k v ne) st.
  Proof.
    intros H Ha Hl. rewrite eval_nodes_cons by exact H. unfold eval_node. cbn [n_op n_args n_ty map].
    rewrite Ha. cbn [of_opt opt_all Datatypes.option_map]. rewrite bind_ret_l, bind_bind.
    rewrite Hl. cbn [of_opt_ub]. rewrite !bind_ret_l. reflexivity.
  Qed.

  Lemma eval_storenode k l ne st nv na zv za m' m :
    PositiveMap.find k (d_nodes d) = Some (mkNode (SStore m) [nv; na] I64) ->
    PositiveMap.find nv ne = Some zv -> PositiveMap.find na ne = Some za ->
    store (s_mem st) za (mvt_bytes m) zv = Some m' ->
    EN (k :: l) ne st ≅ EN l (PositiveMap.add k 0 ne) (mkSt (s_regs st) m').
  Proof.
    intros H Hv Ha Hs. rewrite eval_nodes_cons by exact H. unfold eval_node. cbn [n_op n_args n_ty map hd].
    rewrite Hv, Ha. cbn [of_opt opt_all Datatypes.option_map]. rewrite bind_ret_l, bind_bind.
    rewrite Hs. cbn [of_opt_ub]. rewrite !bind_ret_l. reflexivity.
  Qed.
End Eval4.

Lemma nth_map_seq {A} (f : nat -> A) n i d : (i < n)%nat -> nth i (map f (seq 0 n)) d = f i.
Proof.
  intros H. rewrite (nth_indep _ d (f 0%nat)) by (rewrite length_map, length_seq; lia).
  rewrite map_nth, seq_nth by lia. reflexivity.
Qed.

(** A supported integer type: its width, and the bytes of an access. *)
Lemma int_bits_w t z : int_bits t = Some z -> exists w, t = DTYPE_Base (DTYPE_I w) /\ z = Zpos w /\
  In w [8; 16; 32; 64]%positive /\ mvt_bytes (mvt_of t) = Z.to_nat (Zpos w / 8) /\
  (0 < Z.to_nat (Zpos w / 8) <= 8)%nat /\ 8 * Z.of_nat (Z.to_nat (Zpos w / 8)) = Zpos w.
Proof.
  destruct t as [b| |]; try discriminate; destruct b; try discriminate; cbn; intros H;
    repeat match type of H with context [match ?p with _ => _ end] => destruct p; try discriminate end;
    injection H as <-; eexists; (split; [reflexivity|]); cbn; repeat split; auto 6; lia.
Qed.

(** ** The three memory instructions. *)
Section Sim4.
  Context {Pa : Params}.
  Existing Instance MemoryModelPrimitivesV.
  Hypothesis sz_b8 : alloc_size_dtyp (DTYPE_B 8) = 1%N.
  Hypothesis sz_int : forall t w, int_bits t = Some w -> store_size_dtyp t = Z.to_N (w / 8).
  Hypothesis sz_ptr : store_size_dtyp (DTYPE_Base DTYPE_Pointer) = 8%N.
  Hypothesis prov_single : forall pr pr' : provenance,
    access_allowed (provenance_to_prov pr) (provenance_to_allocation_id pr') = true -> pr = pr'.
  Context (RC : prerel CallL CallC) (RC' : postrel CallL CallC).
  Context (T : TargetData) (e : env) (fc : fname) (objs : list fobj) (sp : Z) (D : sdag (opc T)).
  Context (g : global_env) (lty : list (raw_id * dtyp)) (vr : list (raw_id * vreg)).
  Context {R1 : Type} (RR : R1 -> ((bid * SDagSem.sstate) + (i64 * cmem))%type -> Prop).
  Hypothesis vr_inj : forall x y r, lookup_raw x vr = Some r -> lookup_raw y vr = Some r -> x = y.
  Context (funs : list (raw_id * fname)).
  Context (spc : Z) (j0 : Z -> option Z) (fs0 : Framestack) (cm1 : cmem) (entry : bool).

  Abbreviation BR := (brefines RC RC' RR).
  Abbreviation TG := (TGT T e fc objs sp D).
  Abbreviation INV := (inv T D lty vr).
  Abbreviation X := (xinv objs sp spc j0 fs0 cm1).
  Abbreviation FR := (frs objs entry).

  Lemma inv_upd j j' s s1 ne st st1 bs : INV j s ne st bs -> jincl j j' -> l_env s1 = l_env s ->
    s_regs st1 = s_regs st -> mrel j' (l_mem s1) (s_mem st1) -> INV j' s1 ne st1 bs.
  Proof.
    intros [IR IT ID IW IM] J El Er Hm. constructor; rewrite ?El, ?Er; auto.
    - intros x v r Hx Hr. destruct (IR x v r Hx Hr) as (z & Hz & Hv). eauto using vrel_mono.
    - intros x n Hx. destruct (ID x n Hx) as [Hlt (v & z & Hl & Hn & Hv & Ht)]. split; auto.
      exists v, z. eauto 6 using vrel_mono.
  Qed.

  Lemma alloca_sim2 x t anns md defs rets :
    sup_instr defs rets lty entry ((IId x, INSTR_Alloca t anns), md) = true ->
    defs_typed lty ((IId x, INSTR_Alloca t anns), md) ->
    isim2 RC RC' T e fc objs sp D g lty vr RR funs spc j0 fs0 cm1 entry ((IId x, INSTR_Alloca t anns), md).
  Proof.
    intros Hsup Hdt j s ne st bs bs' nobj nobj' rem K1 Hbi Hno IV HX Hp Hr Hs K.
    specialize (Hno eq_refl).
    cbn in Hsup. rewrite !andb_true_iff in Hsup. destruct Hsup as [[Hen Hw] _].
    assert (Hsz : exists nb, In nb [1; 2; 4; 8]%nat /\ store_size_dtyp t = N.of_nat nb /\
                             dtyp_eqb t DTYPE_Void = false).
    { unfold is_word, is_int in Hw. apply orb_true_iff in Hw as [Hw|Hw].
      - destruct (int_bits t) as [z|] eqn:E; [|discriminate].
        pose proof (sz_int _ E) as Hs8. apply int_bits_w in E as (w & -> & -> & Hin & _).
        rewrite Hs8. destruct Hin as [<-|[<-|[<-|[<-|[]]]]];
          [exists 1%nat|exists 2%nat|exists 4%nat|exists 8%nat]; split; cbn; auto 6.
      - apply is_ptr_eq in Hw; subst t. exists 8%nat. split; [cbn; auto 6|split; [exact sz_ptr|reflexivity]]. }
    destruct Hsz as (nb & Hnb & Hsz & Hvoid).
    cbn -[emit def_local] in Hbi.
    destruct (emit bs _) as [bs1 n] eqn:Hem. apply emit_eq in Hem as [-> ->].
    apply res_bind_ok in Hbi as (bs2 & Hdl & Hbi). apply ok_inj in Hbi. injection Hbi as <- <-.
    pose proof (i_wf IV) as W.
    pose proof (emit_wf (mkNode (SFrameIndex nobj) [] I64) W) as W1.
    pose proof (@def_local_grows T vr _ x _ _ W1 Hdl) as G2.
    destruct (emit_step Hp (grows_reach G2 Hr)) as (rem1 & -> & Hp1).
    destruct (sub_emit W (grows_sub G2 Hs)) as [_ Hf].
    cbn [lm_instr]. destruct (find_option ann_num_elements anns) as [?|]; [apply br_raise_l|].
    unfold brefines. rewrite bind_bind. apply br_lm_mem. intros [σ' v] Hex.
    destruct (mexec_alloca sz_b8 t _ _ Hnb Hsz Hvoid Hex)
      as (p & al' & ptrs & Hv & HP & Hpp & Hprov & Hrd & Hfs & Hptrs).
    cbn [fst snd] in Hv, HP, Hpp, Hprov, Hrd, Hfs. subst v. unfold brefines; cbv beta iota. rewrite bind_ret_l.
    remember (ptr_to_int p) as P eqn:EP in *.
    set (aidn := provenance_to_allocation_id (next_provenance (state_provenance (l_mem s)))) in *.
    pose proof (fun k mb => @aids_fresh _ (l_mem s) k mb (x_aids HX)) as Hfr0. fold aidn in Hfr0.
    destruct (x_objs HX Hno) as (Hfo & Hb0 & Hb8 & Hacc).
    remember (objaddr objs sp nobj) as b eqn:Eb.
    assert (HP1 : 1 <= P) by (rewrite HP; apply next_key_pos).
    assert (Hn8 : (0 < nb <= 8)%nat) by (destruct Hnb as [<-|[<-|[<-|[<-|[]]]]]; lia).
    assert (Hcase : forall k, (P <= k < P + Z.of_nat nb /\ rdm σ' k = Some (poison_memory_byte, aidn)) \/
                              (~ (P <= k < P + Z.of_nat nb) /\ rdm σ' k = rdm (l_mem s) k)).
    { intros k. rewrite Hrd. destruct (Z.leb_spec P k), (Z.ltb_spec k (P + Z.of_nat nb)); cbn;
        [left|right..]; split; auto; lia. }
    assert (Hbelow : forall a b', j a = Some b' -> a < P).
    { intros a b' Hj. destruct (x_mem HX a Hj) as (mb0 & aid0 & Hr0 & _).
      rewrite HP. exact (next_key_gt _ al' _ Hr0). }
    assert (Hrdo : forall k, k < P -> rdm σ' k = rdm (l_mem s) k).
    { intros k Hk. destruct (Hcase k) as [[? _]|[_ E]]; [lia|exact E]. }
    assert (Hfr : forall a b', j a = Some b' -> b + 8 <= b' \/ b' + 8 <= b).
    { intros a b' Hj. subst b. exact (x_fresh HX nobj (conj Hen (conj (Nat.le_refl _) Hno)) a Hj). }
    set (j' := fun a => if a =? P then Some b else j a).
    assert (J : jincl j j').
    { intros a b' Hj. unfold j'. destruct (Z.eqb_spec a P); [specialize (Hbelow _ _ Hj); lia|exact Hj]. }
    assert (Hacc' : forall i, 0 <= i < 8 -> accessible (s_mem st) (b + i) = true).
    { intros i Hi. rewrite (x_acc HX). subst b. apply Hacc; lia. }
    assert (M : mrelb j' σ' (s_mem st)).
    { intros a c Ha. unfold j' in Ha. destruct (Z.eqb_spec a P) as [->|Hne].
      - injection Ha as <-. exists poison_memory_byte, aidn. split; [|split].
        + destruct (Hcase P) as [[_ E]|[H _]]; [exact E|lia].
        + intros k mb Hk. change (rdm σ' k = Some (mb, aidn)) in Hk.
          destruct (Hcase k) as [[Hin E]|[_ E]].
          * split; [lia|]. split; [apply Hacc'; lia|]. exists poison_memory_byte, aidn.
            split; [exact E|apply brel0_poison].
          * rewrite E in Hk. exfalso. exact (Hfr0 _ _ Hk).
        + intros a' c' mb Ha' Hr'. change (rdm σ' a' = Some (mb, aidn)) in Hr'. unfold j' in Ha'.
          destruct (Z.eqb_spec a' P) as [->|Hne']; [reflexivity|].
          rewrite Hrdo in Hr' by exact (Hbelow _ _ Ha'). exfalso. exact (Hfr0 _ _ Hr').
      - destruct (x_mem HX a Ha) as (mb0 & aid0 & Hr0 & Hblk & Ho). exists mb0, aid0.
        assert (Hn0 : aid0 <> aidn) by (intros ->; exact (Hfr0 _ _ Hr0)).
        split; [|split].
        + change (rdm σ' a = Some (mb0, aid0)). rewrite Hrdo by exact (Hbelow _ _ Ha). exact Hr0.
        + intros k mb Hk. change (rdm σ' k = Some (mb, aid0)) in Hk.
          destruct (Hcase k) as [[_ E]|[_ E]]; rewrite E in Hk; [injection Hk as _ E2; congruence|].
          destruct (Hblk k mb Hk) as [Hrg Hrel]. split; [exact Hrg|].
          eapply byte_rel0_eq; [exact Hrel|exact E].
        + intros a' c' mb Ha' Hr'. change (rdm σ' a' = Some (mb, aid0)) in Hr'. unfold j' in Ha'.
          destruct (Z.eqb_spec a' P) as [->|Hne'].
          * exfalso. destruct (Hcase P) as [[_ E]|[H _]]; [|lia]. rewrite E in Hr'.
            injection Hr' as _ E2. congruence.
          * rewrite Hrdo in Hr' by exact (Hbelow _ _ Ha'). exact (Ho a' c' mb Ha' Hr'). }
    assert (A1 : aids_ok σ').
    { apply (@aids_step _ (l_mem s)); [right; exact Hprov| |exact (x_aids HX)].
      intros k mb aid Hk. destruct (Hcase k) as [[_ E]|[_ E]]; rewrite E in Hk.
      - injection Hk as _ <-. left. rewrite Hprov. reflexivity.
      - right. eauto. }
    set (s1 := {| l_env := l_env s; l_mem := σ' |}).
    assert (X1 : X (FR (S nobj)) j' s1 (s_mem st)).
    { destruct HX as [Hd Hrg Hi0 Hj0 Hm Ha0 Hz Hac Hag Hob Hfresh Hfrm]. constructor; cbn [l_mem s1].
      - intros a a' c c' Ha Ha' Hne. unfold j' in Ha, Ha'.
        destruct (Z.eqb_spec a P) as [->|E1], (Z.eqb_spec a' P) as [->|E2].
        + congruence.
        + injection Ha as <-. specialize (Hfr _ _ Ha'). lia.
        + injection Ha' as <-. specialize (Hfr _ _ Ha). lia.
        + exact (Hd a a' c c' Ha Ha' Hne).
      - intros a c Ha. unfold j' in Ha. destruct (Z.eqb_spec a P); [injection Ha as <-; lia|eauto].
      - intros a c Ha. apply J, Hi0, Ha.
      - exact Hj0.
      - exact M.
      - exact A1.
      - change (rdm σ' 0 = None). rewrite Hrdo by lia. exact Hz.
      - exact Hac.
      - exact Hag.
      - exact Hob.
      - intros k [Hk1 [Hk2 Hk3]] a c Ha. unfold j' in Ha. destruct (Z.eqb_spec a P).
        + injection Ha as <-. left. destruct (Hob k Hk3) as [Hfk _]. subst b. unfold objaddr.
          rewrite Hfk, Hfo. lia.
        + exact (Hfresh k (conj Hk1 (conj (Nat.le_trans _ _ _ (Nat.le_succ_diag_r nobj) Hk2) Hk3)) a c Ha).
      - destruct Hfrm as (f & Hfs0 & Hf'). exists (ptrs ++ f). split.
        + rewrite Hfs, Hfs0. reflexivity.
        + intros q Hq a c Ha. apply in_app_or in Hq as [Hq|Hq].
          * specialize (Hptrs q Hq). specialize (Hbelow _ _ (Hi0 _ _ Ha)). lia.
          * exact (Hf' q Hq a c Ha). }
    assert (I1 : INV j' s1 ne st bs).
    { eapply inv_upd; [exact IV|exact J|reflexivity|reflexivity|apply mrelb_mrel; exact M]. }
    assert (Hnrm : norm 64 (sp - fo_off objs nobj) = b).
    { unfold norm. subst b. unfold objaddr in *. apply Z.mod_small. lia. }
    unfold TGT at 1. rewrite eval_frameidx by exact Hf. rewrite Hnrm.
    fold (TGT T e fc objs sp D rem1 (PositiveMap.add (b_next bs) b ne) st).
    eapply (def_local_sim2 e fc objs sp vr_inj (j := j') (s := s1) (v := DVALUE_Base (DVALUE_Pointer p)) (z := b)).
    - exact Hdl.
    - apply inv_emit. exact I1.
    - exact Hp1.
    - exact Hr.
    - exact Hs.
    - apply PositiveMap.gss.
    - cbn [vrel]. unfold pimg. rewrite <- EP. destruct (Z.eqb_spec P 0); [lia|]. unfold j'. now rewrite Z.eqb_refl.
    - cbn; lia.
    - left. unfold node_ty. now rewrite Hf.
    - intros t' Ht'. rewrite (Hdt x (DTYPE_Base DTYPE_Pointer)) in Ht' by (cbn; auto).
      injection Ht' as <-. change (pv (DVALUE_Base (DVALUE_Pointer p))). right. eauto.
    - intros r ne' rem' _ Hp' I'. apply (K j'); auto. eapply xinv_mem; [|exact X1]; reflexivity.
  Qed.

  Lemma load_sim2 x t tp p anns md defs rets en :
    sup_instr defs rets lty en ((IId x, INSTR_Load t (tp, p) anns), md) = true ->
    defs_typed lty ((IId x, INSTR_Load t (tp, p) anns), md) ->
    isim2 RC RC' T e fc objs sp D g lty vr RR funs spc j0 fs0 cm1 entry ((IId x, INSTR_Load t (tp, p) anns), md).
  Proof.
    intros Hsup Hdt j s ne st bs bs' nobj nobj' rem K1 Hbi _ IV HX Hp Hr Hs K.
    cbn in Hsup. rewrite !andb_true_iff in Hsup. destruct Hsup as [[[Ht Htp] Hop] _].
    unfold is_int in Ht. destruct (int_bits t) as [z|] eqn:Ez; [|discriminate].
    pose proof (sz_int _ Ez) as Hsz.
    destruct (@int_bits_w _ _ Ez) as (w & -> & -> & Hw & Hmb & Hn0 & Hn8).
    apply is_ptr_eq in Htp; subst tp.
    set (n := Z.to_nat (Zpos w / 8)) in *.
    cbn -[emit operand def_local mvt_of] in Hbi.
    apply res_bind_ok in Hbi as ([bs1 na] & Hop1 & Hbi).
    destruct (emit bs1 _) as [bs2 n'] eqn:He. apply emit_eq in He as [-> ->].
    apply res_bind_ok in Hbi as (bs3 & Hdl & Hbi). apply ok_inj in Hbi. injection Hbi as <- <-.
    set (nd := mkNode (SLoad (mvt_of (DTYPE_Base (DTYPE_I w)))) [na] I64) in *.
    pose proof (i_wf IV) as W.
    pose proof (@operand_grows T vr bs bs1 _ p na W Hop1) as G1. pose proof (proj2 (proj2 (proj2 G1)) W) as W1.
    pose proof (grows_emit T nd W1) as G2.
    pose proof (emit_wf nd W1) as W2.
    pose proof (@def_local_grows T vr _ x _ _ W2 Hdl) as G3.
    cbn [lm_instr]. unfold brefines. rewrite !bind_bind.
    eapply operand_sim; eauto.
    { eapply grows_reach; [eapply grows_trans; eauto|]; eauto. }
    { eapply grows_sub; [eapply grows_trans; eauto|]; eauto. }
    intros a za ne1 rem1 Hp1 Hza Hva Hta Hlt1 _ Hk1 I1.
    unfold brefines; cbv beta. rewrite ?bind_bind.
    apply br_lift_l. intros u _. unfold brefines; cbv beta. rewrite ?bind_bind.
    apply br_lm_mem. intros [σ' v] Hex.
    destruct a as [ab| |]; try contradiction. destruct ab as [ap| | | | | | |]; try contradiction;
      try (cbn in Hex; discriminate).
    destruct (mexec_load sz_b8 _ _ _ Hex) as (E & bytes & Hlb & Hdv & Hbytes).
    cbn [fst snd] in E, Hdv. subst σ'. rewrite Hsz, Z_N_nat in Hlb, Hbytes. fold n in Hlb, Hbytes.
    pose proof (x_zero HX) as Hz. change (rdm (l_mem s) 0 = None) in Hz.
    assert (Hnz : ptr_to_int ap <> 0).
    { intros E0. destruct (Hbytes 0%nat ltac:(lia)) as (aid & Hr0 & _).
      replace (ptr_to_int ap + Z.of_nat 0) with 0 in Hr0 by lia. congruence. }
    assert (Hja : j (ptr_to_int ap) = Some za).
    { cbn [vrel] in Hva. unfold pimg in Hva. rewrite (proj2 (Z.eqb_neq _ _) Hnz) in Hva. exact Hva. }
    assert (Hpr : exists pr, ptr_provenance ap = provenance_to_prov pr).
    { change (pv (DVALUE_Base (DVALUE_Pointer ap))) in Hta. destruct Hta as [E0|H]; [contradiction|exact H]. }
    destruct (@block_bytes _ prov_single j (l_mem s) (s_mem st) ap za n (x_mem HX) (x_aids HX) Hpr Hja ltac:(lia))
      as (aid0 & Hbb).
    { intros i Hi. destruct (Hbytes i Hi) as (aid & Hr' & Ha'). eauto. }
    set (ts := map (fun i => byte_at (s_mem st) (za + Z.of_nat i)) (seq 0 n)).
    assert (Hlts : length ts = n) by (unfold ts; now rewrite length_map, length_seq).
    assert (F : Forall2 brel0 bytes ts).
    { apply F2_of_nth with (d1 := poison_memory_byte) (d2 := zb); [rewrite Hlts; exact Hlb|].
      intros i Hi. rewrite Hlb in Hi.
      destruct (Hbb i Hi) as (_ & (_ & mb & aid & Hr' & Hb') & _).
      destruct (Hbytes i Hi) as (aid' & Hr'' & _).
      change (rdm (l_mem s) (ptr_to_int ap + Z.of_nat i) = Some (mb, aid)) in Hr'.
      rewrite Hr'' in Hr'. injection Hr' as Emb _. subst mb.
      unfold ts. rewrite nth_map_seq by lia. exact Hb'. }
    assert (Hld : load (s_mem st) za (mvt_bytes (mvt_of (DTYPE_Base (DTYPE_I w)))) = Some (decode_le ts)).
    { rewrite Hmb. unfold load. rewrite all_acc_true; [now rewrite peek_eq|].
      intros i Hi. exact (proj1 (proj1 (proj2 (Hbb i Hi)))). }
    clearbody ts. assert (Hv : intv w v /\ vrel j v (decode_le ts)).
    { destruct (@load_bytes_int _ sz_int w _ _ _ Hw F ltac:(rewrite Hlts; exact Hn8) Hdv) as [-> | ->];
        cbn [vrel intv]; split; auto.
      pose proof (decode_le_range ts) as Hrg. rewrite Hlts, Hn8 in Hrg.
      rewrite unsigned_repr_eq, modulus_w, Z.mod_small by lia. reflexivity. }
    destruct Hv as [Hiv Hvz].
    unfold brefines; cbv beta iota. rewrite ?bind_bind.
    apply br_lift_l. intros u' Hu.
    assert (Hpu : pz v u').
    { eapply pz_trans; [apply (range_int w); exact Hiv|]. eapply (apply_attrs_int w); [|exact Hu].
      eapply pz_intv; [exact Hiv|]. apply (range_int w); exact Hiv. }
    assert (Hiu : intv w u') by (eapply pz_intv; eauto).
    unfold brefines; cbv beta. rewrite ?bind_bind.
    unfold assert_load_dereferenceable. destruct (load_metadata_dereferenceable md) as [[on nb]|].
    { destruct u' as [ub| |]; try contradiction. destruct ub as [up| | | | | | |]; try contradiction;
        cbn [assert_dereferenceable]; first [apply br_run_mem_raise | apply br_run_mem_ub]. }
    unfold brefines. cbn [ret Monad_itree]. rewrite run_mem_ret, bind_ret_l. cbv beta iota. rewrite bind_ret_l.
    destruct (emit_step Hp1 (grows_reach G3 Hr)) as (rem2 & -> & Hp2).
    destruct (sub_emit W1 (grows_sub G3 Hs)) as [_ Hf].
    unfold TGT at 1. rewrite eval_loadnode by eassumption.
    fold (TGT T e fc objs sp D rem2 (PositiveMap.add (b_next bs1) (decode_le ts) ne1) st).
    set (s1 := {| l_env := l_env s; l_mem := l_mem s |}).
    assert (I2 : INV j s1 ne1 st bs1).
    { eapply inv_upd; [exact I1|apply jincl_refl|reflexivity|reflexivity|exact (i_mem I1)]. }
    eapply (def_local_sim2 e fc objs sp vr_inj (j := j) (s := s1) (v := u') (z := decode_le ts)).
    - exact Hdl.
    - apply inv_emit. exact I2.
    - exact Hp2.
    - exact Hr.
    - exact Hs.
    - apply PositiveMap.gss.
    - eapply pz_vrel; eauto.
    - cbn; lia.
    - left. unfold node_ty. now rewrite Hf.
    - intros t' Ht'. rewrite (Hdt x (DTYPE_Base (DTYPE_I w))) in Ht' by (cbn; auto).
      injection Ht' as <-. apply (@vtyped_int _ _ w _ Ez). exact Hiu.
    - intros r ne' rem' _ Hp' I'. apply (K j); auto using jincl_refl. eapply xinv_mem; [|exact HX]; reflexivity.
  Qed.

  Lemma store_sim2 y t v tp p anns md defs rets en :
    sup_instr defs rets lty en ((IVoid y, INSTR_Store (t, v) (tp, p) anns), md) = true ->
    isim2 RC RC' T e fc objs sp D g lty vr RR funs spc j0 fs0 cm1 entry ((IVoid y, INSTR_Store (t, v) (tp, p) anns), md).
  Proof.
    intros Hsup j s ne st bs bs' nobj nobj' rem K1 Hbi _ IV HX Hp Hr Hs K.
    cbn in Hsup. rewrite !andb_true_iff in Hsup. destruct Hsup as [[[[Ht Htp] Hop1] Hop2] _].
    unfold is_int in Ht. destruct (int_bits t) as [z|] eqn:Ez; [|discriminate].
    destruct (@int_bits_w _ _ Ez) as (w & -> & -> & Hw & Hmb & Hn0 & Hn8).
    apply is_ptr_eq in Htp; subst tp.
    set (n := Z.to_nat (Zpos w / 8)) in *.
    cbn -[emit operands mvt_of wbits] in Hbi.
    apply res_bind_ok in Hbi as ([bs1 ns] & Hops & Hbi).
    apply operands2 in Hops as (bsa & nv & na & H1 & H2 & ->).
    destruct (emit bs1 _) as [bs2 n'] eqn:He. apply emit_eq in He as [-> ->].
    apply ok_inj in Hbi. injection Hbi as <- <-.
    set (nd := mkNode (SStore (mvt_of (DTYPE_Base (DTYPE_I w)))) [nv; na] I64) in *.
    pose proof (i_wf IV) as W.
    pose proof (@operand_grows T vr bs bsa _ v nv W H1) as Ga. pose proof (proj2 (proj2 (proj2 Ga)) W) as Wa.
    pose proof (@operand_grows T vr bsa bs1 _ p na Wa H2) as G1. pose proof (proj2 (proj2 (proj2 G1)) Wa) as W1.
    pose proof (grows_emit T nd W1) as G2.
    cbn [lm_instr]. unfold brefines. rewrite !bind_bind.
    eapply operand_sim; eauto.
    { eapply grows_reach; [eapply grows_trans; [exact G1|exact G2]|]; eauto. }
    { eapply grows_sub; [eapply grows_trans; [exact G1|exact G2]|]; eauto. }
    intros vv zv ne1 rem1 Hp1 Hzv Hvv Htv Hltv Hntv Hk1 I1.
    unfold brefines; cbv beta. rewrite !bind_bind.
    eapply operand_sim; eauto.
    { eapply grows_reach; [exact G2|]; eauto. }
    { eapply grows_sub; [exact G2|]; eauto. }
    intros a za ne2 rem2 Hp2 Hza Hva Hta Hlta _ Hk2 I2.
    unfold brefines; cbv beta. rewrite ?bind_bind.
    apply br_lift_l. intros u _. unfold brefines; cbv beta.
    destruct a as [ab| |]; try contradiction. destruct ab as [ap| | | | | | |]; try contradiction;
      try (apply br_raiseUB_l);
      try (rewrite bind_bind; apply br_lm_mem; intros ? Hex; cbn in Hex; discriminate).
    rewrite bind_bind. apply br_lm_mem. intros [σ' u'] Hex.
    destruct (mexec_store _ _ _ _ Hex) as (bytes & Hby & Hwr).
    destruct (mexec_write_bytes sz_b8 _ _ _ Hwr) as (Hfs & Hprov & Hout & Hin).
    cbn [fst] in Hfs, Hprov, Hout, Hin.
    assert (Fb : Forall2 brel0 bytes (encode_le n zv)).
    { apply (@vtyped_int _ _ w _ Ez) in Htv. destruct vv as [vb| |]; try contradiction.
      destruct vb; try contradiction; cbn in Hvv, Htv.
      - subst sz zv. exact (@store_bytes_int _ sz_int _ _ _ Hw Hby).
      - exact (@store_bytes_poison _ sz_int _ _ _ Hw Hby). }
    assert (Hlb : length bytes = n) by (rewrite (Forall2_length Fb); apply encode_le_length).
    rewrite Hlb in Hout, Hin.
    pose proof (x_zero HX) as Hz. change (rdm (l_mem s) 0 = None) in Hz.
    assert (Hnz : ptr_to_int ap <> 0).
    { intros E0. destruct (Hin 0%nat ltac:(lia)) as (mb & aid & Hr0 & _).
      replace (ptr_to_int ap + Z.of_nat 0) with 0 in Hr0 by lia. congruence. }
    assert (Hja : j (ptr_to_int ap) = Some za).
    { cbn [vrel] in Hva. unfold pimg in Hva. rewrite (proj2 (Z.eqb_neq _ _) Hnz) in Hva. exact Hva. }
    assert (Hpr : exists pr, ptr_provenance ap = provenance_to_prov pr).
    { change (pv (DVALUE_Base (DVALUE_Pointer ap))) in Hta. destruct Hta as [E0|H]; [contradiction|exact H]. }
    destruct (@block_bytes _ prov_single j (l_mem s) (s_mem st) ap za n (x_mem HX) (x_aids HX) Hpr Hja ltac:(lia))
      as (aid0 & Hbb).
    { intros i Hi. destruct (Hin i Hi) as (mb & aid & Hr' & Ha' & _). eauto. }
    set (A := ptr_to_int ap) in *.
    set (cm' := poke (s_mem st) za n zv).
    assert (Hst : store (s_mem st) za (mvt_bytes (mvt_of (DTYPE_Base (DTYPE_I w)))) zv = Some cm').
    { rewrite Hmb. unfold store. rewrite all_acc_true; [reflexivity|].
      intros i Hi. exact (proj1 (proj1 (proj2 (Hbb i Hi)))). }
    (* Every byte keeps its allocation id. *)
    assert (Hsame : forall k aid, (exists mb, rdm σ' k = Some (mb, aid)) <-> (exists mb, rdm (l_mem s) k = Some (mb, aid))).
    { intros k aid. destruct (Z.leb_spec A k) as [K1'|K1']; [destruct (Z.ltb_spec k (A + Z.of_nat n)) as [K2|K2]|].
      2,3: rewrite Hout by lia; reflexivity.
      destruct (Hin (Z.to_nat (k - A)) ltac:(lia)) as (mb & aid' & Hr1 & _ & Hr2).
      rewrite Z2Nat.id in Hr1, Hr2 by lia. replace (A + (k - A)) with k in Hr1, Hr2 by lia.
      rewrite Hr1, Hr2. split; intros (mb' & E'); injection E' as _ <-; eauto. }
    assert (M : mrelb j σ' cm').
    { intros a c Ha. destruct (x_mem HX a Ha) as (mb0 & aid1 & Hr0 & Hblk & Ho).
      destruct (proj2 (Hsame a aid1) (ex_intro _ mb0 Hr0)) as (mb1 & Hr1).
      exists mb1, aid1. split; [exact Hr1|]. split.
      - intros k mb Hk. change (rdm σ' k = Some (mb, aid1)) in Hk.
        destruct (proj1 (Hsame k aid1) (ex_intro _ mb Hk)) as (mb' & Hk').
        destruct (Hblk k mb' Hk') as [Hrg [Hacc0 (mb2 & aid2 & Hr2 & Hbits)]]. split; [exact Hrg|].
        split; [unfold cm'; rewrite acc_poke; exact Hacc0|].
        exists mb, aid1. split; [exact Hk|].
        destruct (Z.leb_spec A k) as [K1'|K1']; [destruct (Z.ltb_spec k (A + Z.of_nat n)) as [K2|K2]|].
        + (* a written byte: its block is the block at [A] *)
          destruct (Hbb 0%nat ltac:(lia)) as (_ & _ & mbA & HrA).
          destruct (Hbb (Z.to_nat (k - A)) ltac:(lia)) as (_ & _ & mbk & Hrk).
          rewrite Z2Nat.id in Hrk by lia. replace (A + (k - A)) with k in Hrk by lia.
          change (rdm (l_mem s) k = Some (mb', aid1)) in Hk'. rewrite Hk' in Hrk. injection Hrk as _ <-.
          replace (A + Z.of_nat 0) with A in HrA by lia.
          assert (EA : A = a) by exact (Ho A za mbA Hja HrA).
          assert (Ec : c = za) by (rewrite <- EA in Ha; congruence). subst c. rewrite <- EA.
          destruct (Hin (Z.to_nat (k - A)) ltac:(lia)) as (mbx & aidx & _ & _ & Hw2).
          rewrite Z2Nat.id in Hw2 by lia. replace (A + (k - A)) with k in Hw2 by lia.
          rewrite Hk in Hw2. injection Hw2 as -> _.
          unfold cm'. rewrite byte_poke_in by lia.
          replace (Z.to_nat (za + (k - A) - za)) with (Z.to_nat (k - A)) by (f_equal; lia).
          exact (F2_nth' poison_memory_byte zb Fb (i := Z.to_nat (k - A)) ltac:(lia)).
        + rewrite Hout in Hk by lia.
          change (rdm (l_mem s) k = Some (mb2, aid2)) in Hr2. rewrite Hk in Hr2. injection Hr2 as <- <-.
          assert (Hout' : ~ (za <= c + (k - a) < za + Z.of_nat n)).
          { destruct (Z.eq_dec a A) as [->|Hne]; [rewrite Hja in Ha; injection Ha as <-; lia|].
            destruct (x_disj HX Ha Hja Hne); lia. }
          unfold cm'. rewrite byte_poke_out by exact Hout'. exact Hbits.
        + rewrite Hout in Hk by lia.
          change (rdm (l_mem s) k = Some (mb2, aid2)) in Hr2. rewrite Hk in Hr2. injection Hr2 as <- <-.
          assert (Hout' : ~ (za <= c + (k - a) < za + Z.of_nat n)).
          { destruct (Z.eq_dec a A) as [->|Hne]; [rewrite Hja in Ha; injection Ha as <-; lia|].
            destruct (x_disj HX Ha Hja Hne); lia. }
          unfold cm'. rewrite byte_poke_out by exact Hout'. exact Hbits.
      - intros a' c' mb Ha' Hr'. change (rdm σ' a' = Some (mb, aid1)) in Hr'.
        destruct (proj1 (Hsame a' aid1) (ex_intro _ mb Hr')) as (mb' & Hr''). exact (Ho a' c' mb' Ha' Hr''). }
    assert (A1 : aids_ok σ').
    { apply (@aids_step _ (l_mem s)); [left; exact Hprov| |exact (x_aids HX)].
      intros k mb aid Hk. right. exists k. exact (proj1 (Hsame k aid) (ex_intro _ mb Hk)). }
    set (s1 := {| l_env := l_env s; l_mem := σ' |}).
    assert (X1 : X (FR nobj) j s1 cm').
    { destruct HX as [Hd Hrg Hi0 Hj0 Hm Ha0 Hz0 Hac Hag Hob Hfresh Hfrm]. constructor; cbn [l_mem s1].
      - exact Hd.
      - exact Hrg.
      - exact Hi0.
      - exact Hj0.
      - exact M.
      - exact A1.
      - change (rdm σ' 0 = None). destruct (rdm σ' 0) as [[mb aid]|] eqn:E0; [|reflexivity].
        destruct (proj1 (Hsame 0 aid) (ex_intro _ mb E0)) as (mb' & E1). congruence.
      - intros b0. unfold cm'. rewrite acc_poke. apply Hac.
      - exact Hag.
      - exact Hob.
      - exact Hfresh.
      - destruct Hfrm as (f & Hf1 & Hf2). exists f. rewrite Hfs. auto. }
    assert (I3 : INV j s1 ne2 (mkSt (s_regs st) cm') bs1).
    { eapply inv_upd; [exact I2|apply jincl_refl|reflexivity|reflexivity|apply mrelb_mrel; exact M]. }
    unfold brefines; cbv beta iota. rewrite bind_ret_l.
    destruct (emit_step Hp2 Hr) as (rem3 & -> & Hp3).
    destruct (sub_emit W1 Hs) as [_ Hf].
    assert (Hzv' : PositiveMap.find nv ne2 = Some zv) by (rewrite Hk2; auto).
    unfold TGT at 1. erewrite eval_storenode by eassumption.
    fold (TGT T e fc objs sp D rem3 (PositiveMap.add (b_next bs1) 0 ne2) (mkSt (s_regs st) cm')).
    apply (K j); auto using jincl_refl. apply inv_emit. exact I3.
  Qed.
End Sim4.

(** The hypotheses about the parameters hold at VeLLVM's finite parameters. *)
Section PFin.
  #[local] Existing Instance Refinement.PFin.
  Existing Instance MemoryModelPrimitivesV.

  Lemma PFin_sizes :
    alloc_size_dtyp (DTYPE_B 8) = 1%N /\
    (forall t w, int_bits t = Some w -> store_size_dtyp t = Z.to_N (w / 8)) /\
    store_size_dtyp (DTYPE_Base DTYPE_Pointer) = 8%N /\
    store_size_dtyp (DTYPE_Struct true []) = 0%N /\
    (forall pr pr' : provenance,
       access_allowed (provenance_to_prov pr) (provenance_to_allocation_id pr') = true -> pr = pr').
  Proof.
    split; [reflexivity|]. split.
    { intros t w H. destruct t as [b| |]; try discriminate; destruct b; try discriminate; cbn in H;
        repeat match type of H with context [match ?p with _ => _ end] => destruct p; try discriminate end;
        injection H as <-; reflexivity. }
    split; [reflexivity|]. split; [reflexivity|].
    cbn; intros pr pr' H; rewrite Bool.orb_false_r in H; apply N.eqb_eq in H; congruence.
  Qed.
End PFin.
