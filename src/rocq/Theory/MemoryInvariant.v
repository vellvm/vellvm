(** An invariant of the model's memory.

    A property of one state of the model, with no relation in it, that
    every operation of the memory keeps ([handle_memoryM_keeps],
    [handle_intrinsicM_keeps]).  It is proved once, beside the
    refinements; a refinement that needs the memory well formed adds
    it to its relation on states.

    What it says ([minv]):
    - the bytes of an object that has a record are there, over its
      whole extent, and carry its id;
    - a heap block with no bytes has no byte at its address, and the
      address is in the heap map;
    - no two heap blocks with no bytes are at the same address.

    Nothing is asked of the frames of the stack: when a frame or a
    block is freed, the record of every object that loses a byte is
    dropped with it ([drop_allocs_of]), so the first clause is kept
    whatever the frame holds. *)

From Stdlib Require Import List ZArith String Lia Bool.
From Vellvm Require Import
  Utils Syntax Params EOU DynamicValues MemoryBytes IntMaps
  Semantics.LLVMEvents Semantics.Interfaces.Memory
  Semantics.Implementations.Memory Semantics.Handlers.Memory
  Semantics.IntrinsicsDefinitions.

Import ListNotations.

Existing Instance MemoryModelStateV.
Existing Instance MemoryModelPrimitivesV.

Section MemoryInvariant.
  Context {Pa : Params}.

  (** ** What a computation of the model does to its state

      A Hoare-style reading of one computation, with no relation and
      no world: from the state [σ], whatever the answers to the choices
      that the state allows, [Ψ] holds of the state and the result at
      the end.  The angel's node is read in both ways the handlers have:
      the state as it is (the model's event), and the state with
      another last provenance (the implementation's reserved one). *)
  Fixpoint holds {X} (Ψ : state -> X -> Prop) (m : memM X) (σ : state) : Prop :=
    match m with
    | Mret x => Ψ σ x
    | Moom _ | Mub _ | Merr _ => True
    | Mget k => holds Ψ (k σ) σ
    | Mput σ' k => holds Ψ (k tt) σ'
    | Mchoose c k => forall a, choice_ok c σ a -> holds Ψ (k a) (choice_upd c a σ)
    | Mangel _ k =>
        forall x, holds Ψ (k x) σ /\ forall v, holds Ψ (k x) (with_provenance σ v)
    end.

  Lemma holds_mono {X} (Ψ Ψ' : state -> X -> Prop) (m : memM X) :
    (forall σ x, Ψ σ x -> Ψ' σ x) -> forall σ, holds Ψ m σ -> holds Ψ' m σ.
  Proof.
    intros SUB. induction m; cbn; intros σ0 Hh; auto.
    intros x. destruct (Hh x). split; auto.
  Qed.

  Lemma holds_bind {X Y} (Ψ : state -> X -> Prop) (Ψ' : state -> Y -> Prop)
    (m : memM X) (k : X -> memM Y) :
    (forall σ x, Ψ σ x -> holds Ψ' (k x) σ) ->
    forall σ, holds Ψ m σ -> holds Ψ' (memS_bind m k) σ.
  Proof.
    intros HK. induction m; cbn; intros σ0 Hh; auto.
    intros x. destruct (Hh x). split; auto.
  Qed.

  Lemma holds_lift {X} (Ψ : state -> X -> Prop) (c : EOU X) σ :
    (forall x, c = raise_ret x -> Ψ σ x) -> holds Ψ (lift c) σ.
  Proof. intros Hc. destruct c; cbn; auto. Qed.

  (** ** The invariant *)

  Record minv (m : memory) (h : Heap) (al : Allocs) : Prop :=
    { mi_bytes : forall o r, IM.find o al = Some r ->
        forall i, (0 <= i < Z.of_N (ar_size r))%Z ->
          exists b aid, IM.find (ar_base r + i)%Z m = Some (b, aid)
                   /\ allocation_id_key aid = Some o;
      mi_empty : forall o r, IM.find o al = Some r ->
        ar_kind r = AK_Heap -> ar_size r = 0%N ->
        IM.find (ar_base r) m = None /\ IM.In (ar_base r) h;
      mi_one : forall o1 r1 o2 r2, IM.find o1 al = Some r1 -> IM.find o2 al = Some r2 ->
        ar_kind r1 = AK_Heap -> ar_size r1 = 0%N ->
        ar_kind r2 = AK_Heap -> ar_size r2 = 0%N ->
        ar_base r1 = ar_base r2 -> o1 = o2 }.

  Definition mem_inv (σ : State) : Prop :=
    minv (state_mem σ) (state_heap σ) (state_allocs σ).

  Lemma mem_inv_initial : mem_inv initial_state.
  Proof.
    split.
    - intros o r F. cbn in F. try rewrite IP.F.empty_o in F. discriminate F.
    - intros o r F. cbn in F. try rewrite IP.F.empty_o in F. discriminate F.
    - intros o1 r1 o2 r2 F. cbn in F. try rewrite IP.F.empty_o in F. discriminate F.
  Qed.

  (** ** Changes that keep it *)

  Lemma N_length_nat {A} (l : list A) : N.length l = N.of_nat (length l).
  Proof.
    unfold N.length.
    assert (H : forall (l0 : list A) acc, N.length_h l0 acc = (N.of_nat (length l0) + acc)%N).
    { induction l0 as [| a l0 IH]; intros acc; cbn [N.length_h length]; [lia |]. rewrite IH. lia. }
    rewrite H. lia.
  Qed.

  (* the bytes that [add_all_index_acc] writes, and those it leaves *)
  Lemma add_all_out {A} (l : list A) : forall z (m : IntMap A) k,
      (k < z \/ z + Z.of_nat (length l) <= k)%Z ->
      IM.find k (add_all_index_acc l z m) = IM.find k m.
  Proof.
    induction l as [| a l IH]; intros z m k Hk; cbn [add_all_index_acc]; [reflexivity |].
    cbn [length] in Hk. rewrite IH by lia. unfold add. apply IP.F.add_neq_o. lia.
  Qed.

  Lemma add_all_in {A} (l : list A) : forall z (m : IntMap A) k,
      (z <= k < z + Z.of_nat (length l))%Z ->
      exists a, In a l /\ IM.find k (add_all_index_acc l z m) = Some a.
  Proof.
    induction l as [| a l IH]; intros z m k Hk; cbn [length] in Hk; [lia |].
    cbn [add_all_index_acc]. destruct (Z.eq_dec k z) as [-> | NE].
    - exists a. split; [now left |]. rewrite add_all_out by lia.
      unfold add. apply IP.F.add_eq_o. reflexivity.
    - destruct (IH (z + 1)%Z (add z a m) k) as (b & Hb & F); [lia |].
      exists b. split; [now right | exact F].
  Qed.

  (* the bytes change, the objects they belong to do not *)
  Definition key_at (m : memory) (z : Z) : option (option Z) :=
    option_map (fun c : byte => allocation_id_key (snd c)) (IM.find z m).

  Lemma minv_tags m m' h al :
    (forall z, key_at m' z = key_at m z) -> minv m h al -> minv m' h al.
  Proof.
    unfold key_at. intros T [HB HE HU]. split; [| | exact HU].
    - intros o r F i Hi. destruct (HB o r F i Hi) as (b & aid & Fm & K).
      specialize (T (ar_base r + i)%Z). rewrite Fm in T. cbn in T.
      destruct (IM.find (ar_base r + i)%Z m') as [[b' aid'] |]; cbn in T; [| discriminate T].
      injection T as T. exists b', aid'. split; [reflexivity | congruence].
    - intros o r F Kd Sz. destruct (HE o r F Kd Sz) as [N I]. split; [| exact I].
      specialize (T (ar_base r)). rewrite N in T.
      destruct (IM.find (ar_base r) m'); [discriminate T | reflexivity].
  Qed.

  Lemma minv_heap m h h' al :
    (forall k, IM.In k h -> IM.In k h') -> minv m h al -> minv m h' al.
  Proof.
    intros SUB [HB HE HU]. split; [exact HB | | exact HU].
    intros o r F Kd Sz. destruct (HE o r F Kd Sz). auto.
  Qed.

  (* a record is replaced by one of the same object *)
  Lemma minv_set_alloc m h al o r r' :
    IM.find o al = Some r ->
    ar_base r' = ar_base r -> ar_size r' = ar_size r -> ar_kind r' = ar_kind r ->
    minv m h al -> minv m h (IM.add o r' al).
  Proof.
    intros Fo B S K [HB HE HU].
    assert (G : forall k rk, IM.find k (IM.add o r' al) = Some rk ->
              exists r0, IM.find k al = Some r0 /\ ar_base rk = ar_base r0
                    /\ ar_size rk = ar_size r0 /\ ar_kind rk = ar_kind r0).
    { intros k rk F. destruct (Z.eq_dec o k) as [<- | NE].
      - rewrite IP.F.add_eq_o in F by reflexivity. injection F as <-. eauto.
      - rewrite IP.F.add_neq_o in F by exact NE. eauto. }
    split.
    - intros k rk F i Hi. destruct (G k rk F) as (r0 & F0 & E1 & E2 & _).
      rewrite E1. rewrite E2 in Hi. eauto.
    - intros k rk F Kd Sz. destruct (G k rk F) as (r0 & F0 & E1 & E2 & E3).
      rewrite E1. apply (HE k r0 F0); congruence.
    - intros k1 r1 k2 r2 F1 F2 K1 S1 K2 S2 Bq.
      destruct (G _ _ F1) as (a1 & A1 & B1 & Z1 & Q1), (G _ _ F2) as (a2 & A2 & B2 & Z2 & Q2).
      apply (HU k1 a1 k2 a2); congruence.
  Qed.

  (** *** Freeing bytes: the record of an object that loses a byte goes *)

  Definition free_all (ps : list ptr) (m : memory) : memory :=
    fold_left (fun m key => free_byte (ptr_to_int key) m) ps m.

  Lemma drop_find ps m : forall (al : Allocs) k r,
      IM.find k (drop_allocs_of ps m al) = Some r ->
      IM.find k al = Some r /\
      forall p b aid, In p ps -> IM.find (ptr_to_int p) m = Some (b, aid) ->
                 allocation_id_key aid <> Some k.
  Proof.
    unfold drop_allocs_of. induction ps as [| q ps IH]; intros al k r F; cbn [fold_left] in F.
    - split; [exact F | intros ? ? ? []].
    - apply IH in F as [F Hps]. unfold read_byte_raw_mem in F.
      destruct (IM.find (ptr_to_int q) m) as [[b0 aid0] |] eqn:Fq.
      + unfold drop_alloc in F. destruct (allocation_id_key aid0) as [k0 |] eqn:K0.
        * rewrite IP.F.remove_o in F. destruct (IP.F.eq_dec k0 k) as [-> | NE]; [discriminate F |].
          split; [exact F |]. intros p b aid [<- | IN] Fp; [| eauto].
          rewrite Fq in Fp. injection Fp as <- <-. rewrite K0. congruence.
        * split; [exact F |]. intros p b aid [<- | IN] Fp; [| eauto].
          rewrite Fq in Fp. injection Fp as <- <-. rewrite K0. discriminate.
      + split; [exact F |]. intros p b aid [<- | IN] Fp; [| eauto].
        rewrite Fq in Fp. discriminate Fp.
  Qed.

  Lemma free_all_some ps : forall m z c,
      IM.find z (free_all ps m) = Some c -> IM.find z m = Some c.
  Proof.
    unfold free_all. induction ps as [| q ps IH]; intros m z c F; cbn [fold_left] in F;
      [exact F |].
    apply IH in F. unfold free_byte, delete in F. rewrite IP.F.remove_o in F.
    destruct (IP.F.eq_dec (ptr_to_int q) z); [discriminate F | exact F].
  Qed.

  Lemma free_all_keep ps : forall m z,
      (forall p, In p ps -> ptr_to_int p <> z) -> IM.find z (free_all ps m) = IM.find z m.
  Proof.
    unfold free_all. induction ps as [| q ps IH]; intros m z H; cbn [fold_left]; [reflexivity |].
    rewrite IH by (intros; apply H; now right). unfold free_byte, delete.
    apply IP.F.remove_neq_o. apply H. now left.
  Qed.

  Lemma hits_dec (ps : list ptr) z :
    (exists p, In p ps /\ ptr_to_int p = z) \/ (forall p, In p ps -> ptr_to_int p <> z).
  Proof.
    induction ps as [| a ps IH]; [right; intros ? [] |].
    destruct (Z.eq_dec (ptr_to_int a) z) as [E | NE]; [left; exists a; split; [now left | exact E] |].
    destruct IH as [(p & IN & E) | N].
    - left. exists p. split; [now right | exact E].
    - right. intros p [<- | IN]; auto.
  Qed.

  Lemma minv_drop ps m h al :
    minv m h al -> minv (free_all ps m) h (drop_allocs_of ps m al).
  Proof.
    intros [HB HE HU]. split.
    - intros o r F i Hi. apply drop_find in F as [F Hps].
      destruct (HB o r F i Hi) as (b & aid & Fm & K). exists b, aid. split; [| exact K].
      destruct (hits_dec ps (ar_base r + i)%Z) as [(p & IN & E) | N].
      + exfalso. rewrite <- E in Fm. exact (Hps p b aid IN Fm K).
      + rewrite free_all_keep by exact N. exact Fm.
    - intros o r F Kd Sz. apply drop_find in F as [F _].
      destruct (HE o r F Kd Sz) as [N I]. split; [| exact I].
      destruct (IM.find (ar_base r) (free_all ps m)) as [c |] eqn:Fc; [| reflexivity].
      apply free_all_some in Fc. congruence.
    - intros o1 r1 o2 r2 F1 F2. apply drop_find in F1 as [F1 _]. apply drop_find in F2 as [F2 _].
      apply (HU o1 r1 o2 r2 F1 F2).
  Qed.

  (* [free]: after the bytes, the entry of the heap map and the record *)
  Lemma minv_free m h al m1 al1 o r :
    minv m h al -> minv m1 h al1 ->
    (forall k rk, IM.find k al1 = Some rk -> IM.find k al = Some rk) ->
    IM.find o al = Some r -> ar_kind r = AK_Heap ->
    minv m1 (IM.remove (ar_base r) h) (IM.remove o al1).
  Proof.
    intros [HB HE HU] [HB1 HE1 HU1] SUB Fo Kd.
    assert (G : forall k rk, IM.find k (IM.remove o al1) = Some rk ->
                        k <> o /\ IM.find k al1 = Some rk).
    { intros k rk F. rewrite IP.F.remove_o in F.
      destruct (IP.F.eq_dec o k); [discriminate F |]. split; [congruence | exact F]. }
    split.
    - intros k rk F. apply G in F as [_ F]. now apply HB1.
    - intros k rk F Kk Sk. apply G in F as [NE F].
      destruct (HE1 k rk F Kk Sk) as [N I]. split; [exact N |].
      apply IP.F.remove_neq_in_iff; [intros Bq | exact I].
      pose proof (SUB k rk F) as Fa.
      destruct (N.eq_dec (ar_size r) 0) as [Sz | Sz].
      + apply NE. apply (HU k rk o r Fa Fo Kk Sk Kd Sz). congruence.
      + destruct (HB o r Fo 0%Z) as (b & aid & Fm & _); [lia |].
        destruct (HE k rk Fa Kk Sk) as [Nn _]. rewrite Z.add_0_r, Bq in Fm. congruence.
    - intros k1 r1 k2 r2 F1 F2. apply G in F1 as [_ F1]. apply G in F2 as [_ F2].
      apply (HU1 _ _ _ _ F1 F2).
  Qed.

  (** *** A new object

      Its addresses hold no byte and are the start of no heap block;
      for a heap block that includes its first address even when it
      has no bytes ([footprint]). *)
  Lemma minv_allocate m h h' al z bytes aid kind :
    minv m h al ->
    (forall i, (0 <= i < Z.of_N (N.length bytes))%Z ->
          ~ IM.In (z + i)%Z m /\ ~ IM.In (z + i)%Z h) ->
    (kind = AK_Heap -> ~ IM.In z m /\ ~ IM.In z h) ->
    (forall k, IM.In k h -> IM.In k h') ->
    (kind = AK_Heap -> N.length bytes = 0%N -> IM.In z h') ->
    minv (add_all_index_acc (memory_bytes_to_bytes aid bytes) z m) h'
      (set_alloc aid (mkAllocRecord z (N.length bytes) kind true true false) al).
  Proof.
    intros [HB HE HU] FREE HP SUB EMP.
    set (l := memory_bytes_to_bytes aid bytes).
    assert (LEN : Z.of_nat (length l) = Z.of_N (N.length bytes)).
    { subst l. unfold memory_bytes_to_bytes. rewrite map_acc_eq, length_map, N_length_nat. lia. }
    assert (OUT : forall k c, IM.find k m = Some c -> IM.find k (add_all_index_acc l z m) = Some c).
    { intros k c F. rewrite add_all_out; [exact F |].
      destruct (Z_lt_dec k z); [now left |].
      destruct (Z_le_dec (z + Z.of_nat (length l)) k); [now right |].
      exfalso. destruct (FREE (k - z)%Z) as [NI _]; [lia |]. apply NI.
      replace (z + (k - z))%Z with k by lia. apply IP.F.in_find_iff. congruence. }
    assert (INR : forall i, (0 <= i < Z.of_N (N.length bytes))%Z ->
                       exists b, IM.find (z + i)%Z (add_all_index_acc l z m) = Some (b, aid)).
    { intros i Hi. destruct (@add_all_in _ l z m (z + i)%Z) as ([b a] & IN & F); [lia |].
      subst l. unfold memory_bytes_to_bytes in IN. rewrite map_acc_eq in IN.
      apply in_map_iff in IN as (b0 & E & _). injection E as <- <-. eauto. }
    assert (NONE : forall k, IM.In k h -> IM.find k m = None ->
                        IM.find k (add_all_index_acc l z m) = None).
    { intros k I N. rewrite add_all_out; [exact N |].
      destruct (Z_lt_dec k z); [now left |].
      destruct (Z_le_dec (z + Z.of_nat (length l)) k); [now right |].
      exfalso. destruct (FREE (k - z)%Z) as [_ NI]; [lia |]. apply NI.
      now replace (z + (k - z))%Z with k by lia. }
    assert (OLD : minv (add_all_index_acc l z m) h' al).
    { split.
      - intros o r F i Hi. destruct (HB o r F i Hi) as (b & a & Fm & K). eauto.
      - intros o r F Kd Sz. destruct (HE o r F Kd Sz) as [N I].
        split; [now apply NONE | now apply SUB].
      - exact HU. }
    unfold set_alloc. destruct (allocation_id_key aid) as [o |] eqn:Ko; [| exact OLD].
    destruct OLD as [HB' HE' HU']. split.
    - intros k r F i Hi. destruct (Z.eq_dec o k) as [<- | NE].
      + rewrite IP.F.add_eq_o in F by reflexivity. injection F as <-. cbn in *.
        destruct (INR i Hi) as [b Fb]. eauto.
      + rewrite IP.F.add_neq_o in F by exact NE. eauto.
    - intros k r F Kd Sz. destruct (Z.eq_dec o k) as [<- | NE].
      + rewrite IP.F.add_eq_o in F by reflexivity. injection F as <-. cbn in *.
        split; [| now apply EMP]. rewrite add_all_out by lia.
        destruct (HP Kd) as [NI _]. destruct (IM.find z m) eqn:Fz; [| reflexivity].
        exfalso. apply NI, IP.F.in_find_iff. congruence.
      + rewrite IP.F.add_neq_o in F by exact NE. eauto.
    - intros k1 r1 k2 r2 F1 F2 K1 S1 K2 S2 Bq.
      destruct (Z.eq_dec o k1) as [<- | NE1], (Z.eq_dec o k2) as [E2 | NE2].
      + exact E2.
      + rewrite IP.F.add_eq_o in F1 by reflexivity. injection F1 as <-.
        rewrite IP.F.add_neq_o in F2 by exact NE2. cbn in *.
        exfalso. destruct (HP K1) as [_ NI]. apply NI. rewrite Bq. apply (HE k2 r2 F2 K2 S2).
      + subst k2. rewrite IP.F.add_eq_o in F2 by reflexivity. injection F2 as <-.
        rewrite IP.F.add_neq_o in F1 by exact NE1. cbn in *.
        exfalso. destruct (HP K2) as [_ NI]. apply NI. rewrite <- Bq. apply (HE k1 r1 F1 K1 S1).
      + rewrite IP.F.add_neq_o in F1 by exact NE1. rewrite IP.F.add_neq_o in F2 by exact NE2.
        eapply HU; eauto.
  Qed.

  (* the bytes of an object are written again, with its id *)
  Lemma minv_fill m h al o r aid (bs : list memory_byte) :
    IM.find o al = Some r -> allocation_id_key aid = Some o ->
    (Z.of_nat (length bs) <= Z.of_N (ar_size r))%Z ->
    minv m h al ->
    minv (add_all_index_acc (memory_bytes_to_bytes aid bs) (ar_base r) m) h al.
  Proof.
    intros Fo Ko LE Inv. eapply minv_tags; [| exact Inv]. intros z. unfold key_at.
    set (l := memory_bytes_to_bytes aid bs).
    assert (LEN : length l = length bs).
    { subst l. unfold memory_bytes_to_bytes. now rewrite map_acc_eq, length_map. }
    destruct (Z_lt_dec z (ar_base r)); [now rewrite add_all_out by lia |].
    destruct (Z_le_dec (ar_base r + Z.of_nat (length l)) z); [now rewrite add_all_out by lia |].
    destruct (@add_all_in _ l (ar_base r) m z) as ([b a] & IN & F); [lia |]. rewrite F.
    subst l. unfold memory_bytes_to_bytes in IN. rewrite map_acc_eq in IN.
    apply in_map_iff in IN as (b0 & E & _). injection E as <- <-.
    destruct (@mi_bytes _ _ _ Inv o r Fo (z - ar_base r)%Z) as (b1 & aid1 & Fm & K1); [lia |].
    replace (ar_base r + (z - ar_base r))%Z with z in Fm by lia. rewrite Fm. cbn.
    congruence.
  Qed.

  (** ** The operations keep it *)

  Definition keeps {X} (m : memM X) : Prop :=
    forall σ, mem_inv σ -> holds (fun σ' (_ : X) => mem_inv σ') m σ.

  Lemma keeps_ret {X} (x : X) : keeps (Mret x).
  Proof. intros σ Inv. exact Inv. Qed.
  Lemma keeps_ub {X} s : keeps (Mub s : memM X).
  Proof. intros σ Inv. exact I. Qed.
  Lemma keeps_err {X} s : keeps (Merr s : memM X).
  Proof. intros σ Inv. exact I. Qed.
  Lemma keeps_oom {X} s : keeps (Moom s : memM X).
  Proof. intros σ Inv. exact I. Qed.
  Lemma keeps_lift {X} (c : EOU X) : keeps (lift c).
  Proof. intros σ Inv. apply holds_lift. auto. Qed.

  Lemma keeps_bind {X Y} (m : memM X) (k : X -> memM Y) :
    keeps m -> (forall x, keeps (k x)) -> keeps (memS_bind m k).
  Proof.
    intros Hm Hk σ Inv. eapply holds_bind; [| apply Hm, Inv].
    intros σ' x Inv'. apply Hk, Inv'.
  Qed.

  Lemma keeps_map_monad {X Y} (f : X -> memM Y) l :
    (forall x, keeps (f x)) -> keeps (map_monad f l).
  Proof.
    intros H. induction l as [| a l IH]; cbn; [apply keeps_ret |].
    apply keeps_bind; [apply H |]. intros y. apply keeps_bind; [exact IH |].
    intros ys. apply keeps_ret.
  Qed.

  Lemma keeps_map_monad_acc {X Y} (f : X -> memM Y) l :
    (forall x, keeps (f x)) -> keeps (map_monad_acc f l).
  Proof.
    intros H. unfold map_monad_acc. generalize (@nil Y) at 2.
    induction l as [| a l IH]; intros acc; cbn; [apply keeps_ret |].
    apply keeps_bind; [apply H |]. intros y. apply IH.
  Qed.

  Lemma keeps_loop_monad {X Y} (f : X -> memM Y) l :
    (forall x, keeps (f x)) -> keeps (loop_monad f l).
  Proof.
    intros H. induction l as [| a l IH]; cbn; [apply keeps_ret |].
    apply keeps_bind; [apply H |]. intros _. exact IH.
  Qed.

  Ltac inv_cbn := unfold mem_inv, state_mem, state_heap in *; cbn in *.

  (* the state is read, not written *)
  Ltac same_state Inv :=
    cbn;
    repeat (match goal with
            | |- context [match ?x with _ => _ end] => destruct x
            end; cbn);
    first [exact I | exact Inv].

  Lemma alloc_of_ptr_find p al aid r :
    alloc_of_ptr p al = Some (aid, r) ->
    exists o, allocation_id_key aid = Some o /\ IM.find o al = Some r.
  Proof.
    unfold alloc_of_ptr, lookup_alloc. destruct (prov_allocation_id _) as [a |]; [| discriminate].
    destruct (allocation_id_key a) as [o |] eqn:K; [| discriminate].
    destruct (IM.find o al) as [r0 |] eqn:F; cbn; [| discriminate].
    intros E. injection E as <- <-. eauto.
  Qed.

  Lemma minv_set_alloc_ptr m h al p aid r r' :
    alloc_of_ptr p al = Some (aid, r) ->
    ar_base r' = ar_base r -> ar_size r' = ar_size r -> ar_kind r' = ar_kind r ->
    minv m h al -> minv m h (set_alloc aid r' al).
  Proof.
    intros E B S K Inv. apply alloc_of_ptr_find in E as (o & Ko & Fo).
    unfold set_alloc. rewrite Ko. eapply minv_set_alloc; eauto.
  Qed.

  (** *** The primitives *)

  Lemma keeps_fresh_prov : keeps (fresh_prov tt).
  Proof. intros σ Inv a Ha. exact Inv. Qed.

  Lemma keeps_Inttoptr_prov : keeps Inttoptr_prov.
  Proof. intros σ Inv x. split; [exact Inv | intros v; exact Inv]. Qed.

  Lemma keeps_Read_byte p : keeps (Read_byte p).
  Proof.
    intros [[m fs h] pr al] Inv. unfold Read_byte, read_byte_raw, check_access, get_allocs.
    same_state Inv.
  Qed.

  Lemma keeps_Function_key p : keeps (Function_key p).
  Proof.
    intros [[m fs h] pr al] Inv. unfold Function_key, read_byte_raw, check_access, get_allocs.
    same_state Inv.
  Qed.

  Lemma keeps_Object_bounds p : keeps (Object_bounds p).
  Proof. intros [[m fs h] pr al] Inv. exact Inv. Qed.

  Lemma keeps_Mempush : keeps Mempush.
  Proof. intros [[m fs h] pr al] Inv. exact Inv. Qed.

  Lemma keeps_Write_byte p b : keeps (Write_byte p b).
  Proof.
    intros [[m fs h] pr al] Inv.
    unfold Write_byte, read_byte_raw, check_access, get_allocs, set_byte_raw, get_mem, upd_mem,
      app_mem. cbn.
    destruct (read_byte_raw_mem m (ptr_to_int p)) as [[b0 aid] |] eqn:R; cbn; [| exact I].
    destruct (access_allowed _ _); cbn; [| exact I].
    assert (G : minv (set_byte_raw_mem m (ptr_to_int p) (b, aid)) h al).
    { eapply minv_tags; [| exact Inv]. intros z. unfold key_at, set_byte_raw_mem, state_mem.
      cbn [state_memory_stack Memory_stack_memory].
      destruct (Z.eq_dec (ptr_to_int p) z) as [<- | NE].
      - rewrite IP.F.add_eq_o by reflexivity. unfold read_byte_raw_mem in R. rewrite R. reflexivity.
      - rewrite IP.F.add_neq_o by exact NE. reflexivity. }
    destruct (lookup_alloc aid al) as [r |]; cbn; [| exact G].
    destruct (ar_kind r); cbn; try exact I;
      destruct (ar_writable r); cbn; try exact I;
      destruct (ar_alive r); cbn; try exact I; exact G.
  Qed.

  Lemma keeps_Seal_object p : keeps (Seal_object p).
  Proof.
    intros [[m fs h] pr al] Inv. unfold Seal_object, get_allocs, app_allocs. cbn.
    destruct (alloc_of_ptr p al) as [[aid r] |] eqn:E; cbn; [| exact I].
    inv_cbn. eapply minv_set_alloc_ptr; eauto.
  Qed.

  Lemma keeps_Expose p : keeps (Expose p).
  Proof.
    intros [[m fs h] pr al] Inv. unfold Expose, get_allocs, app_allocs. cbn.
    destruct (alloc_of_ptr p al) as [[aid r] |] eqn:E; cbn; [| exact Inv].
    inv_cbn. eapply minv_set_alloc_ptr; eauto.
  Qed.

  Lemma poison_bytes_length n : length (generate_num_poison_bytes n) = N.to_nat n.
  Proof.
    unfold generate_num_poison_bytes, generate_num_poison_bytes_h.
    rewrite seq_map_acc_eq, length_map, Nseq_length, N_to_nat_safe_eq. reflexivity.
  Qed.

  Lemma keeps_Set_lifetime alive p : keeps (Set_lifetime alive p).
  Proof.
    intros [[m fs h] pr al] Inv. unfold Set_lifetime, get_allocs, app_allocs, app_mem. cbn.
    destruct (alloc_of_ptr p al) as [[aid r] |] eqn:E; cbn; [| exact I].
    destruct (ar_kind r) eqn:Kd; cbn; try exact I.
    destruct (ptr_to_int p =? ar_base r)%Z; cbn; [| exact I].
    inv_cbn. apply alloc_of_ptr_find in E as (o & Ko & Fo). unfold set_alloc. rewrite Ko.
    eapply (@minv_fill _ _ _ o
              (mkAllocRecord (ar_base r) (ar_size r) AK_Stack (ar_writable r) alive
                 (ar_exposed r))).
    - apply IP.F.add_eq_o. reflexivity.
    - exact Ko.
    - cbn. rewrite poison_bytes_length. lia.
    - eapply minv_set_alloc; [exact Fo | reflexivity | reflexivity | cbn; congruence | exact Inv].
  Qed.

  Lemma keeps_Mempop : keeps Mempop.
  Proof.
    intros [[m fs h] pr al] Inv.
    unfold Mempop, get_frame, get_frame_stack, app_frame_stack_eob, get_framestack,
      pop_frame_stack, upd_frame_stack, app_frame_stack, get_mem, app_allocs, app_mem. cbn.
    destruct fs as [f | fs f]; cbn; [exact I |]. inv_cbn. apply minv_drop. exact Inv.
  Qed.

  Lemma keeps_Free p : keeps (Free p).
  Proof.
    intros [[m fs h] pr al] Inv.
    unfold Free, free_block, get_allocs, get_heap, get_mem, app_allocs, app_mem, upd_heap,
      app_heap. cbn.
    destruct (alloc_of_ptr p al) as [[aid r] |] eqn:E; cbn; [| exact I].
    destruct (ar_kind r) eqn:Kd; cbn; try exact I.
    destruct (ptr_to_int p =? ar_base r)%Z eqn:B; cbn; [| exact I]. apply Z.eqb_eq in B.
    destruct (lookup (ptr_to_int p) h) as [blk |] eqn:L; cbn; [| exact I].
    apply alloc_of_ptr_find in E as (o & Ko & Fo). inv_cbn.
    unfold drop_alloc. rewrite Ko, B. unfold delete.
    eapply minv_free; [exact Inv | apply minv_drop; exact Inv | | exact Fo | exact Kd].
    intros k rk F. apply drop_find in F as [F _]. exact F.
  Qed.

  (** *** Allocation *)

  Lemma add_all_to_frame_mem ks : forall ms,
      Memory_stack_memory (add_all_to_frame ks ms) = Memory_stack_memory ms
      /\ Memory_stack_heap (add_all_to_frame ks ms) = Memory_stack_heap ms.
  Proof.
    unfold add_all_to_frame. induction ks as [| k ks IH]; intros ms; cbn [fold_left]; [auto |].
    destruct (IH (add_to_frame ms k)) as [-> ->]. destruct ms as [m [f | s f] h]; cbn; auto.
  Qed.

  Lemma add_with_in {A B} k (v : A) (def : A -> B) merge (h : IntMap B) x :
    IM.In x h -> IM.In x (add_with k v def merge h).
  Proof.
    intros H. unfold add_with, add. destruct (IM.find k h); apply IP.F.add_in_iff; auto.
  Qed.

  Lemma add_all_to_heap'_mem root ks : forall ms,
      Memory_stack_memory (add_all_to_heap' ms root ks) = Memory_stack_memory ms
      /\ forall k, IM.In k (Memory_stack_heap ms) ->
             IM.In k (Memory_stack_heap (add_all_to_heap' ms root ks)).
  Proof.
    unfold add_all_to_heap'. induction ks as [| a ks IH]; intros ms; cbn [fold_left]; [auto |].
    destruct (IH (add_to_heap ms root a)) as [-> SUB]. destruct ms as [m s h]; cbn.
    split; [reflexivity |]. intros k Hk. apply SUB. apply add_with_in. exact Hk.
  Qed.

  Lemma addr_free_le σ n n' align z :
    (n' <= n)%N -> addr_free σ n align z -> addr_free σ n' align z.
  Proof.
    intros LE [(P & A & F) (P2 & A2 & F2)].
    split; (split; [assumption |]; split; [assumption |]); intros i Hi; [apply F | apply F2]; lia.
  Qed.

  (* the object is put at a free address *)
  Lemma keeps_placed kind bytes align aid z σ :
    mem_inv σ ->
    addr_free σ (N.length bytes) align z ->
    (kind = AK_Heap -> addr_free σ 1 align z) ->
    holds (fun σ' (_ : ptr) => mem_inv σ')
      (ptr <- lift (int_to_ptr z (allocation_id_to_prov aid)) ;;
       ptrs <- lift (get_consecutive_ptrs ptr (N.length bytes));;
       add_block_of_kind kind aid ptr ptrs bytes;;
       app_allocs (set_alloc aid
                     (mkAllocRecord (ptr_to_int ptr) (N.length bytes) kind true true false));;
       ret ptr) σ.
  Proof.
    destruct σ as [[m fs h] pr al]. intros Inv [(_ & _ & Fm) (_ & _ & Fh)] HP.
    assert (HP' : kind = AK_Heap -> ~ IM.In z m /\ ~ IM.In z h).
    { intros K. destruct (HP K) as [(_ & _ & F1) (_ & _ & F2)].
      specialize (F1 0%Z ltac:(lia)). specialize (F2 0%Z ltac:(lia)).
      rewrite Z.add_0_r in F1, F2. split; [exact F1 | exact F2]. }
    assert (FREE : forall i, (0 <= i < Z.of_N (N.length bytes))%Z ->
                        ~ IM.In (z + i)%Z m /\ ~ IM.In (z + i)%Z h).
    { intros i Hi. split; [exact (Fm i Hi) | exact (Fh i Hi)]. }
    clear HP Fm Fh.
    destruct (int_to_ptr z (allocation_id_to_prov aid)) as [| | | q] eqn:IPq;
      cbn -[get_consecutive_ptrs]; try exact I.
    pose proof (ptr_to_int_int_to_ptr _ _ IPq) as Pq.
    destruct (get_consecutive_ptrs q (N.length bytes)) as [| | | ptrs] eqn:GC;
      cbn; try exact I.
    destruct kind;
      unfold add_block_of_kind, add_block_to_heap, add_block_to_stack, add_block,
        add_ptrs_to_frame, add_ptrs_to_heap, get_mem, upd_mem, app_mem, app_mem_stack,
        app_allocs; cbn.
    2: destruct ptrs as [| p0 ptrs]; cbn.
    all: inv_cbn; rewrite ?Pq.
    2: { apply minv_allocate with (h := h); auto.
         - intros k Hk. apply IP.F.add_in_iff. auto.
         - intros _ _. apply IP.F.add_in_iff. auto. }
    2: { pose proof (add_all_to_heap'_mem p0 ptrs) as Hh.
         match goal with
         | |- minv (Memory_stack_memory (fold_left ?f ptrs ?ms)) _ _ =>
             change (fold_left f ptrs ms) with (add_all_to_heap' ms p0 ptrs);
             destruct (Hh ms) as [E1 SUB]
         end.
         rewrite E1. cbn [Memory_stack_memory].
         apply minv_allocate with (h := h); auto.
         - intros k Hk. apply SUB. cbn [Memory_stack_heap]. apply add_with_in. exact Hk.
         - intros _ L0. rewrite L0 in GC. cbn in GC. discriminate GC. }
    all: match goal with
         | |- context [add_all_to_frame ?ks ?ms] =>
             pose proof (add_all_to_frame_mem ks) as Hf; destruct (Hf ms) as [E1 E2];
             rewrite E1, E2
         end;
      cbn [Memory_stack_memory Memory_stack_heap]; apply minv_allocate with (h := h); auto;
      intros; discriminate.
  Qed.

  Lemma place_alloc_holds kind size align σ :
    holds (fun σ' pl =>
             σ' = σ /\ match pl with
                      | Placed z => addr_free σ size align z
                                   /\ (kind = AK_Heap -> addr_free σ 1 align z)
                      | NoPlace => True
                      end)
      (place_alloc kind size align) σ.
  Proof.
    destruct kind; unfold place_alloc, place, next_key, Mnext_key; cbn.
    - destruct (size =? 0)%N; cbn.
      + intros a Ha. split; [reflexivity |]. split; [exact Ha | intros K; discriminate K].
      + intros [z |] Ha; cbn in *; [| auto]. destruct Ha as [Ha _].
        split; [reflexivity |]. split; [exact Ha | intros K; discriminate K].
    - intros [z |] Ha; cbn in *; [| auto]. destruct Ha as [Ha _].
      split; [reflexivity |]. split; [| intros _]; eapply addr_free_le; try exact Ha; lia.
    - intros a Ha. split; [reflexivity |]. split; [exact Ha | intros K; discriminate K].
    - intros a Ha. split; [reflexivity |]. split; [exact Ha | intros K; discriminate K].
  Qed.

  Lemma keeps_Allocate_bytes_with_pr kind bytes align pr :
    keeps (Allocate_bytes_with_pr kind bytes align pr).
  Proof.
    intros σ Inv. unfold Allocate_bytes_with_pr. cbv zeta.
    eapply holds_bind; [| apply place_alloc_holds].
    intros σ' pl [-> P]. destruct pl as [z |].
    - destruct P as [P1 P2]. apply keeps_placed with (align := align); assumption.
    - destruct kind; cbn; first [exact I | exact Inv].
  Qed.

  (** *** The handlers *)

  Ltac kp :=
    repeat first
      [ apply keeps_ret | apply keeps_ub | apply keeps_err | apply keeps_oom | apply keeps_lift
      | apply keeps_fresh_prov | apply keeps_Inttoptr_prov | apply keeps_Read_byte
      | apply keeps_Function_key | apply keeps_Object_bounds | apply keeps_Mempush
      | apply keeps_Write_byte | apply keeps_Seal_object | apply keeps_Expose
      | apply keeps_Set_lifetime | apply keeps_Mempop | apply keeps_Free
      | apply keeps_Allocate_bytes_with_pr
      | apply keeps_map_monad; intros ?
      | apply keeps_map_monad_acc; intros ?
      | apply keeps_loop_monad; intros ?
      | match goal with |- keeps (match ?x with _ => _ end) => destruct x end
      | progress (unfold allocate_dtyp, allocate_bytes, read_dvalue, read_bytes, write_dvalue,
                   write_bytes, convert_impure, convert_impure_base, expose_by,
                   assert_inttoptr_types_ok, assert_ptrtoint_types_ok, handle_memcpy,
                   handle_memmove, handle_memtransfer, handle_memset, handle_malloc,
                   handle_free, handle_lifetime, mem_at_sig, memcpy, memmove, memset;
                 cbv zeta)
      | apply keeps_bind; [| intros ?] ].

  Theorem handle_memoryM_keeps T (e : MemoryE T) : keeps (handle_memoryM e).
  Proof. unfold handle_memoryM. destruct e; kp. Qed.

  Theorem handle_intrinsicM_keeps T (e : IntrinsicE T) : keeps (handle_intrinsicM e).
  Proof. unfold handle_intrinsicM. destruct e. cbv zeta. kp. Qed.

End MemoryInvariant.
