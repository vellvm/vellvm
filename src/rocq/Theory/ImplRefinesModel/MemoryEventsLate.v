(** * The events of the memory, for the implementation

    After the resolution of its pointer, the implementation's
    computation for an event of the memory against the model's, one
    event at a time, at the angel's world (AngelWorld.v).  Where the
    source's pointer may not access what is at its address the source
    has undefined behaviour, whatever the target does ([dies]). *)

From Stdlib Require Import List ZArith String Lia Bool.
From ITree Require Import Basics.HeterogeneousRelations.
From CTree Require Import CTree Eq Eq.WSim Interp.Fold.
From Vellvm Require Import
  Utils Syntax Params EOU DynamicValues MemoryBytes IntMaps
  Semantics.LLVMEvents Semantics.Interfaces.Memory
  Semantics.Implementations.Memory Semantics.Handlers.Memory Semantics.Handlers.MemoryLate
  Theory.EOURel Theory.ValueRefinement Theory.BytesMonotone Theory.PointerRefinement
  Theory.DenotationRelations
  Theory.MemoryBytesFacts Theory.MemRel.MemRel Theory.MemRel.MemRelModel Theory.MemoryMonotone
  Theory.MemIntrinsicsMonotone Semantics.VellvmIntegers Semantics.IntrinsicsDefinitions
  Theory.OperationMonotone Theory.OperationFailure Theory.OperationTyped Semantics.Operations.
From Vellvm Require Import Semantics.Handlers Semantics.InterpretationStack Semantics.TopLevel
  Theory.HandlersMonotone.
From Vellvm Require Import Theory.WSimK.WSimK.
From Vellvm Require Import Theory.World Theory.DenotationRelations Theory.DenotationRules Theory.HandlersMonotone Theory.TopLevelMonotone.
From Vellvm Require Import
  Theory.ImplRefinesModel.ProvenanceLaws
  Theory.ImplRefinesModel.LateRel
  Theory.ImplRefinesModel.HandlersLate
  Theory.ImplRefinesModel.HeapObject.
From Vellvm Require Import
  Theory.ImplRefinesModel.AngelWorld
  Theory.ImplRefinesModel.LockstepMemory.

Import ListNotations.

Existing Instance MemoryModelStateV.
Existing Instance MemoryModelPrimitivesV.

Section MemoryEventsLate.
  Context {Pa : Params}.
  Context {PL : ProvenanceLaws (P := PROV)}.

  (** ** An access through a pointer that may not access

      The second case of [resolve_spec]: the source's pointer may not
      access what is at its address.  The first thing an access does
      with its operand is check the byte at that address, so the source
      has undefined behaviour ([dies]), whatever the target does. *)

  Inductive dies {X} (σ : State) : memM X -> Prop :=
  | dies_ub s : dies σ (Mub s)
  | dies_err s : dies σ (Merr s)
  | dies_get k : dies σ (k σ) -> dies σ (Mget k).

  Lemma dies_late {X1 X2} (Φ : State -> Candidates -> X1 -> State -> X2 -> Prop)
    (m' : memM X1) σ' tb (m : memM X2) σ :
    dies σ m -> late_rel Φ m' σ' tb m σ.
  Proof.
    induction 1; [apply LR_ub | apply LR_err | now apply LR_get_r].
  Qed.

  Lemma dies_bind {X Y} σ (m : memM X) (k : X -> memM Y) :
    dies σ m -> dies σ (memS_bind m k).
  Proof. induction 1; cbn; constructor; auto. Qed.

  Lemma Read_byte_dies σ p : dead σ p -> dies σ (Read_byte p).
  Proof.
    intros D. unfold Read_byte, read_byte_raw. cbn. constructor. cbn.
    unfold dead, state_mem in D.
    destruct (read_byte_raw_mem (Memory_stack_memory (state_memory_stack σ)) (ptr_to_int p))
      as [[b aid] |] eqn:R; cbn; [| constructor].
    unfold check_access. rewrite (D b aid eq_refl). cbn. constructor.
  Qed.

  (* the pointers of a block that is not empty start with the pointer *)
  Lemma map_monad_acc_head {A B} (f : A -> EOU B) a l r :
    map_monad_acc f (a :: l) = ret r -> exists b bs, f a = ret b /\ r = b :: bs.
  Proof.
    unfold map_monad_acc.
    assert (G : forall l acc r,
               (fix loop acc l := match l with
                                  | [] => ret (rev_append acc [])
                                  | a :: l' => b <- f a;; loop (b :: acc) l'
                                  end) acc l = ret r ->
               exists bs, r = rev_append acc bs).
    { induction l0 as [| x xs IH]; intros acc r0 H.
      - cbn in H. injection H as <-. now exists [].
      - cbn in H. destruct (f x) as [| | | b] eqn:E; cbn in H; try discriminate H.
        destruct (IH _ _ H) as [bs ->]. exists (b :: bs). reflexivity. }
    cbn. destruct (f a) as [| | | b] eqn:E; cbn; try discriminate.
    intros H. destruct (G _ _ _ H) as [bs ->]. exists b, bs. split; reflexivity.
  Qed.

  Lemma consecutive_head p n l :
    (0 < n)%N -> get_consecutive_ptrs p n = ret l ->
    exists p0 rest, l = p0 :: rest
               /\ ptr_to_int p0 = ptr_to_int p /\ ptr_provenance p0 = ptr_provenance p.
  Proof.
    intros POS. unfold get_consecutive_ptrs, intptr_seq.
    rewrite seq_map_monad_acc_eq, N_to_nat_safe_eq.
    destruct (N.to_nat n) as [| k] eqn:E; [lia |]. cbn [Nseq map_monad].
    unfold Basics.compose at 1. cbn [Z.of_N]. rewrite from_Z_0. cbn.
    destruct (map_monad _ _) as [| | | ixs]; cbn; try discriminate.
    intros H. apply map_monad_acc_head in H as (p0 & rest & H0 & ->).
    exists p0, rest. split; [reflexivity |]. unfold ptr_byte_offset in H0.
    rewrite to_Z_0, Z.mul_0_r, Z.add_0_r in H0.
    split; [exact (ptr_to_int_int_to_ptr _ _ H0) | exact (int_to_ptr_provenance _ _ H0)].
  Qed.

  Lemma get_consecutive_ptrs_zero p : get_consecutive_ptrs p 0 = ret [].
  Proof. reflexivity. Qed.

  (* at one address the two sides fail together, whatever the provenances *)
  Lemma int_to_ptr_any z pr' pr :
    eou_rel (fun _ _ : ptr => True) (int_to_ptr z pr') (int_to_ptr z pr).
  Proof.
    destruct (int_to_ptr_no_ub_err z pr') as [U' N'].
    destruct (int_to_ptr z pr') as [| | | a'] eqn:E'; cbn in U', N'; try tauto; try (constructor; fail).
    edestruct int_to_ptr_between with (x := z) (p := pr) as [a Ea]; [exact E' | exact E' | lia |].
    rewrite Ea. constructor. exact I.
  Qed.

  Lemma get_consecutive_ptrs_any p' p n :
    ptr_to_int p' = ptr_to_int p ->
    eou_rel (fun _ _ => True) (get_consecutive_ptrs p' n) (get_consecutive_ptrs p n).
  Proof.
    intros A. unfold get_consecutive_ptrs.
    eapply eou_rel_bind; [apply eou_rel_refl |]. intros ixs ? <-.
    eapply eou_rel_mono; [| eapply eou_rel_map_monad_acc2 with (RB := fun _ _ => True);
                             [apply Forall2_refl_eq |]].
    - auto.
    - intros ix ? <-. unfold ptr_byte_offset. rewrite A. apply int_to_ptr_any.
  Qed.

  Lemma read_bytes_dead {X1 X2} (Φ : State -> Candidates -> X1 -> State -> X2 -> Prop)
    σ' tb σ q p n (k' : list memory_byte -> memM X1) (k : list memory_byte -> memM X2) :
    ptr_to_int q = ptr_to_int p -> dead σ p -> (0 < n)%N ->
    late_rel Φ (memS_bind (read_bytes q n) k') σ' tb (memS_bind (read_bytes p n) k) σ.
  Proof.
    intros A D POS. unfold read_bytes.
    pose proof (@get_consecutive_ptrs_any q p n A) as R.
    destruct (get_consecutive_ptrs p n) as [| | | l] eqn:EP;
      inversion R as [l' ? _ EQ' | | |]; subst; cbn;
      try apply LR_ub; try apply LR_err; try apply LR_oom.
    destruct (@consecutive_head p n _ POS EP) as (p0 & rest & -> & A0 & P0).
    apply dies_late, dies_bind. unfold map_monad_acc. cbn -[Read_byte].
    apply dies_bind, Read_byte_dies.
    intros b aid Rd. rewrite A0, P0 in *. exact (D b aid Rd).
  Qed.

  (** ** The events of the memory, for the implementation

      One by one: the implementation's computation for the event after
      the resolution, against the model's. *)

  Definition late_postA (w : answers) {X Y} (RA : answers -> X -> Y -> Prop)
    : State -> Candidates -> X -> State -> Y -> Prop :=
    fun σ1 tb x1 σ2 x2 => exists w', ext_ans w w' /\ SRL w' (σ1, tb) σ2 /\ RA w' x1 x2.

  Lemma Load_late w t a' a σ' tb σ :
    SRL w (σ', tb) σ -> dvalue_refine (ptr_relK w) a' a ->
    late_rel (late_postA w (fun w' => test_at (ptr_relK w') t))
      (handle_memoryM (fst (resolve_memory tb σ' (Load t a')))) σ'
      (snd (resolve_memory tb σ' (Load t a')))
      (handle_memoryM (Load t a)) σ.
  Proof.
    intros [HS OK] Ha. cbn [fst snd] in *.
    cbn [handle_memoryM]. destruct a as [[] | |]; try apply LR_ub.
    assert (PI : exists p', a' = DVALUE_Base (DVALUE_Pointer p') /\ ptr_relK w p' p).
    { inversion Ha as [| b' b Hb | |]; subst. inversion Hb; subst. eauto. }
    destruct PI as (p' & -> & Hp).
    cbn [resolve_memory resolve_dv].
    pose proof (@resolve_spec _ _ w (0 <? store_size_dtyp t)%N tb σ' σ p' p HS OK Hp) as (A & TB & C).
    destruct (resolve (0 <? store_size_dtyp t)%N tb σ' p') as [q tb1]. cbn [fst snd] in *. cbn [handle_memoryM].
    destruct C as [[ACC OK1] | D].
    - eapply late_rel_mono;
        [| eapply lock_late with (RS := SRa w);
           [intros; eapply SRa_choices; eauto | apply lk_read_dvalue; exact ACC | exact HS]].
      intros σ1 tb2 x1 σ2 x2 (HS1 & -> & (R & T1 & T2)). exists w.
      split; [apply ext_ans_refl |]. split; [split; assumption |]. split; auto.
    - destruct (N.ltb_spec 0 (store_size_dtyp t)) as [POS | Z0].
      + unfold read_dvalue. now apply read_bytes_dead.
      + rewrite (TB eq_refl). assert (E0 : store_size_dtyp t = 0%N) by lia.
        unfold read_dvalue, read_bytes. rewrite !E0, !get_consecutive_ptrs_zero. cbn.
        destruct (read_memory_bytes [] t) as [| | | x]; cbn;
          try apply LR_ub; try apply LR_err; try apply LR_oom.
        apply LR_ret. exists w. split; [apply ext_ans_refl |]. split; [split; assumption |].
        split; [apply dvalue_refine_refl, ptr_relK_refl | auto].
  Qed.

  Lemma Write_byte_dies σ p b : dead σ p -> dies σ (Write_byte p b).
  Proof.
    intros D. unfold Write_byte, read_byte_raw. cbn. constructor. cbn.
    unfold dead, state_mem in D.
    destruct (read_byte_raw_mem (Memory_stack_memory (state_memory_stack σ)) (ptr_to_int p))
      as [[b0 aid] |] eqn:R; cbn; [| constructor].
    unfold check_access. rewrite (D b0 aid eq_refl). cbn. constructor.
  Qed.

  Lemma Function_key_dies σ p : dead σ p -> dies σ (Function_key p).
  Proof.
    intros D. unfold Function_key, read_byte_raw. cbn. constructor. cbn.
    unfold dead, state_mem in D.
    destruct (read_byte_raw_mem (Memory_stack_memory (state_memory_stack σ)) (ptr_to_int p))
      as [[b0 aid] |] eqn:R; cbn; [| constructor].
    unfold check_access. rewrite (D b0 aid eq_refl). cbn. constructor.
  Qed.

  Lemma write_bytes_dead (Φ : State -> Candidates -> unit -> State -> unit -> Prop)
    σ' tb σ q p bs' b bs :
    ptr_to_int q = ptr_to_int p -> dead σ p -> N.length bs' = N.length (b :: bs) ->
    late_rel Φ (write_bytes q bs') σ' tb (write_bytes p (b :: bs)) σ.
  Proof.
    intros A D LEN. unfold write_bytes. rewrite LEN.
    pose proof (@get_consecutive_ptrs_any q p (N.length (b :: bs)) A) as R.
    destruct (get_consecutive_ptrs p (N.length (b :: bs))) as [| | | l] eqn:EP;
      inversion R as [l' ? _ EQ' | | |]; subst; cbn;
      try apply LR_ub; try apply LR_err; try apply LR_oom.
    assert (POS : (0 < N.length (b :: bs))%N).
    { unfold N.length. cbn [N.length_h].
      assert (G : forall (l : list memory_byte) acc, (acc <= N.length_h l acc)%N).
      { induction l0 as [| x xs IH]; intros acc; cbn [N.length_h]; [lia |].
        specialize (IH (1 + acc)%N). lia. }
      specialize (G bs (1 + 0)%N). lia. }
    destruct (@consecutive_head p _ _ POS EP) as (p0 & rest & -> & A0 & P0).
    apply dies_late. rewrite zip_acc_eq. cbn [zip loop_monad].
    refine (@dies_bind _ _ σ (Write_byte p0 b) _ _). apply Write_byte_dies.
    intros b0 aid Rd. rewrite A0, P0 in *. exact (D b0 aid Rd).
  Qed.

  (* the value stored is of the type on the two sides, as the question
     of the event asks (notes/series-x-design-log.md, entry 14) *)
  Lemma Store_late w t a' a v' v σ' tb σ :
    SRL w (σ', tb) σ -> dvalue_refine (ptr_relK w) a' a ->
    dvalue_refine_at (ptr_relK w) t v' v ->
    late_rel (late_postA w (fun _ (_ _ : unit) => True))
      (handle_memoryM (fst (resolve_memory tb σ' (Store t a' v')))) σ'
      (snd (resolve_memory tb σ' (Store t a' v')))
      (handle_memoryM (Store t a v)) σ.
  Proof.
    intros [HS OK] Ha Hv. cbn [fst snd] in *.
    cbn [handle_memoryM]. destruct a as [[] | |]; try apply LR_ub.
    assert (PI : exists p', a' = DVALUE_Base (DVALUE_Pointer p') /\ ptr_relK w p' p).
    { inversion Ha as [| b' b Hb | |]; subst. inversion Hb; subst. eauto. }
    destruct PI as (p' & -> & Hp).
    cbn [resolve_memory resolve_dv].
    pose proof (@resolve_spec _ _ w (0 <? store_size_dtyp t)%N tb σ' σ p' p HS OK Hp) as (A & TB & C).
    destruct (resolve (0 <? store_size_dtyp t)%N tb σ' p') as [q tb1]. cbn [fst snd] in *.
    cbn [handle_memoryM].
    destruct C as [[ACC OK1] | D].
    - eapply late_rel_mono;
        [| eapply lock_late with (RS := SRa w);
           [intros; eapply SRa_choices; eauto | apply lk_write_dvalue; eassumption | exact HS]].
      intros σ1 tb2 [] σ2 [] (HS1 & -> & _). exists w.
      split; [apply ext_ans_refl |]. split; [split; assumption | exact I].
    - unfold write_dvalue.
      destruct (dvalue_to_memory_bytes_ret None (proj2 (proj2 Hv))) as [bs E].
      pose proof (dvalue_to_memory_bytes_mono None Hv) as M. rewrite E in *.
      pose proof (@dvalue_to_memory_bytes_sizeof _ _ _ None _ (proj2 (proj2 Hv)) E) as SZ.
      inversion M as [bs' ? F | | |]; subst; cbn; [| apply LR_oom].
      destruct bs as [| b bs].
      + (* nothing to write *)
        inversion F; subst. cbn in SZ.
        assert (TB' : tb1 = tb).
        { apply TB. apply N.ltb_ge. rewrite <- SZ. reflexivity. }
        subst tb1. unfold write_bytes. cbn.
        apply LR_ret. exists w. split; [apply ext_ans_refl |]. split; [split; assumption | exact I].
      + apply write_bytes_dead; [exact A | exact D | exact (Forall2_length_N F)].
  Qed.

  Lemma Callee_late w a' a σ' tb σ :
    SRL w (σ', tb) σ -> dvalue_refine (ptr_relK w) a' a ->
    late_rel (late_postA w (fun _ => @Logic.eq Z))
      (handle_memoryM (fst (resolve_memory tb σ' (Callee a')))) σ'
      (snd (resolve_memory tb σ' (Callee a')))
      (handle_memoryM (Callee a)) σ.
  Proof.
    intros [HS OK] Ha. cbn [fst snd] in *.
    cbn [handle_memoryM]. destruct a as [[] | |]; try apply LR_ub.
    assert (PI : exists p', a' = DVALUE_Base (DVALUE_Pointer p') /\ ptr_relK w p' p).
    { inversion Ha as [| b' b Hb | |]; subst. inversion Hb; subst. eauto. }
    destruct PI as (p' & -> & Hp).
    cbn [resolve_memory resolve_dv].
    pose proof (@resolve_spec _ _ w true tb σ' σ p' p HS OK Hp) as (A & TB & C).
    destruct (resolve true tb σ' p') as [q tb1]. cbn [fst snd] in *. cbn [handle_memoryM].
    destruct C as [[ACC OK1] | D].
    - eapply late_rel_mono;
        [| eapply lock_late with (RS := SRa w);
           [intros; eapply SRa_choices; eauto | apply lk_Function_key; exact ACC | exact HS]].
      intros σ1 tb2 x1 σ2 x2 (HS1 & -> & EQ). exists w.
      split; [apply ext_ans_refl |]. split; [split; assumption | exact EQ].
    - apply dies_late, Function_key_dies, D.
  Qed.

  (* the events with no address operand: the table stays *)
  Lemma lock_late_same {X} (RA : X -> X -> Prop) w (m' m : memM X) σ' tb σ :
    SRL w (σ', tb) σ -> lock (SRa w) RA m' m ->
    late_rel (late_postA w (fun _ => RA)) m' σ' tb m σ.
  Proof.
    intros [HS OK] L.
    eapply late_rel_mono;
      [| eapply lock_late with (RS := SRa w);
         [intros; eapply SRa_choices; eauto | exact L | exact HS]].
    intros σ1 tb2 x1 σ2 x2 (HS1 & -> & R). exists w.
    split; [apply ext_ans_refl |]. split; [split; assumption | exact R].
  Qed.

  Lemma MemPush_late w σ' tb σ :
    SRL w (σ', tb) σ ->
    late_rel (late_postA w (fun _ (_ _ : unit) => True))
      (handle_memoryM MemPush) σ' tb (handle_memoryM MemPush) σ.
  Proof. intros H. eapply lock_late_same; [exact H | apply lk_Mempush]. Qed.

  Lemma MemPop_late w σ' tb σ :
    SRL w (σ', tb) σ ->
    late_rel (late_postA w (fun _ (_ _ : unit) => True))
      (handle_memoryM MemPop) σ' tb (handle_memoryM MemPop) σ.
  Proof. intros H. eapply lock_late_same; [exact H | apply lk_Mempop]. Qed.

  Lemma Alloca_late w k t n al σ' tb σ :
    SRL w (σ', tb) σ ->
    late_rel (late_postA w (fun _ => @Logic.eq dvalue))
      (handle_memoryM (Alloca k t n al)) σ' tb (handle_memoryM (Alloca k t n al)) σ.
  Proof.
    intros [HS OK]. cbn [fst snd] in HS, OK. cbn [handle_memoryM].
    eapply late_rel_bind; [apply allocate_dtyp_late; exact HS |].
    intros s1 tb1 p' s2 p (HS1 & -> & ->). apply LR_ret. exists w.
    split; [apply ext_ans_refl |]. split; [split; assumption | reflexivity].
  Qed.
End MemoryEventsLate.
