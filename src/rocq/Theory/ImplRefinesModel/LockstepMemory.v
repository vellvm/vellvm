(** * The operations of the memory that do the same on the two sides

    The model's operations are run on both sides, by the
    implementation and by the model.  At one world of the angel
    (AngelWorld.v) most of them are lockstep ([lk]): none asks the
    angel, so the world stays.  Allocation, frames, freeing a block and
    the accesses. *)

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
  Theory.ImplRefinesModel.AngelWorld.

Import ListNotations.

Existing Instance MemoryModelStateV.
Existing Instance MemoryModelPrimitivesV.

Section LockstepMemory.
  Context {Pa : Params}.
  Context {PL : ProvenanceLaws (P := PROV)}.

  (** ** The operations that do the same on the two sides

      At one world: none of these asks the angel, so the world stays.
      The port of the lockstep part of Theory/MemoryMonotone.v. *)
  Section AtWorld.
  Variable w : answers.

  Abbreviation lk := (lock (S1 := State) (S2 := State) (A1 := ptr) (A2 := ptr) (P := provenance) (SRa w)).
  Lemma SRa_choices c σ' σ a :
    SRa w σ' σ -> choice_ok c σ' a -> choice_ok c σ a /\ SRa w (choice_upd c a σ') (choice_upd c a σ).
  Proof.
    intros H Ha.
    assert (AF : forall size align z, addr_free σ' size align z -> addr_free σ size align z).
    { intros size align z [KM KH]. split.
      - exact (key_ok_refine (proj1 (sa_mem H)) KM).
      - unfold state_heap in *. now rewrite <- (sa_heap H). }
    destruct c as [size align | pk size align |]; cbn in *.
    - split; [now apply AF | exact H].
    - split; [| exact H]. destruct a as [z |]; cbn in *; [| exact I].
      destruct Ha as [K O]. split; [now apply AF | exact O].
    - destruct H as [M F Hp A P C4 C5]. split.
      + destruct P as [E | LT]; [now rewrite E | eapply provenance_lt_trans; eauto].
      + constructor; cbn; auto.
        * intros v p Hv Hk LT.
          eapply C4; [exact Hv | exact Hk |]. eapply provenance_lt_trans; eauto.
        * eapply alloc_inv_grow; eauto.
  Qed.

  Ltac mbind := eapply lock_bind.

  Lemma lk_read {X} (f : State -> X) (R : X -> X -> Prop) :
    (forall σ' σ, (SRa w) σ' σ -> R (f σ') (f σ)) ->
    lk R (s <- get ;; ret (f s)) (s <- get ;; ret (f s)).
  Proof. intros H. mbind; [apply lock_get |]. intros σ' σ Hσ. constructor. auto. Qed.

  Lemma lk_app (f' f : State -> State) :
    (forall σ' σ, (SRa w) σ' σ -> (SRa w) (f' σ') (f σ)) ->
    lk (fun _ _ : unit => True) (s <- get ;; put (f' s)) (s <- get ;; put (f s)).
  Proof.
    intros H. mbind; [apply lock_get |]. intros σ' σ Hσ. apply lock_put. auto.
  Qed.

  Lemma lk_get_mem : lk (mem_relK w) get_mem get_mem.
  Proof. apply lk_read. intros σ' σ H. exact (sa_mem H). Qed.

  Lemma lk_get_allocs : lk allocs_refine get_allocs get_allocs.
  Proof. apply lk_read. intros σ' σ H. exact (sa_allocs H). Qed.

  Lemma lk_get_heap : lk Logic.eq get_heap get_heap.
  Proof. apply lk_read. intros σ' σ H. exact (sa_heap H). Qed.

  Lemma lk_get_frame_stack : lk Logic.eq get_frame_stack get_frame_stack.
  Proof. apply lk_read. intros σ' σ H. exact (sa_frames H). Qed.

  Lemma lk_get_framestack : lk Logic.eq get_framestack get_framestack.
  Proof. apply lk_read. intros σ' σ H. exact (sa_frames H). Qed.

  Lemma lk_app_mem f' f :
    (forall m' m, (mem_relK w) m' m -> (mem_relK w) (f' m') (f m)) ->
    lk (fun _ _ : unit => True) (app_mem f') (app_mem f).
  Proof.
    intros H. apply lk_app. intros σ' σ [M F Hp A P C4 C5]. constructor; cbn; auto.
  Qed.

  Lemma lk_app_allocs f' f :
    (forall al' al, allocs_refine al' al -> allocs_refine (f' al') (f al)) ->
    (forall (al : Allocs) k r, IM.find k (f' al) = Some r ->
        exists r0, IM.find k al = Some r0 /\ (ar_exposed r0 = true -> ar_exposed r = true)) ->
    lk (fun _ _ : unit => True) (app_allocs f') (app_allocs f).
  Proof.
    intros H K. apply lk_app. intros σ' σ [M F Hp A P C4 C5]. constructor; cbn; auto.
    eapply alloc_inv_keeps; [apply K | exact C5].
  Qed.

  Lemma lk_app_heap f : lk (fun _ _ : unit => True) (app_heap f) (app_heap f).
  Proof.
    apply lk_app. intros σ' σ [M F Hp A P C4 C5]. constructor; cbn; auto. now f_equal.
  Qed.

  Lemma lk_app_frame_stack f :
    lk (fun _ _ : unit => True) (app_frame_stack f) (app_frame_stack f).
  Proof.
    apply lk_app. intros σ' σ [M F Hp A P C4 C5]. constructor; cbn; auto. now f_equal.
  Qed.


  Lemma lk_app_mem_stack f :
    frames_only f -> lk (fun _ _ : unit => True) (app_mem_stack f) (app_mem_stack f).
  Proof.
    intros H. apply lk_app.
    intros [[m1 s1 h1] p1 a1] [[m2 s2 h2] p2 a2] [M F Hp A P C4 C5]; cbn in *. subst.
    destruct (H m1 m2 s2 h2) as (s3 & h3 & E1 & E2).
    constructor; cbn; auto; rewrite E1, E2; auto.
  Qed.

  Abbreviation byte_ok := (fun b' b : memory_byte => byte_refine (ptr_relK w) b' b /\ memory_byte_wf b).

  Lemma lk_read_byte_raw p' p msg' msg :
    ptr_to_int p' = ptr_to_int p ->
    lk (fun c' c => (cell_relK w) c' c /\ memory_byte_wf (fst c))
       (read_byte_raw p' msg') (read_byte_raw p msg).
  Proof.
    intros EA. unfold read_byte_raw, read_byte_raw_mem. rewrite EA. mbind; [apply lock_get |].
    intros σ' σ H. cbn. destruct (sa_mem H) as [M W].
    pose proof (IM_Refine_lookup _ _ _ M (ptr_to_int p)) as L. unfold lookup in L.
    destruct (IM.find (ptr_to_int p) (Memory_stack_memory (state_memory_stack σ))) as [[b aid] |] eqn:E;
      inversion L as [| c' ? HC]; subst; constructor.
    split; [exact HC | eapply W; exact E].
  Qed.

  Lemma lk_set_byte_raw addr b' b aid :
    byte_refine (ptr_relK w) b' b -> memory_byte_wf b -> allocation_id_key aid <> None ->
    lk (fun _ _ : unit => True) (set_byte_raw addr (b', aid)) (set_byte_raw addr (b, aid)).
  Proof.
    intros Hb Wb Ky. unfold set_byte_raw. mbind; [apply lk_get_mem |].
    intros m' m [M W]. apply lk_app_mem. intros _ _ _. unfold set_byte_raw_mem. split.
    - apply IM_Refine_add; [exact M | repeat split; auto].
    - now apply mem_wf_add.
  Qed.

  Lemma lk_lift_same {X} (c : EOU X) : lk Logic.eq (lift c) (lift c).
  Proof. apply lock_lift, eou_rel_refl. Qed.

  Lemma poison_byte_ok : byte_ok poison_memory_byte poison_memory_byte.
  Proof. split; [apply byte_refine_poison |]; reflexivity. Qed.

  Lemma poison_bytes_ok n :
    Forall2 byte_ok (generate_num_poison_bytes n) (generate_num_poison_bytes n).
  Proof.
    unfold generate_num_poison_bytes, generate_num_poison_bytes_h.
    rewrite seq_map_acc_eq. generalize 0%N.
    induction (N_to_nat_safe n) as [| k IH]; intros s; cbn [Nseq map]; constructor;
      [apply poison_byte_ok | apply IH].
  Qed.

  Lemma cellsK aid (bs' bs : list memory_byte) :
    allocation_id_key aid <> None -> Forall2 byte_ok bs' bs ->
    Forall2 (cell_relK w) (memory_bytes_to_bytes aid bs') (memory_bytes_to_bytes aid bs)
    /\ Forall (fun c : byte => memory_byte_wf (fst c)) (memory_bytes_to_bytes aid bs).
  Proof.
    intros Ky H. unfold memory_bytes_to_bytes. rewrite !map_acc_eq.
    induction H as [| b' b ? ? [Hb Wb] _ [IH1 IH2]]; split; cbn; constructor; auto.
    repeat split; auto.
  Qed.

  Lemma memrelK_add_all aid bs' bs z m' m :
    allocation_id_key aid <> None -> Forall2 byte_ok bs' bs -> (mem_relK w) m' m ->
    (mem_relK w) (add_all_index_acc (memory_bytes_to_bytes aid bs') z m')
               (add_all_index_acc (memory_bytes_to_bytes aid bs) z m).
  Proof.
    intros Ky H [M W]. destruct (@cellsK aid _ _ Ky H) as [C CW]. split.
    - now apply IM_Refine_add_all_index_acc.
    - now apply mem_wf_add_all.
  Qed.

  Lemma lk_add_block aid p ptrs bs' bs :
    allocation_id_key aid <> None -> Forall2 byte_ok bs' bs ->
    lk (fun _ _ : unit => True) (add_block aid p ptrs bs') (add_block aid p ptrs bs).
  Proof.
    intros Ky H. unfold add_block. mbind; [apply lk_get_mem |]. intros m' m M.
    apply lk_app_mem. intros _ _ _. now apply memrelK_add_all.
  Qed.

  Lemma lk_place_alloc kind size align :
    lk Logic.eq (place_alloc kind size align) (place_alloc kind size align).
  Proof.
    unfold place_alloc.
    destruct kind; [destruct (_ =? 0)%N | | |];
      first [ apply lock_place
            | mbind; [apply lock_next_key |]; intros a1 a2 ->; constructor; reflexivity ].
  Qed.

  (** ** Allocation

      The record of the new object is added under the key of a
      provenance taken fresh at the start.  That the key is new is what
      keeps the invariant of the records ([alloc_inv]), and the
      lockstep relation does not know it: it is carried as a property
      of the target's state that the steps in between keep
      ([stays]). *)
  Lemma lkQ_app (Q : State -> Prop) (f' f : State -> State) :
    (forall σ' σ, SRa w σ' σ -> Q σ' -> SRa w (f' σ') (f σ) /\ Q (f' σ')) ->
    lock (S1 := State) (S2 := State) (A1 := ptr) (A2 := ptr) (P := provenance)
      (fun σ' σ => SRa w σ' σ /\ Q σ') (fun _ _ : unit => True)
      (s <- get ;; put (f' s)) (s <- get ;; put (f s)).
  Proof.
    intros H. mbind; [apply lock_get |]. intros σ' σ [Hσ Q']. apply lock_put. now apply H.
  Qed.

  Section Alloc.
    Variable pr : provenance.

    (* [pr] is among the provenances used *)
    Definition used_now (σ' : State) : Prop := ~ provenance_lt (state_provenance σ') pr.

    Hypothesis no_answer : forall v o, w v = Some (Some o) -> key pr <> Some o.
    Hypothesis no_variable : forall kp, key pr = Some kp -> w kp = None.

    Abbreviation lkQ :=
      (lock (S1 := State) (S2 := State) (A1 := ptr) (A2 := ptr) (P := provenance)
         (fun σ' σ => SRa w σ' σ /\ used_now σ')).

    Lemma lk_up {X} (R : X -> X -> Prop) (m' m : memM X) :
      lk R m' m -> stays used_now m' -> lkQ R m' m.
    Proof. apply lock_stays. Qed.

    Lemma stays_place_alloc kind size align : stays used_now (place_alloc kind size align).
    Proof.
      unfold place_alloc. destruct kind; [destruct (_ =? 0)%N | | |]; cbn; intros; exact I.
    Qed.

    Lemma stays_add_block_of_kind kind aid p ptrs bs :
      stays used_now (add_block_of_kind kind aid p ptrs bs).
    Proof.
      unfold add_block_of_kind, add_block_to_stack, add_block_to_heap, add_block,
        add_ptrs_to_frame, add_ptrs_to_heap, upd_mem, app_mem, app_mem_stack, get_mem, used_now.
      destruct kind; try destruct ptrs; cbn; repeat (intros; split); auto.
    Qed.

    Lemma lkQ_Allocate_bytes_with_pr kind bs' bs align :
      Forall2 byte_ok bs' bs ->
      lkQ Logic.eq (Allocate_bytes_with_pr kind bs' align pr)
        (Allocate_bytes_with_pr kind bs align pr).
    Proof.
      intros H. unfold Allocate_bytes_with_pr. rewrite (Forall2_length_N H).
      assert (Ky : allocation_id_key (provenance_to_allocation_id pr) <> None).
      { destruct (key_total pr) as [k E]. unfold key in E. rewrite E. discriminate. }
      mbind; [apply lk_up; [apply lk_place_alloc | apply stays_place_alloc] |]. intros pl' pl ->.
      destruct pl as [addr |]; [| destruct kind; constructor; reflexivity].
      mbind; [apply lk_up; [apply lk_lift_same | apply stays_lift] |]. intros q' q ->.
      mbind; [apply lk_up; [apply lk_lift_same | apply stays_lift] |]. intros ptrs' ptrs ->.
      mbind.
      { apply lk_up; [| apply stays_add_block_of_kind].
        unfold add_block_of_kind, add_block_to_stack, add_block_to_heap, add_ptrs_to_frame,
          add_ptrs_to_heap.
        destruct kind; (mbind; [now apply lk_add_block |]); intros _ _ _;
          try (apply lk_app_mem_stack, frames_only_add_all_to_frame).
        destruct ptrs; apply lk_app_mem_stack;
          [apply frames_only_add_empty_to_heap | apply frames_only_add_all_to_heap]. }
      intros _ _ _. mbind.
      { apply lkQ_app. intros σ' σ [M F Hp A P C4 C5] Q. split; [| exact Q].
        constructor; cbn; auto.
        - apply allocs_refine_set; [apply alloc_refine_refl | exact A].
        - apply alloc_inv_alloc; [exact C5 | exact Q | exact no_answer | exact no_variable]. }
      intros _ _ _. constructor. reflexivity.
    Qed.
  End Alloc.

  Lemma allocate_bytes_late kind bs' bs align σ' tb σ :
    SRa w σ' σ -> Forall2 byte_ok bs' bs ->
    late_rel (fun s1 tb1 p' s2 p => SRa w s1 s2 /\ tb1 = tb /\ p' = p)
      (allocate_bytes kind bs' align) σ' tb (allocate_bytes kind bs align) σ.
  Proof.
    intros HS F. unfold allocate_bytes, fresh_prov, Mfresh_prov. cbn -[Allocate_bytes_with_pr].
    apply LR_dem_l. intros a Ha.
    destruct (@SRa_choices Cfresh_prov σ' σ a HS Ha) as [Ha2 HS2].
    eapply LR_dem_r; [exact Ha2 |].
    pose proof HS as [_ _ _ _ _ Hused [_ K _]].
    eapply late_rel_mono;
      [| eapply lock_late with (RS := fun s' s => SRa w s' s /\ used_now a s');
         [| apply lkQ_Allocate_bytes_with_pr; [ | | exact F] | split; [exact HS2 |]]].
    - intros s1 tb1 x1 s2 x2 ([H1 _] & -> & ->). auto.
    - intros c s1 s2 x [H1 Q1] Hx.
      destruct (@SRa_choices c s1 s2 x H1 Hx) as [Hx2 H2].
      split; [exact Hx2 | split; [exact H2 |]].
      destruct c; cbn; auto. intros LT. apply Q1.
      eapply provenance_lt_trans; [exact Hx | exact LT].
    - intros v o Hv Hk. destruct (K v o Hv) as [(p & Kp & NL) _].
      rewrite (@key_inj _ _ _ _ _ Kp Hk) in NL. apply NL. exact Ha.
    - intros kp Hk. destruct (w kp) eqn:E; [| reflexivity].
      exfalso. eapply Hused; [| exact Hk | exact Ha]. congruence.
    - cbn. apply provenance_lt_nrefl.
  Qed.

  Lemma allocate_dtyp_late kind dt n align σ' tb σ :
    SRa w σ' σ ->
    late_rel (fun s1 tb1 p' s2 p => SRa w s1 s2 /\ tb1 = tb /\ p' = p)
      (allocate_dtyp kind dt n align) σ' tb (allocate_dtyp kind dt n align) σ.
  Proof.
    intros HS. unfold allocate_dtyp.
    destruct (dtyp_eqb dt DTYPE_Void); [first [apply LR_ub | apply LR_err] |].
    apply allocate_bytes_late; [exact HS |]. rewrite !concat_acc_eq.
    apply Forall2_concat, Forall2_repeatN, poison_bytes_ok.
  Qed.

  (** ** Frames *)

  Lemma lk_Mempush : lk (fun _ _ : unit => True) Mempush Mempush.
  Proof. apply lk_app_frame_stack. Qed.


  Lemma drop_allocs_of_refine ps m' m :
    (mem_relK w) m' m ->
    forall al' al, allocs_refine al' al ->
              allocs_refine (drop_allocs_of ps m' al') (drop_allocs_of ps m al).
  Proof.
    intros [M _]. unfold drop_allocs_of.
    induction ps as [| q ps IH]; intros al' al A; cbn [fold_left]; [exact A |].
    apply IH. unfold read_byte_raw_mem.
    pose proof (IM_Refine_lookup _ _ _ M (ptr_to_int q)) as L. unfold lookup in L.
    destruct L as [| [b' aid'] [b aid] [_ [E _]]]; [exact A |]. cbn in E. subst.
    now apply allocs_refine_drop.
  Qed.

  Lemma drop_allocs_of_keeps ps m (al : Allocs) k r :
    IM.find k (drop_allocs_of ps m al) = Some r ->
    exists r0, IM.find k al = Some r0 /\ (ar_exposed r0 = true -> ar_exposed r = true).
  Proof.
    unfold drop_allocs_of. revert al. induction ps as [| q ps IH]; intros al H; cbn [fold_left] in H;
      [eauto |].
    apply IH in H as (r0 & F0 & E).
    destruct (read_byte_raw_mem m (ptr_to_int q)) as [[b aid] |]; [| eauto].
    unfold drop_alloc in F0. destruct (allocation_id_key aid); [| eauto].
    rewrite IP.F.remove_o in F0. destruct (IP.F.eq_dec _ _); [discriminate F0 | eauto].
  Qed.

  Lemma memrelK_free ps : forall m' m,
      (mem_relK w) m' m ->
      (mem_relK w) (fold_left (fun m key => free_byte (ptr_to_int key) m) ps m')
                 (fold_left (fun m key => free_byte (ptr_to_int key) m) ps m).
  Proof.
    induction ps as [| q ps IH]; intros m' m [M W]; cbn [fold_left]; [now split |].
    apply IH. unfold free_byte. split; [now apply IM_Refine_remove | now apply mem_wf_remove].
  Qed.

  Lemma lk_Mempop : lk (fun _ _ : unit => True) Mempop Mempop.
  Proof.
    unfold Mempop, get_frame. mbind.
    { mbind; [apply lk_get_frame_stack |]. intros fs' fs ->.
      instantiate (1 := Logic.eq). destruct fs; constructor; reflexivity. }
    intros f' f ->. mbind.
    { unfold app_frame_stack_eob. mbind; [apply lk_get_framestack |]. intros fs' fs ->.
      mbind; [apply lk_lift_same |]. intros x' x ->. apply lk_app_frame_stack. }
    intros _ _ _. mbind; [apply lk_get_mem |]. intros m' m M.
    mbind; [apply lk_app_allocs; [now apply drop_allocs_of_refine | apply drop_allocs_of_keeps] |].
    intros _ _ _.
    apply lk_app_mem. apply memrelK_free.
  Qed.

  (** ** Freeing a block: found by its address *)
  Lemma lk_free_block q p :
    ptr_to_int q = ptr_to_int p -> lk (fun _ _ : unit => True) (free_block q) (free_block p).
  Proof.
    intros A. unfold free_block. rewrite A. mbind; [apply lk_get_heap |]. intros h' h ->.
    destruct (lookup _ h) as [blk |]; [| constructor].
    mbind; [apply lk_get_mem |]. intros m' m M.
    mbind; [apply lk_app_allocs; [now apply drop_allocs_of_refine | apply drop_allocs_of_keeps] |].
    intros _ _ _.
    mbind; [apply lk_app_mem, memrelK_free |]. intros _ _ _.
    apply lk_app_heap.
  Qed.

  Lemma lk_drop_alloc aid2 aid o :
    allocation_id_key aid2 = Some o -> allocation_id_key aid = Some o ->
    lk (fun _ _ : unit => True) (app_allocs (drop_alloc aid2)) (app_allocs (drop_alloc aid)).
  Proof.
    intros K2 K. apply lk_app_allocs.
    - intros al' al H. unfold drop_alloc. rewrite K2, K. now apply IM_Refine_remove.
    - intros al k r F. unfold drop_alloc in F. rewrite K2 in F.
      rewrite IP.F.remove_o in F. destruct (IP.F.eq_dec _ _); [discriminate F | eauto].
  Qed.


  (** ** Accesses

      The address operand of an access: one address, and the target's
      pointer may access whatever the source's may ([ptr_acc]).  That
      is what the implementation's resolution gives, and with it an
      access is lockstep. *)
  Lemma lk_check_access p' p aid msg' msg :
    prov_acc (ptr_provenance p') (ptr_provenance p) ->
    lk (fun _ _ : unit => True) (check_access p' aid msg') (check_access p aid msg).
  Proof.
    intros H. unfold check_access.
    destruct (access_allowed (ptr_provenance p) aid) eqn:AL; [| apply lock_ub].
    rewrite (H aid AL). constructor. exact I.
  Qed.

  Lemma lk_Read_byte p' p : ptr_acc p' p -> lk byte_ok (Read_byte p') (Read_byte p).
  Proof.
    intros [A HP]. unfold Read_byte.
    mbind; [apply (lk_read_byte_raw _ _ _ _ A) |].
    intros [b' aid'] [b aid] [[Hb [Ha Ky]] Wb]; cbn in Hb, Ha, Ky, Wb. subst aid'.
    mbind; [now apply lk_check_access |]. intros _ _ _.
    mbind; [apply lk_get_allocs |]. intros al' al AL.
    destruct (lookup_alloc_refine aid AL) as [| r' r (_ & _ & K & _)];
      [constructor; split; auto |].
    rewrite K. destruct (ar_kind r); first [apply lock_ub | constructor; split; auto].
  Qed.

  Lemma lk_Write_byte p' p b' b :
    ptr_acc p' p -> byte_refine (ptr_relK w) b' b -> memory_byte_wf b ->
    lk (fun _ _ : unit => True) (Write_byte p' b') (Write_byte p b).
  Proof.
    intros [A HP] Hb Wb. unfold Write_byte. cbn zeta. rewrite A.
    mbind; [apply (lk_read_byte_raw _ _ _ _ A) |].
    intros [b0' aid'] [b0 aid] [[_ [Ha Ky]] _]; cbn in Ha, Ky. subst aid'.
    mbind; [now apply lk_check_access |]. intros _ _ _.
    mbind; [apply lk_get_allocs |]. intros al' al AL.
    destruct (lookup_alloc_refine aid AL) as [| r' r (_ & _ & K & Wr & Al & _)];
      [now apply lk_set_byte_raw |].
    rewrite K, Wr, Al. destruct (ar_kind r); try apply lock_ub.
    all: destruct (negb (ar_writable r)); [apply lock_ub |].
    all: destruct (negb (ar_alive r)); [apply lock_ub |].
    all: now apply lk_set_byte_raw.
  Qed.

  Lemma int_to_ptr_acc z pr' pr :
    prov_acc pr' pr -> eou_rel ptr_acc (int_to_ptr z pr') (int_to_ptr z pr).
  Proof.
    intros H. destruct (int_to_ptr_no_ub_err z pr') as [U' N'].
    destruct (int_to_ptr z pr') as [| | | a'] eqn:E'; cbn in U', N'; try tauto; try (constructor; fail).
    edestruct int_to_ptr_between with (x := z) (p := pr) as [a Ea]; [exact E' | exact E' | lia |].
    rewrite Ea. constructor. split.
    - now rewrite (ptr_to_int_int_to_ptr _ _ E'), (ptr_to_int_int_to_ptr _ _ Ea).
    - now rewrite (int_to_ptr_provenance _ _ E'), (int_to_ptr_provenance _ _ Ea).
  Qed.

  Lemma get_consecutive_ptrs_acc p' p n :
    ptr_acc p' p ->
    eou_rel (Forall2 ptr_acc) (get_consecutive_ptrs p' n) (get_consecutive_ptrs p n).
  Proof.
    intros H. unfold get_consecutive_ptrs.
    eapply eou_rel_bind; [apply eou_rel_refl |]. intros ixs ? <-.
    eapply eou_rel_map_monad_acc2; [apply Forall2_refl_eq |]. intros ix ? <-.
    unfold ptr_byte_offset. rewrite (proj1 H). apply int_to_ptr_acc; exact (proj2 H).
  Qed.

  Lemma lk_read_bytes p' p n :
    ptr_acc p' p -> lk (Forall2 byte_ok) (read_bytes p' n) (read_bytes p n).
  Proof.
    intros H. unfold read_bytes.
    mbind; [apply lock_lift, (get_consecutive_ptrs_acc n H) |]. intros l' l F.
    eapply lock_map_monad_acc; [exact F |]. intros a' a Ha. now apply lk_Read_byte.
  Qed.

  Lemma byte_ok_split (bs' bs : list memory_byte) :
    Forall2 byte_ok bs' bs -> Forall2 (byte_refine (ptr_relK w)) bs' bs /\ Forall memory_byte_wf bs.
  Proof. induction 1 as [| ? ? ? ? [] _ []]; split; constructor; auto. Qed.

  Lemma read_value_mono dt bs' bs :
    Forall2 (byte_refine (ptr_relK w)) bs' bs -> Forall memory_byte_wf bs ->
    eou_rel (dvalue_refine (ptr_relK w)) (read_memory_bytes bs' dt) (read_memory_bytes bs dt).
  Proof.
    intros F W. apply read_memory_bytes_mono; auto.
    all: first [ intros ? ? [? _]; assumption
               | intros z; apply int_to_ptr_relK, prov_relK_refl
               | intros; now apply ptr_relK_bytes ].
  Qed.

  Lemma lk_read_dvalue dt p' p :
    ptr_acc p' p ->
    lk (dvalue_refine_at (ptr_relK w) dt) (read_dvalue dt p') (read_dvalue dt p).
  Proof.
    intros H. unfold read_dvalue. mbind; [now apply lk_read_bytes |].
    intros bs' bs F0. destruct (byte_ok_split F0) as [F W]. apply lock_lift.
    assert (W' : Forall memory_byte_wf bs').
    { clear - F0. induction F0 as [| ? ? ? ? [? ?] _ IH]; constructor; eauto using byte_refine_wf. }
    pose proof (read_value_mono dt F W) as M.
    destruct (read_memory_bytes bs' dt) eqn:E', (read_memory_bytes bs dt) eqn:E;
      inversion M; subst; try (constructor; fail). apply ER_ret.
    repeat split;
      [assumption | exact (read_memory_bytes_has_dtyp _ W' E')
      | exact (read_memory_bytes_has_dtyp _ W E)].
  Qed.

  Lemma lk_write_bytes p' p bs' bs :
    ptr_acc p' p -> Forall2 byte_ok bs' bs ->
    lk (fun _ _ : unit => True) (write_bytes p' bs') (write_bytes p bs).
  Proof.
    intros H F. unfold write_bytes. rewrite (Forall2_length_N F).
    mbind; [apply lock_lift, (get_consecutive_ptrs_acc _ H) |]. intros l' l Fl.
    rewrite !zip_acc_eq.
    eapply lock_loop_monad with (RX := prod_rel ptr_acc byte_ok);
      [eapply Forall2_zip; eassumption |].
    intros [pa ba] [pb bb] [Hp [Hb Wb]]; cbn in *. now apply lk_Write_byte.
  Qed.

  Lemma lk_write_dvalue p' p dt v' v :
    ptr_acc p' p -> dvalue_refine_at (ptr_relK w) dt v' v ->
    lk (fun _ _ : unit => True) (write_dvalue p' dt v') (write_dvalue p dt v).
  Proof.
    intros Hp H. unfold write_dvalue.
    destruct (dvalue_to_memory_bytes_ret None (proj2 (proj2 H))) as [bs E].
    pose proof (dvalue_to_memory_bytes_mono None H) as M. rewrite E in *.
    pose proof (dvalue_to_memory_bytes_wf _ _ _ E) as W.
    inversion M as [bs' ? F | | |]; subst; cbn; [| apply lock_oom].
    apply lk_write_bytes; [exact Hp |]. clear - F W.
    induction F; inversion W; subst; constructor; auto.
  Qed.

  (* a call through a pointer: an access, as a read is *)
  Lemma lk_Function_key p' p :
    ptr_acc p' p -> lk Logic.eq (Function_key p') (Function_key p).
  Proof.
    intros [A HP]. unfold Function_key.
    mbind; [apply (lk_read_byte_raw _ _ _ _ A) |].
    intros [b' aid'] [b aid] [[_ [Ha Ky]] _]; cbn in Ha, Ky. subst aid'.
    mbind; [now apply lk_check_access |]. intros _ _ _.
    mbind; [apply lk_get_allocs |]. intros al' al AL.
    destruct (lookup_alloc_refine aid AL) as [| r' r (_ & _ & K & _)]; [apply lock_ub |].
    rewrite K. destruct (allocation_id_key aid); [| apply lock_ub].
    destruct (ar_kind r); first [apply lock_ub | constructor; reflexivity].
  Qed.

  End AtWorld.
End LockstepMemory.
