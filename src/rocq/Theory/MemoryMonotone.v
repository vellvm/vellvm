(** * The memory model is monotone

    The operations of the memory model, run from two states of which the
    target refines the source, on operands that refine, are related: the
    target's result refines the source's and the states stay related.

    Pointers are related by [ptr_refine]: the target's pointer is the
    source's, or the source's has no provenance.  Through a pointer
    without provenance the source can do nothing: an access, a call and
    a [free] are undefined, and sealing fails.

    The statements are triples of [mem_rel] at the angel's reading of the
    choices ([angel_sem]).  Most operations do the same thing on the two
    sides, step by step; those are proved with the lockstep relation
    [I2F_memS] and brought to a triple by [lockstep_triple]. *)

From Stdlib Require Import List ZArith String Lia Bool.

From ExtLib Require Import Structures.Monads Structures.Functor.

From ITree Require Import Basics.HeterogeneousRelations.

From Vellvm Require Import
  Utils
  Syntax
  Semantics.Interfaces.Params
  Semantics.EOU
  Semantics.DynamicValues
  Semantics.MemoryBytes
  Semantics.Operations
  Semantics.LLVMEvents
  Semantics.Interfaces.Memory
  Semantics.Implementations.Memory
  Semantics.Handlers.Memory
  Theory.EOURel
  Theory.ValueRefinement
  Theory.OperationFailure
  Theory.OperationMonotone
  Theory.OperationTyped
  Theory.AggregateMonotone
  Theory.MemoryBytesFacts
  Theory.BytesMonotone
  Theory.PointerRefinement
  Theory.I2F.I2FMemS
  Theory.MemRel.MemRel
  Theory.MemRel.MemRelModel.

Import ListNotations.
Import MonadNotation.

Existing Instance MemoryModelStateV.
Existing Instance MemoryModelPrimitivesV.

#[local] Arguments read_byte_raw : simpl never.
#[local] Arguments set_byte_raw : simpl never.
#[local] Arguments get_allocs : simpl never.
#[local] Arguments app_allocs : simpl never.
#[local] Arguments get_consecutive_ptrs : simpl never.

Section State.
  Context {Pa : Params}.

  Abbreviation RP := (@ptr_refine Pa).

  (** ** The relation on states *)

  (* a byte of memory: a byte that refines, of the same object *)
  Definition cell_refine (c' c : byte) : Prop :=
    byte_refine RP (fst c') (fst c) /\ snd c' = snd c.

  (* an allocation record: the same object; the target may have exposed it
     where the source has not *)
  Definition alloc_refine (r' r : AllocRecord) : Prop :=
    ar_base r' = ar_base r /\ ar_size r' = ar_size r /\ ar_kind r' = ar_kind r
    /\ ar_writable r' = ar_writable r /\ ar_alive r' = ar_alive r
    /\ (ar_exposed r = true -> ar_exposed r' = true).

  (* every byte of a memory has eight bits *)
  Definition mem_wf (m : memory) : Prop :=
    forall z b aid, IM.find z m = Some (b, aid) -> memory_byte_wf b.

  Definition mem_refine (m' m : memory) : Prop := IM_Refine cell_refine m' m /\ mem_wf m.

  Definition allocs_refine : Allocs -> Allocs -> Prop := IM_Refine alloc_refine.

  (* The states are equal, but for the bytes, which refine, and for what
     is exposed, which is more in the target. *)
  Record SR (σ' σ : State) : Prop :=
    { sr_mem : mem_refine (Memory_stack_memory (state_memory_stack σ'))
                          (Memory_stack_memory (state_memory_stack σ));
      sr_frames : Memory_stack_frame_stack (state_memory_stack σ')
                  = Memory_stack_frame_stack (state_memory_stack σ);
      sr_heap : Memory_stack_heap (state_memory_stack σ')
                = Memory_stack_heap (state_memory_stack σ);
      sr_prov : state_provenance σ' = state_provenance σ;
      sr_allocs : allocs_refine (state_allocs σ') (state_allocs σ);
      sr_cands : state_exposed_candidates σ' = state_exposed_candidates σ }.

  Definition post {X} (R : X -> X -> Prop) : State -> X -> State -> X -> Prop :=
    fun σ' x' σ x => SR σ' σ /\ R x' x.

  Lemma alloc_refine_refl r : alloc_refine r r.
  Proof. repeat split; auto. Qed.

  (** ** Maps *)

  Lemma key_ok_refine {V} (R : V -> V -> Prop) (m' m : IntMap V) size align z :
    IM_Refine R m' m -> key_ok m' size align z -> key_ok m size align z.
  Proof.
    intros [DOM _] (P & A & F). repeat split; auto.
    intros i Hi IN. apply (F i Hi).
    apply IM.mem_2. apply DOM. apply IM.mem_1. exact IN.
  Qed.

  Lemma mem_wf_add z b aid m : mem_wf m -> memory_byte_wf b -> mem_wf (IM.add z (b, aid) m).
  Proof.
    intros W Wb k b0 aid0 H. rewrite IP.F.add_o in H.
    destruct (IP.F.eq_dec z k); [inversion H; subst; exact Wb | eapply W; exact H].
  Qed.

  Lemma mem_wf_remove z m : mem_wf m -> mem_wf (IM.remove z m).
  Proof.
    intros W k b0 aid0 H. rewrite IP.F.remove_o in H.
    destruct (IP.F.eq_dec z k); [discriminate H | eapply W; exact H].
  Qed.

  (* the exposed objects of the source are exposed in the target *)
  Lemma exposed_keys_spec al k :
    In k (exposed_keys al) <-> exists r, IM.find k al = Some r /\ ar_exposed r = true.
  Proof.
    unfold exposed_keys. rewrite in_map_iff. split.
    - intros ([k0 r] & <- & H). apply filter_In in H as [H E]. exists r. split; [| exact E].
      apply IM.find_1, IM.elements_2. apply SetoidList.In_InA; [| exact H].
      apply IP.eqke_equiv.
    - intros (r & F & E). exists (k, r). split; [reflexivity |]. apply filter_In. split; [| exact E].
      apply IM.find_2, IM.elements_1 in F. apply SetoidList.InA_alt in F as ([k0 r0] & [K R0] & H).
      cbn in K, R0. subst. exact H.
  Qed.

  Lemma exposed_keys_refine al' al k :
    allocs_refine al' al -> In k (exposed_keys al) -> In k (exposed_keys al').
  Proof.
    intros A H. apply exposed_keys_spec in H as (r & F & E). apply exposed_keys_spec.
    pose proof (IM_Refine_lookup _ _ _ A k) as L. unfold lookup in L. rewrite F in L.
    inversion L as [| r' ? HR]; subst. exists r'. split; [reflexivity |]. now apply HR.
  Qed.

  (** ** From lockstep to triples

      Computations that agree step by step are related at the angel's
      reading of the choices.  A demonic choice of the target is one the
      source may make: the two memories have the same addresses.  An
      answer to the source's angel is one the target's may give: what the
      source has exposed the target has. *)

  Abbreviation ls := (I2F_memS (S1 := State) (S2 := State) (A1 := ptr) (A2 := ptr) (P := provenance) SR).
  Abbreviation triple :=
    (mem_triple (A1 := ptr) (A2 := ptr) (angel_sem (Pa := Pa)) (angel_sem (Pa := Pa))).

  Lemma SR_choices c σ' σ a :
    SR σ' σ -> choice_ok c σ' a -> choice_ok c σ a /\ SR (choice_upd c a σ') (choice_upd c a σ).
  Proof.
    intros H Ha.
    assert (AF : forall size align z, addr_free σ' size align z -> addr_free σ size align z).
    { intros size align z [KM KH]. split.
      - exact (key_ok_refine (proj1 (sr_mem H)) KM).
      - unfold state_heap in *. now rewrite <- (sr_heap H). }
    destruct c as [size align | pk size align |]; cbn in *.
    - split; [now apply AF | exact H].
    - split; [| exact H]. destruct a as [z |]; cbn in *; [| exact I].
      destruct Ha as [K O]. split; [now apply AF | exact O].
    - split; [rewrite <- (sr_prov H); exact Ha |]. destruct H. constructor; cbn; auto.
  Qed.

  Lemma SR_answers c σ' σ a :
    SR σ' σ -> angel_ok c σ a -> angel_ok c σ' a.
  Proof.
    intros H. destruct c; cbn. destruct a as [p |]; cbn; [| auto].
    intros (k & K & IN). exists k. split; [exact K |].
    eapply exposed_keys_refine; [exact (sr_allocs H) | exact IN].
  Qed.

  Theorem lockstep_triple {X} (RR : X -> X -> Prop) (m' m : memM X) :
    ls RR m' m -> triple SR m' m (post RR).
  Proof.
    induction 1 as [x1 x2 HR | s m1 | s m1 | m2 s | k1 k2 _ IH
                   | σa σb k1 k2 HS _ IH | c k1 k2 _ IH | c k1 k2 _ IH];
      intros σ' σ Hσ.
    - apply MR_ret. split; auto.
    - apply MR_err.
    - apply MR_ub.
    - apply MR_oom.
    - apply MR_get_l, MR_get_r. now apply IH.
    - apply MR_put_l, MR_put_r. now apply IH.
    - apply MR_dem_l. intros a Ha.
      destruct (SR_choices c a Hσ Ha) as [Ha2 Hσ'].
      eapply MR_dem_r; [exact Ha2 |]. now apply IH.
    - apply MR_ang_r; [reflexivity |]. intros a Ha.
      eapply MR_ang_l; [reflexivity | exact (SR_answers c a Hσ Ha) |]. now apply IH.
  Qed.

  (** ** The state, read and written *)

  Ltac mbind := eapply I2F_memS_bind.

  Lemma ls_read {X} (f : State -> X) (R : X -> X -> Prop) :
    (forall σ' σ, SR σ' σ -> R (f σ') (f σ)) ->
    ls R (s <- get ;; ret (f s)) (s <- get ;; ret (f s)).
  Proof. intros H. mbind; [apply I2F_memS_get |]. intros σ' σ Hσ. constructor. auto. Qed.

  Lemma ls_app (f' f : State -> State) :
    (forall σ' σ, SR σ' σ -> SR (f' σ') (f σ)) ->
    ls (fun _ _ : unit => True) (s <- get ;; put (f' s)) (s <- get ;; put (f s)).
  Proof.
    intros H. mbind; [apply I2F_memS_get |]. intros σ' σ Hσ. apply I2F_memS_put. auto.
  Qed.

  Lemma ls_get_mem : ls mem_refine get_mem get_mem.
  Proof. apply ls_read. intros σ' σ H. exact (sr_mem H). Qed.

  Lemma ls_get_allocs : ls allocs_refine get_allocs get_allocs.
  Proof. apply ls_read. intros σ' σ H. exact (sr_allocs H). Qed.

  Lemma ls_get_heap : ls Logic.eq get_heap get_heap.
  Proof. apply ls_read. intros σ' σ H. exact (sr_heap H). Qed.

  Lemma ls_get_frame_stack : ls Logic.eq get_frame_stack get_frame_stack.
  Proof. apply ls_read. intros σ' σ H. exact (sr_frames H). Qed.

  Lemma ls_get_framestack : ls Logic.eq get_framestack get_framestack.
  Proof. apply ls_read. intros σ' σ H. exact (sr_frames H). Qed.

  Lemma ls_get_exposed_candidates : ls Logic.eq get_exposed_candidates get_exposed_candidates.
  Proof. apply ls_read. intros σ' σ H. exact (sr_cands H). Qed.

  Lemma ls_app_mem f' f :
    (forall m' m, mem_refine m' m -> mem_refine (f' m') (f m)) ->
    ls (fun _ _ : unit => True) (app_mem f') (app_mem f).
  Proof.
    intros H. apply ls_app. intros σ' σ [M F Hp P A C]. constructor; cbn; auto.
  Qed.

  Lemma ls_app_allocs f' f :
    (forall al' al, allocs_refine al' al -> allocs_refine (f' al') (f al)) ->
    ls (fun _ _ : unit => True) (app_allocs f') (app_allocs f).
  Proof.
    intros H. apply ls_app. intros σ' σ [M F Hp P A C]. constructor; cbn; auto.
  Qed.

  Lemma ls_app_exposed_candidates f :
    ls (fun _ _ : unit => True) (app_exposed_candidates f) (app_exposed_candidates f).
  Proof.
    apply ls_app. intros σ' σ [M F Hp P A C]. constructor; cbn; auto. now f_equal.
  Qed.

  Lemma ls_app_heap f : ls (fun _ _ : unit => True) (app_heap f) (app_heap f).
  Proof.
    apply ls_app. intros σ' σ [M F Hp P A C]. constructor; cbn; auto. now f_equal.
  Qed.

  Lemma ls_app_frame_stack f :
    ls (fun _ _ : unit => True) (app_frame_stack f) (app_frame_stack f).
  Proof.
    apply ls_app. intros σ' σ [M F Hp P A C]. constructor; cbn; auto. now f_equal.
  Qed.

  (* a change to the frames and the heap that leaves the bytes alone *)
  Definition frames_only (f : Memory_stack -> Memory_stack) : Prop :=
    forall m1 m2 s h, exists s2 h2,
      f (mkMemoryStack m1 s h) = mkMemoryStack m1 s2 h2
      /\ f (mkMemoryStack m2 s h) = mkMemoryStack m2 s2 h2.

  Lemma ls_app_mem_stack f :
    frames_only f -> ls (fun _ _ : unit => True) (app_mem_stack f) (app_mem_stack f).
  Proof.
    intros H. apply ls_app.
    intros [[m1 s1 h1] p1 a1 c1] [[m2 s2 h2] p2 a2 c2] [M F Hp P A C]; cbn in *. subst.
    destruct (H m1 m2 s2 h2) as (s3 & h3 & E1 & E2).
    constructor; cbn; auto; rewrite E1, E2; auto.
  Qed.

  Lemma frames_only_fold {A} (g : Memory_stack -> A -> Memory_stack) :
    (forall a, frames_only (fun ms => g ms a)) ->
    forall l, frames_only (fun ms => fold_left g l ms).
  Proof.
    intros H l. induction l as [| a l IH]; intros m1 m2 s h; cbn.
    - eauto.
    - destruct (H a m1 m2 s h) as (s2 & h2 & -> & ->). apply IH.
  Qed.

  Lemma frames_only_add_all_to_frame ks : frames_only (add_all_to_frame ks).
  Proof.
    apply frames_only_fold. intros k m1 m2 s h. destruct s; cbn; eauto.
  Qed.

  Lemma frames_only_add_all_to_heap ks : frames_only (add_all_to_heap ks).
  Proof.
    destruct ks as [| root ks]; [intros m1 m2 s h; cbn; eauto |].
    apply (frames_only_fold (fun ms k => add_to_heap ms root k)).
    intros k m1 m2 s h. cbn. eauto.
  Qed.

  Lemma frames_only_add_empty_to_heap p : frames_only (add_empty_to_heap p).
  Proof. intros m1 m2 s h. cbn. eauto. Qed.

  (** ** The bytes *)

  Abbreviation byte_ok := (fun b' b : memory_byte => byte_refine RP b' b /\ memory_byte_wf b).

  Lemma ls_read_byte_raw p msg :
    ls (fun c' c => cell_refine c' c /\ memory_byte_wf (fst c))
       (read_byte_raw p msg) (read_byte_raw p msg).
  Proof.
    unfold read_byte_raw, read_byte_raw_mem. mbind; [apply I2F_memS_get |].
    intros σ' σ H. cbn. destruct (sr_mem H) as [M W].
    pose proof (IM_Refine_lookup _ _ _ M (ptr_to_int p)) as L. unfold lookup in L.
    destruct (IM.find (ptr_to_int p) (Memory_stack_memory (state_memory_stack σ))) as [[b aid] |] eqn:E;
      inversion L as [| c' ? HC]; subst; constructor.
    split; [exact HC | eapply W; exact E].
  Qed.

  Lemma ls_set_byte_raw addr b' b aid :
    byte_refine RP b' b -> memory_byte_wf b ->
    ls (fun _ _ : unit => True) (set_byte_raw addr (b', aid)) (set_byte_raw addr (b, aid)).
  Proof.
    intros Hb Wb. unfold set_byte_raw. mbind; [apply ls_get_mem |].
    intros m' m [M W]. apply ls_app_mem. intros _ _ _. unfold set_byte_raw_mem. split.
    - apply IM_Refine_add; [exact M | split; auto].
    - now apply mem_wf_add.
  Qed.

  Lemma ls_check_access p aid msg :
    ls (fun _ _ : unit => True) (check_access p aid msg) (check_access p aid msg).
  Proof.
    unfold check_access. destruct (access_allowed _ _); [constructor; auto |].
    destruct (prov_keys _) as [| v vs]; [constructor |].
    destruct (allocation_id_key aid) as [o |]; [| constructor].
    mbind; [apply ls_get_exposed_candidates |]. intros ec' ec ->.
    destruct (forallb _ _); [apply ls_app_exposed_candidates | constructor].
  Qed.

  Lemma ls_check_access_key p o msg :
    ls (fun _ _ : unit => True) (check_access_key p o msg) (check_access_key p o msg).
  Proof.
    unfold check_access_key. destruct (prov_keys _) as [| v vs]; [constructor |].
    mbind; [apply ls_get_exposed_candidates |]. intros ec' ec ->.
    destruct (forallb _ _); [apply ls_app_exposed_candidates | constructor].
  Qed.

  (* the records of one object in the two states *)
  Lemma lookup_alloc_refine aid al' al :
    allocs_refine al' al ->
    option_rel alloc_refine (lookup_alloc aid al') (lookup_alloc aid al).
  Proof.
    intros A. unfold lookup_alloc. destruct (allocation_id_key aid) as [k |]; [| constructor].
    exact (IM_Refine_lookup _ _ _ A k).
  Qed.

  Lemma ls_Read_byte p : ls byte_ok (Read_byte p) (Read_byte p).
  Proof.
    unfold Read_byte. mbind; [apply ls_read_byte_raw |].
    intros [b' aid'] [b aid] [[Hb Ha] Wb]; cbn in *. subst aid'.
    mbind; [apply ls_check_access |]. intros _ _ _.
    mbind; [apply ls_get_allocs |]. intros al' al A.
    destruct (lookup_alloc_refine aid A) as [| r' r (_ & _ & K & _)]; [constructor; auto |].
    rewrite K. destruct (ar_kind r); constructor; auto.
  Qed.

  Lemma ls_Write_byte p b' b :
    byte_refine RP b' b -> memory_byte_wf b ->
    ls (fun _ _ : unit => True) (Write_byte p b') (Write_byte p b).
  Proof.
    intros Hb Wb. unfold Write_byte. mbind; [apply ls_read_byte_raw |].
    intros [b0' aid'] [b0 aid] [[_ Ha] _]; cbn in *. subst aid'.
    mbind; [apply ls_check_access |]. intros _ _ _.
    mbind; [apply ls_get_allocs |]. intros al' al A.
    destruct (lookup_alloc_refine aid A) as [| r' r (_ & _ & K & Wr & Al & _)];
      [now apply ls_set_byte_raw |].
    rewrite K, Wr, Al. destruct (ar_kind r); try constructor.
    all: destruct (negb (ar_writable r)); [constructor |].
    all: destruct (negb (ar_alive r)); [constructor |].
    all: now apply ls_set_byte_raw.
  Qed.

  (** ** Values *)

  Lemma ls_lift_same {X} (c : EOU X) : ls Logic.eq (lift c) (lift c).
  Proof. apply I2F_memS_lift, eou_rel_refl. Qed.

  Lemma Forall2_same {A} (l1 l2 : list A) : Forall2 Logic.eq l1 l2 -> l1 = l2.
  Proof. induction 1; subst; auto. Qed.

  Lemma Forall2_refl_eq {A} (l : list A) : Forall2 Logic.eq l l.
  Proof. induction l; constructor; auto. Qed.

  Lemma ls_read_bytes p size : ls (Forall2 byte_ok) (read_bytes p size) (read_bytes p size).
  Proof.
    unfold read_bytes. mbind; [apply ls_lift_same |]. intros ptrs' ptrs ->.
    eapply I2F_memS_map_monad_acc2; [apply Forall2_refl_eq |].
    intros q' q ->. apply ls_Read_byte.
  Qed.

  Lemma byte_ok_split (bs' bs : list memory_byte) :
    Forall2 byte_ok bs' bs -> Forall2 (byte_refine RP) bs' bs /\ Forall memory_byte_wf bs.
  Proof. induction 1 as [| ? ? ? ? [] _ []]; split; constructor; auto. Qed.

  (* The pointers put together from related bytes are related, where
     the bytes of the source are those of a pointer. *)
  Lemma RP_bytes : forall p' p dbs' dbs,
      RP p' p -> Forall2 (byte_refine RP) dbs' dbs ->
      valid_pointer_bytes p 0 (List.map (rebase_byte p) dbs) = raise_ret (NoPois true) ->
      eou_rel RP (int_to_ptr (ptr_to_int p') (bytes_prov p' dbs'))
                 (int_to_ptr (ptr_to_int p) (bytes_prov p dbs)).
  Proof. apply @ptr_refine_bytes. Qed.

  Lemma ls_read_dvalue dt p : ls (dvalue_refine RP) (read_dvalue dt p) (read_dvalue dt p).
  Proof.
    unfold read_dvalue. mbind; [apply ls_read_bytes |]. intros bs' bs H.
    apply byte_ok_split in H as [F W]. apply I2F_memS_lift.
    apply read_memory_bytes_mono; auto using RP_bytes.
    - apply @ptr_refine_addr.
    - intros z. destruct (int_to_ptr z nil_prov); constructor. apply ptr_refine_refl.
  Qed.

  Lemma ls_write_bytes p bs' bs :
    Forall2 byte_ok bs' bs -> ls (fun _ _ : unit => True) (write_bytes p bs') (write_bytes p bs).
  Proof.
    intros H. unfold write_bytes. rewrite (Forall2_length_N H).
    mbind; [apply ls_lift_same |]. intros ptrs' ptrs ->.
    rewrite !zip_acc_eq. eapply I2F_memS_loop_monad2.
    - eapply Forall2_zip; [apply Forall2_refl_eq | exact H].
    - intros [pa ba] [pb bb] [Hp [Hb Wb]]; cbn in *. subst. now apply ls_Write_byte.
  Qed.

  Lemma ls_write_dvalue p dt v' v :
    dvalue_refine_at RP dt v' v ->
    ls (fun _ _ : unit => True) (write_dvalue p dt v') (write_dvalue p dt v).
  Proof.
    intros H. unfold write_dvalue.
    destruct (dvalue_to_memory_bytes_ret None (proj2 (proj2 H))) as [bs E].
    pose proof (dvalue_to_memory_bytes_mono None H) as M. rewrite E in *.
    pose proof (dvalue_to_memory_bytes_wf _ _ _ E) as W.
    inversion M as [bs' ? F | | |]; subst; cbn; [| constructor].
    apply ls_write_bytes. clear - F W.
    induction F; inversion W; subst; constructor; auto.
  Qed.

  (** ** Allocation *)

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

  Lemma cells_refine aid (bs' bs : list memory_byte) :
    Forall2 byte_ok bs' bs ->
    Forall2 cell_refine (memory_bytes_to_bytes aid bs') (memory_bytes_to_bytes aid bs)
    /\ Forall (fun c : byte => memory_byte_wf (fst c)) (memory_bytes_to_bytes aid bs).
  Proof.
    intros H. unfold memory_bytes_to_bytes. rewrite !map_acc_eq.
    induction H as [| b' b ? ? [Hb Wb] _ [IH1 IH2]]; split; cbn; constructor; auto.
    split; auto.
  Qed.

  Lemma mem_wf_add_all : forall (l : list byte) z m,
      Forall (fun c : byte => memory_byte_wf (fst c)) l -> mem_wf m ->
      mem_wf (add_all_index_acc l z m).
  Proof.
    induction l as [| [b aid] l IH]; intros z m F W; [exact W |].
    inversion F; subst. cbn [add_all_index_acc]. apply IH; [assumption |].
    now apply mem_wf_add.
  Qed.

  Lemma mem_refine_add_all aid bs' bs z m' m :
    Forall2 byte_ok bs' bs -> mem_refine m' m ->
    mem_refine (add_all_index_acc (memory_bytes_to_bytes aid bs') z m')
               (add_all_index_acc (memory_bytes_to_bytes aid bs) z m).
  Proof.
    intros H [M W]. destruct (cells_refine aid H) as [C CW]. split.
    - now apply IM_Refine_add_all_index_acc.
    - now apply mem_wf_add_all.
  Qed.

  Lemma ls_add_block aid p ptrs bs' bs :
    Forall2 byte_ok bs' bs ->
    ls (fun _ _ : unit => True) (add_block aid p ptrs bs') (add_block aid p ptrs bs).
  Proof.
    intros H. unfold add_block. mbind; [apply ls_get_mem |]. intros m' m M.
    apply ls_app_mem. intros _ _ _. now apply mem_refine_add_all.
  Qed.

  Lemma ls_place_alloc kind size align :
    ls Logic.eq (place_alloc kind size align) (place_alloc kind size align).
  Proof.
    unfold place_alloc.
    destruct kind; [destruct (_ =? 0)%N | | |];
      first [ apply I2F_memS_place
            | mbind; [apply I2F_memS_next_key |]; intros a1 a2 ->; constructor; reflexivity ].
  Qed.

  Lemma allocs_refine_set aid r' r al' al :
    alloc_refine r' r -> allocs_refine al' al ->
    allocs_refine (set_alloc aid r' al') (set_alloc aid r al).
  Proof.
    intros R A. unfold set_alloc. destruct (allocation_id_key aid); [| exact A].
    now apply IM_Refine_add.
  Qed.

  Lemma allocs_refine_drop aid al' al :
    allocs_refine al' al -> allocs_refine (drop_alloc aid al') (drop_alloc aid al).
  Proof.
    intros A. unfold drop_alloc. destruct (allocation_id_key aid); [| exact A].
    now apply IM_Refine_remove.
  Qed.

  Lemma ls_Allocate_bytes_with_pr kind bs' bs align pr :
    Forall2 byte_ok bs' bs ->
    ls Logic.eq (Allocate_bytes_with_pr kind bs' align pr) (Allocate_bytes_with_pr kind bs align pr).
  Proof.
    intros H. unfold Allocate_bytes_with_pr. rewrite (Forall2_length_N H).
    mbind; [apply ls_place_alloc |]. intros pl' pl ->.
    destruct pl as [addr |]; [| destruct kind; constructor; reflexivity].
    mbind; [apply ls_lift_same |]. intros q' q ->.
    mbind; [apply ls_lift_same |]. intros ptrs' ptrs ->.
    mbind.
    { unfold add_block_of_kind, add_block_to_stack, add_block_to_heap, add_ptrs_to_frame,
        add_ptrs_to_heap.
      destruct kind; (mbind; [now apply ls_add_block |]); intros _ _ _;
        try (apply ls_app_mem_stack, frames_only_add_all_to_frame).
      destruct ptrs; apply ls_app_mem_stack;
        [apply frames_only_add_empty_to_heap | apply frames_only_add_all_to_heap]. }
    intros _ _ _. mbind.
    { apply ls_app_allocs. intros al' al A. apply allocs_refine_set; [apply alloc_refine_refl | exact A]. }
    intros _ _ _. constructor. reflexivity.
  Qed.

  Lemma ls_allocate_bytes kind bs' bs align :
    Forall2 byte_ok bs' bs ->
    ls Logic.eq (allocate_bytes kind bs' align) (allocate_bytes kind bs align).
  Proof.
    intros H. unfold allocate_bytes. mbind; [apply I2F_memS_fresh_prov |]. intros pr' pr ->.
    now apply ls_Allocate_bytes_with_pr.
  Qed.

  Lemma ls_allocate_dtyp kind dt n align :
    ls Logic.eq (allocate_dtyp kind dt n align) (allocate_dtyp kind dt n align).
  Proof.
    unfold allocate_dtyp. destruct (dtyp_eqb dt DTYPE_Void); [constructor |].
    apply ls_allocate_bytes. rewrite !concat_acc_eq.
    apply Forall2_concat, Forall2_repeatN, poison_bytes_ok.
  Qed.

  (** ** Frames *)

  Lemma ls_Mempush : ls (fun _ _ : unit => True) Mempush Mempush.
  Proof. apply ls_app_frame_stack. Qed.

  (* the records of the objects that the bytes at [ps] belong to *)
  Lemma drop_allocs_of_refine ps m' m :
    mem_refine m' m ->
    forall al' al, allocs_refine al' al ->
              allocs_refine (drop_allocs_of ps m' al') (drop_allocs_of ps m al).
  Proof.
    intros [M _]. unfold drop_allocs_of.
    induction ps as [| q ps IH]; intros al' al A; cbn [fold_left]; [exact A |].
    apply IH. unfold read_byte_raw_mem.
    pose proof (IM_Refine_lookup _ _ _ M (ptr_to_int q)) as L. unfold lookup in L.
    destruct L as [| [b' aid'] [b aid] [_ E]]; [exact A |]. cbn in E. subst.
    now apply allocs_refine_drop.
  Qed.

  Lemma mem_refine_free ps : forall m' m,
      mem_refine m' m ->
      mem_refine (fold_left (fun m key => free_byte (ptr_to_int key) m) ps m')
                 (fold_left (fun m key => free_byte (ptr_to_int key) m) ps m).
  Proof.
    induction ps as [| q ps IH]; intros m' m [M W]; cbn [fold_left]; [now split |].
    apply IH. unfold free_byte. split; [now apply IM_Refine_remove | now apply mem_wf_remove].
  Qed.

  Lemma ls_Mempop : ls (fun _ _ : unit => True) Mempop Mempop.
  Proof.
    unfold Mempop, get_frame. mbind.
    { mbind; [apply ls_get_frame_stack |]. intros fs' fs ->.
      instantiate (1 := Logic.eq). destruct fs; constructor; reflexivity. }
    intros f' f ->. mbind.
    { unfold app_frame_stack_eob. mbind; [apply ls_get_framestack |]. intros fs' fs ->.
      mbind; [apply ls_lift_same |]. intros x' x ->. apply ls_app_frame_stack. }
    intros _ _ _. mbind; [apply ls_get_mem |]. intros m' m M.
    mbind; [apply ls_app_allocs; now apply drop_allocs_of_refine |]. intros _ _ _.
    apply ls_app_mem. apply mem_refine_free.
  Qed.

  (** ** Objects *)

  Lemma alloc_of_ptr_refine p al' al :
    allocs_refine al' al ->
    option_rel (fun x' x => fst x' = fst x /\ alloc_refine (snd x') (snd x))
      (alloc_of_ptr p al') (alloc_of_ptr p al).
  Proof.
    intros A. unfold alloc_of_ptr. destruct (prov_allocation_id _) as [aid |]; [| constructor].
    destruct (lookup_alloc_refine aid A); cbn; constructor. split; auto.
  Qed.

  Lemma ls_free_block p : ls (fun _ _ : unit => True) (free_block p) (free_block p).
  Proof.
    unfold free_block. mbind; [apply ls_get_heap |]. intros h' h ->.
    destruct (lookup _ h) as [blk |]; [| constructor].
    mbind; [apply ls_get_mem |]. intros m' m M.
    mbind; [apply ls_app_allocs; now apply drop_allocs_of_refine |]. intros _ _ _.
    mbind; [apply ls_app_mem, mem_refine_free |]. intros _ _ _.
    apply ls_app_heap.
  Qed.

  (* related maps have the same keys, in the same order *)
  Lemma sorted_keys {V} (l : list (Z * V)) :
    Sorted.Sorted (@IM.lt_key V) l -> Sorted.Sorted Z.lt (List.map fst l).
  Proof.
    induction 1 as [| a l _ IH HD]; cbn; constructor; auto.
    destruct HD; cbn; constructor; auto.
  Qed.

  Lemma elements_keys {V} (m : IntMap V) k :
    In k (List.map fst (IM.elements m)) <-> IM.mem k m = true.
  Proof.
    rewrite <- IP.F.mem_in_iff, IP.F.elements_in_iff, in_map_iff. split.
    - intros ([k0 v] & <- & H). exists v. apply SetoidList.In_InA; [apply IP.eqke_equiv | exact H].
    - intros (v & H). apply SetoidList.InA_alt in H as ([k0 v0] & [K E] & H). cbn in K, E. subst.
      exists (k0, v0). auto.
  Qed.

  Lemma IM_Refine_elements {V} (R : V -> V -> Prop) (m' m : IntMap V) :
    IM_Refine R m' m ->
    Forall2 (fun a b => fst a = fst b /\ R (snd a) (snd b)) (IM.elements m') (IM.elements m).
  Proof.
    intros [DOM REL].
    assert (K : List.map fst (IM.elements m') = List.map fst (IM.elements m)).
    { assert (E : SetoidList.eqlistA Logic.eq (List.map fst (IM.elements m'))
                    (List.map fst (IM.elements m))).
      { apply (@SetoidList.SortA_equivlistA_eqlistA _ Logic.eq _ Z.lt); try typeclasses eauto.
        - apply sorted_keys, IM.elements_3.
        - apply sorted_keys, IM.elements_3.
        - intros k. rewrite !SetoidList.InA_alt. split; intros (y & -> & H); exists y;
            (split; [reflexivity |]); apply elements_keys; apply elements_keys in H;
            unfold member in DOM; now apply DOM. }
      clear - E. induction E; subst; auto. }
    assert (F : forall k v, In (k, v) (IM.elements m) -> IM.find k m = Some v).
    { intros k v H. apply IM.find_1, IM.elements_2.
      apply SetoidList.In_InA; [apply IP.eqke_equiv | exact H]. }
    assert (F' : forall k v, In (k, v) (IM.elements m') -> IM.find k m' = Some v).
    { intros k v H. apply IM.find_1, IM.elements_2.
      apply SetoidList.In_InA; [apply IP.eqke_equiv | exact H]. }
    revert K F F'. generalize (IM.elements m') as l'. generalize (IM.elements m) as l.
    induction l as [| [k v] l IH]; intros [| [k' v'] l'] K F F'; try discriminate K; constructor.
    - cbn in K. inversion K; subst. split; [reflexivity |]. cbn.
      eapply REL; [apply F' | apply F]; now left.
    - apply IH; [cbn in K; now inversion K | |]; intros; [apply F | apply F']; now right.
  Qed.

  Lemma empty_heap_block_at_refine z al' al :
    allocs_refine al' al -> empty_heap_block_at z al' = empty_heap_block_at z al.
  Proof.
    intros A. unfold empty_heap_block_at. apply IM_Refine_elements in A.
    induction A as [| [k' r'] [k r] l' l [K (B & Sz & Kd & _)] _ IH]; [reflexivity |].
    cbn in K, B, Sz, Kd. subst k'. cbn [find]. rewrite B, Sz, Kd.
    destruct (match ar_kind r with AK_Heap => _ | _ => false end); [reflexivity | exact IH].
  Qed.

  Lemma ls_Free p : ls (fun _ _ : unit => True) (Free p) (Free p).
  Proof.
    unfold Free. mbind; [apply ls_get_allocs |]. intros al' al A.
    rewrite (empty_heap_block_at_refine _ A).
    destruct (alloc_of_ptr_refine p A) as [| [aid' r'] [aid r] [E (B & _ & K & _)]].
    - mbind; [apply ls_get_mem |]. intros m' m [M W]. unfold read_byte_raw_mem.
      pose proof (IM_Refine_lookup _ _ _ M (ptr_to_int p)) as L. unfold lookup in L.
      destruct L as [| [b' aid'] [b aid] [_ E]].
      + destruct (empty_heap_block_at _ al) as [o |]; [| constructor].
        mbind; [apply ls_check_access_key |]. intros _ _ _.
        mbind; [apply ls_free_block |]. intros _ _ _.
        apply ls_app_allocs. intros a' a Ha. now apply IM_Refine_remove.
      + cbn in E. subst. mbind; [apply ls_check_access |]. intros _ _ _. apply ls_free_block.
    - cbn in E, B, K. subst. rewrite K, B. destruct (ar_kind r); try constructor.
      destruct (_ =? _)%Z; [| constructor].
      mbind; [apply ls_free_block |]. intros _ _ _.
      apply ls_app_allocs. intros a' a Ha. now apply allocs_refine_drop.
  Qed.

  Lemma ls_Object_bounds p : ls Logic.eq (Object_bounds p) (Object_bounds p).
  Proof.
    unfold Object_bounds. mbind; [apply ls_get_allocs |]. intros al' al A. constructor.
    destruct (alloc_of_ptr_refine p A) as [| [aid' r'] [aid r] [E (B & Sz & _)]]; [reflexivity |].
    cbn in *. now rewrite B, Sz.
  Qed.

  Lemma ls_Seal_object p : ls (fun _ _ : unit => True) (Seal_object p) (Seal_object p).
  Proof.
    unfold Seal_object. mbind; [apply ls_get_allocs |]. intros al' al A.
    destruct (alloc_of_ptr_refine p A) as [| [aid' r'] [aid r] [E (B & Sz & K & Wr & Al & Ex)]];
      [constructor; auto |].
    cbn in *. subst. apply ls_app_allocs. intros a' a Ha.
    apply allocs_refine_set; [repeat split; cbn; auto | exact Ha].
  Qed.

  Lemma ls_Set_lifetime alive p :
    ls (fun _ _ : unit => True) (Set_lifetime alive p) (Set_lifetime alive p).
  Proof.
    unfold Set_lifetime. mbind; [apply ls_get_allocs |]. intros al' al A.
    destruct (alloc_of_ptr_refine p A) as [| [aid' r'] [aid r] [E (B & Sz & K & Wr & Al & Ex)]];
      [constructor |].
    cbn in *. subst. rewrite K, B, Sz. destruct (ar_kind r); try constructor.
    destruct (_ =? _)%Z; [| constructor].
    mbind.
    { apply ls_app_allocs. intros a' a Ha.
      apply allocs_refine_set; [repeat split; cbn; auto | exact Ha]. }
    intros _ _ _. apply ls_app_mem. intros m' m M.
    apply mem_refine_add_all; [apply poison_bytes_ok | exact M].
  Qed.

  Lemma ls_Function_key p : ls Logic.eq (Function_key p) (Function_key p).
  Proof.
    unfold Function_key. mbind; [apply ls_read_byte_raw |].
    intros [b' aid'] [b aid] [[_ Ha] _]; cbn in *. subst aid'.
    mbind; [apply ls_check_access |]. intros _ _ _.
    mbind; [apply ls_get_allocs |]. intros al' al A.
    destruct (lookup_alloc_refine aid A) as [| r' r (_ & _ & K & _)]; [constructor |].
    rewrite K. destruct (allocation_id_key aid); [| constructor].
    destruct (ar_kind r); constructor; reflexivity.
  Qed.

  (** ** Exposure *)

  Lemma ls_Expose p : ls (fun _ _ : unit => True) (Expose p) (Expose p).
  Proof.
    unfold Expose. mbind; [apply ls_get_allocs |]. intros al' al A.
    destruct (alloc_of_ptr_refine p A) as [| [aid' r'] [aid r] [E (B & Sz & K & Wr & Al & Ex)]];
      [constructor; auto |].
    cbn in *. subst. apply ls_app_allocs. intros a' a Ha.
    apply allocs_refine_set; [repeat split; cbn; auto | exact Ha].
  Qed.

  Lemma ls_Inttoptr_prov : ls Logic.eq Inttoptr_prov Inttoptr_prov.
  Proof.
    unfold Inttoptr_prov. mbind; [apply I2F_memS_exposed_prov |]. intros a' a ->.
    constructor. reflexivity.
  Qed.

  (** ** Conversions

      A conversion between pointers and integers gives poison for a poison
      operand and touches nothing.  For an operand that refines poison the
      target may do more: [ptrtoint] exposes the object of its pointer, and
      [inttoptr] asks the angel for a provenance.  The states stay related,
      the target having exposed more. *)

  Abbreviation rel := (mem_rel (A1 := ptr) (A2 := ptr) (angel_sem (Pa := Pa)) (angel_sem (Pa := Pa))).

  Lemma IM_Refine_update {V} (R : V -> V -> Prop) k v' (m' m : IntMap V) r0 :
    IM.find k m' = Some r0 -> (forall v, IM.find k m = Some v -> R v' v) ->
    IM_Refine R m' m -> IM_Refine R (IM.add k v' m') m.
  Proof.
    intros F H [D L]. split.
    - intros k0. unfold member in *. rewrite IP.F.add_b. unfold IP.F.eqb.
      destruct (IP.F.eq_dec k k0) as [-> |]; cbn; [| apply D].
      rewrite <- D, IP.F.mem_find_b, F. tauto.
    - intros k0 e e' L1 L2. unfold lookup in *. rewrite IP.F.add_o in L1.
      destruct (IP.F.eq_dec k k0) as [-> |]; [inversion L1; subst; now apply H | eapply L; eauto].
  Qed.

  Lemma SR_expose p σ' σ aid r' :
    SR σ' σ -> alloc_of_ptr p (state_allocs σ') = Some (aid, r') ->
    SR (mkState (state_memory_stack σ') (state_provenance σ')
          (set_alloc aid (mkAllocRecord (ar_base r') (ar_size r') (ar_kind r') (ar_writable r')
                            (ar_alive r') true) (state_allocs σ'))
          (state_exposed_candidates σ')) σ.
  Proof.
    intros [M F Hp P A C] E. constructor; cbn; auto.
    unfold alloc_of_ptr in E. destruct (prov_allocation_id _) as [aid0 |]; [| discriminate E].
    unfold lookup_alloc in E. unfold set_alloc.
    destruct (allocation_id_key aid0) as [k |] eqn:K; [| discriminate E].
    destruct (IM.find k (state_allocs σ')) as [r0 |] eqn:F0; inversion E; subst. rewrite K.
    eapply IM_Refine_update; [exact F0 | | exact A].
    intros v Fv. pose proof (IM_Refine_lookup _ _ _ A k) as L. unfold lookup in L.
    rewrite F0, Fv in L. inversion L as [| ? ? (B & Sz & Kd & Wr & Al & _)]; subst.
    repeat split; auto.
  Qed.

  (* the target exposes, the source does nothing *)
  Lemma tgt_expose_by {X Y} conv p (k : unit -> memM X) (m : memM Y) Φ σ' σ :
    SR σ' σ -> (forall σ'', SR σ'' σ -> rel Φ (k tt) σ'' m σ) ->
    rel Φ (x <- expose_by conv p ;; k x) σ' m σ.
  Proof.
    intros H K. destruct conv; cbn; try (now apply K).
    unfold Expose, get_allocs, app_allocs. cbn. apply MR_get_l.
    destruct (alloc_of_ptr p (state_allocs σ')) as [[aid r'] |] eqn:E; cbn; [| now apply K].
    apply MR_get_l, MR_put_l. apply K. eapply SR_expose; eauto.
  Qed.

  (* the target computes, the source has its result *)
  Lemma tgt_lift {X} (R : X -> X -> Prop) (c : EOU X) (x : X) σ' σ :
    SR σ' σ -> ok c -> (forall a, c = raise_ret a -> R a x) ->
    rel (post R) (lift c) σ' (Mret x) σ.
  Proof.
    intros H [U E] Hr. destruct c; cbn in *; try tauto; [apply MR_oom | apply MR_ret; split; auto].
  Qed.

  Lemma coerce_ok bits z : ok (coerce_integer_to_int bits z).
  Proof.
    destruct bits; [apply ok_ret |]. unfold coerce_integer_to_int. apply ok_bind.
    - rewrite VMemInt_iptr_mrepr_from_Z. split; apply from_Z_no_ub_err.
    - intros; apply ok_ret.
  Qed.

  Lemma ls_convert_impure_base conv t1 t2 b :
    ls Logic.eq (convert_impure_base conv t1 b t2) (convert_impure_base conv t1 b t2).
  Proof.
    unfold convert_impure_base. destruct conv.
    - mbind; [instantiate (1 := Logic.eq); destruct t1, t2; cbn; constructor; auto |]. intros _ _ _.
      destruct b; try apply ls_lift_same;
        (mbind; [apply ls_Inttoptr_prov |]); intros pr' pr ->; apply ls_lift_same.
    - mbind; [instantiate (1 := Logic.eq); destruct t1, t2; cbn; constructor; auto |]. intros _ _ _.
      destruct b, t2; try apply ls_lift_same; try apply I2F_Merr_l;
        (mbind; [apply ls_Expose |]); intros _ _ _; apply ls_lift_same.
    - mbind; [instantiate (1 := Logic.eq); destruct t1, t2; cbn; constructor; auto |]. intros _ _ _.
      destruct b, t2; try apply ls_lift_same; try apply I2F_Merr_l;
        (mbind; [instantiate (1 := Logic.eq); constructor; auto |]); intros _ _ _; apply ls_lift_same.
    - constructor.
  Qed.

  (** ** A pointer without provenance in the source

      It is based on no object and may access none: an access, a call
      and a [free] through it are undefined, sealing fails, and
      [ptrtoint] exposes nothing. *)

  Lemma alloc_of_ptr_nil p al : ptr_provenance p = nil_prov -> alloc_of_ptr p al = None.
  Proof. intros N. unfold alloc_of_ptr. now rewrite N, prov_allocation_id_nil. Qed.

  Lemma src_Read_byte_nil {X} (m' : memM X) Φ σ' σ p :
    ptr_provenance p = nil_prov -> rel Φ m' σ' (Read_byte p) σ.
  Proof.
    intros N. unfold Read_byte, read_byte_raw. cbn. apply MR_get_r.
    destruct (read_byte_raw_mem _ _) as [[b aid] |]; cbn; [| apply MR_ub].
    unfold check_access. rewrite N, access_allowed_nil, prov_keys_nil. apply MR_ub.
  Qed.

  Lemma src_Write_byte_nil {X} (m' : memM X) Φ σ' σ p b :
    ptr_provenance p = nil_prov -> rel Φ m' σ' (Write_byte p b) σ.
  Proof.
    intros N. unfold Write_byte, read_byte_raw. cbn. apply MR_get_r.
    destruct (read_byte_raw_mem _ _) as [[b0 aid] |]; cbn; [| apply MR_ub].
    unfold check_access. rewrite N, access_allowed_nil, prov_keys_nil. apply MR_ub.
  Qed.

  Lemma src_Function_key_nil {X} (m' : memM X) Φ σ' σ p :
    ptr_provenance p = nil_prov -> rel Φ m' σ' (Function_key p) σ.
  Proof.
    intros N. unfold Function_key, read_byte_raw. cbn. apply MR_get_r.
    destruct (read_byte_raw_mem _ _) as [[b0 aid] |]; cbn; [| apply MR_ub].
    unfold check_access. rewrite N, access_allowed_nil, prov_keys_nil. apply MR_ub.
  Qed.

  Lemma src_Free_nil {X} (m' : memM X) Φ σ' σ p :
    ptr_provenance p = nil_prov -> rel Φ m' σ' (Free p) σ.
  Proof.
    intros N. unfold Free, get_allocs, get_mem. cbn. apply MR_get_r.
    rewrite (alloc_of_ptr_nil _ _ N). cbn. apply MR_get_r.
    destruct (read_byte_raw_mem _ _) as [[b aid] |]; cbn.
    - unfold check_access. rewrite N, access_allowed_nil, prov_keys_nil. apply MR_ub.
    - destruct (empty_heap_block_at _ _); cbn; [| apply MR_ub].
      unfold check_access_key. rewrite N, prov_keys_nil. apply MR_ub.
  Qed.

  Lemma src_expose_by_nil {X Y} conv p (m' : memM X) (k : unit -> memM Y) Φ σ' σ :
    ptr_provenance p = nil_prov -> rel Φ m' σ' (k tt) σ ->
    rel Φ m' σ' (x <- expose_by conv p ;; k x) σ.
  Proof.
    intros N K. destruct conv; cbn; try exact K.
    unfold Expose, get_allocs. cbn. apply MR_get_r. rewrite (alloc_of_ptr_nil _ _ N). exact K.
  Qed.

  Lemma rel_lift_same {X} (R : X -> X -> Prop) (c : EOU X) σ' σ :
    SR σ' σ -> (forall x, R x x) -> rel (post R) (lift c) σ' (lift c) σ.
  Proof.
    intros H HR. destruct c; cbn;
      first [apply MR_ub | apply MR_err | apply MR_oom | apply MR_ret; split; auto].
  Qed.

  (** ** Accesses through pointers that refine *)

  Lemma Read_byte_mono p' p :
    RP p' p -> triple SR (Read_byte p') (Read_byte p) (post byte_ok).
  Proof.
    intros [A [N | E]].
    - intros σ' σ _. now apply src_Read_byte_nil.
    - rewrite (@ptr_ext _ _ _ A E). apply lockstep_triple, ls_Read_byte.
  Qed.

  Lemma Write_byte_mono p' p b' b :
    RP p' p -> byte_refine RP b' b -> memory_byte_wf b ->
    triple SR (Write_byte p' b') (Write_byte p b) (post (fun _ _ : unit => True)).
  Proof.
    intros [A [N | E]] Hb Wb.
    - intros σ' σ _. now apply src_Write_byte_nil.
    - rewrite (@ptr_ext _ _ _ A E). now apply lockstep_triple, ls_Write_byte.
  Qed.

  Lemma get_consecutive_ptrs_mono p' p n :
    RP p' p -> eou_rel (Forall2 RP) (get_consecutive_ptrs p' n) (get_consecutive_ptrs p n).
  Proof.
    intros H. unfold get_consecutive_ptrs.
    eapply eou_rel_bind; [apply eou_rel_refl |]. intros ixs ? <-.
    eapply eou_rel_map_monad_acc2; [apply Forall2_refl_eq |]. intros ix ? <-.
    unfold ptr_byte_offset. rewrite (ptr_refine_addr H). now apply ptr_refine_int_to_ptr.
  Qed.

  Lemma consecutive_triple p' p n :
    RP p' p ->
    triple SR (lift (get_consecutive_ptrs p' n)) (lift (get_consecutive_ptrs p n))
      (post (Forall2 RP)).
  Proof.
    intros H σ' σ Hσ. apply mem_rel_lift.
    destruct (get_consecutive_ptrs_mono n H); constructor. now split.
  Qed.

  Lemma read_bytes_mono p' p n :
    RP p' p -> triple SR (read_bytes p' n) (read_bytes p n) (post (Forall2 byte_ok)).
  Proof.
    intros H. unfold read_bytes. eapply mem_triple_bind; [now apply consecutive_triple |].
    intros l' l σ' σ [Hσ F].
    eapply mem_triple_map_monad_acc with (I := SR) (RX := RP) (RY := byte_ok);
      [| exact F | exact Hσ].
    intros a' a Ha. now apply Read_byte_mono.
  Qed.

  Lemma read_value_mono dt bs' bs :
    Forall2 (byte_refine RP) bs' bs -> Forall memory_byte_wf bs ->
    eou_rel (dvalue_refine RP) (read_memory_bytes bs' dt) (read_memory_bytes bs dt).
  Proof.
    intros F W. apply read_memory_bytes_mono; auto using RP_bytes.
    - apply @ptr_refine_addr.
    - intros z. destruct (int_to_ptr z nil_prov); constructor. apply ptr_refine_refl.
  Qed.

  Lemma read_dvalue_mono dt p' p :
    RP p' p -> triple SR (read_dvalue dt p') (read_dvalue dt p) (post (dvalue_refine_at RP dt)).
  Proof.
    intros H. unfold read_dvalue. eapply mem_triple_bind; [now apply read_bytes_mono |].
    intros bs' bs σ' σ [Hσ F0]. destruct (byte_ok_split F0) as [F W]. apply mem_rel_lift.
    assert (W' : Forall memory_byte_wf bs').
    { clear - F0. induction F0 as [| ? ? ? ? [? ?] _ IH]; constructor; eauto using byte_refine_wf. }
    pose proof (read_value_mono dt F W) as M.
    destruct (read_memory_bytes bs' dt) eqn:E', (read_memory_bytes bs dt) eqn:E;
      inversion M; subst; try (constructor; fail). apply ER_ret.
    split; [assumption |].
    repeat split;
      [assumption | exact (read_memory_bytes_has_dtyp _ W' E')
      | exact (read_memory_bytes_has_dtyp _ W E)].
  Qed.

  Lemma write_bytes_mono p' p bs' bs :
    RP p' p -> Forall2 byte_ok bs' bs ->
    triple SR (write_bytes p' bs') (write_bytes p bs) (post (fun _ _ : unit => True)).
  Proof.
    intros H F. unfold write_bytes. rewrite (Forall2_length_N F).
    eapply mem_triple_bind; [now apply consecutive_triple |].
    intros l' l σ' σ [Hσ Fl]. rewrite !zip_acc_eq.
    eapply mem_rel_mono;
      [| eapply mem_triple_loop_monad
           with (I := SR) (RX := prod_rel RP byte_ok) (RY := fun _ _ : unit => True);
         [| eapply Forall2_zip; eassumption | exact Hσ]].
    - intros ? ? ? ? ?. now split.
    - intros [pa ba] [pb bb] [Hp [Hb Wb]]; cbn in *. now apply Write_byte_mono.
  Qed.

  Lemma write_dvalue_mono p' p dt v' v :
    RP p' p -> dvalue_refine_at RP dt v' v ->
    triple SR (write_dvalue p' dt v') (write_dvalue p dt v) (post (fun _ _ : unit => True)).
  Proof.
    intros Hp H. unfold write_dvalue.
    destruct (dvalue_to_memory_bytes_ret None (proj2 (proj2 H))) as [bs E].
    pose proof (dvalue_to_memory_bytes_mono None H) as M. rewrite E in *.
    pose proof (dvalue_to_memory_bytes_wf _ _ _ E) as W.
    inversion M as [bs' ? F | | |]; subst; cbn; [| intros ? ? ?; apply MR_oom].
    apply write_bytes_mono; [exact Hp |]. clear - F W.
    induction F; inversion W; subst; constructor; auto.
  Qed.

  (* one value, stored at two addresses that refine *)
  Lemma write_dvalue_same p' p dt v :
    RP p' p ->
    triple SR (write_dvalue p' dt v) (write_dvalue p dt v) (post (fun _ _ : unit => True)).
  Proof.
    intros Hp. unfold write_dvalue.
    destruct (dvalue_to_memory_bytes dt v None) as [s | s | s | bs] eqn:E; cbn.
    - intros ? ? ?. apply MR_err.
    - intros ? ? ?. apply MR_oom.
    - intros ? ? ?. apply MR_ub.
    - pose proof (dvalue_to_memory_bytes_wf _ _ _ E) as W.
      apply write_bytes_mono; [exact Hp |]. clear - W.
      induction W; constructor; auto. split; [apply bv_refine_refl; apply ptr_refine_refl | assumption].
  Qed.

  Lemma Free_mono p' p :
    RP p' p -> triple SR (Free p') (Free p) (post (fun _ _ : unit => True)).
  Proof.
    intros [A [N | E]].
    - intros σ' σ _. now apply src_Free_nil.
    - rewrite (@ptr_ext _ _ _ A E). apply lockstep_triple, ls_Free.
  Qed.

  Lemma Function_key_mono p' p :
    RP p' p -> triple SR (Function_key p') (Function_key p) (post Logic.eq).
  Proof.
    intros [A [N | E]].
    - intros σ' σ _. now apply src_Function_key_nil.
    - rewrite (@ptr_ext _ _ _ A E). apply lockstep_triple, ls_Function_key.
  Qed.

  Lemma base_refine_same b : base_refine RP b b.
  Proof. apply base_refine_refl, ptr_refine_refl. Qed.

  Lemma convert_impure_base_mono conv t1 t2 b' b :
    base_refine_at RP t1 b' b ->
    triple SR (convert_impure_base conv t1 b' t2) (convert_impure_base conv t1 b t2)
      (post (base_refine RP)).
  Proof.
    intros (R & T' & T).
    assert (SAME : forall x, triple SR (convert_impure_base conv t1 x t2)
                          (convert_impure_base conv t1 x t2) (post (base_refine RP))).
    { intros x. eapply mem_triple_mono; [| | apply lockstep_triple, ls_convert_impure_base]; auto.
      intros ? ? ? ? [? ->]. split; [assumption | apply base_refine_same]. }
    unfold base_typed in T, T'.
    destruct R as [b' | p' p [A [N | E]] | | | | | | sz bv' bv Hbv]; try apply SAME.
    2: { (* a pointer without provenance in the source: it exposes nothing *)
      intros σ' σ Hσ. unfold convert_impure_base.
      destruct conv; [| | | apply MR_err].
      - destruct t1, t2; try apply MR_err; discriminate T.
      - destruct t1, t2; try apply MR_err; try discriminate T.
        all: apply src_expose_by_nil; [exact N |].
        all: apply tgt_expose_by; [assumption |]; intros σ'' Hσ''.
        all: rewrite A; apply rel_lift_same; [assumption | apply base_refine_same].
      - destruct t1, t2; try apply MR_err; try discriminate T.
        all: apply src_expose_by_nil; [exact N |].
        all: apply tgt_expose_by; [assumption |]; intros σ'' Hσ''.
        all: rewrite A; apply rel_lift_same; [assumption | apply base_refine_same]. }
    2: { rewrite (@ptr_ext _ _ _ A E). apply SAME. }
    - (* the source's operand is poison *)
      intros σ' σ Hσ. unfold convert_impure_base.
      destruct conv; [| | | apply MR_err].
      + destruct t1, t2; try apply MR_err; destruct b'; try discriminate T'; cbn.
        all: try (apply MR_ret; split; [assumption | constructor]).
        all: (eapply MR_ang_l with (a := Datatypes.None); [reflexivity | exact I |]); cbn.
        all: apply tgt_lift; [assumption | apply ok_fmap; split; apply int_to_ptr_no_ub_err
                             | intros; constructor].
      + destruct t1, t2; try apply MR_err; destruct b'; try discriminate T'.
        all: try (cbn; apply MR_ret; split; [assumption | constructor]).
        all: apply tgt_expose_by; [assumption |]; intros σ'' Hσ''.
        all: apply tgt_lift; [assumption | apply coerce_ok | intros; constructor].
      + destruct t1, t2; try apply MR_err; destruct b'; try discriminate T'.
        all: try (cbn; apply MR_ret; split; [assumption | constructor]).
        all: apply tgt_expose_by; [assumption |]; intros σ'' Hσ''.
        all: apply tgt_lift; [assumption | apply coerce_ok | intros; constructor].
    - (* a byte value is at no type that is converted *)
      intros σ' σ Hσ. unfold convert_impure_base.
      destruct conv, t1, t2; try apply MR_err; discriminate T.
  Qed.

  (** What each side returns, added to a triple. *)
  Lemma triple_returns {X} (Pre : State -> State -> Prop) (m' m : memM X) Φ (Q' Q : X -> Prop) :
    returns Q' m' -> returns Q m -> triple Pre m' m Φ ->
    triple Pre m' m (fun σ' x' σ x => Φ σ' x' σ x /\ Q' x' /\ Q x).
  Proof. intros R' R H σ' σ Hσ. apply mem_rel_returns; auto. Qed.

  (* a conversion answers with a value of the type it converts to, which
     is not [void] *)
  Lemma convert_impure_base_ok conv t1 b t2 :
    returns (fun x => base_ok t2 x /\ NO_VOID_base t2) (convert_impure_base conv t1 b t2).
  Proof.
    unfold convert_impure_base. destruct conv; [| | | exact I].
    all: destruct t1, t2; cbn; try exact I; destruct b; cbn; try exact I.
    all: try solve [repeat split; cbn; auto using Pos.eqb_refl].
    all: intros;
      repeat match goal with
        | |- context [int_to_ptr ?z ?p] => destruct (int_to_ptr z p); cbn
        end;
      try exact I; try solve [repeat split; cbn; auto using Pos.eqb_refl].
    all: try (eapply (returns_bind (fun _ => True)); [apply returns_top | intros _ _]).
    all: repeat match goal with
           | |- context [VellvmIntegers.mrepr ?z] => destruct (VellvmIntegers.mrepr z); cbn
           end;
      try exact I;
      repeat split; unfold base_typed; cbn; auto using Pos.eqb_refl.
  Qed.

  (* A conversion answers at the type it converts to, or with the same
     value on both sides: a vector of no lanes at a type that is not
     converted to is not of its type. *)
  Lemma convert_impure_mono conv t1 t2 v' v :
    dvalue_refine_at RP t1 v' v ->
    triple SR (convert_impure conv t1 v' t2) (convert_impure conv t1 v t2)
      (post (fun r' r => dvalue_refine_at RP t2 r' r \/ r' = r)).
  Proof.
    intros H. unfold convert_impure.
    destruct t1 as [a | ? ? | [|] sz t1].
    - apply refine_at_base_inv in H as (x' & x & -> & -> & Hx).
      destruct (get_base_conversion_type _ t2) as [[a' b'] |] eqn:G; [| intros ? ? ?; apply MR_err].
      destruct t2; inversion G; subst.
      eapply mem_triple_bind;
        [apply triple_returns;
         [apply convert_impure_base_ok | apply convert_impure_base_ok
         | now apply convert_impure_base_mono] |].
      intros r' r σ' σ ([Hσ Hr] & [O' _] & [O _]). apply MR_ret. split; [assumption |].
      left. repeat split; [now apply dvalue_refine_Base | now apply base_ok_has..].
    - intros σ' σ Hσ. destruct v as [x | |]; [| apply MR_err | apply MR_err].
      cbn. apply MR_err.
    - destruct (get_vector_conversion_type _ t2) as [[a b] |] eqn:G;
        [| intros σ' σ Hσ; destruct (vector_elts sz v); apply MR_err].
      assert (t1 = DTYPE_Base a /\ t2 = DTYPE_Array true sz (DTYPE_Base b)) as [-> ->].
      { cbn in G. destruct t1; try discriminate G. destruct t2 as [| | [|] n []]; try discriminate G.
        destruct (N.eqb _ _) eqn:Q; inversion G. apply N.eqb_eq in Q. now subst. }
      pose proof (proj1 (proj2 H)) as T'. pose proof (proj2 (proj2 H)) as T.
      destruct (refine_at_lanes H) as (xs' & xs & E' & E & F).
      pose proof (vector_elts_length T' E') as L'. pose proof (vector_elts_length T E) as L.
      rewrite length_map in L', L. rewrite E', E.
      rewrite !map_monad_to_base.
      eapply mem_triple_bind.
      { apply mem_triple_ret with (Φ := fun σ' l' σ l => SR σ' σ /\ l' = xs' /\ l = xs). auto. }
      intros l' l σ' σ (Hσ & -> & ->). revert σ' σ Hσ.
      eapply mem_triple_bind.
      { apply triple_returns;
          [apply returns_map_monad; intros; apply convert_impure_base_ok
          | apply returns_map_monad; intros; apply convert_impure_base_ok |].
        eapply mem_triple_map_monad with (RX := base_refine_at RP a) (RY := base_refine RP);
          [| exact F].
        intros; now apply convert_impure_base_mono. }
      intros r' r σ' σ ([Hσ Fr] & [O' Lr'] & [O Lr]). apply MR_ret. split; [assumption |].
      destruct O as [| x r [Ox NV] O].
      + right. inversion Fr. reflexivity.
      + left. repeat split; [now apply canonicalize_lanes_mono | |].
        * apply canonicalize_lanes_typed; [exact NV | | congruence].
          eapply Forall_impl; [| exact O']. now intros ? [].
        * apply canonicalize_lanes_typed; [exact NV | | congruence].
          constructor; [exact Ox |]. eapply Forall_impl; [| exact O]. now intros ? [].
    - intros σ' σ Hσ. destruct v as [x | |]; [| apply MR_err | apply MR_err].
      cbn. apply MR_err.
  Qed.

  (** ** The events of the memory

      Two events are related when they are the same operation on operands
      that refine.  A store and a conversion take their operand at the type
      of the event.  The check of an [inbounds] address computation is not
      monotone in its operands by itself: where the operands differ, the
      source's result, which the check gives back or replaces by poison,
      has to be poison already. *)

  Variant memE_refine : forall X, MemoryE X -> MemoryE X -> Prop :=
  | ME_Push : memE_refine MemPush MemPush
  | ME_Pop : memE_refine MemPop MemPop
  | ME_Alloca k t n al : memE_refine (Alloca k t n al) (Alloca k t n al)
  | ME_Load t a' a : dvalue_refine RP a' a -> memE_refine (Load t a') (Load t a)
  | ME_Store t a' a v' v :
      dvalue_refine RP a' a -> dvalue_refine_at RP t v' v ->
      memE_refine (Store t a' v') (Store t a v)
  | ME_Store_same t a' a v :
      dvalue_refine RP a' a -> memE_refine (Store t a' v) (Store t a v)
  | ME_Conv c t v' v t' :
      dvalue_refine_at RP t v' v -> memE_refine (Conv c t v' t') (Conv c t v t')
  | ME_InBounds t a' a vs' vs r' r :
      dvalue_refine_at RP (DTYPE_Base DTYPE_Pointer) r' r ->
      (dvalue_refine RP a' a /\ a <> DVALUE_Base DVALUE_Poison /\ vs' = vs)
      \/ r = DVALUE_Base DVALUE_Poison ->
      memE_refine (InBounds t a' vs' r') (InBounds t a vs r)
  | ME_Seal a' a : dvalue_refine RP a' a -> memE_refine (Seal a') (Seal a)
  | ME_Callee a' a : dvalue_refine RP a' a -> memE_refine (Callee a') (Callee a).

  (* Results.  What is loaded is of the type of the load, and what a
     bounds check answers is a pointer, on both sides.  A conversion
     answers at its type or with the same value ([convert_impure_mono]).
     Anything else is the same on both sides. *)
  Definition res_refine {X} (e : MemoryE X) : X -> X -> Prop :=
    match e in MemoryE X return X -> X -> Prop with
    | Load t _ => dvalue_refine_at RP t
    | Conv _ _ _ t => fun x' x => dvalue_refine_at RP t x' x \/ x' = x
    | InBounds _ _ _ _ => dvalue_refine_at RP (DTYPE_Base DTYPE_Pointer)
    | _ => Logic.eq
    end.

  Lemma dvalue_refine_same v : dvalue_refine RP v v.
  Proof. apply dvalue_refine_refl, ptr_refine_refl. Qed.

  (* only a pointer refines a pointer *)
  Lemma refine_pointer_inv a' p :
    dvalue_refine RP a' (DVALUE_Base (DVALUE_Pointer p)) ->
    exists p', a' = DVALUE_Base (DVALUE_Pointer p') /\ RP p' p.
  Proof.
    intros H. inversion H as [| b' b Hb | |]; subst. inversion Hb; subst. eauto.
  Qed.

  Lemma ptr_no_provenance_nil p : ptr_provenance p = nil_prov -> ptr_no_provenance p = true.
  Proof.
    intros N. unfold ptr_no_provenance. rewrite (int_to_ptr_ptr_to_int p N). cbn.
    destruct (eq_dec_ptr p p); [reflexivity | contradiction].
  Qed.

  Lemma ls_triple_unit (m' m : memM unit) :
    ls (fun _ _ => True) m' m -> triple SR m' m (post Logic.eq).
  Proof.
    intros H. eapply mem_triple_mono; [| | apply lockstep_triple, H]; auto.
    intros ? [] ? [] [? _]. split; auto.
  Qed.

  Lemma ls_triple_eq {X} (R : X -> X -> Prop) (m' m : memM X) :
    (forall x, R x x) -> ls Logic.eq m' m -> triple SR m' m (post R).
  Proof.
    intros HR H. eapply mem_triple_mono; [| | apply lockstep_triple, H]; auto.
    intros ? ? ? ? [? ->]. split; auto.
  Qed.

  (* the bounds of an object are read, and nothing is changed *)
  Lemma tgt_inbounds {Y} t a vs r (m : memM Y) Φ σ' σ :
    (forall x, rel Φ (Mret x) σ' m σ) -> rel Φ (handle_memoryM (InBounds t a vs r)) σ' m σ.
  Proof.
    intros H. cbn. destruct a as [[] | |]; try apply H.
    unfold Object_bounds, get_allocs. cbn. apply MR_get_l.
    destruct (alloc_of_ptr _ _) as [[aid rc] |]; cbn;
      [| destruct (ptr_no_provenance _ && _); apply H].
    destruct (gep_in_bounds _ _ _ _ _); apply H.
  Qed.

  Lemma src_inbounds_poison {X} t a vs (m' : memM X) Φ σ' σ :
    rel Φ m' σ' (Mret (DVALUE_Base DVALUE_Poison)) σ ->
    rel Φ m' σ' (handle_memoryM (InBounds t a vs (DVALUE_Base DVALUE_Poison))) σ.
  Proof.
    intros H. cbn. destruct a as [[] | |]; try apply H.
    unfold Object_bounds, get_allocs. cbn. apply MR_get_r.
    destruct (alloc_of_ptr _ _) as [[aid rc] |]; cbn;
      [| destruct (ptr_no_provenance _ && _); apply H].
    destruct (gep_in_bounds _ _ _ _ _); apply H.
  Qed.

  (* The bounds check on bases that refine.  A base without provenance
     in the source is in bounds of nothing: the source has poison if a
     step moves the pointer, and where none does the target's check
     passes too. *)
  Lemma inbounds_mono t a' a vs r' r :
    dvalue_refine RP r' r -> dvalue_refine RP a' a -> a <> DVALUE_Base DVALUE_Poison ->
    triple SR (handle_memoryM (InBounds t a' vs r')) (handle_memoryM (InBounds t a vs r))
      (post (dvalue_refine RP)).
  Proof.
    intros Hr Ha NP σ' σ Hσ.
    inversion Ha as [| b' b Hb | |]; subst; [contradiction | | |];
      try (cbn; apply MR_ret; split; assumption).
    destruct Hb as [b' | p' p [A [N | E]] | | | | | |];
      try (cbn; apply MR_ret; split; [assumption | assumption]).
    - contradiction.
    - assert (G : gep_stays t vs = true -> forall base size, gep_in_bounds t p' vs base size = true)
        by (intros S base size; unfold gep_in_bounds; now rewrite S).
      cbn -[gep_in_bounds gep_stays]. unfold Object_bounds, get_allocs.
      cbn -[gep_in_bounds gep_stays]. apply MR_get_r, MR_get_l.
      rewrite (alloc_of_ptr_nil _ (state_allocs σ) N), (ptr_no_provenance_nil _ N).
      cbn -[gep_in_bounds gep_stays].
      destruct (gep_stays t vs) eqn:S; cbn -[gep_in_bounds gep_stays].
      + destruct (alloc_of_ptr _ _) as [[aid rc] |]; cbn -[gep_in_bounds gep_stays].
        * rewrite (G eq_refl). apply MR_ret. split; assumption.
        * rewrite andb_false_r. apply MR_ret. split; assumption.
      + destruct (alloc_of_ptr _ _) as [[aid rc] |]; cbn -[gep_in_bounds gep_stays];
          [destruct (gep_in_bounds _ _ _ _ _) | destruct (ptr_no_provenance _ && _)];
          apply MR_ret; split; first [assumption | constructor].
    - rewrite (@ptr_ext _ _ _ A E). revert σ' σ Hσ. apply lockstep_triple. cbn.
      mbind; [apply ls_Object_bounds |]. intros ob' ob ->.
      destruct ob as [[base size] |];
        [| destruct (ptr_no_provenance _ && _); constructor; [constructor | assumption]].
      destruct (gep_in_bounds _ _ _ _ _); constructor; [assumption | constructor].
  Qed.

  (* a bounds check answers with the result it is handed, or poison *)
  Lemma inbounds_returns t a vs r :
    returns (fun x => x = r \/ x = DVALUE_Base DVALUE_Poison) (handle_memoryM (InBounds t a vs r)).
  Proof.
    cbn. destruct a as [[] | |]; cbn; auto.
    unfold Object_bounds, get_allocs. cbn. intros σ.
    destruct (alloc_of_ptr _ _) as [[aid rc] |]; cbn;
      [destruct (gep_in_bounds _ _ _ _ _) | destruct (ptr_no_provenance _ && _)]; cbn; auto.
  Qed.

  Theorem handle_memoryM_mono X (e' e : MemoryE X) :
    memE_refine e' e ->
    triple SR (handle_memoryM e') (handle_memoryM e) (post (res_refine e)).
  Proof.
    intros H. destruct H as [| | k t n al | t a' a Ha | t a' a v' v Ha Hv | t a' a v Ha | c t v' v t' Hv
                            | t a' a vs' vs r' r Hr Hs | a' a Ha | a' a Ha]; cbn [res_refine].
    - apply ls_triple_unit, ls_Mempush.
    - apply ls_triple_unit, ls_Mempop.
    - apply ls_triple_eq; [reflexivity |]. cbn.
      mbind; [apply ls_allocate_dtyp |]. intros p' p ->. constructor. reflexivity.
    - cbn. destruct a as [[] | |]; try (intros ? ? ?; apply MR_ub).
      destruct (refine_pointer_inv Ha) as (p' & -> & Hp). now apply read_dvalue_mono.
    - cbn. destruct a as [[] | |]; try (intros ? ? ?; apply MR_ub).
      destruct (refine_pointer_inv Ha) as (p' & -> & Hp).
      eapply mem_triple_mono; [| | apply write_dvalue_mono; eassumption]; auto.
      intros ? [] ? [] [? _]. split; auto.
    - cbn. destruct a as [[] | |]; try (intros ? ? ?; apply MR_ub).
      destruct (refine_pointer_inv Ha) as (p' & -> & Hp).
      eapply mem_triple_mono; [| | apply write_dvalue_same; eassumption]; auto.
      intros ? [] ? [] [? _]. split; auto.
    - now apply convert_impure_mono.
    - destruct Hr as (Hr & Tr' & Tr).
      eapply mem_triple_mono;
        [| | apply triple_returns with (Φ := post (dvalue_refine RP));
             [apply inbounds_returns | apply inbounds_returns |]].
      + intros ? ? Hx; exact Hx.
      + intros σ' x' σ x ([Hσ Hx] & Q' & Q). split; [assumption |].
        assert (TP : dvalue_has_dtyp (DVALUE_Base DVALUE_Poison) (DTYPE_Base DTYPE_Pointer))
          by now constructor.
        repeat split; [assumption | destruct Q' as [-> | ->] | destruct Q as [-> | ->]]; assumption.
      + destruct Hs as [(Ha & NP & ->) | ->].
        * now apply inbounds_mono.
        * intros σ' σ Hσ. apply src_inbounds_poison, tgt_inbounds. intros x.
          apply MR_ret. split; [assumption | constructor].
    - cbn. destruct a as [[] | |]; try (intros ? ? ?; apply MR_err).
      destruct (refine_pointer_inv Ha) as (p' & -> & [A [N | E]]).
      + intros σ' σ _. unfold Seal_object, get_allocs. cbn. apply MR_get_r.
        rewrite (alloc_of_ptr_nil _ _ N). apply MR_err.
      + rewrite (@ptr_ext _ _ _ A E). apply ls_triple_unit, ls_Seal_object.
    - cbn. destruct a as [[] | |]; try (intros ? ? ?; apply MR_ub).
      destruct (refine_pointer_inv Ha) as (p' & -> & Hp). now apply Function_key_mono.
  Qed.

  (** ** The intrinsics that touch the memory

      Copying and moving are stated for the same pointers and length; a
      marker of a lifetime for the same arguments, since it is not monotone
      in its argument. *)

  Theorem memcpy_mono src dst size vol :
    triple SR (memcpy src dst size vol) (memcpy src dst size vol) (post Logic.eq).
  Proof.
    apply ls_triple_unit. unfold memcpy. destruct (_ || _); [| constructor].
    mbind; [apply ls_read_bytes |]. intros bs' bs H. now apply ls_write_bytes.
  Qed.

  Theorem memmove_mono src dst size vol :
    triple SR (memmove src dst size vol) (memmove src dst size vol) (post Logic.eq).
  Proof.
    apply ls_triple_unit. unfold memmove.
    mbind; [apply ls_read_bytes |]. intros bs' bs H. now apply ls_write_bytes.
  Qed.

  Theorem memset_mono dst b' b len vol :
    byte_refine RP b' b -> memory_byte_wf b ->
    triple SR (memset dst b' len vol) (memset dst b len vol) (post Logic.eq).
  Proof.
    intros Hb Wb. apply ls_triple_unit. unfold memset. apply ls_write_bytes.
    apply Forall2_repeatN. split; assumption.
  Qed.

  Theorem handle_malloc_mono args align :
    triple SR (handle_malloc args align) (handle_malloc args align) (post Logic.eq).
  Proof.
    apply ls_triple_eq; [reflexivity |]. unfold handle_malloc.
    destruct args as [| [] []];
      first [apply I2F_Merr_l | apply ls_allocate_bytes, poison_bytes_ok].
  Qed.

  Theorem handle_free_mono args' args :
    Forall2 (base_refine RP) args' args ->
    triple SR (handle_free args') (handle_free args) (post Logic.eq).
  Proof.
    intros F. unfold handle_free.
    destruct F as [| b' b l' l Hb F]; [intros ? ? ?; apply MR_err |].
    destruct F; [| destruct b; intros ? ? ?; apply MR_err].
    destruct Hb as [b' | p' p Hp | | | | | |]; try (intros ? ? ?; apply MR_err).
    - intros ? ? ?. apply MR_ub.
    - intros σ' σ Hσ. rewrite (ptr_refine_addr Hp).
      destruct (_ =? _)%Z; [apply MR_ret; split; auto |].
      eapply mem_rel_mono; [| apply (Free_mono Hp); exact Hσ].
      intros ? [] ? [] [? _]. split; auto.
  Qed.

  Theorem handle_lifetime_mono alive args :
    triple SR (handle_lifetime alive args) (handle_lifetime alive args) (post Logic.eq).
  Proof.
    apply ls_triple_unit. unfold handle_lifetime.
    destruct args as [| [] [| [] []]]; first [apply I2F_Merr_l | apply ls_Set_lifetime].
  Qed.

End State.
