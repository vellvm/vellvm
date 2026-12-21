(** * Infinite to finite: the memory model

    The operations of the memory model, as computations of the memory
    monad ([memS]): related states, then each primitive and each
    handler.  Ported from the proofs on interaction trees; the monad is
    the same. *)

From Equations Require Import Equations.

From Stdlib Require Import
  Lia
  ZArith
  Strings.String
  List
  Morphisms.
Import ListNotations.

From ExtLib Require Import Structures.Monads.

From ITree Require Import Basics.HeterogeneousRelations.

From Vellvm Require Import
  Theory.EOURel
  Utils
  Syntax
  Params
  Integers
  VellvmIntegers
  EOU
  Implementations.DataLayout
  Implementations.Provenance
  Implementations.Pointer
  Implementations.IPtrInfinite
  Implementations.IPtrFinite
  Implementations.Memory
  Implementations.ParamsV
  Interfaces.Memory
  Semantics.DynamicValues
  Semantics.MemoryBytes
  Semantics.LLVMEvents
  Semantics.Operations
  Semantics.IntrinsicsDefinitions
  Handlers.Memory
  Theory.I2F.I2FRelations
  Theory.I2F.I2FValues
  Theory.I2F.I2FMemS
  Theory.I2F.I2FFreeze.

Import MonadNotation.

Existing Instance MemoryModelStateV.
Existing Instance MemoryModelPrimitivesV.

Section I2FMemory.
  Variable dl : data_layout.

  #[local] Abbreviation PInf := (I2FRelations.PInf dl).
  #[local] Abbreviation PFin := (I2FRelations.PFin dl).
  #[local] Abbreviation I2F_Iptr := (@I2FRelations.I2F_Iptr dl).
  #[local] Abbreviation I2F_Addr := (@I2FRelations.I2F_Addr dl).
  #[local] Abbreviation I2F_memory_bit := (@I2FRelations.I2F_memory_bit dl).
  #[local] Abbreviation I2F_dvalue_bv := (@I2FRelations.I2F_dvalue_bv dl _).
  #[local] Abbreviation I2F_dvalue_base := (@I2FRelations.I2F_dvalue_base dl).
  #[local] Abbreviation I2F_dvalue := (@I2FRelations.I2F_dvalue dl).
  #[local] Abbreviation I2F_memory_byte := (@I2FValues.I2F_memory_byte dl).

  #[local] Abbreviation pbits := (ptr_index_bits dl).
  #[local] Abbreviation IP64Bit := (IPBit pbits).

  #[local] Arguments ptr_index_bits : simpl never.

  #[local] Abbreviation eq := Logic.eq.

(** * Relating [ptr]/[EOU] operations underlying the memory model

    Pure facts about pointers and [EOU]-valued primitives (address
    creation, sequences of intptrs, integer coercions) that the state-ful
    lemmas below build on. *)

Lemma I2F_Addr_to_int : forall (p : @ptr (@PROV PInf) (@PTR PInf)) (p' : @ptr (@PROV PFin) (@PTR PFin)),
    I2F_Addr p' p -> @ptr_to_int _ _ (@P2I PInf) p = @ptr_to_int _ _ (@P2I PFin) p'.
Proof.
  intros [z pr] [i pr'] [HI ->]; cbn; red in HI; auto.
Qed.

(** [intptr_seq] traverses the SAME (Params-independent) index list on
    both sides: a single-list [map_monad] compatibility suffices. *)
Lemma I2F_intptr_seq : forall start size,
    eou_rel (Forall2 I2F_Iptr) (@intptr_seq IP64Bit start size) (@intptr_seq IPZ start size).
Proof.
  intros start size; unfold intptr_seq.
  rewrite 2 seq_map_monad_acc_eq.
  apply eou_rel_map_monad.
  intros a _; apply I2F_from_Z.
Qed.

Lemma I2F_ptr_byte_offset : forall p p' ix1 ix2,
    I2F_Addr p' p ->
    I2F_Iptr ix2 ix1 ->
    eou_rel I2F_Addr (@ptr_byte_offset PFin p' ix2) (@ptr_byte_offset PInf p ix1).
Proof.
  intros p p' ix1 ix2 HA HI.
  destruct p, p'; destruct HA as [HA ->]; red in HA, HI; subst.
  apply I2F_int_to_ptr.
Qed.

Lemma I2F_get_consecutive_ptrs : forall p p',
    I2F_Addr p' p ->
    forall n,
      eou_rel (Forall2 I2F_Addr)
        (@get_consecutive_ptrs PFin p' n)
        (@get_consecutive_ptrs PInf p n).
Proof.
  intros p p' Hp n; unfold get_consecutive_ptrs.
  eapply eou_rel_bind; [apply I2F_intptr_seq |].
  intros ixs1 ixs2 HIXS.
  eapply eou_rel_map_monad_acc2; eauto.
  intros ix1 ix2 Hix.
  apply I2F_ptr_byte_offset; auto.
Qed.

Lemma I2F_coerce_integer_to_int : forall b z,
    eou_rel I2F_dvalue_base (@coerce_integer_to_int PFin b z) (@coerce_integer_to_int PInf b z).
Proof.
  intros [sz|] z; unfold coerce_integer_to_int.
  - repeat constructor.
  - eapply eou_rel_bind; [apply I2F_from_Z |].
    intros i1 i2 Hi; repeat constructor; auto.
Qed.

Lemma I2F_no_overlap : forall (a1 a2 : @ptr (@PROV PInf) (@PTR PInf)) sz1
                              (a1' a2' : @ptr (@PROV PFin) (@PTR PFin)) sz2,
    I2F_Addr a1' a1 -> I2F_Addr a2' a2 ->
    @no_overlap _ _ (@overlaps_ptoi _ _ (@P2I PInf)) a1 sz1 a2 sz2 =
    @no_overlap _ _ (@overlaps_ptoi _ _ (@P2I PFin)) a1' sz1 a2' sz2.
Proof.
  intros [z1 pr1] [z2 pr2] sz1 [i1 pr1'] [i2 pr2'] sz2 [HI1 ->] [HI2 ->].
  red in HI1, HI2; subst.
  reflexivity.
Qed.


Lemma generate_num_poison_bytes_h_0 {Pa : Params} (start : N) :
  generate_num_poison_bytes_h start 0 = [].
Proof. reflexivity. Qed.

Lemma generate_num_poison_bytes_h_succ {Pa : Params} (start num : N) :
  generate_num_poison_bytes_h start (N.succ num) =
  poison_memory_byte :: generate_num_poison_bytes_h (N.succ start) num .
Proof.
  unfold generate_num_poison_bytes_h.
  rewrite !seq_map_acc_eq, !N_to_nat_safe_eq, Nnat.N2Nat.inj_succ.
  cbn [Nseq map]; reflexivity.
Qed.

Lemma I2F_generate_num_poison_bytes_h : forall start num,
    Forall2 I2F_memory_byte
      (@generate_num_poison_bytes_h PFin start num)
      (@generate_num_poison_bytes_h PInf start num).
Proof.
  intros start num; revert start; induction num using N.peano_ind; intros start.
  - rewrite 2 generate_num_poison_bytes_h_0; constructor.
  - rewrite 2 generate_num_poison_bytes_h_succ.
    constructor; auto.
    repeat constructor.
Qed.

Lemma I2F_generate_num_poison_bytes : forall num,
    Forall2 I2F_memory_byte
      (@generate_num_poison_bytes PFin num)
      (@generate_num_poison_bytes PInf num).
Proof.
  intros; apply I2F_generate_num_poison_bytes_h.
Qed.

Lemma I2F_generate_poison_bytes : forall dt,
    Forall2 I2F_memory_byte
      (@generate_poison_bytes PFin dt)
      (@generate_poison_bytes PInf dt).
Proof.
  intros; unfold generate_poison_bytes.
  rewrite I2F_store_size_dtyp.
  apply I2F_generate_num_poison_bytes.
Qed.

(** * State relation

    Componentwise relation on the concrete implementation's memory
    state: memories are related as [IM_Refine]-related maps of
    [I2F_byte]-related bytes, framestacks structurally, heaps as
    [IM_Refine]-related maps of [I2F_Addr]-related pointer lists,
    and provenances equal. *)

Definition I2F_byte (b' : @byte PFin) (b : @byte PInf) : Prop :=
  let '(mb, aid) := b in
  let '(mb', aid') := b' in
  I2F_memory_byte mb' mb /\ aid = aid'.

Definition I2F_memory : @memory PFin -> @memory PInf -> Prop := IM_Refine I2F_byte.

Definition I2F_Frame : @Frame PFin -> @Frame PInf -> Prop := Forall2 I2F_Addr.

Inductive I2F_Framestack : @Framestack PFin -> @Framestack PInf -> Prop :=
| I2F_FS_Singleton f f' : I2F_Frame f' f -> I2F_Framestack (Singleton f') (Singleton f)
| I2F_FS_Snoc s s' f f' :
  I2F_Framestack s' s -> I2F_Frame f' f -> I2F_Framestack (Snoc s' f') (Snoc s f)
.

Definition I2F_Heap : @Heap PFin -> @Heap PInf -> Prop := IM_Refine (Forall2 I2F_Addr).

Record I2F_Memory_stack (ms' : @Memory_stack PFin) (ms : @Memory_stack PInf) : Prop :=
  { i2f_ms_memory : I2F_memory (Memory_stack_memory ms') (Memory_stack_memory ms);
    i2f_ms_fs     : I2F_Framestack (Memory_stack_frame_stack ms') (Memory_stack_frame_stack ms);
    i2f_ms_heap   : I2F_Heap (Memory_stack_heap ms') (Memory_stack_heap ms)
  }.

Record I2F_State (σ' : @State PFin) (σ : @State PInf) : Prop :=
  { i2f_st_ms   : I2F_Memory_stack (state_memory_stack σ') (state_memory_stack σ);
    i2f_st_prov : state_provenance σ' = state_provenance σ;
    i2f_st_allocs : state_allocs σ' = state_allocs σ;
    i2f_st_exposed_candidates : state_exposed_candidates σ' = state_exposed_candidates σ
  }.

(* late binding keeps the states related: the same variable gets the same
   candidates *)
Lemma I2F_with_prov_variable σ σ' v :
  I2F_State σ' σ ->
  I2F_State (@with_prov_variable PFin σ' v) (@with_prov_variable PInf σ v).
Proof.
  intros [Hms Hprov Hal Hec]. constructor; cbn; auto.
  now rewrite Hal, Hec.
Qed.

(** ** [IM_Refine]/map-operation corollaries *)

Lemma I2F_free_frame_memory : forall f f',
    I2F_Frame f' f ->
    forall m1 m2, I2F_memory m2 m1 ->
    I2F_memory (@free_frame_memory PFin f' m2) (@free_frame_memory PInf f m1).
Proof.
  intros f f' HF; induction HF as [| [z pr] [i pr'] fs fs' [HI ->] HF' IH];
    intros m1 m2 Hm; [cbn; auto|].
  red in HI; subst.
  cbn [free_frame_memory fold_left free_byte] in *.
  apply IH.
  apply IM_Refine_remove; auto.
Qed.

Lemma I2F_free_block_memory : forall b b',
    Forall2 I2F_Addr b' b ->
    forall m1 m2, I2F_memory m2 m1 ->
    I2F_memory (@free_block_memory PFin b' m2) (@free_block_memory PInf b m1).
Proof.
  intros b b' HB; induction HB as [| [z pr] [i pr'] bs bs' [HI ->] HB' IH];
    intros m1 m2 Hm; [cbn; auto|].
  red in HI; subst.
  cbn [free_block_memory fold_left free_byte] in *.
  apply IH.
  apply IM_Refine_remove; auto.
Qed.

Lemma I2F_add_to_frame : forall ms1 ms2,
    I2F_Memory_stack ms2 ms1 ->
    forall (k1 : @ptr (@PROV PInf) (@PTR PInf)) (k2 : @ptr (@PROV PFin) (@PTR PFin)),
      I2F_Addr k2 k1 ->
    I2F_Memory_stack (@add_to_frame PFin ms2 k2) (@add_to_frame PInf ms1 k1).
Proof.
  intros [m1 s1 h1] [m2 s2 h2] [Hmem Hfs Hheap] k1 k2 Hk; cbn in *.
  destruct Hfs as [f f' Hf | s s' f f' Hs Hf].
  - constructor; cbn.
    + auto.
    + apply I2F_FS_Singleton; constructor; auto.
    + auto.
  - constructor; cbn.
    + auto.
    + apply I2F_FS_Snoc; auto; constructor; auto.
    + auto.
Qed.

Lemma I2F_add_all_to_frame : forall (ks1 : list (@ptr (@PROV PInf) (@PTR PInf)))
                                    (ks2 : list (@ptr (@PROV PFin) (@PTR PFin))),
    Forall2 I2F_Addr ks2 ks1 ->
    forall ms1 ms2, I2F_Memory_stack ms2 ms1 ->
    I2F_Memory_stack (@add_all_to_frame PFin ks2 ms2) (@add_all_to_frame PInf ks1 ms1).
Proof.
  intros ks1 ks2 HK; induction HK; intros ms1 ms2 Hms; cbn; auto.
  apply IHHK, I2F_add_to_frame; auto.
Qed.

Lemma I2F_add_to_heap : forall ms1 ms2,
    I2F_Memory_stack ms2 ms1 ->
    forall (root1 : @ptr (@PROV PInf) (@PTR PInf)) (root2 : @ptr (@PROV PFin) (@PTR PFin)),
      I2F_Addr root2 root1 ->
    forall (p1 : @ptr (@PROV PInf) (@PTR PInf)) (p2 : @ptr (@PROV PFin) (@PTR PFin)),
      I2F_Addr p2 p1 ->
    I2F_Memory_stack (@add_to_heap PFin ms2 root2 p2) (@add_to_heap PInf ms1 root1 p1).
Proof.
  intros [m1 s1 h1] [m2 s2 h2] [Hmem Hfs Hheap]
    [z pr] [i pr'] Hroot p1 p2 Hp; cbn in *.
  destruct Hroot as [HI ->]; red in HI; subst.
  unfold add_to_heap, add_with; cbn.
  constructor.
  - auto.
  - auto.
  - cbn.
    destruct Hheap as [DOM VAL].
    lazymatch goal with
    | |- I2F_Heap match ?e2 with Some _ => _ | None => _ end match ?e1 with Some _ => _ | None => _ end =>
        destruct e1 as [l1|] eqn:E1; destruct e2 as [l2|] eqn:E2
    end.
    + assert (HL : Forall2 I2F_Addr l2 l1) by (eapply VAL; eauto).
      apply IM_Refine_add; [exact (conj DOM VAL) | constructor; auto].
    + exfalso.
      apply lookup_member in E1; apply DOM in E1; apply member_lookup in E1 as [v Hv].
      assert (Hcontra : Some v = None)
        by (transitivity (lookup (unsigned i) h2); [symmetry; exact Hv | exact E2]).
      discriminate.
    + exfalso.
      apply lookup_member in E2; apply DOM in E2; apply member_lookup in E2 as [v Hv].
      assert (Hcontra : Some v = None)
        by (transitivity (lookup (unsigned i) h1); [symmetry; exact Hv | exact E1]).
      discriminate.
    + apply IM_Refine_add; [exact (conj DOM VAL) | constructor; auto].
Qed.

Lemma I2F_add_all_to_heap' : forall ms1 ms2,
    I2F_Memory_stack ms2 ms1 ->
    forall (root1 : @ptr (@PROV PInf) (@PTR PInf)) (root2 : @ptr (@PROV PFin) (@PTR PFin)),
      I2F_Addr root2 root1 ->
    forall (ks1 : list (@ptr (@PROV PInf) (@PTR PInf))) (ks2 : list (@ptr (@PROV PFin) (@PTR PFin))),
      Forall2 I2F_Addr ks2 ks1 ->
    I2F_Memory_stack (@add_all_to_heap' PFin ms2 root2 ks2) (@add_all_to_heap' PInf ms1 root1 ks1).
Proof.
  intros ms1 ms2 Hms root1 root2 Hroot ks1 ks2 HK; revert ms1 ms2 Hms.
  induction HK; intros ms1 ms2 Hms; cbn; auto.
  apply IHHK, I2F_add_to_heap; auto.
Qed.

Lemma I2F_add_all_to_heap : forall (ks1 : list (@ptr (@PROV PInf) (@PTR PInf)))
                                   (ks2 : list (@ptr (@PROV PFin) (@PTR PFin))),
    Forall2 I2F_Addr ks2 ks1 ->
    forall ms1 ms2, I2F_Memory_stack ms2 ms1 ->
    I2F_Memory_stack (@add_all_to_heap PFin ks2 ms2) (@add_all_to_heap PInf ks1 ms1).
Proof.
  intros ks1 ks2 HK; destruct HK as [| k1 k2 ks1 ks2 Hk HK]; intros ms1 ms2 Hms;
    cbn [add_all_to_heap].
  - auto.
  - apply I2F_add_all_to_heap'; auto.
Qed.

(** ** Accessor pack *)

Lemma I2F_get_mem : I2F_memS I2F_State I2F_memory get_mem get_mem.
Proof.
  unfold get_mem.
  eapply I2F_memS_bind; [apply I2F_memS_get |].
  intros σ1 σ2 [[Hmem Hfs Hheap] Hprov Hal Hec]; cbn.
  constructor; exact Hmem.
Qed.

Lemma I2F_get_frame_stack : I2F_memS I2F_State I2F_Framestack get_frame_stack get_frame_stack.
Proof.
  unfold get_frame_stack.
  eapply I2F_memS_bind; [apply I2F_memS_get |].
  intros σ1 σ2 [[Hmem Hfs Hheap] Hprov Hal Hec]; cbn.
  constructor; exact Hfs.
Qed.

Lemma I2F_get_framestack : I2F_memS I2F_State I2F_Framestack get_framestack get_framestack.
Proof.
  unfold get_framestack.
  eapply I2F_memS_bind; [apply I2F_memS_get |].
  intros σ1 σ2 [[Hmem Hfs Hheap] Hprov Hal Hec]; cbn.
  constructor; exact Hfs.
Qed.

Lemma I2F_get_frame : I2F_memS I2F_State I2F_Frame get_frame get_frame.
Proof.
  unfold get_frame.
  eapply I2F_memS_bind; [apply I2F_get_frame_stack |].
  intros fs1 fs2 Hfs.
  destruct Hfs as [f f' Hf | s s' f f' Hs Hf]; constructor; auto.
Qed.

Lemma I2F_get_heap : I2F_memS I2F_State I2F_Heap get_heap get_heap.
Proof.
  unfold get_heap.
  eapply I2F_memS_bind; [apply I2F_memS_get |].
  intros σ1 σ2 [[Hmem Hfs Hheap] Hprov Hal Hec]; cbn.
  constructor; exact Hheap.
Qed.

Lemma I2F_app_mem_stack : forall f1 f2,
    (forall ms1 ms2, I2F_Memory_stack ms2 ms1 -> I2F_Memory_stack (f2 ms2) (f1 ms1)) ->
    I2F_memS I2F_State (fun (_ _ : unit) => True) (app_mem_stack f2) (app_mem_stack f1).
Proof.
  intros f1 f2 Hf; unfold app_mem_stack.
  eapply I2F_memS_bind; [apply I2F_memS_get |].
  intros [ms1 pv1 al1 ec1] [ms2 pv2 al2 ec2] [Hms Hprov Hal Hec]; cbn in *.
  apply I2F_memS_put; auto.
  constructor; cbn; auto.
Qed.

Lemma I2F_app_mem : forall f1 f2,
    (forall m1 m2, I2F_memory m2 m1 -> I2F_memory (f2 m2) (f1 m1)) ->
    I2F_memS I2F_State (fun (_ _ : unit) => True) (app_mem f2) (app_mem f1).
Proof.
  intros f1 f2 Hf; unfold app_mem.
  eapply I2F_memS_bind; [apply I2F_memS_get |].
  intros [[m1 s1 h1] pv1 al1 ec1] [[m2 s2 h2] pv2 al2 ec2] [[Hmem Hfs Hheap] Hprov Hal Hec]; cbn in *.
  apply I2F_memS_put.
  constructor; cbn; auto. constructor; cbn; auto.
Qed.

Lemma I2F_app_heap : forall f1 f2,
    (forall h1 h2, I2F_Heap h2 h1 -> I2F_Heap (f2 h2) (f1 h1)) ->
    I2F_memS I2F_State (fun (_ _ : unit) => True) (app_heap f2) (app_heap f1).
Proof.
  intros f1 f2 Hf; unfold app_heap.
  eapply I2F_memS_bind; [apply I2F_memS_get |].
  intros [[m1 s1 h1] pv1 al1 ec1] [[m2 s2 h2] pv2 al2 ec2] [[Hmem Hfs Hheap] Hprov Hal Hec]; cbn in *.
  apply I2F_memS_put.
  constructor; cbn; auto. constructor; cbn; auto.
Qed.

Lemma I2F_app_frame_stack : forall f1 f2,
    (forall fs1 fs2, I2F_Framestack fs2 fs1 -> I2F_Framestack (f2 fs2) (f1 fs1)) ->
    I2F_memS I2F_State (fun (_ _ : unit) => True) (app_frame_stack f2) (app_frame_stack f1).
Proof.
  intros f1 f2 Hf; unfold app_frame_stack.
  eapply I2F_memS_bind; [apply I2F_memS_get |].
  intros [[m1 s1 h1] pv1 al1 ec1] [[m2 s2 h2] pv2 al2 ec2] [[Hmem Hfs Hheap] Hprov Hal Hec]; cbn in *.
  apply I2F_memS_put.
  constructor; cbn; auto. constructor; cbn; auto.
Qed.

Lemma I2F_get_allocs : I2F_memS I2F_State eq get_allocs get_allocs.
Proof.
  unfold get_allocs.
  eapply I2F_memS_bind; [apply I2F_memS_get |].
  intros σ1 σ2 [[Hmem Hfs Hheap] Hprov Hal Hec]; cbn.
  constructor; exact Hal.
Qed.

Lemma I2F_app_allocs : forall f1 f2,
    (forall al, f1 al = f2 al) ->
    I2F_memS I2F_State (fun (_ _ : unit) => True)
      (@app_allocs PFin f2) (@app_allocs PInf f1).
Proof.
  intros f1 f2 Hf; unfold app_allocs.
  eapply I2F_memS_bind; [apply I2F_memS_get |].
  intros [ms1 pv1 al1 ec1] [ms2 pv2 al2 ec2] [Hms Hprov Hal Hec]; cbn in *.
  apply I2F_memS_put; auto.
  constructor; cbn; auto. subst. symmetry. apply Hf.
Qed.

Lemma I2F_get_exposed_candidates : I2F_memS I2F_State eq get_exposed_candidates get_exposed_candidates.
Proof.
  unfold get_exposed_candidates.
  eapply I2F_memS_bind; [apply I2F_memS_get |].
  intros σ1 σ2 [[Hmem Hfs Hheap] Hprov Hal Hec]; cbn.
  constructor; auto.
Qed.

Lemma I2F_app_exposed_candidates : forall f,
    I2F_memS I2F_State (fun (_ _ : unit) => True)
      (@app_exposed_candidates PFin f) (@app_exposed_candidates PInf f).
Proof.
  intros f; unfold app_exposed_candidates.
  eapply I2F_memS_bind; [apply I2F_memS_get |].
  intros [ms1 pv1 al1 ec1] [ms2 pv2 al2 ec2] [Hms Hprov Hal Hec]; cbn in *.
  apply I2F_memS_put; auto.
  constructor; cbn; auto. now subst.
Qed.

Lemma I2F_upd_mem : forall m1 m2,
    I2F_memory m2 m1 ->
    I2F_memS I2F_State (fun (_ _ : unit) => True) (upd_mem m2) (upd_mem m1).
Proof. intros; apply I2F_app_mem; auto. Qed.

Lemma I2F_upd_heap : forall h1 h2,
    I2F_Heap h2 h1 ->
    I2F_memS I2F_State (fun (_ _ : unit) => True) (upd_heap h2) (upd_heap h1).
Proof. intros; apply I2F_app_heap; auto. Qed.

Lemma I2F_upd_frame_stack : forall fs1 fs2,
    I2F_Framestack fs2 fs1 ->
    I2F_memS I2F_State (fun (_ _ : unit) => True) (upd_frame_stack fs2) (upd_frame_stack fs1).
Proof. intros; apply I2F_app_frame_stack; auto. Qed.

Lemma I2F_pop_frame_stack : forall fs1 fs2,
    I2F_Framestack fs2 fs1 ->
    eou_rel I2F_Framestack (pop_frame_stack fs2) (pop_frame_stack fs1).
Proof.
  intros fs1 fs2 Hfs; destruct Hfs as [f f' Hf | s s' f f' Hs Hf]; cbn.
  - constructor.
  - constructor; auto.
Qed.

Lemma I2F_app_frame_stack_eob : I2F_memS I2F_State (fun (_ _ : unit) => True)
    (app_frame_stack_eob pop_frame_stack) (app_frame_stack_eob pop_frame_stack).
Proof.
  unfold app_frame_stack_eob.
  eapply I2F_memS_bind; [apply I2F_get_framestack |].
  intros fs1 fs2 Hfs.
  eapply I2F_memS_bind; [apply I2F_memS_lift, I2F_pop_frame_stack; auto |].
  intros fs1' fs2' Hfs'.
  apply I2F_upd_frame_stack; auto.
Qed.

(** ** Primitives *)

#[local] Arguments read_byte_raw : simpl never.
#[local] Arguments set_byte_raw : simpl never.
#[local] Arguments get_allocs : simpl never.
#[local] Arguments app_allocs : simpl never.
#[local] Arguments get_consecutive_ptrs : simpl never.

Ltac mbind := eapply I2F_memS_bind.

(* two lookups in related maps *)
Ltac opt2 HL :=
  lazymatch goal with
  | |- I2F_memS _ _ match ?e1 with Some _ => _ | None => _ end
                    match ?e2 with Some _ => _ | None => _ end =>
      let HL' := fresh "HL" in
      assert (HL' : option_rel _ e1 e2) by exact HL;
      clear HL; revert HL'; destruct e1, e2; intros HL'; inversion HL'; subst; clear HL'
  end.

Ltac if2 :=
  lazymatch goal with
  | |- I2F_memS _ _ (if ?c then _ else _) (if ?c then _ else _) => destruct c
  end.

Lemma I2F_alloc_of_ptr (p1 : @ptr (@PROV PInf) (@PTR PInf)) (p2 : @ptr (@PROV PFin) (@PTR PFin)) al :
  I2F_Addr p2 p1 -> @alloc_of_ptr PInf p1 al = @alloc_of_ptr PFin p2 al.
Proof. destruct p1 as [z1 pr1], p2 as [z2 pr2]. intros [HI ->]. reflexivity. Qed.

Lemma I2F_read_byte_raw (p1 : @ptr (@PROV PInf) (@PTR PInf)) (p2 : @ptr (@PROV PFin) (@PTR PFin)) msg1 msg2 :
  I2F_Addr p2 p1 ->
  I2F_memS I2F_State I2F_byte (read_byte_raw p2 msg2) (read_byte_raw p1 msg1).
Proof.
  revert p1 p2. intros [z1 pr1] [z2 pr2] Hp; unfold read_byte_raw, read_byte_raw_mem.
  assert (Hp' := Hp). destruct Hp' as [HI ->]; red in HI; subst.
  mbind; [apply I2F_memS_get |].
  intros [[m1 s1 h1] pv1 al1 ec1] [[m2 s2 h2] pv2 al2 ec2] [[Hmem Hfs Hheap] Hprov Hal Hec]; cbn.
  cbn in Hmem.
  pose proof (IM_Refine_lookup _ _ _ Hmem (unsigned z2)) as HL.
  opt2 HL; [constructor; auto | constructor].
Qed.

Lemma I2F_set_byte_raw : forall addr b1 b2,
    I2F_byte b2 b1 ->
    I2F_memS I2F_State (fun (_ _ : unit) => True) (set_byte_raw addr b2) (set_byte_raw addr b1).
Proof.
  intros addr b1 b2 Hb; unfold set_byte_raw.
  mbind; [apply I2F_get_mem |].
  intros m1 m2 Hm.
  apply I2F_upd_mem.
  unfold set_byte_raw_mem.
  apply IM_Refine_add; auto.
Qed.

(* the two pointers have the same provenance, so they ask the same
   question of the same candidates *)
Lemma I2F_check_access : forall (p1 : @ptr (@PROV PInf) (@PTR PInf)) (p2 : @ptr (@PROV PFin) (@PTR PFin)) aid msg1 msg2,
    I2F_Addr p2 p1 ->
    I2F_memS I2F_State (fun (_ _ : unit) => True)
      (@check_access PFin p2 aid msg2) (@check_access PInf p1 aid msg1).
Proof.
  intros [z1 pr1] [z2 pr2] aid msg1 msg2 [HI ->]; unfold check_access; cbn.
  if2; [constructor; auto |].
  destruct pr2 as [[| n l] |]; cbn; try (constructor; fail).
  destruct (option_map Z.of_N aid) as [o |]; [| constructor].
  constructor. intros σ1 σ2 Hσ. rewrite (i2f_st_exposed_candidates Hσ).
  if2; [| constructor].
  exact (I2F_app_exposed_candidates
           (fun ec => fold_right (narrow_candidates o) ec (Z.of_N n :: List.map Z.of_N l))).
Qed.

Lemma I2F_check_access_key : forall (p1 : @ptr (@PROV PInf) (@PTR PInf)) (p2 : @ptr (@PROV PFin) (@PTR PFin)) o msg1 msg2,
    I2F_Addr p2 p1 ->
    I2F_memS I2F_State (fun (_ _ : unit) => True)
      (@check_access_key PFin p2 o msg2) (@check_access_key PInf p1 o msg1).
Proof.
  intros [z1 pr1] [z2 pr2] o msg1 msg2 [HI ->]; unfold check_access_key; cbn.
  destruct pr2 as [[| n l] |]; cbn; try (constructor; fail).
  constructor. intros σ1 σ2 Hσ. rewrite (i2f_st_exposed_candidates Hσ).
  if2; [| constructor].
  exact (I2F_app_exposed_candidates
           (fun ec => fold_right (narrow_candidates o) ec (Z.of_N n :: List.map Z.of_N l))).
Qed.

Lemma I2F_Read_byte : forall (p1 : @ptr (@PROV PInf) (@PTR PInf)) (p2 : @ptr (@PROV PFin) (@PTR PFin)),
    I2F_Addr p2 p1 ->
    I2F_memS I2F_State I2F_memory_byte (Read_byte p2) (Read_byte p1).
Proof.
  intros [z1 pr1] [z2 pr2] Hp; unfold Read_byte.
  assert (Hp' := Hp). destruct Hp' as [HI ->]; red in HI; subst.
  mbind; [apply I2F_read_byte_raw; exact Hp |].
  intros [b2 aid2] [b1 aid1] [Hb Haid]; cbn.
  rewrite Haid.
  mbind; [apply I2F_check_access; exact Hp |]. intros _ _ _.
  mbind; [apply I2F_get_allocs |]. intros al1 al2 ->.
  change (@lookup_alloc PInf aid2 al2) with (@lookup_alloc PFin aid2 al2).
  destruct (@lookup_alloc PFin aid2 al2) as [r |]; [| constructor; auto].
  destruct (ar_kind r); constructor; auto.
Qed.

Lemma I2F_Write_byte : forall (p1 : @ptr (@PROV PInf) (@PTR PInf)) (p2 : @ptr (@PROV PFin) (@PTR PFin)),
    I2F_Addr p2 p1 ->
    forall b1 b2, I2F_memory_byte b2 b1 ->
    I2F_memS I2F_State (fun (_ _ : unit) => True) (Write_byte p2 b2) (Write_byte p1 b1).
Proof.
  intros [z1 pr1] [z2 pr2] Hp b1 b2 Hb; unfold Write_byte.
  assert (Hp' := Hp). destruct Hp' as [HI ->]; red in HI; subst.
  mbind; [apply I2F_read_byte_raw; exact Hp |].
  intros [b2' aid2] [b1' aid1] [Hb' Haid]; cbn.
  rewrite Haid.
  mbind; [apply I2F_check_access; exact Hp |]. intros _ _ _.
  mbind; [apply I2F_get_allocs |]. intros al1 al2 ->.
  change (@lookup_alloc PInf aid2 al2) with (@lookup_alloc PFin aid2 al2).
  destruct (@lookup_alloc PFin aid2 al2) as [r |].
  - destruct (ar_kind r); try constructor.
    all: destruct (negb (ar_writable r)); [constructor |].
    all: destruct (negb (ar_alive r)); [constructor |].
    all: apply I2F_set_byte_raw; split; auto.
  - apply I2F_set_byte_raw; split; auto.
Qed.

Lemma I2F_memory_bytes_to_bytes : forall aid
    (bytes1 : list (@memory_byte PInf)) (bytes2 : list (@memory_byte PFin)),
    Forall2 I2F_memory_byte bytes2 bytes1 ->
    Forall2 I2F_byte (@memory_bytes_to_bytes PFin aid bytes2) (@memory_bytes_to_bytes PInf aid bytes1).
Proof.
  intros aid bytes1 bytes2 H; unfold memory_bytes_to_bytes; rewrite !map_acc_eq.
  induction H; cbn; constructor; auto.
  split; auto.
Qed.

Lemma I2F_add_block : forall aid (p1 : @ptr (@PROV PInf) (@PTR PInf)) (p2 : @ptr (@PROV PFin) (@PTR PFin)),
    I2F_Addr p2 p1 ->
    forall (ptrs1 : list (@ptr (@PROV PInf) (@PTR PInf))) (ptrs2 : list (@ptr (@PROV PFin) (@PTR PFin)))
           (bytes1 : list (@memory_byte PInf)) (bytes2 : list (@memory_byte PFin)),
      Forall2 I2F_memory_byte bytes2 bytes1 ->
    I2F_memS I2F_State (fun (_ _ : unit) => True)
      (@add_block PFin aid p2 ptrs2 bytes2) (@add_block PInf aid p1 ptrs1 bytes1).
Proof.
  intros aid p1 p2 Hp ptrs1 ptrs2 bytes1 bytes2 Hbytes; unfold add_block.
  destruct p1 as [z1 pr1]; destruct p2 as [z2 pr2].
  destruct Hp as [HI ->]; red in HI; subst.
  mbind; [apply I2F_get_mem |].
  intros m1 m2 Hm.
  apply I2F_upd_mem.
  apply IM_Refine_add_all_index_acc; auto.
  apply I2F_memory_bytes_to_bytes; auto.
Qed.

Lemma I2F_add_ptrs_to_frame :
    forall (ptrs1 : list (@ptr (@PROV PInf) (@PTR PInf))) (ptrs2 : list (@ptr (@PROV PFin) (@PTR PFin))),
    Forall2 I2F_Addr ptrs2 ptrs1 ->
    I2F_memS I2F_State (fun (_ _ : unit) => True)
      (@add_ptrs_to_frame PFin ptrs2) (@add_ptrs_to_frame PInf ptrs1).
Proof.
  intros ptrs1 ptrs2 Hptrs; unfold add_ptrs_to_frame.
  apply I2F_app_mem_stack.
  intros ms1 ms2 Hms; apply I2F_add_all_to_frame; auto.
Qed.

Lemma I2F_add_ptrs_to_heap :
    forall (ptrs1 : list (@ptr (@PROV PInf) (@PTR PInf))) (ptrs2 : list (@ptr (@PROV PFin) (@PTR PFin))),
    Forall2 I2F_Addr ptrs2 ptrs1 ->
    I2F_memS I2F_State (fun (_ _ : unit) => True)
      (@add_ptrs_to_heap PFin ptrs2) (@add_ptrs_to_heap PInf ptrs1).
Proof.
  intros ptrs1 ptrs2 Hptrs; unfold add_ptrs_to_heap.
  apply I2F_app_mem_stack.
  intros ms1 ms2 Hms; apply I2F_add_all_to_heap; auto.
Qed.

Lemma I2F_add_block_to_stack : forall aid (p1 : @ptr (@PROV PInf) (@PTR PInf)) (p2 : @ptr (@PROV PFin) (@PTR PFin)),
    I2F_Addr p2 p1 ->
    forall (ptrs1 : list (@ptr (@PROV PInf) (@PTR PInf))) (ptrs2 : list (@ptr (@PROV PFin) (@PTR PFin))),
      Forall2 I2F_Addr ptrs2 ptrs1 ->
    forall (bytes1 : list (@memory_byte PInf)) (bytes2 : list (@memory_byte PFin)),
      Forall2 I2F_memory_byte bytes2 bytes1 ->
    I2F_memS I2F_State (fun (_ _ : unit) => True)
      (@add_block_to_stack PFin aid p2 ptrs2 bytes2) (@add_block_to_stack PInf aid p1 ptrs1 bytes1).
Proof.
  intros aid p1 p2 Hp ptrs1 ptrs2 Hptrs bytes1 bytes2 Hbytes; unfold add_block_to_stack.
  mbind; [apply I2F_add_block; auto |].
  intros _ _ _; apply I2F_add_ptrs_to_frame; auto.
Qed.

Lemma I2F_add_block_to_heap : forall aid (p1 : @ptr (@PROV PInf) (@PTR PInf)) (p2 : @ptr (@PROV PFin) (@PTR PFin)),
    I2F_Addr p2 p1 ->
    forall (ptrs1 : list (@ptr (@PROV PInf) (@PTR PInf))) (ptrs2 : list (@ptr (@PROV PFin) (@PTR PFin))),
      Forall2 I2F_Addr ptrs2 ptrs1 ->
    forall (bytes1 : list (@memory_byte PInf)) (bytes2 : list (@memory_byte PFin)),
      Forall2 I2F_memory_byte bytes2 bytes1 ->
    I2F_memS I2F_State (fun (_ _ : unit) => True)
      (@add_block_to_heap PFin aid p2 ptrs2 bytes2) (@add_block_to_heap PInf aid p1 ptrs1 bytes1).
Proof.
  intros aid p1 p2 Hp ptrs1 ptrs2 Hptrs bytes1 bytes2 Hbytes; unfold add_block_to_heap.
  mbind; [apply I2F_add_block; auto |].
  intros _ _ _. destruct Hptrs as [| q1 q2 qs1 qs2 Hq Hqs].
  - apply I2F_app_mem_stack. intros [m1 s1 h1] [m2 s2 h2] [Hm Hs Hh].
    destruct p1 as [z1 pr1], p2 as [z2 pr2]. destruct Hp as [HI ->]; red in HI; subst.
    constructor; cbn in *; auto.
    apply IM_Refine_add; auto.
  - apply I2F_add_ptrs_to_heap; auto.
Qed.

(* the record of a new object: the same on both sides *)
Lemma set_alloc_eq aid b1 b2 sz k w a x al :
  b1 = b2 ->
  @set_alloc PInf aid (mkAllocRecord b1 sz k w a x) al
  = @set_alloc PFin aid (mkAllocRecord b2 sz k w a x) al.
Proof. intros ->. reflexivity. Qed.

Ltac rec_eq H := intros ?; apply set_alloc_eq; exact (I2F_Addr_to_int _ _ H).

Lemma I2F_Addr_null : I2F_Addr (@null _ (@PTR PFin)) (@null _ (@PTR PInf)).
Proof. split; reflexivity. Qed.

Lemma I2F_place_alloc : forall kind size align,
    I2F_memS I2F_State eq (place_alloc (Pa := PFin) kind size align) (place_alloc (Pa := PInf) kind size align).
Proof.
  intros kind size align; unfold place_alloc.
  destruct kind; [destruct (_ =? 0)%N | | |];
    first [ apply I2F_memS_place
          | mbind; [apply I2F_memS_next_key |]; intros a1 a2 ->; constructor; reflexivity ].
Qed.

Lemma I2F_Allocate_bytes_with_pr : forall kind
    (init_bytes1 : list (@memory_byte PInf)) (init_bytes2 : list (@memory_byte PFin)),
    Forall2 I2F_memory_byte init_bytes2 init_bytes1 ->
    forall align pr,
    I2F_memS I2F_State I2F_Addr
      (@Allocate_bytes_with_pr PFin kind init_bytes2 align pr)
      (@Allocate_bytes_with_pr PInf kind init_bytes1 align pr).
Proof.
  intros kind init_bytes1 init_bytes2 Hbytes align pr; unfold Allocate_bytes_with_pr.
  rewrite (Forall2_length_N Hbytes).
  mbind; [apply I2F_place_alloc |].
  intros pl1 pl2 ->.
  destruct pl2 as [addr |].
  - mbind; [apply I2F_memS_lift, I2F_int_to_ptr |].
    intros ptr1 ptr2 Hptr.
    mbind; [apply I2F_memS_lift, I2F_get_consecutive_ptrs; exact Hptr |].
    intros ptrs1 ptrs2 Hptrs.
    mbind; [unfold add_block_of_kind; destruct kind;
            [apply I2F_add_block_to_stack | apply I2F_add_block_to_heap
            | apply I2F_add_block_to_stack | apply I2F_add_block_to_stack]; auto |].
    intros _ _ _.
    mbind; [apply I2F_app_allocs; rec_eq Hptr |].
    intros _ _ _. constructor; exact Hptr.
  - destruct kind; constructor. apply I2F_Addr_null.
Qed.

Lemma I2F_push_frame_stack :
    forall (f1 : @Frame PInf) (f2 : @Frame PFin), I2F_Frame f2 f1 ->
    forall fs1 fs2, I2F_Framestack fs2 fs1 ->
    I2F_Framestack (push_frame_stack f2 fs2) (push_frame_stack f1 fs1).
Proof. intros f1 f2 Hf fs1 fs2 Hfs; constructor; auto. Qed.

Lemma I2F_Mempush : I2F_memS I2F_State (fun (_ _ : unit) => True) Mempush Mempush.
Proof.
  unfold Mempush.
  apply I2F_app_frame_stack.
  intros fs1 fs2 Hfs; apply I2F_push_frame_stack; auto.
  constructor.
Qed.

(* the records dropped with the bytes of related pointers *)
Lemma I2F_drop_allocs_of (ps1 : list (@ptr (@PROV PInf) (@PTR PInf))) (ps2 : list (@ptr (@PROV PFin) (@PTR PFin))) m1 m2 :
  Forall2 I2F_Addr ps2 ps1 -> I2F_memory m2 m1 ->
  forall al, @drop_allocs_of PInf ps1 m1 al = @drop_allocs_of PFin ps2 m2 al.
Proof.
  intros HF Hm. unfold drop_allocs_of.
  induction HF as [| y x ys xs Hxy _ IH]; intros al; cbn [fold_left]; [reflexivity |].
  pose proof (IM_Refine_lookup _ _ _ Hm (ptr_to_int y)) as HL.
  rewrite <- (I2F_Addr_to_int _ _ Hxy) in HL at 2.
  unfold read_byte_raw_mem. unfold lookup in HL. revert HL.
  match goal with |- option_rel _ ?a ?b -> _ =>
    destruct a as [[? ?] |], b as [[? ?] |] end;
    intros HL; inversion HL; subst; [| apply IH].
  match goal with H : I2F_byte _ _ |- _ => destruct H as [_ ->] end. apply IH.
Qed.

Lemma I2F_Mempop : I2F_memS I2F_State (fun (_ _ : unit) => True) Mempop Mempop.
Proof.
  unfold Mempop.
  mbind; [apply I2F_get_frame |].
  intros f1 f2 Hf.
  mbind; [apply I2F_app_frame_stack_eob |].
  intros _ _ _.
  mbind; [apply I2F_get_mem |].
  intros m1 m2 Hm.
  mbind; [apply I2F_app_allocs; intros al; apply I2F_drop_allocs_of; auto |].
  intros _ _ _.
  apply I2F_app_mem.
  intros m1' m2' Hm'; apply I2F_free_frame_memory; auto.
Qed.

Lemma I2F_free_block : forall (p1 : @ptr (@PROV PInf) (@PTR PInf)) (p2 : @ptr (@PROV PFin) (@PTR PFin)),
    I2F_Addr p2 p1 ->
    I2F_memS I2F_State (fun (_ _ : unit) => True) (free_block p2) (free_block p1).
Proof.
  intros [z1 pr1] [z2 pr2] Hp; unfold free_block.
  destruct Hp as [HI ->]; red in HI; subst.
  mbind; [apply I2F_get_heap |].
  intros h1 h2 Hh.
  pose proof (IM_Refine_lookup _ _ _ Hh (unsigned z2)) as HL.
  opt2 HL; [| constructor].
  mbind; [apply I2F_get_mem |].
  intros m1 m2 Hm.
  mbind; [apply I2F_app_allocs; intros al; apply I2F_drop_allocs_of; auto |].
  intros _ _ _.
  mbind; [apply I2F_app_mem; intros m1' m2' Hm'; apply I2F_free_block_memory; auto |].
  intros _ _ _; apply I2F_upd_heap.
  apply IM_Refine_remove; exact Hh.
Qed.

Lemma I2F_Free : forall (p1 : @ptr (@PROV PInf) (@PTR PInf)) (p2 : @ptr (@PROV PFin) (@PTR PFin)),
    I2F_Addr p2 p1 ->
    I2F_memS I2F_State (fun (_ _ : unit) => True) (Free p2) (Free p1).
Proof.
  intros p1 p2 Hp; unfold Free.
  mbind; [apply I2F_get_allocs |]. intros al1 al2 ->.
  rewrite (I2F_alloc_of_ptr _ _ al2 Hp).
  destruct (alloc_of_ptr p2 al2) as [[aid r] |].
  - destruct (ar_kind r); try constructor.
    pose proof (I2F_Addr_to_int _ _ Hp) as E.
    lazymatch goal with
    | |- I2F_memS _ _ (if ?c2 then _ else _) (if ?c1 then _ else _) =>
        replace c1 with c2 by (f_equal; symmetry; exact E); destruct c2
    end; [| constructor].
    mbind; [apply I2F_free_block; auto |]. intros _ _ _.
    apply I2F_app_allocs; reflexivity.
  - mbind; [apply I2F_get_mem |]. intros m1 m2 Hm.
    pose proof (I2F_Addr_to_int _ _ Hp) as E.
    pose proof (IM_Refine_lookup _ _ _ Hm (ptr_to_int p2)) as HL.
    unfold read_byte_raw_mem. rewrite E. unfold lookup in HL. revert HL.
    match goal with |- option_rel _ ?a ?b -> _ =>
      destruct a as [[? aid1] |], b as [[? aid2] |] end;
      intros HL; inversion HL; subst.
    + match goal with H : I2F_byte _ _ |- _ => destruct H as [_ Haid] end.
      cbn in Haid. rewrite Haid.
      mbind; [now apply I2F_check_access |]. intros _ _ _.
      apply I2F_free_block; auto.
    + destruct (empty_heap_block_at (ptr_to_int p2) al2) as [o |]; [| constructor].
      mbind; [now apply I2F_check_access_key |]. intros _ _ _.
      mbind; [apply I2F_free_block; auto |]. intros _ _ _.
      apply I2F_app_allocs; reflexivity.
Qed.

Lemma I2F_Object_bounds : forall (p1 : @ptr (@PROV PInf) (@PTR PInf)) (p2 : @ptr (@PROV PFin) (@PTR PFin)),
    I2F_Addr p2 p1 ->
    I2F_memS I2F_State eq (Object_bounds p2) (Object_bounds p1).
Proof.
  intros p1 p2 Hp; unfold Object_bounds.
  mbind; [apply I2F_get_allocs |]. intros al1 al2 ->.
  rewrite (I2F_alloc_of_ptr _ _ al2 Hp). constructor; reflexivity.
Qed.

Lemma I2F_Seal_object : forall (p1 : @ptr (@PROV PInf) (@PTR PInf)) (p2 : @ptr (@PROV PFin) (@PTR PFin)),
    I2F_Addr p2 p1 ->
    I2F_memS I2F_State (fun (_ _ : unit) => True) (Seal_object p2) (Seal_object p1).
Proof.
  intros p1 p2 Hp; unfold Seal_object.
  mbind; [apply I2F_get_allocs |]. intros al1 al2 ->.
  rewrite (I2F_alloc_of_ptr _ _ al2 Hp).
  destruct (alloc_of_ptr p2 al2) as [[aid r] |];
    [apply I2F_app_allocs; reflexivity | constructor; auto].
Qed.

Lemma I2F_Set_lifetime : forall alive (p1 : @ptr (@PROV PInf) (@PTR PInf)) (p2 : @ptr (@PROV PFin) (@PTR PFin)),
    I2F_Addr p2 p1 ->
    I2F_memS I2F_State (fun (_ _ : unit) => True) (Set_lifetime alive p2) (Set_lifetime alive p1).
Proof.
  intros alive p1 p2 Hp; unfold Set_lifetime.
  mbind; [apply I2F_get_allocs |]. intros al1 al2 ->.
  rewrite (I2F_alloc_of_ptr _ _ al2 Hp).
  destruct (alloc_of_ptr p2 al2) as [[aid r] |]; [| constructor; auto].
  destruct (ar_kind r); try (constructor; auto; fail).
  rewrite (I2F_Addr_to_int _ _ Hp).
  destruct (_ =? _)%Z; [| constructor].
  mbind; [apply I2F_app_allocs; reflexivity |].
  intros _ _ _.
  apply I2F_app_mem. intros m1 m2 Hm.
  apply IM_Refine_add_all_index_acc; auto.
  apply I2F_memory_bytes_to_bytes, I2F_generate_num_poison_bytes.
Qed.

(** ** Derived operations *)

Lemma I2F_read_bytes : forall (p1 : @ptr (@PROV PInf) (@PTR PInf)) (p2 : @ptr (@PROV PFin) (@PTR PFin)),
    I2F_Addr p2 p1 -> forall size,
    I2F_memS I2F_State (Forall2 I2F_memory_byte) (read_bytes p2 size) (read_bytes p1 size).
Proof.
  intros p1 p2 Hp size; unfold read_bytes.
  eapply I2F_memS_bind; [apply I2F_memS_lift, I2F_get_consecutive_ptrs; auto |].
  intros ptrs1 ptrs2 Hptrs.
  eapply I2F_memS_map_monad_acc2.
  - exact Hptrs.
  - intros; apply I2F_Read_byte; auto.
Qed.

Lemma I2F_read_dvalue : forall (p1 : @ptr (@PROV PInf) (@PTR PInf)) (p2 : @ptr (@PROV PFin) (@PTR PFin)),
    I2F_Addr p2 p1 -> forall dt,
    I2F_memS I2F_State I2F_dvalue (read_dvalue dt p2) (read_dvalue dt p1).
Proof.
  intros p1 p2 Hp dt; unfold read_dvalue.
  eapply I2F_memS_bind; [apply I2F_read_bytes; auto |].
  intros bytes1 bytes2 Hbytes.
  apply I2F_memS_lift.
  apply I2F_read_memory_bytes; auto.
Qed.

Lemma I2F_write_bytes : forall (p1 : @ptr (@PROV PInf) (@PTR PInf)) (p2 : @ptr (@PROV PFin) (@PTR PFin)),
    I2F_Addr p2 p1 ->
    forall (bytes1 : list (@memory_byte PInf)) (bytes2 : list (@memory_byte PFin)),
      Forall2 I2F_memory_byte bytes2 bytes1 ->
    I2F_memS I2F_State (fun (_ _ : unit) => True) (write_bytes p2 bytes2) (write_bytes p1 bytes1).
Proof.
  intros p1 p2 Hp bytes1 bytes2 Hbytes; unfold write_bytes.
  rewrite (Forall2_length_N Hbytes).
  eapply I2F_memS_bind; [apply I2F_memS_lift, I2F_get_consecutive_ptrs; auto |].
  intros ptrs1 ptrs2 Hptrs.
  rewrite !zip_acc_eq.
  eapply I2F_memS_loop_monad2.
  - eapply Forall2_zip; eauto.
  - intros [pa ba] [pb bb] [Hpp Hbb]; cbn; apply I2F_Write_byte; auto.
Qed.

Lemma I2F_write_dvalue : forall (p1 : @ptr (@PROV PInf) (@PTR PInf)) (p2 : @ptr (@PROV PFin) (@PTR PFin)),
    I2F_Addr p2 p1 ->
    forall dt v1 v2, I2F_dvalue v2 v1 ->
    I2F_memS I2F_State (fun (_ _ : unit) => True) (write_dvalue p2 dt v2) (write_dvalue p1 dt v1).
Proof.
  intros p1 p2 Hp dt v1 v2 Hv; unfold write_dvalue.
  eapply I2F_memS_bind with (RX:=Forall2 I2F_memory_byte).
  apply I2F_memS_lift.
  apply I2F_memory_dvalue_to_memory_bytes; auto.
  intros; apply I2F_write_bytes; auto.
Qed.

Lemma I2F_allocate_bytes : forall kind
    (init_bytes1 : list (@memory_byte PInf)) (init_bytes2 : list (@memory_byte PFin)),
    Forall2 I2F_memory_byte init_bytes2 init_bytes1 ->
    forall align,
    I2F_memS I2F_State I2F_Addr
      (@allocate_bytes PFin _ kind init_bytes2 align) (@allocate_bytes PInf _ kind init_bytes1 align).
Proof.
  intros kind init_bytes1 init_bytes2 Hbytes align; unfold allocate_bytes.
  eapply I2F_memS_bind; [apply I2F_memS_fresh_prov |].
  intros pr1 pr2 ->.
  apply I2F_Allocate_bytes_with_pr; auto.
Qed.

Lemma I2F_allocate_dtyp : forall kind dt num_elements align,
    I2F_memS I2F_State I2F_Addr
      (@allocate_dtyp PFin _ kind dt num_elements align) (@allocate_dtyp PInf _ kind dt num_elements align).
Proof.
  intros kind dt num_elements align; unfold allocate_dtyp.
  destruct (dtyp_eqb dt DTYPE_Void).
  - constructor.
  - apply I2F_allocate_bytes.
    rewrite !concat_acc_eq.
    apply Forall2_concat.
    apply Forall2_repeatN.
    apply I2F_generate_poison_bytes.
Qed.

(** ** [convert_impure]: impure type conversions *)

Lemma I2F_assert_inttoptr_types_ok : forall t_from t_to,
    I2F_memS I2F_State (fun (_ _ : unit) => True)
      (@assert_inttoptr_types_ok PFin _ t_from t_to) (@assert_inttoptr_types_ok PInf _ t_from t_to).
Proof.
  intros t_from t_to; unfold assert_inttoptr_types_ok.
  destruct t_from, t_to; constructor; auto.
Qed.

Lemma I2F_assert_ptrtoint_types_ok : forall t_from t_to,
    I2F_memS I2F_State (fun (_ _ : unit) => True)
      (@assert_ptrtoint_types_ok PFin _ t_from t_to) (@assert_ptrtoint_types_ok PInf _ t_from t_to).
Proof.
  intros t_from t_to; unfold assert_ptrtoint_types_ok.
  destruct t_from, t_to; constructor; auto.
Qed.

(* the same object at the address, so the same function *)
Lemma I2F_Function_key : forall (p1 : @ptr (@PROV PInf) (@PTR PInf)) (p2 : @ptr (@PROV PFin) (@PTR PFin)),
    I2F_Addr p2 p1 ->
    I2F_memS I2F_State eq (Function_key p2) (Function_key p1).
Proof.
  intros p1 p2 Hp; unfold Function_key.
  mbind; [apply I2F_read_byte_raw; exact Hp |].
  intros [b2 aid2] [b1 aid1] [Hb Haid]; cbn.
  rewrite Haid.
  mbind; [apply I2F_check_access; exact Hp |]. intros _ _ _.
  mbind; [apply I2F_get_allocs |]. intros al1 al2 ->.
  change (@lookup_alloc PInf aid2 al2) with (@lookup_alloc PFin aid2 al2).
  destruct (@lookup_alloc PFin aid2 al2) as [r |]; [| constructor].
  destruct (option_map Z.of_N aid2) as [k |]; [| constructor].
  destruct (ar_kind r); constructor; reflexivity.
Qed.

(* [ptrtoint] exposes the object its argument is based on *)
Lemma I2F_Expose : forall (p1 : @ptr (@PROV PInf) (@PTR PInf)) (p2 : @ptr (@PROV PFin) (@PTR PFin)),
    I2F_Addr p2 p1 ->
    I2F_memS I2F_State (fun (_ _ : unit) => True) (Expose p2) (Expose p1).
Proof.
  intros p1 p2 Hp; unfold Expose.
  mbind; [apply I2F_get_allocs |]. intros al1 al2 ->.
  rewrite (I2F_alloc_of_ptr _ _ al2 Hp).
  destruct (alloc_of_ptr p2 al2) as [[aid r] |];
    [apply I2F_app_allocs; reflexivity | constructor; auto].
Qed.

Lemma I2F_expose_by : forall conv (p1 : @ptr (@PROV PInf) (@PTR PInf)) (p2 : @ptr (@PROV PFin) (@PTR PFin)),
    I2F_Addr p2 p1 ->
    I2F_memS I2F_State (fun (_ _ : unit) => True)
      (@expose_by PFin _ conv p2) (@expose_by PInf _ conv p1).
Proof.
  intros conv p1 p2 Hp; destruct conv; cbn;
    first [now apply I2F_Expose | constructor; auto].
Qed.

(* [inttoptr] asks the same choice *)
Lemma I2F_Inttoptr_prov :
    I2F_memS I2F_State eq (@Inttoptr_prov PFin) (@Inttoptr_prov PInf).
Proof.
  unfold Inttoptr_prov.
  mbind; [apply I2F_memS_exposed_prov |]. intros a1 a2 ->.
  constructor; reflexivity.
Qed.

Lemma I2F_convert_impure_base : forall conv t_from t_to v1 v2,
    I2F_dvalue_base v2 v1 ->
    I2F_memS I2F_State I2F_dvalue_base
      (@convert_impure_base PFin _ conv t_from v2 t_to) (@convert_impure_base PInf _ conv t_from v1 t_to).
Proof.
  intros conv t_from t_to v1 v2 Hv; unfold convert_impure_base.
  destruct conv.
  - eapply I2F_memS_bind; [apply I2F_assert_inttoptr_types_ok |].
    intros _ _ _.
    pose proof Hv as Hv'; destruct Hv'; cbv beta iota;
      first [ (* poison maps to poison *)
              solve [apply I2F_memS_lift; repeat constructor]
            | mbind; [apply I2F_Inttoptr_prov |]; intros pr1 pr2 ->;
              apply I2F_memS_lift;
              rewrite (I2F_dvalue_base_int_unsigned Hv);
              eapply eou_rel_bind; [apply I2F_int_to_ptr |];
              intros a1 a2 Ha; repeat constructor; auto ].
  - eapply I2F_memS_bind; [apply I2F_assert_ptrtoint_types_ok |].
    intros _ _ _.
    destruct Hv as [[z1 pr1] [z2 pr2] HI | | | | | | | ];
      [ | constructor | constructor | constructor | constructor
        | (* poison maps to poison *)
          destruct t_to; first [apply I2F_memS_lift; repeat constructor | constructor]
        | constructor | constructor ].
    pose proof HI as Hp. destruct HI as [HI ->]; red in HI; subst.
    destruct t_to;
      [ mbind; [apply I2F_expose_by; exact Hp |]; intros _ _ _;
        apply I2F_memS_lift; apply I2F_coerce_integer_to_int
      | mbind; [apply I2F_expose_by; exact Hp |]; intros _ _ _;
        apply I2F_memS_lift; apply I2F_coerce_integer_to_int
      | constructor .. ].
  - eapply I2F_memS_bind; [apply I2F_assert_ptrtoint_types_ok |].
    intros _ _ _.
    destruct Hv as [[z1 pr1] [z2 pr2] HI | | | | | | | ];
      [ | constructor | constructor | constructor | constructor
        | (* poison maps to poison *)
          destruct t_to; first [apply I2F_memS_lift; repeat constructor | constructor]
        | constructor | constructor ].
    pose proof HI as Hp. destruct HI as [HI ->]; red in HI; subst.
    destruct t_to;
      [ mbind; [apply I2F_expose_by; exact Hp |]; intros _ _ _;
        apply I2F_memS_lift; apply I2F_coerce_integer_to_int
      | mbind; [apply I2F_expose_by; exact Hp |]; intros _ _ _;
        apply I2F_memS_lift; apply I2F_coerce_integer_to_int
      | constructor .. ].
  - constructor.
Qed.

Lemma I2F_convert_impure : forall conv t_from t_to v1 v2,
    I2F_dvalue v2 v1 ->
    I2F_memS I2F_State I2F_dvalue
      (@convert_impure PFin _ conv t_from v2 t_to) (@convert_impure PInf _ conv t_from v1 t_to).
Proof.
  intros conv t_from t_to v1 v2 Hv; unfold convert_impure.
  destruct t_from as [ ? | ? ? | [|] sz t ].
  3: { (* vector: [vector_elts] expands both sides to related lanes, as in
         [I2F_convert_pure]; the result is canonicalised at [t_to] *)
    pose proof (I2F_vector_elts sz Hv) as V.
    destruct (get_vector_conversion_type _ t_to) as [[tf' tt']|]; [| apply I2F_Merr_l].
    destruct (vector_elts sz v1) as [elts1|], (vector_elts sz v2) as [elts2|];
      try contradiction; [| apply I2F_Merr_l].
    eapply I2F_memS_bind.
    { apply I2F_memS_lift, eou_rel_map_monad2 with (RA := I2F_dvalue); auto.
      intros a1 a2 Ha; apply I2F_dvalue_to_dvalue_base; auto. }
    intros elts1' elts2' Helts.
    eapply I2F_memS_bind.
    { eapply I2F_memS_map_monad2; eauto.
      intros x1 x2 Hx; apply I2F_convert_impure_base; auto. }
    intros val1 val2 Hval.
    apply I2F_Mret, I2F_canonicalize_agg.
    clear - Hval. induction Hval as [| x y l l' Hxy _ IH]; cbn; constructor;
      [constructor; exact Hxy | exact IH]. }
  (* a scalar type: only a base value converts *)
  all: destruct Hv as [b1 b2 Hb | p s1 s2 Hs | v s1 s2 Hs]; try apply I2F_Merr_l.
  all: destruct (get_base_conversion_type _ t_to) as [[tf' tt']|]; cbn; [| apply I2F_Merr_l].
  all: eapply I2F_memS_bind; [apply I2F_convert_impure_base; auto |].
  all: intros b1' b2' Hb'; apply I2F_Mret; constructor; auto.
Qed.

(** ** [handle_memoryM] *)

Lemma I2F_gep_in_bounds t (p1 : @ptr (@PROV PInf) (@PTR PInf)) (p2 : @ptr (@PROV PFin) (@PTR PFin))
  vs1 vs2 base size :
  I2F_Addr p2 p1 -> Forall2 I2F_dvalue vs2 vs1 ->
  @gep_in_bounds PInf t p1 vs1 base size = @gep_in_bounds PFin t p2 vs2 base size.
Proof.
  destruct p1 as [z pr], p2 as [i pr']. intros [HI ->] Hv; red in HI; subst.
  unfold gep_in_bounds, gep_stays. erewrite I2F_gep_steps by exact Hv.
  destruct (gep_steps t vs2) as [| | | []]; reflexivity.
Qed.

Lemma I2F_gep_stays t vs1 vs2 :
  Forall2 I2F_dvalue vs2 vs1 -> @gep_stays PInf t vs1 = @gep_stays PFin t vs2.
Proof.
  intros Hv. unfold gep_stays. erewrite I2F_gep_steps by exact Hv. reflexivity.
Qed.

Lemma F2I_Forall2_flip (xs : list (@dvalue PFin)) (ys : list (@dvalue PInf)) :
  Forall2 (@F2I_dvalue dl) xs ys -> Forall2 I2F_dvalue xs ys.
Proof. induction 1; constructor; auto. Qed.

(* the events of the memory: the target first, as in [I2FRelations] *)
Theorem I2F_handle_memoryM :
  forall T1 T2 (e1 : @MemoryE PInf T1) (e2 : @MemoryE PFin T2),
    @ask_Memory dl _ _ e2 e1 ->
    I2F_memS I2F_State (@ans_Memory dl _ _ e2 e1)
      (@handle_memoryM PFin _ T2 e2) (@handle_memoryM PInf _ T1 e1).
Proof.
  intros T1 T2 e1 e2 H.
  destruct e1 as [ | | k1 t1 n1 align1 | t1 a1 | t1 a1 v1 | cv1 tf1 v1 tt1 | t1 a1 vs1 r1 | a1 | a1];
    destruct e2 as [ | | k2 t2 n2 align2 | t2 a2 | t2 a2 v2 | cv2 tf2 v2 tt2 | t2 a2 vs2 r2 | a2 | a2];
    cbn in H; try contradiction; unfold handle_memoryM.
  - (* MemPush *)
    eapply I2F_memS_mono; [ | apply I2F_Mempush]. intros; exact I.
  - (* MemPop *)
    eapply I2F_memS_mono; [ | apply I2F_Mempop]. intros; exact I.
  - (* Alloca *)
    destruct H as [Hk [Ht [Hn Halign]]]; subst.
    destruct align1 as [align|]; cbn.
    all: mbind; [apply I2F_allocate_dtyp |];
      intros ptr1 ptr2 Hptr;
      apply I2F_Mret; repeat constructor; auto.
  - (* Load *)
    destruct H as [Ht Ha]; subst. unfold F2I_dvalue in Ha.
    destruct Ha as [b1 b2 Hb | p1 s1 s2 Hs | v1 s1 s2 Hs].
    + destruct Hb as [p1 p2 Hp | | | | | | | ]; [ | apply I2F_Mub_l ..].
      eapply I2F_memS_mono; [ | apply I2F_read_dvalue; auto].
      intros x y HH; exact HH.
    + apply I2F_Mub_l.
    + apply I2F_Mub_l.
  - (* Store *)
    destruct H as [Ht [Ha Hv]]; subst. unfold F2I_dvalue in Ha, Hv.
    destruct Ha as [b1 b2 Hb | p1 s1 s2 Hs | v1' s1 s2 Hs].
    + destruct Hb as [p1 p2 Hp | | | | | | | ]; [ | apply I2F_Mub_l ..].
      eapply I2F_memS_mono; [ | apply I2F_write_dvalue; auto].
      intros; exact I.
    + apply I2F_Mub_l.
    + apply I2F_Mub_l.
  - (* Conv *)
    destruct H as [Hcv [Htf [Hv Htt]]]; subst.
    eapply I2F_memS_mono; [ | apply I2F_convert_impure; exact Hv].
    intros x y HH; exact HH.
  - (* InBounds *)
    destruct H as [Ht [Ha [Hvs Hr]]]; subst. unfold F2I_dvalue in Ha.
    apply F2I_Forall2_flip in Hvs.
    destruct Ha as [b1 b2 Hb | p1 s1 s2 Hs | v1' s1 s2 Hs];
      try (apply I2F_Mret; exact Hr).
    destruct Hb as [p1 p2 Hp | | | | | | | ]; try (apply I2F_Mret; exact Hr).
    mbind; [apply (I2F_Object_bounds _ _ Hp) |].
    intros ob1 ob2 ->.
    destruct ob2 as [[base size] |].
    2: { rewrite (I2F_ptr_no_provenance_eq _ _ Hp), (I2F_gep_stays t1 Hvs).
         if2; apply I2F_Mret; [repeat constructor | exact Hr]. }
    rewrite (I2F_gep_in_bounds _ _ _ base size Hp Hvs).
    if2; apply I2F_Mret;
      [exact Hr | repeat constructor].
  - (* Seal *)
    unfold F2I_dvalue in H.
    destruct H as [b1 b2 Hb | p1 s1 s2 Hs | v1' s1 s2 Hs]; try apply I2F_Merr_l.
    destruct Hb as [p1 p2 Hp | | | | | | | ]; try apply I2F_Merr_l.
    eapply I2F_memS_mono; [ | apply (I2F_Seal_object _ _ Hp)]. intros; exact I.
  - (* Callee *)
    unfold F2I_dvalue in H.
    destruct H as [b1 b2 Hb | p1 s1 s2 Hs | v1' s1 s2 Hs]; try apply I2F_Mub_l.
    destruct Hb as [p1 p2 Hp | | | | | | | ]; try apply I2F_Mub_l.
    eapply I2F_memS_mono; [ | apply (I2F_Function_key _ _ Hp)]. intros x y ->; reflexivity.
Qed.

(** ** [handle_intrinsicM] (memcpy/memset/malloc/free) *)

Lemma I2F_memcpy : forall (src1 dst1 : @ptr (@PROV PInf) (@PTR PInf))
                          (src2 dst2 : @ptr (@PROV PFin) (@PTR PFin)),
    I2F_Addr src2 src1 -> I2F_Addr dst2 dst1 ->
    forall size volatile,
    I2F_memS I2F_State (fun (_ _ : unit) => True)
      (memcpy src2 dst2 size volatile) (memcpy src1 dst1 size volatile).
Proof.
  intros src1 dst1 src2 dst2 Hsrc Hdst size volatile.
  unfold memcpy.
  rewrite <- (I2F_no_overlap dst1 src1 size dst2 src2 size Hdst Hsrc).
  rewrite <- (I2F_Addr_to_int _ _ Hsrc).
  rewrite <- (I2F_Addr_to_int _ _ Hdst).
  destruct (orb (no_overlap dst1 size src1 size) (Z.eqb (ptr_to_int src1) (ptr_to_int dst1))).
  - eapply I2F_memS_bind; [apply I2F_read_bytes; auto |].
    intros bytes1 bytes2 Hbytes.
    apply I2F_write_bytes; auto.
  - apply I2F_Mub_l.
Qed.

Lemma I2F_memmove : forall (src1 dst1 : @ptr (@PROV PInf) (@PTR PInf))
                          (src2 dst2 : @ptr (@PROV PFin) (@PTR PFin)),
    I2F_Addr src2 src1 -> I2F_Addr dst2 dst1 ->
    forall size volatile,
    I2F_memS I2F_State (fun (_ _ : unit) => True)
      (memmove src2 dst2 size volatile) (memmove src1 dst1 size volatile).
Proof.
  intros src1 dst1 src2 dst2 Hsrc Hdst size volatile; unfold memmove.
  eapply I2F_memS_bind; [apply I2F_read_bytes; auto |].
  intros bytes1 bytes2 Hbytes.
  apply I2F_write_bytes; auto.
Qed.

Lemma I2F_memset : forall (dst1 : @ptr (@PROV PInf) (@PTR PInf)) (dst2 : @ptr (@PROV PFin) (@PTR PFin)),
    I2F_Addr dst2 dst1 ->
    forall byte1 byte2, I2F_memory_byte byte2 byte1 ->
    forall len volatile,
    I2F_memS I2F_State (fun (_ _ : unit) => True)
      (memset dst2 byte2 len volatile) (memset dst1 byte1 len volatile).
Proof.
  intros dst1 dst2 Hdst byte1 byte2 Hbyte len volatile; unfold memset.
  apply I2F_write_bytes; auto.
  apply Forall2_repeatN; auto.
Qed.

(** The shared argument handling of memcpy and memmove.  (The lemma
    quantifies over the [overlap_ok] flag rather than over the copy
    primitive: spelling out a [memM]-valued function type here sends
    instance resolution into a loop.) *)
Lemma I2F_handle_memtransfer : forall overlap_ok
    (args1 : list (@dvalue_base PInf)) (args2 : list (@dvalue_base PFin)),
    Forall2 I2F_dvalue_base args2 args1 ->
    I2F_memS I2F_State (fun (_ _ : unit) => True)
      (handle_memtransfer overlap_ok args2) (handle_memtransfer overlap_ok args1).
Proof.
  intros overlap_ok args1 args2 Hargs; unfold handle_memtransfer.
  destruct Hargs as [ | dst1 dst2 l1 l2 Hdst Hargs]; [apply I2F_Merr_l |].
  destruct Hargs as [ | src1 src2 l1' l2' Hsrc Hargs]; [apply I2F_Merr_l |].
  destruct Hargs as [ | sz1 sz2 l1'' l2'' Hsz Hargs]; [apply I2F_Merr_l |].
  destruct Hargs as [ | vol1 vol2 l1''' l2''' Hvol Hargs]; [apply I2F_Merr_l |].
  destruct Hvol as [ | szv2 vv1 | | | | | | ]; try apply I2F_Merr_l.
  destruct Hargs; [ | apply I2F_Merr_l].
  (* The length: the same [N] on both sides, UB for poison, or an error. *)
  eapply I2F_memS_bind with (RX := fun (n1 n2 : BinNums.N) => n1 = n2).
  { destruct Hsz as [ | szv i1 | ip1 ip2 Hip | | | | | ]; try apply I2F_Merr_l.
    - constructor; reflexivity.
    - red in Hip; subst; cbn; constructor; reflexivity.
    - apply I2F_Mub_l. }
  intros size ? <-.
  (* The pointers: poison with a nonzero length is UB on the infinite
     side, and with length 0 a no-op on both. *)
  destruct Hdst as [pdst1 pdst2 Hpdst | | | | | | | ];
    destruct Hsrc as [psrc1 psrc2 Hpsrc | | | | | | | ];
    try apply I2F_Merr_l;
    try (destruct (size =? 0)%N; [constructor; auto | apply I2F_Mub_l]).
  destruct overlap_ok; [apply I2F_memmove | apply I2F_memcpy]; auto.
Qed.


Lemma I2F_handle_memcpy : forall (args1 : list (@dvalue_base PInf)) (args2 : list (@dvalue_base PFin)),
    Forall2 I2F_dvalue_base args2 args1 ->
    I2F_memS I2F_State (fun (_ _ : unit) => True) (handle_memcpy args2) (handle_memcpy args1).
Proof. apply I2F_handle_memtransfer. Qed.

Lemma I2F_handle_memmove : forall (args1 : list (@dvalue_base PInf)) (args2 : list (@dvalue_base PFin)),
    Forall2 I2F_dvalue_base args2 args1 ->
    I2F_memS I2F_State (fun (_ _ : unit) => True) (handle_memmove args2) (handle_memmove args1).
Proof. apply I2F_handle_memtransfer. Qed.

Lemma I2F_handle_memset : forall (args1 : list (@dvalue_base PInf)) (args2 : list (@dvalue_base PFin)),
    Forall2 I2F_dvalue_base args2 args1 ->
    I2F_memS I2F_State (fun (_ _ : unit) => True) (handle_memset args2) (handle_memset args1).
Proof.
  intros args1 args2 Hargs; unfold handle_memset.
  destruct Hargs as [ | dst1 dst2 l1 l2 Hdst Hargs]; [apply I2F_Merr_l |].
  destruct Hargs as [ | val1 val2 l1' l2' Hval Hargs]; [apply I2F_Merr_l |].
  destruct Hargs as [ | len1 len2 l1'' l2'' Hlen Hargs]; [apply I2F_Merr_l |].
  destruct Hargs as [ | vol1 vol2 l1''' l2''' Hvol Hargs]; [apply I2F_Merr_l |].
  destruct Hvol as [ | szvol vv1 | | | | | | ]; try apply I2F_Merr_l.
  destruct Hargs; [ | apply I2F_Merr_l].
  (* The fill byte: the same i8 byte, or poison bytes, on both sides. *)
  eapply I2F_memS_bind with (RX := I2F_memory_byte).
  { destruct Hval as [ | szval v1 | | | | | | ]; try apply I2F_Merr_l.
    - destruct (Pos.eqb szval 8); [repeat constructor | apply I2F_Merr_l].
    - constructor; apply I2F_poison_memory_byte. }
  intros byte1 byte2 Hbyte.
  (* The length: the same [N] on both sides, UB for poison, or an error. *)
  eapply I2F_memS_bind with (RX := fun (n1 n2 : N) => n1 = n2).
  { destruct Hlen as [ | szlen ln1 | | | | | | ]; try apply I2F_Merr_l.
    - constructor; reflexivity.
    - apply I2F_Mub_l. }
  intros size ? <-.
  (* The destination: poison with a nonzero length is UB on the infinite
     side, and with length 0 a no-op on both. *)
  destruct Hdst as [pdst1 pdst2 Hpdst | | | | | | | ]; try apply I2F_Merr_l.
  - apply I2F_memset; auto.
  - destruct (size =? 0)%N; [constructor; auto | apply I2F_Mub_l].
Qed.

Lemma I2F_handle_malloc : forall (args1 : list (@dvalue_base PInf)) (args2 : list (@dvalue_base PFin)),
    Forall2 I2F_dvalue_base args2 args1 ->
    forall align,
    I2F_memS I2F_State I2F_Addr (handle_malloc args2 align) (handle_malloc args1 align).
Proof.
  intros args1 args2 Hargs align; unfold handle_malloc.
  destruct Hargs as [ | sz1 sz2 l1 l2 Hsz Hargs]; [apply I2F_Merr_l |].
  destruct Hsz as [ | szv i1 | ip1 ip2 Hip | | | | | ]; try (destruct Hargs; apply I2F_Merr_l).
  - destruct Hargs; [ | apply I2F_Merr_l].
    apply I2F_allocate_bytes, I2F_generate_num_poison_bytes.
  - destruct Hargs; [ | apply I2F_Merr_l].
    red in Hip; subst; cbn -[allocate_bytes].
    apply I2F_allocate_bytes, I2F_generate_num_poison_bytes.
Qed.

Lemma I2F_handle_free : forall (args1 : list (@dvalue_base PInf)) (args2 : list (@dvalue_base PFin)),
    Forall2 I2F_dvalue_base args2 args1 ->
    I2F_memS I2F_State (fun (_ _ : unit) => True) (handle_free args2) (handle_free args1).
Proof.
  intros args1 args2 Hargs; unfold handle_free.
  destruct Hargs as [ | p1 p2 l1 l2 Hp Hargs]; [apply I2F_Merr_l |].
  destruct Hp as [pdst1 pdst2 Hpdst | | | | | | | ]; try apply I2F_Merr_l;
    (destruct Hargs; [ | apply I2F_Merr_l]).
  - (* The free(NULL) test sees the same addresses on both sides. *)
    assert (HNULL : @ptr_to_int _ _ (@P2I PInf) null = @ptr_to_int _ _ (@P2I PFin) null)
      by reflexivity.
    rewrite (I2F_Addr_to_int _ _ Hpdst), HNULL.
    destruct (_ =? _)%Z; [constructor; auto | apply I2F_Free; auto].
  - (* free(poison) is UB on the infinite side. *)
    apply I2F_Mub_l.
Qed.

Lemma I2F_handle_lifetime : forall alive
    (args1 : list (@dvalue_base PInf)) (args2 : list (@dvalue_base PFin)),
    Forall2 I2F_dvalue_base args2 args1 ->
    I2F_memS I2F_State (fun (_ _ : unit) => True)
      (handle_lifetime alive args2) (handle_lifetime alive args1).
Proof.
  intros alive args1 args2 Hargs; unfold handle_lifetime.
  destruct Hargs as [ | a1 a2 l1 l2 Ha Hargs]; [apply I2F_Merr_l |].
  destruct Hargs as [ | b1 b2 l1 l2 Hb Hargs].
  - destruct Ha; try apply I2F_Merr_l; [now apply I2F_Set_lifetime | constructor; auto].
  - destruct Hargs; [| destruct Ha, Hb; apply I2F_Merr_l].
    destruct Hb; try (destruct Ha; apply I2F_Merr_l).
    + destruct Ha; now apply I2F_Set_lifetime.
    + destruct Ha; constructor; auto.
Qed.

Lemma F2I_targs_snd_flip (args2 : list (dtyp * @dvalue PFin)) (args1 : list (dtyp * @dvalue PInf)) :
  @F2I_targs dl args2 args1 -> Forall2 I2F_dvalue (List.map snd args2) (List.map snd args1).
Proof. induction 1 as [| a b l l' [_ HV] _ IH]; cbn; constructor; auto. Qed.

Theorem I2F_handle_intrinsicM :
  forall T1 T2 (e1 : @IntrinsicE PInf T1) (e2 : @IntrinsicE PFin T2),
    @ask_Intrinsic dl _ _ e2 e1 ->
    I2F_memS I2F_State (@ans_Intrinsic dl _ _ e2 e1)
      (@handle_intrinsicM PFin _ T2 e2) (@handle_intrinsicM PInf _ T1 e1).
Proof.
  intros T1 T2 e1 e2 H.
  destruct e1 as [t1 f1 args1 va1]; destruct e2 as [t2 f2 args2 va2].
  cbn in H.
  destruct H as [Ht [Hf [Hargs Hva]]]; subst.
  assert (ET : List.map fst args2 = List.map fst args1)
    by (clear - Hargs; induction Hargs as [| a b l l' [E _] _ IH]; cbn; congruence).
  unfold handle_intrinsicM. cbv zeta. rewrite ET.
  mbind.
  { apply I2F_memS_lift.
    eapply eou_rel_map_monad2; [exact (F2I_targs_snd_flip Hargs) |].
    intros a1 a2 Ha; apply I2F_dvalue_to_dvalue_base; auto. }
  intros args1' args2' Hargs'.
  destruct (lookup_intrinsic f1) as [[] | ]; try apply I2F_Merr_l;
    unfold mem_at_sig;
    try match goal with
      | |- context [if ?c then _ else _] => destruct c; [| apply I2F_Merr_l]
      end.
  - mbind; [apply I2F_handle_memcpy; auto |].
    intros _ _ _; apply I2F_Mret; cbn; repeat constructor.
  - mbind; [apply I2F_handle_memmove; auto |].
    intros _ _ _; apply I2F_Mret; cbn; repeat constructor.
  - mbind; [apply I2F_handle_memset; auto |].
    intros _ _ _; apply I2F_Mret; cbn; repeat constructor.
  - mbind; [apply I2F_handle_malloc; auto |].
    intros ptr1 ptr2 Hptr; apply I2F_Mret; cbn; repeat constructor; auto.
  - mbind; [apply I2F_handle_free; auto |].
    intros _ _ _; apply I2F_Mret; cbn; repeat constructor.
  - mbind; [apply I2F_handle_lifetime; auto |].
    intros _ _ _; apply I2F_Mret; cbn; repeat constructor.
  - mbind; [apply I2F_handle_lifetime; auto |].
    intros _ _ _; apply I2F_Mret; cbn; repeat constructor.
Qed.

End I2FMemory.
