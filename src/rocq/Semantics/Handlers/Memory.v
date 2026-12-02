(* begin hide *)
From Stdlib Require Import
  String
  Morphisms.

From ExtLib Require Import
  Structures.Maps
  Data.Map.FMapAList.

From ITree Require Import
  Basics.CategoryOps.

From CTree Require Import
  CTree
  Interp.Fold.

Import ITree.Basics.Basics.Monads.

From Vellvm Require Import
  Utils
  Syntax
  Params
  Semantics.LLVMEvents
  Semantics.DynamicValues
  Interfaces.Memory
  Implementations.Memory.
(* end hide *)

(** * Memory handler
    Interpretation of [MemoryE] events into a state monad over the
    memory model.

    The memory monad [memS] leaves some choices open ([Mchoose]): the
    address of a new block and its provenance.  There are two ways to
    interpret them:

    - [memM_model] makes them choices of the tree: branching nodes over
      [MemB].  This is the model.
    - [mem_sched] is a scheduler for those branches, picking the address
      and provenance a bump allocator would.  Refining the model with it
      ([CTree.Interp.Fold.refine]) gives the executable semantics.
*)

(** ** The choices of the memory model

    A branch of [MemB] carries the part of the state its answers depend on,
    and its answer type is the set of acceptable answers (a value with a
    proof).  So a scheduler needs no state of its own, and cannot give an
    answer the model does not allow.

    [Cexposed_prov] is not here: it is an angelic choice, to be added with
    the provenance model (see notes/provenance.md). *)

(* [z] may be the address of a new block of [size] bytes aligned to [align]
   in a memory whose allocated addresses are the keys of [m]: it is not
   null's address, it is aligned, and the block's bytes are free.  (A block
   of size 0 may be put at any aligned address but null.) *)
Definition key_ok {A} (m : IntMap A) (size align : N) (z : Z) : Prop :=
  (0 < z)%Z /\
  (align = 0%N \/ (z mod Z.of_N align = 0)%Z) /\
  forall i, (0 <= i < Z.of_N size)%Z -> ~ IM.In (z + i)%Z m.

(* [a] may be where a new stack object goes.  Failing is always allowed,
   whatever the memory.  The address of a ghost is as
   that of an object of size 0: not null's, aligned, and nothing more, since
   the ghost takes no room. *)
Definition place_ok {A} (m : IntMap A) (size align : N) (a : placement) : Prop :=
  match a with
  | Placed z => key_ok m size align z
  | Ghost z => key_ok m 0 align z
  | NoPlace => True
  end.

Section MemB.
  Context {Pa : Params}.
  Existing Instance MemoryModelPrimitivesV.

  Variant MemB : Type -> Type :=
    (* the address of a new block, given the allocated memory *)
    | NextKey (m : memory) (size align : N) : MemB {z : Z | key_ok m size align z}
    (* where a new stack object goes, given the allocated memory *)
    | Place (m : memory) (size align : N) : MemB {a : placement | place_ok m size align a}
    (* a provenance not used so far, given the last one used *)
    | FreshProv (cur : provenance) : MemB {p : provenance | provenance_lt cur p}.

End MemB.

Section withParams.
  Context {Pa : Params}.
  Context  {E B : Type -> Type} `{FailureE -< E} `{UBE -< E} `{OOME -< E}.
  Existing Instance MemoryModelPrimitivesV.
  
  Definition handle_memory {E B} (h : memM ~> stateT state (ctree E B))
    : MemoryE ~> stateT state (ctree E B) :=
    fun T e => h _ (handle_memoryM e).

  Definition pad_amount (align : N) (offset : N) :=
    ((align - (offset mod align)) mod align)%N.

  Definition pad_to (align : N) (sz : N) :=
    (sz + pad_amount align sz)%N.

  Definition next_key_with_alignment {A} (m : IntMap A) (align : N) : Z :=
    match IM_greatest_key m with
    | Some k => Z.of_N (pad_to align (1 + Z.to_N k))
    (* Never allocate at address 0: that is null's address, and no allocated
       object (function, global, alloca, heap block) may compare equal to
       null. *)
    | None => Z.of_N (pad_to align 1)
    end.

  (* The bump allocator's address is acceptable. *)
  Lemma pad_to_ge : forall align n, (n <= pad_to align n)%N.
  Proof. intros; unfold pad_to; lia. Qed.

  Lemma pad_to_aligned : forall align n,
      align <> 0%N -> (pad_to align n mod align = 0)%N.
  Proof.
    intros align n NZ. unfold pad_to, pad_amount.
    rewrite N.Div0.add_mod_idemp_r.
    pose proof (N.mod_upper_bound n align NZ) as LT.
    rewrite (N.div_mod n align NZ) at 1.
    replace (align * (n / align) + n mod align + (align - n mod align))%N
      with ((1 + n / align) * align)%N by lia.
    apply N.Div0.mod_mul.
  Qed.

  Lemma next_key_with_alignment_ok : forall {A} (m : IntMap A) size align,
      key_ok m size align (next_key_with_alignment m align).
  Proof.
    intros A m size align.
    assert (ALIGNED : forall n,
               align = 0%N \/ (Z.of_N (pad_to align n) mod Z.of_N align = 0)%Z).
    { intros n. destruct (N.eq_dec align 0) as [-> | NZ]; [now left | right].
      rewrite <- N2Z.inj_mod, (pad_to_aligned n NZ); reflexivity. }
    unfold next_key_with_alignment.
    destruct (IM_greatest_key m) as [gk |] eqn:GK.
    - pose proof (pad_to_ge align (1 + Z.to_N gk)) as GE.
      repeat split; [lia | apply ALIGNED |].
      intros i Hi IN.
      apply next_key_correct in IN. unfold IntMaps.next_key in IN.
      rewrite GK in IN. lia.
    - pose proof (pad_to_ge align 1) as GE.
      repeat split; [lia | apply ALIGNED |].
      intros i Hi [v MAPS].
      apply IM_greatest_key_none in GK. eapply GK; eauto.
  Qed.

  Definition with_provenance (σ : state) (p : provenance) : state :=
    {| state_memory_stack := σ.(state_memory_stack) ;
       state_provenance := p ;
       state_allocs := σ.(state_allocs) |}.

  (** The model: the choices of [memS] are choices of the tree. *)
  Fixpoint memM_model `{MemB -< B}
    : memM ~> stateT state (ctree E B) :=
    fun T m σ => match m with
              | Mret x => ret (σ, x)
              | Moom s => raiseOOM s
              | Mub s => raiseUB s
              | Merr s => raise s
              | Mstuck => Stuck
              | Mget   k => memM_model (k σ) σ
              | Mput σ' k => memM_model (k tt) σ'
              | Mchoose (Cnext_key size align) k =>
                  z <- branch (NextKey σ.(state_memory_stack).(Memory_stack_memory) size align) ;;
                  memM_model (k (proj1_sig z)) σ
              | Mchoose (Cplace size align) k =>
                  a <- branch (Place σ.(state_memory_stack).(Memory_stack_memory) size align) ;;
                  memM_model (k (proj1_sig a)) σ
              (* the state remembers the last provenance used, so that the
                 next one differs from all the earlier ones *)
              | Mchoose Cfresh_prov k =>
                  p <- branch (FreshProv σ.(state_provenance)) ;;
                  memM_model (k (proj1_sig p)) (with_provenance σ (proj1_sig p))
              (* TODO deal with provenance *)
              | Mchoose Cexposed_prov k => memM_model (k None) σ
              end.

  (** The scheduler: the address and provenance of a bump allocator.

      [ss] says how stack objects are placed.  [SS_place], the setting of
      the executable semantics: at the bump allocator's address; never a
      ghost, never a failure.  [SS_ghost]: every stack object is a ghost,
      at the address the bump allocator would have used (so the next object
      placed gets the same address).  [SS_fail]: every stack allocation
      fails.  All three refine the model; the last two are there to
      exercise those branches in tests. *)
  Definition mem_sched (ss : stack_sched) : MemB ~> ctree E B :=
    fun T c =>
      match c with
      | NextKey m size align =>
          Ret (exist _ (next_key_with_alignment m align)
                 (next_key_with_alignment_ok m size align))
      | Place m size align =>
          match ss with
          | SS_place =>
              Ret (exist (place_ok m size align) (Placed (next_key_with_alignment m align))
                     (next_key_with_alignment_ok m size align))
          | SS_ghost =>
              Ret (exist (place_ok m size align) (Ghost (next_key_with_alignment m align))
                     (next_key_with_alignment_ok m 0 align))
          | SS_fail => Ret (exist (place_ok m size align) NoPlace I)
          end
      | FreshProv cur =>
          Ret (exist _ (next_provenance cur) (provenance_lt_next_provenance cur))
      end.

  Definition handle_intrinsic {E B} (h : memM ~> stateT state (ctree E B))
    : IntrinsicE ~> stateT state (ctree E B) :=
    fun T e => h _ (handle_intrinsicM e).

End withParams.

Section PARAMS.
  Context {Pa : Params}.
  Existing Instance MemoryModelPrimitivesV.
  
  Variable (E F G B : Type -> Type).
  Context  `{FailureE -< G} `{UBE -< G} `{OOME -< G}.
  Abbreviation Effin := (E +' IntrinsicE +' MemoryE +' G).
  Abbreviation Effout := (E +' G).

  Definition E_trigger {M} : forall R, E R -> (stateT M (ctree Effout B) R) :=
    fun R e m => r <- trigger e ;; ret (m, r).

  Definition G_trigger {M} : forall R, G R -> (stateT M (ctree Effout B) R) :=
    fun R e m => r <- trigger e ;; ret (m, r).
  
  Context `{MemB -< B}.

  Definition interp_memory_h : Effin ~> stateT state (ctree Effout B) :=
    case_ E_trigger
      (case_ (handle_intrinsic memM_model) (case_ (handle_memory memM_model) G_trigger)).
  
  Definition interp_memory : ctree Effin B ~> stateT state (ctree Effout B) :=
    interp_state interp_memory_h.

End PARAMS.
