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
  Semantics.EOU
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

    There is one branch for every demonic choice of [memS].  It carries
    the state, and its answer type is the set of answers that the state
    allows (a value with a proof).  So a scheduler needs no state of its
    own, and cannot give an answer the model does not allow.

    The angelic choice of [memS], the provenance of an [inttoptr]
    pointer ([Aexposed_prov]), is no branch: in the model it is an event
    (notes/vellvm-refinement.md, O14). *)

(* [z] may be the address of a new block of [size] bytes aligned to [align]
   in a memory whose allocated addresses are the keys of [m]: it is not
   null's address, it is aligned, and the block's bytes are free.  (A block
   of size 0 may be put at any aligned address but null.) *)
Definition key_ok {A} (m : IntMap A) (size align : N) (z : Z) : Prop :=
  (0 < z)%Z /\
  (align = 0%N \/ (z mod Z.of_N align = 0)%Z) /\
  forall i, (0 <= i < Z.of_N size)%Z -> ~ IM.In (z + i)%Z m.

Section MemB.
  Context {Pa : Params}.
  Existing Instance MemoryModelPrimitivesV.

  (* [z] is an address a pointer can have.  Every integer is one in the
     infinite model; in the finite model, those of the pointer width. *)
  Definition addr_ok (z : Z) : Prop :=
    exists p : ptr, int_to_ptr z nil_prov = raise_ret p.

  Definition addr_ok_check (z : Z) : Datatypes.option (addr_ok z) :=
    match int_to_ptr z nil_prov as r
          return Datatypes.option (exists p : ptr, r = raise_ret p) with
    | raise_ret p => Datatypes.Some (ex_intro _ p eq_refl)
    | _ => Datatypes.None
    end.

  (* The addresses of an object at [z] of [size] bytes exist, including the
     one past its end.  That is said by the two ends, since addresses are an
     interval ([object_addr_ok_between]). *)
  Definition object_addr_ok (z : Z) (size : N) : Prop :=
    addr_ok z /\ addr_ok (z + Z.of_N size).

  Lemma object_addr_ok_between : forall z size i,
      object_addr_ok z size -> (0 <= i <= Z.of_N size)%Z -> addr_ok (z + i).
  Proof.
    intros z size i [[p1 H1] [p2 H2]] R.
    eapply int_to_ptr_between; [exact H1 | exact H2 | lia].
  Qed.

  Definition state_mem (σ : state) : memory :=
    σ.(state_memory_stack).(Memory_stack_memory).

  Definition with_provenance (σ : state) (p : provenance) : state :=
    {| state_memory_stack := σ.(state_memory_stack) ;
       state_provenance := p ;
       state_allocs := σ.(state_allocs) ;
       state_exposed_candidates := σ.(state_exposed_candidates) |}.

  Definition state_heap (σ : state) : heap :=
    σ.(state_memory_stack).(Memory_stack_heap).

  (* [z] may be the address of a new block of [size] bytes: none of the
     block's addresses holds a byte ([key_ok] of the memory), and none is
     the start of a heap block ([key_ok] of the heap).  The second says
     more than the first only for a heap block with no bytes. *)
  Definition addr_free (σ : state) (size align : N) (z : Z) : Prop :=
    key_ok (state_mem σ) size align z /\ key_ok (state_heap σ) size align z.

  (* The addresses that a new object of [size] bytes must find free.  A
     heap block with no bytes is placed as a block of one byte, so that no
     two blocks of the heap start at the same address: [free] is given
     nothing but that address (notes/vellvm-refinement.md, decision 35).
     Stack objects with no bytes may share an address. *)
  Definition footprint (k : place_kind) (size : N) : N :=
    match k with
    | PK_heap => N.max size 1
    | PK_stack => size
    end.

  (* [a] may be where a new stack or heap object goes.
     - [Placed z]: [z] is a free address for it ([addr_free]) and the
       object's addresses exist.  In the finite model this is what bounds
       the stack.
     - [NoPlace]: failing is always allowed, whatever the memory. *)
  Definition place_ok (k : place_kind) (σ : state) (size align : N) (a : placement) : Prop :=
    match a with
    | Placed z => addr_free σ (footprint k size) align z /\ object_addr_ok z size
    | NoPlace => True
    end.

  (** The answers that the state [σ] allows to the choice [c]: any free
      address, any placement the memory allows, any provenance not used
      so far. *)
  Definition choice_ok (c : memC) : state -> @memCType provenance c -> Prop :=
    match c with
    | Cnext_key size align => fun σ z => addr_free σ size align z
    | Cplace k size align => fun σ a => place_ok k σ size align a
    | Cfresh_prov => fun σ p => provenance_lt σ.(state_provenance) p
    end.

  (** What the answer does to the state: it remembers the last
      provenance used, so that the next one differs from all the earlier
      ones. *)
  Definition choice_upd (c : memC) : @memCType provenance c -> state -> state :=
    match c with
    | Cfresh_prov => fun p σ => with_provenance σ p
    | _ => fun _ σ => σ
    end.

  Variant MemB : Type -> Type :=
    | Choice (c : memC) (σ : state) : MemB {a : memCType c | choice_ok c σ a}.

  (** ** The angel of [inttoptr]

      In the model the pointer that [inttoptr] makes has the provenance
      of an object that is exposed, or none.  Which one is an angelic
      choice: the program has undefined behaviour only if every answer
      leads to it.  The choice is an event, not a branch; a relation on
      trees is told that the event is angelic by a predicate
      (notes/vellvm-refinement.md, decisions 18 and 33).

      The event carries the keys of the exposed objects, and its answers
      are the acceptable ones. *)
  Definition exposed_ok (exposed : list Z) (a : option provenance) : Prop :=
    match a with
    | Some p =>
        exists k, allocation_id_key (provenance_to_allocation_id p) = Some k
             /\ In k exposed
    | None => True
    end.

  Variant ProvE : Type -> Type :=
    | ExposedProv (exposed : list Z) : ProvE {a : option provenance | exposed_ok exposed a}.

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

  (* An address above all the keys of [m] *)
  Definition top {A} (m : IntMap A) : N :=
    match IM_greatest_key m with
    | Some k => Z.to_N k
    | None => 0
    end.

  (* The bump allocator: the next aligned address above every byte and
     every start of a heap block.  It is never 0: that is null's address,
     and no allocated object (function, global, alloca, heap block) may
     compare equal to null. *)
  Definition next_addr (σ : state) (align : N) : Z :=
    Z.of_N (pad_to align (1 + N.max (top (state_mem σ)) (top (state_heap σ)))).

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

  Lemma key_ok_above : forall {A} (m : IntMap A) size align n,
      (top m <= n)%N -> key_ok m size align (Z.of_N (pad_to align (1 + n))).
  Proof.
    intros A m size align n LE.
    pose proof (pad_to_ge align (1 + n)) as GE.
    repeat split; [lia | |].
    - destruct (N.eq_dec align 0) as [-> | NZ]; [now left | right].
      rewrite <- N2Z.inj_mod, (pad_to_aligned (1 + n) NZ); reflexivity.
    - intros i Hi IN. unfold top in LE.
      destruct (IM_greatest_key m) as [gk |] eqn:GK.
      + apply next_key_correct in IN. unfold IntMaps.next_key in IN.
        rewrite GK in IN. lia.
      + destruct IN as [v MAPS].
        apply IM_greatest_key_none in GK. eapply GK; eauto.
  Qed.

  Lemma next_addr_free : forall σ size align,
      addr_free σ size align (next_addr σ align).
  Proof.
    intros σ size align. split; apply key_ok_above; lia.
  Qed.

  (** ** The trees of the memory monad

      The demonic choices of [memS] become choices of the tree: branches
      over [MemB] for the address of a block, its placement and a new
      provenance.  The angelic choice, the provenance of an [inttoptr]
      pointer, has two readings, so it is a parameter: given the state, a
      reading gives the answer and the state to go on in. *)
  Definition reading : Type :=
    forall (a : memA) X, state ->
      (@memAType provenance a -> state -> ctree E B X) -> ctree E B X.

  Fixpoint memM_tree `{MemB -< B} (rd : reading)
    : memM ~> stateT state (ctree E B) :=
    fun T m σ => match m with
              | Mret x => ret (σ, x)
              | Moom s => raiseOOM s
              | Mub s => raiseUB s
              | Merr s => raise FK_unclassified s
              | Mget   k => memM_tree rd (k σ) σ
              | Mput σ' k => memM_tree rd (k tt) σ'
              | Mchoose c k =>
                  a <- branch (Choice c σ) ;;
                  memM_tree rd (k (proj1_sig a)) (choice_upd c (proj1_sig a) σ)
              | Mangel a k =>
                  rd a _ σ (fun x σ' => memM_tree rd (k x) σ')
              end.

  (** Late binding answers for the angel: a new provenance variable,
      whose candidates are the objects exposed now
      ([with_prov_variable]). *)
  Definition late_reading `{MemB -< B} : reading :=
    fun a =>
      match a with
      | Aexposed_prov =>
          fun X σ k =>
            v <- branch (Choice Cfresh_prov σ) ;;
            k (Datatypes.Some (proj1_sig v)) (with_prov_variable σ (proj1_sig v))
      end.

  (** The angel: an event, whose answer is the provenance of an exposed
      object, or none.  The state does not change. *)
  Definition angel_reading `{ProvE -< E} : reading :=
    fun a =>
      match a with
      | Aexposed_prov =>
          fun X σ k =>
            x <- trigger (ExposedProv (exposed_keys σ.(state_allocs))) ;;
            k (proj1_sig x) σ
      end.

  (** [memM_model] reads the choice by late binding, and the theorems of
      the development are about it for now.  [memM_angel] is the model
      with the angel; that [memM_model] refines it is still to prove
      (C36). *)
  Definition memM_model `{MemB -< B} : memM ~> stateT state (ctree E B) :=
    memM_tree late_reading.

  Definition memM_angel `{MemB -< B} `{ProvE -< E} : memM ~> stateT state (ctree E B) :=
    memM_tree angel_reading.

  (** The scheduler: the address and provenance of a bump allocator.

      [ss] says how objects are placed.  [SS_place], the setting of the
      executable semantics: at the bump allocator's address, and a
      failure only when the object's addresses do not exist there, which
      happens in the finite model alone.  [SS_fail]: every stack
      allocation fails.  [SS_heap_fail]: every heap allocation fails.
      All refine the model; the last two are there to exercise those
      branches in tests. *)
  (* The setting for one kind of object: [SS_place] or [SS_fail]. *)
  Definition sched_for (ss : stack_sched) (k : place_kind) : stack_sched :=
    match ss, k with
    | SS_fail, PK_stack | SS_heap_fail, PK_heap => SS_fail
    | _, _ => SS_place
    end.

  Definition choice_answer (ss : stack_sched) (c : memC)
    : forall σ, {a : memCType c | choice_ok c σ a} :=
    match c with
    | Cnext_key size align =>
        fun σ => exist _ (next_addr σ align) (next_addr_free σ size align)
    | Cplace k size align =>
        fun σ =>
          let z := next_addr σ align in
          (* the bump allocator's address, if the object's addresses exist
             there; otherwise the allocation fails.  (It does not look for
             room lower down.) *)
          match sched_for ss k, addr_ok_check z, addr_ok_check (z + Z.of_N size) with
          | SS_place, Datatypes.Some lo, Datatypes.Some hi =>
              exist (place_ok k σ size align) (Placed z)
                (conj (next_addr_free σ (footprint k size) align) (conj lo hi))
          | _, _, _ => exist (place_ok k σ size align) NoPlace I
          end
    | Cfresh_prov =>
        fun σ => exist _ (next_provenance σ.(state_provenance))
                (provenance_lt_next_provenance σ.(state_provenance))
    end.

  Definition mem_answer (ss : stack_sched) : forall T, MemB T -> T :=
    fun T e => match e with Choice c σ => choice_answer ss c σ end.

  Definition mem_sched (ss : stack_sched) : MemB ~> ctree E B :=
    fun T c => Ret (mem_answer ss c).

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
