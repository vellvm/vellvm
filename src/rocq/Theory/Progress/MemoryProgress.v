(** * Progress of the memory model without ghosts

    A ghost allocation makes [Mstuck], "no behaviour", reachable: an access
    through a ghost pointer.  The executable semantics never makes a ghost
    ([mem_sched SS_place]), so it must never get stuck there.  This file
    proves it for the memory handlers:

    - [handle_memoryM_safe], [handle_intrinsicM_safe]: from a state with no
      ghost record ([ghost_free]), a memory or intrinsic event never reaches
      [Mstuck] and leaves a state with no ghost record, whatever the answers
      to its choices, provided no placement is answered by a ghost.
    - [initial_state_ghost_free].
    - [mem_run]: the memory monad run with a scheduler's answers, as a
      function; [mem_run_safe] is the statement above for it.
*)

From Stdlib Require Import
  ZArith
  List
  String
  Lia.

From ExtLib Require Import
  Structures.Monads.

From Vellvm Require Import
  Utils
  Syntax
  Params
  Semantics.EOU
  Semantics.DynamicValues
  Semantics.LLVMEvents
  Semantics.MemoryBytes
  Semantics.IntrinsicsDefinitions
  Semantics.Interfaces.Memory
  Semantics.Implementations.Memory
  Semantics.Handlers.Memory.

Import ListNotations.
Import MonadNotation.
#[local] Open Scope monad_scope.

Section MemoryProgress.
  Context {Pa : Params}.
  Existing Instance MemoryModelPrimitivesV.

  (** ** States with no ghost *)

  Definition allocs_ghost_free (al : Allocs) : Prop :=
    forall k r, IM.find k al = Datatypes.Some r -> ar_ghost r = false.

  Definition ghost_free (σ : state) : Prop :=
    allocs_ghost_free σ.(state_allocs).

  Lemma initial_state_ghost_free : ghost_free initial_state.
  Proof.
    intros k r H. compute in H. discriminate.
  Qed.

  Lemma allocs_ghost_free_set : forall aid r al,
      allocs_ghost_free al -> ar_ghost r = false ->
      allocs_ghost_free (set_alloc aid r al).
  Proof.
    intros aid r al GF R k r' H. unfold set_alloc in H.
    destruct (allocation_id_key aid) as [k0 |]; [| eauto].
    rewrite IP.F.add_o in H. destruct (IP.F.eq_dec k0 k); [| eauto].
    now inversion H; subst.
  Qed.

  Lemma allocs_ghost_free_drop : forall aid al,
      allocs_ghost_free al -> allocs_ghost_free (drop_alloc aid al).
  Proof.
    intros aid al GF k r H. unfold drop_alloc in H.
    destruct (allocation_id_key aid) as [k0 |]; [| eauto].
    rewrite IP.F.remove_o in H. destruct (IP.F.eq_dec k0 k); [discriminate | eauto].
  Qed.

  Lemma allocs_ghost_free_drop_of : forall ptrs m al,
      allocs_ghost_free al -> allocs_ghost_free (drop_allocs_of ptrs m al).
  Proof.
    unfold drop_allocs_of. induction ptrs as [| p ptrs IH]; intros m al GF; cbn; [auto |].
    apply IH. destruct (read_byte_raw_mem m (ptr_to_int p)) as [[b aid] |]; [| auto].
    now apply allocs_ghost_free_drop.
  Qed.

  Lemma is_ghost_false : forall p al, allocs_ghost_free al -> is_ghost p al = false.
  Proof.
    intros p al GF. unfold is_ghost, alloc_of_ptr.
    destruct (prov_allocation_id (ptr_provenance p)) as [aid |]; [| reflexivity].
    unfold lookup_alloc. destruct (allocation_id_key aid) as [k |]; [| reflexivity].
    destruct (IM.find k al) as [r |] eqn:F; cbn; [eauto | reflexivity].
  Qed.

  Lemma alloc_of_ptr_ghost_free : forall p al aid r,
      allocs_ghost_free al -> alloc_of_ptr p al = Datatypes.Some (aid, r) ->
      ar_ghost r = false.
  Proof.
    intros p al aid r GF H. unfold alloc_of_ptr in H.
    destruct (prov_allocation_id (ptr_provenance p)) as [aid' |]; [| discriminate].
    unfold lookup_alloc in H. destruct (allocation_id_key aid') as [k |]; [| discriminate].
    destruct (IM.find k al) as [r' |] eqn:F; cbn in H; [| discriminate].
    inversion H; subst. eauto.
  Qed.

  #[local] Arguments alloc_of_ptr : simpl never.
  #[local] Arguments is_ghost : simpl never.
  #[local] Arguments set_alloc : simpl never.
  #[local] Arguments drop_alloc : simpl never.

  (** ** Safety

      [safe Q σ m]: run from [σ], [m] never reaches [Mstuck], and where it
      returns, the state and the value satisfy [Q].  This is for every
      answer to its choices but one: a placement is not answered by a
      ghost. *)

  Definition not_a_ghost (a : placement) : Prop :=
    match a with
    | Ghost _ => False
    | _ => True
    end.

  Inductive safe {X} (Q : state -> X -> Prop) : state -> memM X -> Prop :=
  | safe_ret : forall σ x, Q σ x -> safe Q σ (Mret x)
  | safe_oom : forall σ s, safe Q σ (Moom s)
  | safe_ub : forall σ s, safe Q σ (Mub s)
  | safe_err : forall σ s, safe Q σ (Merr s)
  | safe_get : forall σ k, safe Q σ (k σ) -> safe Q σ (Mget k)
  | safe_put : forall σ σ' k, safe Q σ' (k tt) -> safe Q σ (Mput σ' k)
  | safe_next_key : forall σ size align (k : Z -> memM X),
      (forall z, safe Q σ (k z)) ->
      safe Q σ (Mchoose (Cnext_key size align) k)
  | safe_place : forall σ pk size align (k : placement -> memM X),
      (forall a, not_a_ghost a -> safe Q σ (k a)) ->
      safe Q σ (Mchoose (Cplace pk size align) k)
  | safe_fresh : forall σ (k : provenance -> memM X),
      (forall p, safe Q (with_provenance σ p) (k p)) ->
      safe Q σ (Mchoose Cfresh_prov k)
  | safe_exposed : forall σ (k : Datatypes.option provenance -> memM X),
      safe Q σ (k Datatypes.None) ->
      safe Q σ (Mchoose Cexposed_prov k).

  Lemma safe_bind : forall {X Y} (m : memM X) (k : X -> memM Y) Q R σ,
      safe Q σ m ->
      (forall σ' x, Q σ' x -> safe R σ' (k x)) ->
      safe R σ (x <- m ;; k x).
  Proof.
    intros X Y m k Q R σ S K.
    induction S; cbn; try (constructor; eauto; fail).
    now apply K.
  Qed.

  Lemma safe_weaken : forall {X} (m : memM X) (Q R : state -> X -> Prop) σ,
      safe Q σ m -> (forall σ' x, Q σ' x -> R σ' x) -> safe R σ m.
  Proof.
    intros X m Q R σ S W. induction S; constructor; eauto.
  Qed.

  (** [gsafe m]: [m] is safe from any state with no ghost, and leaves none. *)
  Definition gsafe {X} (m : memM X) : Prop :=
    forall σ, ghost_free σ -> safe (fun σ' _ => ghost_free σ') σ m.

  Lemma gsafe_ret : forall {X} (x : X), gsafe (ret x).
  Proof. intros X x σ GF. now constructor. Qed.

  Lemma gsafe_bind : forall {X Y} (m : memM X) (k : X -> memM Y),
      gsafe m -> (forall x, gsafe (k x)) -> gsafe (x <- m ;; k x).
  Proof.
    intros X Y m k M K σ GF.
    eapply safe_bind; [apply M, GF |].
    intros σ' x GF'. now apply K.
  Qed.

  Lemma gsafe_lift : forall {X} (c : EOU X), gsafe (lift c).
  Proof. intros X c σ GF. destruct c; now constructor. Qed.

  Lemma gsafe_mub : forall {X} s, gsafe (mub s : memM X).
  Proof. intros X s σ GF. constructor. Qed.

  Lemma gsafe_merr : forall {X} s, gsafe (merr s : memM X).
  Proof. intros X s σ GF. constructor. Qed.

  Lemma gsafe_moom : forall {X} s, gsafe (moom s : memM X).
  Proof. intros X s σ GF. constructor. Qed.

  Lemma gsafe_fmap : forall {X Y} (f : X -> Y) (m : memM X),
      gsafe m -> gsafe (Functor.fmap f m).
  Proof.
    intros X Y f m M. apply gsafe_bind; [exact M |]. intros x. apply gsafe_ret.
  Qed.

  Lemma gsafe_loop_monad : forall {A B} (f : A -> memM B) (l : list A),
      (forall a, gsafe (f a)) -> gsafe (loop_monad f l).
  Proof.
    intros A B f l F. induction l as [| a l IH]; cbn [loop_monad].
    - apply gsafe_ret.
    - apply gsafe_bind; auto.
  Qed.

  Lemma gsafe_map_monad : forall {A B} (f : A -> memM B) (l : list A),
      (forall a, gsafe (f a)) -> gsafe (map_monad f l).
  Proof.
    intros A B f l F. induction l as [| a l IH]; cbn [map_monad].
    - apply gsafe_ret.
    - apply gsafe_bind; [apply F |]. intros b.
      apply gsafe_bind; [apply IH |]. intros bs. apply gsafe_ret.
  Qed.

  Lemma gsafe_map_monad_acc : forall {A B} (f : A -> memM B) (l : list A),
      (forall a, gsafe (f a)) -> gsafe (map_monad_acc f l).
  Proof.
    intros A B f l F. unfold map_monad_acc.
    generalize (@nil B) at 1. generalize (@nil B).
    induction l as [| a l IH]; intros acc tl.
    - apply gsafe_ret.
    - apply gsafe_bind; [apply F |]. intros b. apply IH.
  Qed.

  (** ** The primitives *)

  (* One step of a computation in constructor form. *)
  Ltac safe_step :=
    first [ apply safe_ret | apply safe_oom | apply safe_ub | apply safe_err
          | apply safe_get | apply safe_put
          | apply safe_next_key; intros ?
          | apply safe_place; intros ? ?
          | apply safe_fresh; intros ?
          | apply safe_exposed ].

  (* The state at the end has no ghost: its records are those of the start,
     with some set (to records that are not ghosts) and some dropped. *)
  Ltac gf_state :=
    unfold ghost_free in *; cbn [state_allocs with_provenance] in *;
    repeat first [ assumption
                 | apply allocs_ghost_free_drop
                 | apply allocs_ghost_free_drop_of
                 | apply allocs_ghost_free_set;
                   [| cbn; first [ reflexivity | eauto using alloc_of_ptr_ghost_free ] ] ].

  (* Run a primitive: unfold it to constructor form and follow it, case by
     case.  A ghost check finds no ghost; a placement is not a ghost. *)
  Ltac safe_run :=
    repeat (cbn;
            lazymatch goal with
            | H : not_a_ghost (Ghost _) |- _ => exfalso; exact H
            (* a pure computation: by cases on its outcome, outermost first *)
            | |- safe _ _ (memS_bind (lift ?c) _) => destruct c eqn:?
            | |- safe _ _ (memS_bind (memS_bind (lift ?c) _) _) => destruct c eqn:?
            | |- safe _ _ (memS_bind (memS_bind (memS_bind (lift ?c) _) _) _) =>
                destruct c eqn:?
            | |- safe _ _ (lift ?c) => destruct c eqn:?
            | |- safe _ _ _ =>
                first [ safe_step
                      | rewrite is_ghost_false by gf_state
                      | break_match_goal ]
            end);
    try gf_state.

  Lemma gsafe_Not_ghost : forall p, gsafe (Not_ghost p).
  Proof. intros p σ GF. unfold Not_ghost, get_allocs. safe_run. Qed.

  Lemma gsafe_Read_byte : forall p, gsafe (Read_byte p).
  Proof.
    intros p σ GF.
    unfold Read_byte, read_byte_raw, access_ub, get_allocs. safe_run.
  Qed.

  Lemma gsafe_Write_byte : forall p b, gsafe (Write_byte p b).
  Proof.
    intros p b σ GF.
    unfold Write_byte, read_byte_raw, access_ub, get_allocs, set_byte_raw,
      get_mem, upd_mem, app_mem.
    safe_run.
  Qed.

  Lemma gsafe_Allocate_bytes_with_pr : forall bytes align pr,
      gsafe (Allocate_bytes_with_pr bytes align pr).
  Proof.
    intros bytes align pr σ GF.
    unfold Allocate_bytes_with_pr, get_frame_stack, add_block_to_stack, add_block,
      add_ptrs_to_frame, app_mem_stack, app_allocs, get_mem, upd_mem, app_mem,
      next_key, place.
    safe_run.
  Qed.

  Lemma gsafe_Malloc_bytes_with_pr : forall bytes align pr,
      gsafe (Malloc_bytes_with_pr bytes align pr).
  Proof.
    intros bytes align pr σ GF.
    unfold Malloc_bytes_with_pr, add_block_to_heap, add_block,
      add_ptrs_to_heap, app_mem_stack, app_allocs, get_mem, upd_mem, app_mem,
      place.
    safe_run.
  Qed.

  Lemma gsafe_Mempush : gsafe Mempush.
  Proof. intros σ GF. unfold Mempush, app_frame_stack. safe_run. Qed.

  Lemma gsafe_Mempop : gsafe Mempop.
  Proof.
    intros σ GF.
    unfold Mempop, get_frame, get_frame_stack, app_frame_stack_eob, get_framestack,
      upd_frame_stack, app_frame_stack, get_mem, app_allocs, app_mem.
    safe_run.
  Qed.

  Lemma gsafe_Free : forall p, gsafe (Free p).
  Proof.
    intros p σ GF.
    unfold Free, get_heap, get_mem, app_allocs, app_mem, upd_heap, app_heap.
    safe_run.
  Qed.

  Lemma gsafe_Object_bounds : forall p, gsafe (Object_bounds p).
  Proof. intros p σ GF. unfold Object_bounds, get_allocs. safe_run. Qed.

  Lemma gsafe_Seal_object : forall p, gsafe (Seal_object p).
  Proof.
    intros p σ GF. unfold Seal_object, get_allocs, app_allocs. safe_run.
  Qed.

  Lemma gsafe_Set_lifetime : forall alive p, gsafe (Set_lifetime alive p).
  Proof.
    intros alive p σ GF. unfold Set_lifetime, get_allocs, app_allocs, app_mem. safe_run.
  Qed.

  (** ** The operations built on the primitives *)

  Lemma gsafe_fresh_prov : gsafe (fresh_prov tt).
  Proof. intros σ GF. unfold fresh_prov, Mfresh_prov. safe_run. Qed.

  (* Compositional steps: a bind, a pure computation, a loop, a case
     analysis, down to the primitives. *)
  Ltac gsafe_go :=
    repeat first
      [ apply gsafe_ret | apply gsafe_lift | apply gsafe_mub | apply gsafe_merr
      | apply gsafe_moom
      | apply gsafe_Read_byte | apply gsafe_Write_byte
      | apply gsafe_Allocate_bytes_with_pr | apply gsafe_Malloc_bytes_with_pr
      | apply gsafe_Mempush | apply gsafe_Mempop | apply gsafe_Free
      | apply gsafe_Object_bounds | apply gsafe_Seal_object | apply gsafe_Set_lifetime
      | apply gsafe_Not_ghost | apply gsafe_fresh_prov
      | apply gsafe_map_monad_acc; intros ?
      | apply gsafe_map_monad; intros ?
      | apply gsafe_loop_monad; intros ?
      | apply gsafe_bind; [| intros ?]
      | apply gsafe_fmap
      | progress cbn zeta
      | break_match_goal ].

  Lemma gsafe_read_bytes : forall p size, gsafe (read_bytes p size).
  Proof. intros. unfold read_bytes. gsafe_go. Qed.

  Lemma gsafe_read_dvalue : forall dt p, gsafe (read_dvalue dt p).
  Proof. intros. unfold read_dvalue. gsafe_go; try apply gsafe_read_bytes. Qed.

  Lemma gsafe_write_bytes : forall p bytes, gsafe (write_bytes p bytes).
  Proof. intros. unfold write_bytes. gsafe_go. Qed.

  Lemma gsafe_write_dvalue : forall p dt v, gsafe (write_dvalue p dt v).
  Proof. intros. unfold write_dvalue. gsafe_go; try apply gsafe_write_bytes. Qed.

  Lemma gsafe_allocate_dtyp : forall dt n align, gsafe (allocate_dtyp dt n align).
  Proof. intros. unfold allocate_dtyp, allocate_bytes. gsafe_go. Qed.

  Lemma gsafe_malloc_bytes : forall bytes align, gsafe (malloc_bytes bytes align).
  Proof. intros. unfold malloc_bytes. gsafe_go. Qed.

  Lemma gsafe_convert_impure_base : forall conv t_from dv t_to,
      gsafe (convert_impure_base conv t_from dv t_to).
  Proof.
    intros. unfold convert_impure_base, assert_inttoptr_types_ok, ghost_check. gsafe_go.
  Qed.

  Lemma gsafe_convert_impure : forall conv t_from dv t_to,
      gsafe (convert_impure conv t_from dv t_to).
  Proof.
    intros. unfold convert_impure. gsafe_go; try apply gsafe_convert_impure_base.
  Qed.

  Lemma gsafe_memcpy : forall src dst size vol, gsafe (memcpy src dst size vol).
  Proof.
    intros. unfold memcpy. gsafe_go;
      try first [apply gsafe_read_bytes | apply gsafe_write_bytes].
  Qed.

  Lemma gsafe_memmove : forall src dst size vol, gsafe (memmove src dst size vol).
  Proof.
    intros. unfold memmove. gsafe_go;
      try first [apply gsafe_read_bytes | apply gsafe_write_bytes].
  Qed.

  Lemma gsafe_memset : forall dst byte len vol, gsafe (memset dst byte len vol).
  Proof. intros. unfold memset. apply gsafe_write_bytes. Qed.

  Lemma gsafe_handle_memtransfer : forall overlap_ok args,
      gsafe (handle_memtransfer overlap_ok args).
  Proof.
    intros. unfold handle_memtransfer. gsafe_go;
      try first [apply gsafe_memcpy | apply gsafe_memmove].
  Qed.

  Lemma gsafe_handle_memset : forall args, gsafe (handle_memset args).
  Proof. intros. unfold handle_memset. gsafe_go; try apply gsafe_memset. Qed.

  Lemma gsafe_handle_malloc : forall args align, gsafe (handle_malloc args align).
  Proof. intros. unfold handle_malloc. gsafe_go; try apply gsafe_malloc_bytes. Qed.

  Lemma gsafe_handle_free : forall args, gsafe (handle_free args).
  Proof. intros. unfold handle_free. gsafe_go. Qed.

  Lemma gsafe_handle_lifetime : forall alive args, gsafe (handle_lifetime alive args).
  Proof. intros. unfold handle_lifetime. gsafe_go. Qed.

  (** ** The handlers *)

  Theorem handle_memoryM_safe : forall T (e : MemoryE T), gsafe (handle_memoryM e).
  Proof.
    intros T e. destruct e; cbn [handle_memoryM]; gsafe_go;
      try first [ apply gsafe_allocate_dtyp | apply gsafe_read_dvalue
            | apply gsafe_write_dvalue | apply gsafe_convert_impure ].
  Qed.

  Theorem handle_intrinsicM_safe : forall T (e : IntrinsicE T), gsafe (handle_intrinsicM e).
  Proof.
    intros T e. destruct e; cbn [handle_intrinsicM]; gsafe_go;
      try first [ apply gsafe_handle_memtransfer | apply gsafe_handle_memset
            | apply gsafe_handle_malloc | apply gsafe_handle_free
            | apply gsafe_handle_lifetime ].
  Qed.

  (** ** Running with a scheduler

      [mem_run ss m σ]: the outcome of [m] from [σ] when its choices are
      answered by the scheduler [mem_answer ss].  The executable handler is
      this function (see [Theory/Refinement/MemoryExec.v]). *)

  Variant mem_out (X : Type) : Type :=
    | MO_ret (σ : state) (x : X)
    | MO_oom (s : string)
    | MO_ub (s : string)
    | MO_err (s : string)
    | MO_stuck.
  Arguments MO_ret {X}.
  Arguments MO_oom {X}.
  Arguments MO_ub {X}.
  Arguments MO_err {X}.
  Arguments MO_stuck {X}.

  Fixpoint mem_run (ss : stack_sched) {X} (m : memM X) (σ : state) : mem_out X :=
    match m with
    | Mret x => MO_ret σ x
    | Moom s => MO_oom s
    | Mub s => MO_ub s
    | Merr s => MO_err s
    | Mstuck => MO_stuck
    | Mget k => mem_run ss (k σ) σ
    | Mput σ' k => mem_run ss (k tt) σ'
    | Mchoose (Cnext_key size align) k =>
        let mem := σ.(state_memory_stack).(Memory_stack_memory) in
        mem_run ss (k (proj1_sig (mem_answer ss (NextKey mem size align)))) σ
    | Mchoose (Cplace pk size align) k =>
        let mem := σ.(state_memory_stack).(Memory_stack_memory) in
        mem_run ss (k (proj1_sig (mem_answer ss (Place pk mem size align)))) σ
    | Mchoose Cfresh_prov k =>
        let p := proj1_sig (mem_answer ss (FreshProv σ.(state_provenance))) in
        mem_run ss (k p) (with_provenance σ p)
    | Mchoose Cexposed_prov k => mem_run ss (k Datatypes.None) σ
    end.

  (* The settings that never answer a placement by a ghost: all but
     [SS_ghost] and [SS_heap_ghost]. *)
  Definition no_ghost_sched (ss : stack_sched) : Prop :=
    ss <> SS_ghost /\ ss <> SS_heap_ghost.

  Lemma mem_answer_not_a_ghost : forall ss pk m size align,
      no_ghost_sched ss ->
      not_a_ghost (proj1_sig (mem_answer ss (Place pk m size align))).
  Proof.
    intros ss pk m size align [NG NH]. cbn.
    destruct ss, pk; try congruence; cbn;
      repeat destruct (addr_ok_check _); exact I.
  Qed.

  Definition out_ok {X} (Q : state -> X -> Prop) (o : mem_out X) : Prop :=
    match o with
    | MO_ret σ x => Q σ x
    | MO_stuck => False
    | _ => True
    end.

  Lemma safe_mem_run : forall ss {X} (m : memM X) Q σ,
      no_ghost_sched ss -> safe Q σ m -> out_ok Q (mem_run ss m σ).
  Proof.
    intros ss X m Q σ NG S. induction S; cbn; auto.
    apply H0. now apply mem_answer_not_a_ghost.
  Qed.

  (** Progress of the memory handlers: with a scheduler that makes no
      ghost (the executable semantics', or those that fail every stack
      or heap allocation), an event run from a state with no ghost is not stuck,
      and ends in a state with no ghost. *)
  Theorem mem_run_memory_progress : forall ss T (e : MemoryE T) σ,
      no_ghost_sched ss -> ghost_free σ ->
      out_ok (fun σ' _ => ghost_free σ') (mem_run ss (handle_memoryM e) σ).
  Proof.
    intros. apply safe_mem_run; [assumption |]. now apply handle_memoryM_safe.
  Qed.

  Theorem mem_run_intrinsic_progress : forall ss T (e : IntrinsicE T) σ,
      no_ghost_sched ss -> ghost_free σ ->
      out_ok (fun σ' _ => ghost_free σ') (mem_run ss (handle_intrinsicM e) σ).
  Proof.
    intros. apply safe_mem_run; [assumption |]. now apply handle_intrinsicM_safe.
  Qed.

End MemoryProgress.

Arguments MO_ret {Pa X}.
Arguments MO_oom {Pa X}.
Arguments MO_ub {Pa X}.
Arguments MO_err {Pa X}.
Arguments MO_stuck {Pa X}.
