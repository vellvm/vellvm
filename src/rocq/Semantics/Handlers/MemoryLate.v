(* begin hide *)
From Stdlib Require Import List String ZArith.
From ExtLib Require Import Structures.Maps.
From CTree Require Import CTree Interp.Fold.
From ITree Require Import Basics.Basics.
From Vellvm Require Import
  Utils Syntax Params EOU IntMaps
  Interfaces.Memory Implementations.Memory
  Semantics.DynamicValues Semantics.LLVMEvents Semantics.IntrinsicsDefinitions
  Semantics.Handlers.Memory.
Import ListNotations.
Import ITree.Basics.Basics.Monads.

(* end hide *)

(** * Late binding: an implementation of the angel of [inttoptr]

    In the model the pointer that [inttoptr] makes has the provenance of
    an exposed object, or none, and which is the choice of an angel
    ([Handlers.Memory.angel_reading]).  An implementation cannot know
    the angel's answer when the pointer is made.  The one here answers
    late: the pointer is given a provenance that is reserved for it, a
    _provenance variable_, with the objects exposed at that time as its
    candidates; the first access through the pointer decides which of
    them the variable stands for.

    None of this is in the model.  The model's memory and its operations
    are used as they are ([memM_tree], [handle_memory]); a provenance
    variable is to them the provenance of an object that was never
    allocated.  What is added is around them:

    - the table of candidates, which is this handler's own state
      ([Candidates]);
    - a reading of the angel's choice that reserves a provenance from
      the model's supply and tells the table ([late_reading],
      [Reserve]);
    - before an event that accesses memory through a pointer, the
      pointer is resolved ([resolve]): if the table lets every member
      of its provenance stand for the object at its address, the event
      goes to the model with the pointer re-labelled as that object's.

    Two things must hold of the resolution for the implementation to
    refine the model.  A pointer is re-labelled wherever the model may
    access through it: the model's own check fails on a variable.  And
    the table is narrowed only where the model is certain to check the
    access: a variable bound by an event that accesses nothing (a load
    of a type of size 0) would be refused objects that the angel could
    still answer.  Re-labelling without narrowing is harmless. *)

Section LateImpl.
  Context {Pa : Params}.
  Context {E B : Type -> Type} `{FailureE -< E} `{UBE -< E} `{OOME -< E} `{MemB -< B}.
  Existing Instance MemoryModelPrimitivesV.

  #[local] Abbreviation state := (@Interfaces.Memory.state Pa _).

  (** ** The table *)

  (** A provenance variable is the provenance of no object.  It stands
      for one of the objects that were exposed when its pointer was
      made, or for none.  The table gives each variable its candidates,
      the objects it can still stand for.  Variables and objects are
      named by the keys of their provenances ([allocation_id_key]). *)
  Definition Candidates := IntMap (list Z).
  Definition LateS := (state * Candidates)%type.

  Definition candidates (v : Z) (tb : Candidates) : list Z :=
    match IM.find v tb with
    | Some l => l
    | None => []
    end.

  (* Can the provenance with key [v] stand for the object with key [o]?
     It can when it is the provenance of that object, or a variable
     with the object among its candidates.  The provenance of another
     object is a variable with no candidates. *)
  Definition can_stand_for (tb : Candidates) (o v : Z) : bool :=
    Z.eqb v o || existsb (Z.eqb o) (candidates v tb).

  (* From now on the variable [v] stands for the object [o] only: its
     candidates are narrowed to [o].  The provenance of [o] itself is no
     variable and has no entry. *)
  Definition narrow_candidates (o v : Z) (tb : Candidates) : Candidates :=
    if Z.eqb v o then tb else IM.add v [o] tb.

  (** ** The angel's answer: a provenance reserved from the model's supply *)

  Variant LateE : Type -> Type :=
  | Reserve (v : provenance) (exposed : list Z) : LateE unit.

  Definition late_reading : @reading Pa (LateE +' E) B :=
    fun a =>
      match a with
      | Aexposed_prov =>
          fun X σ k =>
            v <- branch (Choice Cfresh_prov σ) ;;
            trigger (Reserve (proj1_sig v) (exposed_keys σ.(state_allocs))) ;;
            k (Datatypes.Some (proj1_sig v)) (with_provenance σ (proj1_sig v))
      end.

  Definition reserve (v : provenance) (ex : list Z) (tb : Candidates) : Candidates :=
    match allocation_id_key (provenance_to_allocation_id v) with
    | Some kv => IM.add kv ex tb
    | None => tb
    end.

  Definition late_h : (LateE +' E) ~> stateT Candidates (ctree E B) :=
    fun T e tb =>
      match e with
      | inl1 l =>
          match l in LateE T return ctree E B (Candidates * T) with
          | Reserve v ex => Ret (reserve v ex tb, tt)
          end
      | inr1 e => x <- trigger e ;; Ret (tb, x)
      end.

  (** ** Resolving a pointer *)

  (* the pointer with another provenance, at the same address *)
  Definition with_prov (p : ptr) (pr : prov) : ptr :=
    match int_to_ptr (ptr_to_int p) pr with
    | raise_ret q => q
    | _ => p
    end.

  (* The provenance and key of the object with a byte at the address. *)
  Definition object_at (σ : state) (z : Z) : option (prov * Z) :=
    match read_byte_raw_mem (state_mem σ) z with
    | Some (_, aid) =>
        option_map (fun o => (allocation_id_to_prov aid, o)) (allocation_id_key aid)
    | None => None
    end.

  (* For [free]: that, or the heap block with no bytes that starts
     there. *)
  Definition block_at (σ : state) (z : Z) : option (prov * Z) :=
    match object_at σ z with
    | Some x => Some x
    | None => option_map (fun o => (key_to_prov o, o))
                (empty_heap_block_at z σ.(state_allocs))
    end.

  (* [p] is to access the object [ob].  If the table lets every member
     of its provenance stand for [ob], the pointer is given the
     provenance of [ob].  (The provenance of [ob] itself stands for it
     and has no entry, so such a pointer is not changed; the
     provenance of another object stands for nothing.)  The table is
     narrowed only if [bind]: the caller says that the model is
     certain to check the access. *)
  Definition resolve_to (bind : bool) (tb : Candidates) (ob : option (prov * Z)) (p : ptr)
    : ptr * Candidates :=
    match prov_keys (ptr_provenance p), ob with
    | (_ :: _) as vs, Some (pr, o) =>
        if forallb (can_stand_for tb o) vs
        then (with_prov p pr,
              if bind then fold_right (narrow_candidates o) tb vs else tb)
        else (p, tb)
    | _, _ => (p, tb)
    end.

  Definition resolve (bind : bool) (tb : Candidates) (σ : state) (p : ptr) : ptr * Candidates :=
    resolve_to bind tb (object_at σ (ptr_to_int p)) p.

  Definition resolve_dv (bind : bool) (tb : Candidates) (σ : state) (a : dvalue)
    : dvalue * Candidates :=
    match a with
    | DVALUE_Base (DVALUE_Pointer p) =>
        let '(q, tb') := resolve bind tb σ p in (DVALUE_Base (DVALUE_Pointer q), tb')
    | _ => (a, tb)
    end.

  (** ** The events *)

  Definition resolve_memory (tb : Candidates) (σ : state) {T} (e : MemoryE T)
    : MemoryE T * Candidates :=
    match e in MemoryE T return MemoryE T * Candidates with
    | Load t a =>
        let '(a', tb') := resolve_dv (0 <? store_size_dtyp t)%N tb σ a in (Load t a', tb')
    | Store t a v =>
        let '(a', tb') := resolve_dv (0 <? store_size_dtyp t)%N tb σ a in (Store t a' v, tb')
    | Callee a =>
        let '(a', tb') := resolve_dv true tb σ a in (Callee a', tb')
    | e => (e, tb)
    end.

  (* a length that is certainly above zero *)
  Definition len_pos (len : dvalue) : bool :=
    match len with
    | DVALUE_Base (DVALUE_I _ n) => (0 <? VellvmIntegers.unsigned n)%Z
    | DVALUE_Base (DVALUE_Iptr n) => (0 <? to_Z n)%Z
    | _ => false
    end.

  Definition resolve_args (tb : Candidates) (σ : state) (name : string)
    (args : list (dtyp * dvalue)) : list (dtyp * dvalue) * Candidates :=
    match lookup_intrinsic name, args with
    | Some (Intr_memcpy | Intr_memmove), (td, dst) :: (ts, src) :: (tl, len) :: rest =>
        (* the source is read before the destination is written *)
        let '(src', tb1) := resolve_dv (len_pos len) tb σ src in
        let '(dst', tb2) := resolve_dv (len_pos len) tb1 σ dst in
        ((td, dst') :: (ts, src') :: (tl, len) :: rest, tb2)
    | Some Intr_memset, (td, dst) :: v :: (tl, len) :: rest =>
        let '(dst', tb1) := resolve_dv (len_pos len) tb σ dst in
        ((td, dst') :: v :: (tl, len) :: rest, tb1)
    | Some Intr_free, [(t, DVALUE_Base (DVALUE_Pointer p))] =>
        if (ptr_to_int p =? ptr_to_int null)%Z then (args, tb)
        else
          let '(q, tb1) := resolve_to true tb (block_at σ (ptr_to_int p)) p in
          ([(t, DVALUE_Base (DVALUE_Pointer q))], tb1)
    | _, _ => (args, tb)
    end.

  Definition resolve_intrinsic (tb : Candidates) (σ : state) {T} (e : IntrinsicE T)
    : IntrinsicE T * Candidates :=
    match e in IntrinsicE T return IntrinsicE T * Candidates with
    | Intrinsic t name args va =>
        let '(args', tb') := resolve_args tb σ name args in (Intrinsic t name args' va, tb')
    end.

  (** ** The handlers: resolve, run the model, tell the table *)

  Definition late_run {T} (m : stateT state (ctree (LateE +' E) B) T) (tb : Candidates)
    : stateT state (ctree E B) (Candidates * T) :=
    fun σ => '(tb', (σ', x)) <- interp_state late_h (m σ) tb ;; Ret (σ', (tb', x)).

  Definition late_memory : MemoryE ~> stateT LateS (ctree E B) :=
    fun T e '(σ, tb) =>
      let '(e', tb') := resolve_memory tb σ e in
      '(σ', (tb'', x)) <- late_run (handle_memory (memM_tree late_reading) e') tb' σ ;;
      Ret ((σ', tb''), x).

  Definition late_intrinsic : IntrinsicE ~> stateT LateS (ctree E B) :=
    fun T e '(σ, tb) =>
      let '(e', tb') := resolve_intrinsic tb σ e in
      '(σ', (tb'', x)) <- late_run (handle_intrinsic (memM_tree late_reading) e') tb' σ ;;
      Ret ((σ', tb''), x).

End LateImpl.
