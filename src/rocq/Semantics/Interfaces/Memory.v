Require Import Morphisms.

From Vellvm Require Import
  Numeric
  Utils
  Syntax.

From ITree Require Import
  ITree
  Basics.Basics
  Events.Exception
  Eq.Eqit
  Events.StateFacts
  Events.State.

From Vellvm.Semantics Require Import
  EOU
  VellvmIntegers
  Params
  LLVMEvents
  Operations.

From ExtLib Require Import
  Structures.Functor.

From Stdlib Require Import
  ZArith
  Strings.String
  Relations
  RelationClasses
  Wellfounded.

Import Basics.Basics.Monads.
Import Monad.
Import EitherMonad.

From Stdlib Require Import FunctionalExtensionality.
Import Logic.

Open Scope Z.

(* Where a new stack or heap object is put.
   - [Placed z]: at address [z].
   - [NoPlace]: nowhere.  For a stack object the allocation fails and the
     program stops with an out-of-memory event; [malloc] returns null. *)
Variant placement : Set :=
| Placed (z : Z)
| NoPlace.

(* What is being placed.  The model's answers do not depend on it; a
   scheduler's may. *)
Variant place_kind : Set := PK_stack | PK_heap.

(* How a scheduler answers placements.  [SS_place]: at the bump allocator's
   address (the executable semantics).  The others are there to exercise
   the other branches of the model in tests: every stack allocation
   failing, every [malloc] returning null. *)
Variant stack_sched : Set :=
  SS_place | SS_fail | SS_heap_fail.

(* Memory choices.  These are demonic: the address of a new block, where
   an object is placed, a provenance not used so far. *)
Variant memC : Type :=
| Cnext_key (size:N) (align:N) : memC 
| Cplace (k:place_kind) (size:N) (align:N) : memC
| Cfresh_prov : memC 
.

Definition memCType {P:Type} : memC -> Type :=
  fun mc => 
  match mc with
  | Cnext_key size align => Z
  | Cplace k size align => placement
  | Cfresh_prov => P
  end.

(* Angelic choices: the provenance of the pointer that [inttoptr] makes,
   or none. *)
Variant memA : Type :=
| Aexposed_prov : memA
.

Definition memAType {P:Type} : memA -> Type :=
  fun ma =>
  match ma with
  | Aexposed_prov => option P
  end.

Inductive memS {S A P : Type} (X : Type) : Type :=
| Mret (x : X) : memS X
| Moom (s : string) : memS X
| Mub  (s : string) : memS X
| Merr (s : string) : memS X
| Mget (k : S -> memS X) : memS X
(* [k] is thunked ([unit -> memS X], not a bare [memS X]) so that
   [memS_bind]'s [Mput] arm can defer its recursive call inside a closure
   like every other constructor, instead of forcing it eagerly as a
   strict data-constructor argument — see [memS_bind] below. *)
| Mput (σ : S) (k : unit -> memS X) : memS X
| Mchoose (c:@memC) (k : (@memCType P c) -> memS X) : memS X
| Mangel (a:@memA) (k : (@memAType P a) -> memS X) : memS X
(* | Massert (c : S -> A -> P -> Prop) : memS unit ????? *) 
.

Arguments memS : clear implicits.
Arguments Moom {S A P} [X].
Arguments Mub  {S A P} [X].
Arguments Merr {S A P} [X].
Arguments Mget {S A P} [X].
Arguments Mput {S A P} [X].
Arguments Mchoose {S A P} [X].
Arguments Mangel {S A P} [X].

Definition Mnext_key {S A P} X (size:N) (align:N) (k : Z -> @memS S A P X) : @memS S A P X :=
  Mchoose (Cnext_key size align) k.

Definition Mfresh_prov {S A P} X (k : P -> @memS S A P X) : @memS S A P X :=
  Mchoose Cfresh_prov k.

Definition Mexposed_prov {S A P} X (k : (option P) -> @memS S A P X) : @memS S A P X :=
  Mangel Aexposed_prov k.

Arguments Mnext_key {S A P} [X].
Arguments Mfresh_prov {S A P} [X].
Arguments Mexposed_prov {S A P} [X].

Fixpoint memS_bind {S A P X Y} (c : memS S A P X) (k : X -> memS S A P Y) : memS S A P Y :=
  match c with
  | Mret x => k x
  | Moom s => Moom s
  | Mub s => Mub s
  | Merr s => Merr s
  | Mget g => Mget (fun σ => memS_bind (g σ) k)
  (* Closure-wrapped like every other case: constructing this [Mput]
     must not force [memS_bind (g tt) k] eagerly. A long chain of writes
     (e.g. [write_bytes] over a large buffer, bound via [loop_monad])
     otherwise cascades into one native stack frame per element — see
     perf/global-init.ll. *)
  | Mput σ g => Mput σ (fun _ => memS_bind (g tt) k)
  | Mchoose c g => Mchoose c (fun a => memS_bind (g a) k)
  | Mangel a g => Mangel a (fun x => memS_bind (g x) k)
  end.

#[global] Instance memS_mon {S A P} : Monad (memS S A P) :=
  {| ret _ x := Mret x ;
    bind _ _ c k := memS_bind c k |}.

(* Definition memS S A P := stateT S (memB S A P). *)
Definition lift {S A P} : EOU ~> memS S A P :=
  fun _ c => match c with
          | raise_ret x => ret x
          | raise_oom s   => Moom s
          | raise_ub s    => Mub  s
          | raise_error s => Merr s
          end.
Definition mub        {S A P X} s : memS S A P X := Mub s.
Definition merr       {S A P X} s : memS S A P X := Merr s.
Definition moom       {S A P X} s : memS S A P X := Moom s.
Definition put {S A P} (σ: S) : memS S A P unit := Mput σ (fun _ => ret tt).
Definition get {S A P}  : memS S A P S := Mget (fun σ => ret σ).
Definition next_key {S A P} size align : memS S A P Z := Mnext_key size align (fun a => ret a). 
Definition place {S A P} k size align : memS S A P placement :=
  Mchoose (Cplace k size align) (fun a => ret a).
Definition fresh_prov {S A P} : unit -> memS S A P P := fun _ => Mfresh_prov (fun p => ret p).
Definition exposed_prov {S A P} : unit -> memS S A P (option P) := fun _ => Mexposed_prov (fun p => ret p). 

(*** Internal state of memory *)
(* TODO: MemoryModelPrimitives feels fairly reasonable, but what is exposed
   in MemoryModelState feels quite random.
 *)
Class MemoryModelState {Pa : Params} :=
  {
    
    state        : Type;
    memory_stack : Type;
    (* Type for frames and frame stacks *)
    frame        : Type;
    framestack   : Type;
    (* Heaps *)
    heap         : Type;
    
    (* Accessors *)
    state_get_memory        : state -> memory_stack;
    state_get_provenance    : state -> provenance;
    memory_stack_framestack : memory_stack -> framestack;
    memory_stack_heap       : memory_stack -> heap;

    (* Update *)
    state_put_memory        : state -> memory_stack -> state;

    (* Initial state *)
    initial_state           : state;
    initial_frame           : frame;
    initial_heap            : heap;

  }.

Section MemM.
  Context {Pa : Params} {MMS : @MemoryModelState Pa}.

  Definition memM := memS state ptr provenance.

  (* Definition get_state  : memM state := fun s => ret (s,s). *)
  (* Definition get_memory : memM memory_stack := fun s => ret (s, state_get_memory s). *)

End MemM.

(*** Primitives on memory *)
Class MemoryModelPrimitives {Pa : Params} :=
  {
    mm_state :: @MemoryModelState Pa ;

    (** Reads *)
    read_byte : ptr -> memM memory_byte ;

    (** Writes *)
    write_byte : ptr -> memory_byte -> memM unit ;

    (** Allocation of an object of the given kind (stack, heap, global) *)
    (* TODO: The list of bytes get huge in practice when allocating big chunk of memory.
       For performance reasons, it might be better to take a different representation here
       ([Fin n -> memory_byte] for [n] the length of the list?)
     *)
    allocate_bytes_with_pr : alloc_kind -> list memory_byte -> N -> provenance -> memM ptr ;

    (* The free intrinsics is implementation specific to avoid exposing
       in the interface both the lookup from heap to blocs, and an iterator
       over them. TODO: rethink if we are happy with it.
     *)
    free : ptr -> memM unit ;
      
    (** Frame stacks *)
    mempush : memM unit ;
    mempop  : memM unit ;

    (** Allocation records *)
    (* The address range (base, size) of the object the pointer is based
       on, if the memory knows it. *)
    object_bounds : ptr -> memM (option (Z * N)) ;
    (* The object the pointer is based on becomes read-only. *)
    seal_object : ptr -> memM unit ;
    (* [llvm.lifetime.start] ([true]) and [llvm.lifetime.end] ([false]) *)
    set_lifetime : bool -> ptr -> memM unit ;
    (* The key of the function object the pointer may access; undefined
       behaviour if there is none. *)
    function_key : ptr -> memM Z ;

    (** Exposure *)
    (* [ptrtoint]: the object the pointer is based on becomes exposed. *)
    expose : ptr -> memM unit ;
    (* [inttoptr]: the provenance of the pointer it makes. *)
    inttoptr_prov : memM prov ;

  }.
