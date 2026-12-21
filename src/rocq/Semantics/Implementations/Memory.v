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

From Vellvm.Semantics Require Import
  EOU
  DynamicValues
  VellvmIntegers
  Params
  LLVMEvents
  Interfaces.Memory
  MemoryBytes
  Operations.Conversion
  Operations.Gep
  Operations.Freeze
  IntrinsicsDefinitions.
From Stdlib Require Import FunctionalExtensionality.
Import Logic.


Section MemoryModel.
  Context {Pa : Params} {MMP : @MemoryModelPrimitives Pa}.

  Definition ptr_byte_offset (a : ptr) (ix : iptr) : EOU ptr :=
    let ptr := ptr_to_int a in
    let prov := ptr_provenance a in
    let byte_size := alloc_size_dtyp (DTYPE_B 8) in
    let addr := (ptr + (Z.of_N (byte_size) * (to_Z ix)))%Z in
    int_to_ptr addr prov.

  (* We would like a better representation than a list *)
  (* [map_monad_acc] rather than [map_monad]: the list is as long as the
     access is wide, and the collecting [map_monad] recurses that deep. *)
  Definition get_consecutive_ptrs (p : ptr) (size : N) : EOU (list ptr) :=
    ixs <- intptr_seq 0 size;;
    map_monad_acc
      (ptr_byte_offset p)
      ixs.

  (** Reading dvalues *)
  (* [map_monad_acc] rather than [map_monad]: under the free-monad
     interpretation the collecting [map_monad] makes a bulk read quadratic
     in its size (see perf/memcpy-chunk.ll). *)
  Definition read_bytes (p : ptr) (size : N) : memM (list memory_byte) :=
    ptrs <- lift (get_consecutive_ptrs p size);;
    (* Actually perform reads *)
    map_monad_acc read_byte ptrs.
  
  Definition read_dvalue (dt : dtyp) (p : ptr) : memM dvalue :=
    bytes <- read_bytes p (store_size_dtyp dt);;
    lift (read_memory_bytes bytes dt).

  (** Writing dvalues *)
  Definition write_bytes (p : ptr) (bytes : list memory_byte) : memM unit :=
    ptrs <- lift (get_consecutive_ptrs p (N.length bytes));;
    let ptr_bytes := zip_acc ptrs bytes in
    (* Actually perform writes *)
    loop_monad (fun '(ptr, byte) => write_byte ptr byte) ptr_bytes.

  (* TODO: not sure about sub-byte-sized values and bits / poison / padding *)
  Definition write_dvalue (p : ptr) (dt:dtyp) (v : dvalue) : memM unit :=
    bytes <- lift (dvalue_to_memory_bytes dt v None) ;;
    write_bytes p bytes.

  (* [seq_map_acc]/[N_to_nat_safe] rather than [N.recursion]: the latter's
     doubling composition is non-tail (same disease as [Pos.to_nat] — see
     perf/global-init.ll), so filling a large fresh allocation's poison
     bytes this way blew the native stack. *)
  Definition generate_num_poison_bytes_h
    (start_ix : N) (num : N) : list memory_byte :=
    seq_map_acc (fun _ => poison_memory_byte) start_ix (N_to_nat_safe num).

  Definition generate_num_poison_bytes (num : N) : list memory_byte :=
    generate_num_poison_bytes_h 0 num.

  Definition generate_poison_bytes (dt : dtyp) : list memory_byte :=
    generate_num_poison_bytes (store_size_dtyp dt).

  (** Allocating dtyps *)
  Definition allocate_bytes (kind : alloc_kind) (init_bytes : list memory_byte) (align : N) : memM ptr :=
    pr <- fresh_prov tt;;
    allocate_bytes_with_pr kind init_bytes align pr.

  (* [concat_acc] rather than [List.concat]: for a single (num_elements =
     1) large allocation this reduces to [poison_bytes ++ []] under the
     hood — [++]/[app] is non-tail, blowing the native stack (see
     perf/global-init.ll). [concat_acc_eq] shows it is a faithful
     replacement.

     An allocation at [void] fails: the type decides it, so it is a
     failure, as for every instruction at a type it does not apply to, and
     not undefined behaviour. *)
  Definition allocate_dtyp (kind : alloc_kind) (dt : dtyp) (num_elements : N) (align : N) : memM ptr :=
    if dtyp_eqb dt DTYPE_Void
    then merr "allocating void type"
    else let element_bytes := repeatN num_elements (generate_poison_bytes dt) in
         let bytes := concat_acc element_bytes in
         allocate_bytes kind bytes align.


  Definition assert_inttoptr_types_ok (t_from : dtyp_base) (t_to : dtyp_base) : memM unit :=
    match t_from, t_to with
    | DTYPE_I _, DTYPE_Pointer => ret tt
    | DTYPE_Iptr, DTYPE_Pointer => ret tt
    | _, _ => merr "inttoptr: illegal type cast"
    end.
  
  (* As for [inttoptr]: the types are tested before the operand is looked
     at, so a conversion from a type that is not a pointer fails for a
     poison operand too.  Both tests fail, as every instruction at types
     it does not apply to does; they are not undefined behaviour. *)
  Definition assert_ptrtoint_types_ok (t_from : dtyp_base) (t_to : dtyp_base) : memM unit :=
    match t_from, t_to with
    | DTYPE_Pointer, (DTYPE_I _ | DTYPE_Iptr) => ret tt
    | _, _ => merr "ptrtoint: illegal type cast"
    end.

  (* [ptrtoint] exposes the object its argument is based on; [ptrtoaddr]
     gives the same integer and is pure. *)
  Definition expose_by (conv : impure_conversion) (p : ptr) : memM unit :=
    match conv with
    | Ptrtoint => expose p
    | _ => ret tt
    end.

  Definition convert_impure_base (conv : impure_conversion) (t_from : dtyp_base) (dv : dvalue_base) (t_to : dtyp_base) : memM dvalue_base :=
    match conv with
    | Inttoptr =>
        assert_inttoptr_types_ok t_from t_to ;;
        match dv with
        | DVALUE_Poison => lift (ret DVALUE_Poison)
        | _ =>
            (* the provenance is that of an exposed object, or none *)
            pr <- inttoptr_prov ;;
            lift (DVALUE_Pointer <$> (int_to_ptr (dvalue_base_int_unsigned dv) pr))
        end
                         
    | Ptrtoint | Ptrtoaddr =>
       (* the two differ in [expose_by] only *)
       assert_ptrtoint_types_ok t_from t_to ;;
       match dv, t_to with
        | DVALUE_Pointer ptr, DTYPE_I sz =>
            expose_by conv ptr ;;
            lift (coerce_integer_to_int (Some sz) (ptr_to_int ptr))
        | DVALUE_Pointer ptr, DTYPE_Iptr =>
            expose_by conv ptr ;;
            lift (coerce_integer_to_int None (ptr_to_int ptr))
        | DVALUE_Poison, (DTYPE_I _ | DTYPE_Iptr) => lift (ret DVALUE_Poison)
        | _, _ => merr "Invalid PTOI conversion"
       end

    | Addrspacecast => merr "convert_impure: addrspacecast unimplemented" 
    end.

  
  (* At a vector type [t_from], [vector_elts] expands the scalar
     [DVALUE_Poison] to all-poison lanes, and the result is built in
     canonical form at [t_to] (as in [convert_pure]). *)
  Definition convert_impure (conv : impure_conversion) (t_from : dtyp) (dv : dvalue) (t_to : dtyp) : memM dvalue :=
    match t_from with
    | DTYPE_Array true sz _ =>
        match get_vector_conversion_type t_from t_to, vector_elts sz dv with
        | Some (t_from', t_to'), Some elts1 =>
              elts1' <- lift (map_monad dvalue_to_dvalue_base elts1) ;;
              val <- map_monad (fun v => convert_impure_base conv t_from' v t_to') elts1' ;;
              ret (canonicalize_agg t_to (List.map DVALUE_Base val))
        | None, _ =>
            merr "convert_impure: type or vector size mismatch"
        | _, None => merr "convert_impure: invalid input dvalue"
        end
    | _ =>
        match dv with
        | (DVALUE_Base dv) =>
            match get_base_conversion_type t_from t_to with
            | Some (t_from', t_to') =>
                DVALUE_Base <$> (convert_impure_base conv t_from' dv t_to')
            | None =>
                merr "convert_impure: type mismatch"
            end
        | _ => merr "convert_impure: invalid input dvalue"
        end
    end.
  
  Definition handle_memoryM : MemoryE ~> memM :=
    fun T m =>
      match m with
      | MemPush => mempush
      | MemPop => mempop
      | Alloca k t n align =>
          (* LangRef (alloca): "If not specified, the target can choose to
             align the allocation on any convenient boundary compatible with
             the type."  Like LLVM (which uses the preferred type alignment),
             default to the type's preferred alignment.  An explicit alignment
             is a minimum ("at least that boundary") and is used as given.
             A larger alignment would also be allowed, but it would hide
             overestimated-alignment UB in later accesses. *)
          let align :=
            match align with
            | None => preferred_alignment (dtyp_alignment t)
            | Some align => align
            end in
          ptr <- allocate_dtyp k t n align;;
          ret (DVALUE_Base (DVALUE_Pointer ptr))
      | Load t a =>
          match a with
          | DVALUE_Base (DVALUE_Pointer a) =>
              read_dvalue t a
          | _ => mub "Loading from something that isn't an address."
          end
      | Store t a v =>
          match a with
          | DVALUE_Base (DVALUE_Pointer a) =>
              write_dvalue a t v
          | _ => mub "Writing something to somewhere that isn't an address."
          end
      | Conv ct t_from v t_to =>
          convert_impure ct t_from v t_to
      | InBounds t a vs r =>
          match a with
          | DVALUE_Base (DVALUE_Pointer p) =>
              ob <- object_bounds p ;;
              match ob with
              | Some (base, size) =>
                  if gep_in_bounds t p vs base size
                  then ret r
                  else ret (DVALUE_Base DVALUE_Poison)
              (* A pointer without provenance is based on no object, so
                 it is in bounds of none: poison, unless no step moves it.
                 For the other pointers with no single object on record
                 (wildcard provenance, parts of several objects, an object
                 whose record is gone) there is nothing to check against. *)
              | None =>
                  if ptr_no_provenance p && negb (gep_stays t vs)
                  then ret (DVALUE_Base DVALUE_Poison)
                  else ret r
              end
          | _ => ret r
          end
      | Seal a =>
          match a with
          | DVALUE_Base (DVALUE_Pointer a) => seal_object a
          | _ => merr "Sealing something that isn't an address."
          end
      | Callee a =>
          match a with
          | DVALUE_Base (DVALUE_Pointer a) => function_key a
          | _ => mub "Call through something that isn't an address."
          end
      end.

  (** ** Memory-sensitive intrinsics *)
  
  (** Malloc *)
  (** Handle memcpy *)
  Definition memcpy (src dst : ptr) (size : N) (volatile : bool) : memM unit :=
    (* From LangRef: The ‘llvm.memcpy.*’ intrinsics copy a block of
           memory from the source location to the destination location, which
           must either be equal or non-overlapping. *)
    
    if orb (no_overlap dst size src size)
         (Z.eqb (ptr_to_int src) (ptr_to_int dst))
    then 
      src_bytes <- read_bytes src size;;
      (* TODO: Double check that this is correct... Should we check if all writes are allowed first? *)
      write_bytes dst src_bytes
    else
      mub "memcpy with overlapping or non-equal src and dst memory locations.".

  Definition memmove (src dst : ptr) (size : N) (volatile : bool) : memM unit :=
    (* LangRef: "The 'llvm.memmove.*' intrinsics copy a block of memory from
       the source location to the destination location, which may overlap."
       All the source bytes are read before any is written, so overlapping
       ranges are copied correctly. *)
    src_bytes <- read_bytes src size;;
    write_bytes dst src_bytes.

  (** memset spec *)
  Definition memset
    (dst : ptr) (byte : memory_byte) (len : N) (volatile : bool) : memM unit :=
    write_bytes dst (repeatN len byte).
  
  (** The shared argument handling of memcpy and memmove: [overlap_ok] is
      true for memmove (overlapping ranges allowed) and false for memcpy. *)
  Definition handle_memtransfer (overlap_ok : bool) (args : list dvalue_base) : memM unit :=
    let name := if overlap_ok then "memmove" else "memcpy" in
    match args with
    | dst :: src :: len :: DVALUE_I _ volatile :: [] (* volatile ignored *) =>
        size <- match len with
               | DVALUE_I _ size => ret (Z.to_N (unsigned size))
               | DVALUE_Iptr size => ret (Z.to_N (to_Z size))
               (* LangRef: "If <len> is not a well-defined value, the
                  behavior is undefined." *)
               | DVALUE_Poison => mub (name ++ " with poison length.")
               | _ => merr ("Unsupported arguments to " ++ name ++ ".")
               end;;
        match dst, src with
        | DVALUE_Pointer dst, DVALUE_Pointer src =>
            (if overlap_ok then memmove else memcpy)
              src dst size (equ volatile VellvmIntegers.one)
        | DVALUE_Poison, (DVALUE_Pointer _ | DVALUE_Poison)
        | DVALUE_Pointer _, DVALUE_Poison =>
            (* LangRef: "If <len> is 0, it is no-op ...  If <len> is not
               zero, both <dest> and <src> should be well-defined, otherwise
               the behavior is undefined." *)
            if (size =? 0)%N then ret tt
            else mub (name ++ " with a poison source or destination and nonzero length.")
        | _, _ => merr ("Unsupported arguments to " ++ name ++ ".")
        end
    | _ => merr ("Unsupported arguments to " ++ name ++ ".")
    end.

  Definition handle_memcpy (args : list dvalue_base) : memM unit :=
    handle_memtransfer false args.

  Definition handle_memmove (args : list dvalue_base) : memM unit :=
    handle_memtransfer true args.

  Definition handle_memset (args : list dvalue_base) : memM unit :=
    match args with
    | dst :: val :: len :: DVALUE_I _ volatile :: [] (* volatile ignored *) =>
        (* The fill byte: an i8 value, or poison bytes for a poison value
           (which is not UB: it just stores poison). *)
        byte <- match val with
               | DVALUE_I sz v =>
                   if Pos.eqb sz 8 then ret (BYTE_I (repr (unsigned v) : int8))
                   else merr "Unsupported arguments to memset."
               | DVALUE_Poison => ret poison_memory_byte
               | _ => merr "Unsupported arguments to memset."
               end;;
        size <- match len with
               | DVALUE_I _ len => ret (Z.to_N (unsigned len))
               (* LangRef: "If <len> is not a well-defined value, the
                  behavior is undefined." *)
               | DVALUE_Poison => mub "memset with poison length."
               | _ => merr "Unsupported arguments to memset."
               end;;
        match dst with
        | DVALUE_Pointer dst => memset dst byte size (equ volatile VellvmIntegers.one)
        (* LangRef: "If <len> is 0, it is no-op ...  If <len> is not zero,
           <dest> should be well-defined, otherwise the behavior is
           undefined." *)
        | DVALUE_Poison =>
            if (size =? 0)%N then ret tt
            else mub "memset with a poison destination and nonzero length."
        | _ => merr "Unsupported arguments to memset."
        end
    | _ => merr "Unsupported arguments to memset."
    end.

  Definition handle_malloc (args : list dvalue_base) (align : N) : memM ptr :=
    match args with
    | [DVALUE_I bitwidth sz] =>
        allocate_bytes AK_Heap (generate_num_poison_bytes (Z.to_N (unsigned sz))) align
    | [DVALUE_Iptr sz] =>
        allocate_bytes AK_Heap (generate_num_poison_bytes (Z.to_N (to_unsigned sz))) align
    | _ => merr "Malloc: invalid arguments."
    end.

  Definition handle_free (args : list dvalue_base) : memM unit :=
    match args with
    | [DVALUE_Pointer ptr] =>
        (* C11 7.22.3.3: "If ptr is a null pointer, no action occurs."
           Compare addresses only: provenance does not matter, so e.g.
           [inttoptr 0] (which has wildcard provenance) is also null. *)
        if (ptr_to_int ptr =? ptr_to_int null)%Z then ret tt
        else free ptr
    | [DVALUE_Poison] =>
        (* Poison could be any address, including one that is neither null
           nor the start of a live heap block. *)
        mub "Free of a poison pointer."
    | _ => merr "Free: invalid arguments."
    end.

  (* The older signature has a leading size argument.  A marker on the
     literal [poison], which the LangRef allows, does not reach the handler
     ([marker_of_poison]); a value that is poison here is not the result of
     an [alloca], and fails like any other. *)
  Definition handle_lifetime (alive : bool) (args : list dvalue_base) : memM unit :=
    match args with
    | [DVALUE_Pointer p] | [_; DVALUE_Pointer p] => set_lifetime alive p
    | _ => merr "lifetime marker: the argument is not the result of an alloca."
    end.

  (* A computation of the memory, at the types of its signature only. *)
  Definition mem_at_sig {X} (sg : intrinsic_sig) (t : dtyp) (tys : list dtyp) (m : memM X)
    : memM X :=
    if sg t tys then m else merr "an intrinsic at types it is not defined at".

  Definition NONE := DVALUE_Base DVALUE_None.
  
  Definition handle_intrinsicM : IntrinsicE ~> memM :=
    fun T e =>
      match e with
      | Intrinsic t name args _ =>
          let tys := List.map fst args in
          args' <- lift (map_monad dvalue_to_dvalue_base (List.map snd args)) ;;
          match lookup_intrinsic name with
          | Some Intr_memcpy =>
              mem_at_sig sig_memtransfer t tys (handle_memcpy args' ;; ret (inr NONE))
          | Some Intr_memmove =>
              mem_at_sig sig_memtransfer t tys (handle_memmove args' ;; ret (inr NONE))
          | Some Intr_memset =>
              mem_at_sig sig_memset t tys (handle_memset args' ;; ret (inr NONE))
          | Some Intr_malloc =>
              (* NOTE: We are defaulting to 64 for now,
                 it should be implemented as the best alignment
                 given the size.
               *)
              ptr <- handle_malloc args' 8%N;;
              ret (inr (DVALUE_Base (DVALUE_Pointer ptr)))
          | Some Intr_free => handle_free args' ;; ret (inr NONE)
          | Some Intr_lifetime_start =>
              mem_at_sig sig_lifetime t tys (handle_lifetime true args' ;; ret (inr NONE))
          | Some Intr_lifetime_end =>
              mem_at_sig sig_lifetime t tys (handle_lifetime false args' ;; ret (inr NONE))
          | _ => merr ("Unknown intrinsic: " ++ name)
          end
      end.

End MemoryModel.

Section Implementation.
  Context {Pa : Params}.
  
  Definition byte := (memory_byte * allocationId)%type.
  Definition memory := IntMap byte.
  (** ** Frame and Stack frames
      A frame contains the list of block ids that need to be freed when popped,
      i.e. when the function returns.
      A [frame_stack] is a list of such frames.
   *)
  Definition Frame := list ptr.
  Inductive Framestack : Type :=
  | Singleton (f : Frame)
  | Snoc (s : Framestack) (f : Frame).

  (** ** Heaps *)
  Definition block := list ptr.
  Definition Heap := IntMap block.

  (** ** Memory stack
      The full notion of state manipulated by the monad is a pair of a [memory] and a [mem_stack].
   *)
  Record Memory_stack : Type :=
    mkMemoryStack
      { Memory_stack_memory : memory;
        Memory_stack_frame_stack : Framestack;
        Memory_stack_heap : Heap;
      }.

  Definition memory_empty : memory := IntMaps.empty.
  Definition frame_empty : Framestack := Singleton [].
  Definition heap_empty : Heap := IntMaps.empty.
  Definition empty_memory_stack : Memory_stack :=
    mkMemoryStack memory_empty frame_empty heap_empty.

  (** ** Allocation records
      What the memory knows about an allocated object as a whole, as opposed
      to its bytes: where it is, where it was allocated, whether it may be
      written and whether it is alive.  A record is kept under the
      allocation id of the object ([allocation_id_key]), which its bytes
      and the pointers based on it carry, and is dropped with the object:
      an id with no record is that of an object that no longer exists. *)

  Record AllocRecord : Set :=
    mkAllocRecord
      { ar_base : Z;            (* address of the first byte *)
        ar_size : N;            (* in bytes *)
        ar_kind : alloc_kind;
        (* [false] for a [constant] global once it is initialized *)
        ar_writable : bool;
        (* [false] for a stack object outside its lifetime
           ([llvm.lifetime.start] / [llvm.lifetime.end]) *)
        ar_alive : bool;
        (* [true] once a [ptrtoint] has been applied to a pointer based on
           the object *)
        ar_exposed : bool;
      }.

  Definition Allocs := IntMap AllocRecord.

  (** The provenance of a pointer made by [inttoptr] is a variable: it is
      the provenance of no object, and stands for one of the objects that
      were exposed when the pointer was made, or for none.
      [ExposedCandidates] gives each variable its candidates, the objects
      it can still stand for.  Variables and objects are named by the keys
      of their provenances ([allocation_id_key]). *)
  Definition ExposedCandidates := IntMap (list Z).

  (** ** MemState
      A memory stack enriched with a provenance, the allocation records
      and the candidates of the provenance variables
   *)
  Record State :=
    mkState
      { state_memory_stack : Memory_stack;
        (* Used to keep track of allocation ids in use *)
        state_provenance : provenance;
        state_allocs : Allocs;
        state_exposed_candidates : ExposedCandidates;
      }.

  Instance MemoryModelStateV : @MemoryModelState Pa :=
    {|
      state := State ;
      memory_stack := Memory_stack ;
      frame := Frame ;
      framestack := Framestack ;
      heap := Heap ;
      state_get_memory := state_memory_stack ;
      state_get_provenance := state_provenance ;
      memory_stack_framestack := Memory_stack_frame_stack ;
      memory_stack_heap  := Memory_stack_heap ;
      state_put_memory s m := let '(mkState m' p a b) := s in mkState m p a b ;
      initial_state := mkState empty_memory_stack initial_provenance IntMaps.empty IntMaps.empty ;
      initial_frame := [] ;
      initial_heap := heap_empty ;
    |}.

  (** Operations on memory *)
  Definition read_byte_raw_mem (mem : memory) (phys_ptr : Z) : option byte :=
    IM.find phys_ptr mem.
  Definition set_byte_raw_mem  (mem : memory) (phys_ptr : Z) (byte : byte) : memory :=
    IM.add phys_ptr byte mem.
  
 (** Add block to memory with a given allocation id *)
  (* [map_acc] rather than [map]: the latter's [f a :: map f t] is
     non-tail, recursing as deep as [bytes] — a problem for large
     allocations (see perf/global-init.ll). *)
  Definition memory_bytes_to_bytes
    (aid : allocationId) (bytes : list memory_byte) : list byte :=
    map_acc (fun b => (b, aid)) bytes.

  (* Register a concrete address in a frame *)
  Definition add_to_frame (m : memory_stack) (k : ptr) : memory_stack :=
    let '(mkMemoryStack m s h) := m in
    match s with
    | Singleton f => mkMemoryStack m (Singleton (k :: f)) h
    | Snoc s f => mkMemoryStack m (Snoc s (k :: f)) h
    end.

  (* Register a list of concrete addresses in a frame *)
  Definition add_all_to_frame (ks : list ptr) (m : memory_stack) : memory_stack
    := fold_left (fun ms k => add_to_frame ms k) ks m.

  (* Register a ptr with the heap *)
  Definition add_to_heap (m : memory_stack) (root : ptr) (p : ptr) : memory_stack :=
    let '(mkMemoryStack m s h) := m in
    let h' := add_with (ptr_to_int root) p ret cons h in
    mkMemoryStack m s h'.

  (* Register a list of concrete addresses in the heap *)
  Definition add_all_to_heap' (m : memory_stack) (root : ptr) (ks : list ptr) : memory_stack
    := fold_left (fun ms k => add_to_heap ms root k) ks m.

  Definition add_all_to_heap (ks : list ptr) (m : memory_stack) : memory_stack
    := match ks with
       | [] => m
       | (root :: _) =>
           add_all_to_heap' m root ks
       end.

  Definition get_frame_stack : memM Framestack :=
    s <- get ;;
    ret (Memory_stack_frame_stack (state_get_memory s)).
  Definition get_frame : memM Frame :=
    fs <- get_frame_stack ;;
    match fs with
    | Singleton f | Snoc _ f => ret f
    end. 
  Definition get_mem : memM memory :=
    s <- get ;;
    ret (Memory_stack_memory (state_get_memory s)).
  Definition get_framestack : memM Framestack :=
    s <- get ;;
    ret (Memory_stack_frame_stack (state_get_memory s)).
  Definition get_provenance : memM provenance :=
    s <- get ;;
    ret (state_get_provenance s).
  Definition get_heap : memM heap :=
    s <- get ;;
    ret (Memory_stack_heap (state_get_memory s)).
  Definition app_provenance (f : provenance -> provenance) : memM unit :=
    s <- get ;;
    put {| state_memory_stack := s.(state_memory_stack) ;
          state_provenance := f s.(state_provenance) ;
          state_allocs := state_allocs s ;
          state_exposed_candidates := state_exposed_candidates s |}.
   Definition app_state (f : state -> state) : memM unit :=
    s <- get ;;
    put (f s). 
  Definition app_mem_stack (f : Memory_stack -> Memory_stack) : memM unit :=
    s <- get ;;
    put {| state_memory_stack := f s.(state_memory_stack) ;
          state_provenance := state_provenance s ;
             state_allocs := state_allocs s ;
             state_exposed_candidates := state_exposed_candidates s |}.
  Definition get_allocs : memM Allocs :=
    s <- get ;;
    ret (state_allocs s).
  Definition app_allocs (f : Allocs -> Allocs) : memM unit :=
    s <- get ;;
    put {| state_memory_stack := s.(state_memory_stack) ;
          state_provenance := state_provenance s ;
          state_allocs := f s.(state_allocs) ;
          state_exposed_candidates := state_exposed_candidates s |}.

  Definition get_exposed_candidates : memM ExposedCandidates :=
    s <- get ;;
    ret (state_exposed_candidates s).
  Definition app_exposed_candidates (f : ExposedCandidates -> ExposedCandidates) : memM unit :=
    s <- get ;;
    put {| state_memory_stack := s.(state_memory_stack) ;
          state_provenance := state_provenance s ;
          state_allocs := state_allocs s ;
          state_exposed_candidates := f s.(state_exposed_candidates) |}.

  Definition lookup_alloc (aid : allocationId) (al : Allocs) : option AllocRecord :=
    match allocation_id_key aid with
    | Some k => IM.find k al
    | None => None
    end.
  Definition set_alloc (aid : allocationId) (r : AllocRecord) (al : Allocs) : Allocs :=
    match allocation_id_key aid with
    | Some k => IM.add k r al
    | None => al
    end.
  Definition drop_alloc (aid : allocationId) (al : Allocs) : Allocs :=
    match allocation_id_key aid with
    | Some k => IM.remove k al
    | None => al
    end.
  (* The record of the object a pointer is based on, with its id *)
  Definition alloc_of_ptr (p : ptr) (al : Allocs) : option (allocationId * AllocRecord) :=
    match prov_allocation_id (ptr_provenance p) with
    | Some aid => option_map (fun r => (aid, r)) (lookup_alloc aid al)
    | None => None
    end.

  Definition upd_provenance (p : provenance) : memM unit := app_provenance (fun _ => p).
  Definition upd_mem_stack (m : Memory_stack) : memM unit := app_mem_stack (fun _ => m).
  Definition app_mem (f : memory -> memory) : memM unit :=
    s <- get ;;
    put {| state_memory_stack :=
             {| Memory_stack_memory     := f s.(state_memory_stack).(Memory_stack_memory) ;
               Memory_stack_frame_stack := s.(state_memory_stack).(Memory_stack_frame_stack);
               Memory_stack_heap        := s.(state_memory_stack).(Memory_stack_heap)
             |};
           state_provenance := state_provenance s ;
             state_allocs := state_allocs s ;
             state_exposed_candidates := state_exposed_candidates s |}.
  Definition upd_mem (m : memory) : memM unit := app_mem (fun _ => m).
  Definition app_heap (f : heap -> heap) : memM unit :=
    s <- get ;;
    put {| state_memory_stack :=
             {| Memory_stack_memory     := s.(state_memory_stack).(Memory_stack_memory) ;
               Memory_stack_frame_stack := s.(state_memory_stack).(Memory_stack_frame_stack);
               Memory_stack_heap        := f s.(state_memory_stack).(Memory_stack_heap)
             |};
           state_provenance := state_provenance s ;
             state_allocs := state_allocs s ;
             state_exposed_candidates := state_exposed_candidates s |}.
  Definition upd_heap (h : heap) : memM unit := app_heap (fun _ => h).
  Definition app_frame_stack (f : Framestack -> Framestack) : memM unit :=
    s <- get ;;
    put {| state_memory_stack :=
               {| Memory_stack_memory     := s.(state_memory_stack).(Memory_stack_memory) ;
                 Memory_stack_frame_stack := f s.(state_memory_stack).(Memory_stack_frame_stack);
                 Memory_stack_heap        := s.(state_memory_stack).(Memory_stack_heap)
               |};
             state_provenance := state_provenance s ;
             state_allocs := state_allocs s ;
             state_exposed_candidates := state_exposed_candidates s |}.
  Definition upd_frame_stack (fs : Framestack) : memM unit := app_frame_stack (fun _ => fs).
  Definition app_frame_stack_eob : (Framestack -> EOU Framestack) -> memM unit :=
    fun f =>
      fs <- get_framestack ;;
      f' <- lift (f fs) ;;
      upd_frame_stack f'.
  
  Definition push_frame_stack (f : Frame) (fs : Framestack) : Framestack :=
    Snoc fs f.
  Definition pop_frame_stack (fs : Framestack) : EOU Framestack :=
    match fs with
    | Singleton f => raise_error "Last frame, cannot pop."%string
    | Snoc s f => ret s
    end.

  Definition read_byte_raw (p : ptr) (msg : string) : memM byte :=
    s <- get ;;
    match read_byte_raw_mem (Memory_stack_memory (state_get_memory s)) (ptr_to_int p) with
    | Some b => ret b
    | None => mub msg
    end.
  
  Definition set_byte_raw (phys_addr : Z) (byte : byte) : memM unit :=
    m <- get_mem ;;
    upd_mem (set_byte_raw_mem m phys_addr byte).

  (** Add block to memory with a given allocation id *)
  (* [add_all_index_acc] rather than [add_all_index]: the latter's
     recursive call is not in tail position, so bulk-inserting a large
     allocation's bytes blew the native stack (see perf/global-init.ll).
     [IntMaps.add_all_index_acc_eq] shows it is a faithful replacement. *)
  Definition add_block (aid : allocationId) (p : ptr)
    (ptrs : list ptr) (init_bytes : list memory_byte) : memM unit :=
    let mem_bytes := memory_bytes_to_bytes aid init_bytes in
    m <- get_mem;;
    upd_mem (add_all_index_acc mem_bytes (ptr_to_int p) m).

  (** Add pointers to the stack frame *)
  Definition add_ptrs_to_frame (ptrs : list ptr) : memM unit :=
    app_mem_stack (add_all_to_frame ptrs).
  
  Definition add_ptrs_to_heap (ptrs : list ptr) : memM unit :=
    app_mem_stack (add_all_to_heap ptrs).
 
  (** Add a block of bytes to memory, and register it in the current stack frame. *)
  Definition add_block_to_stack (aid : allocationId) (p : ptr)
    (ptrs : list ptr) (init_bytes : list memory_byte) : memM unit :=
    add_block aid p ptrs init_bytes;;
    add_ptrs_to_frame ptrs.

  (* Register a block with no bytes in the heap, at its address *)
  Definition add_empty_to_heap (root : ptr) (m : memory_stack) : memory_stack :=
    let '(mkMemoryStack m s h) := m in
    mkMemoryStack m s (IM.add (ptr_to_int root) [] h).

  (** Add a block of bytes to memory, and register it in the heap.  A
      block with no bytes is registered too: the heap says which
      addresses are the start of a block, and no other object is placed
      at the start of an empty one ([Handlers.Memory.choice_ok]). *)
  Definition add_block_to_heap (aid : allocationId) (p : ptr)
    (ptrs : list ptr) (init_bytes : list memory_byte) : memM unit :=
    add_block aid p ptrs init_bytes;;
    match ptrs with
    | [] => app_mem_stack (add_empty_to_heap p)
    | _ :: _ => add_ptrs_to_heap ptrs
    end.

  (** ** Provenance variables *)

  Definition candidates (v : Z) (ec : ExposedCandidates) : list Z :=
    match IM.find v ec with
    | Some l => l
    | None => []
    end.

  (* The objects that are exposed, by their keys *)
  Definition exposed_keys (al : Allocs) : list Z :=
    map fst (filter (fun '(_, r) => r.(ar_exposed)) (IM.elements al)).

  (* Can the provenance with key [v] stand for the object with key [o]?
     It can when it is the provenance of that object, or a provenance
     variable ([inttoptr]) with the object among its candidates.  The
     provenance of another object is a variable with no candidates. *)
  Definition can_stand_for (ec : ExposedCandidates) (o v : Z) : bool :=
    Z.eqb v o || existsb (Z.eqb o) (candidates v ec).

  (* From now on the provenance variable [v] stands for the object [o]
     only: its candidates are narrowed to [o].  The provenance of [o]
     itself is no variable and has no entry. *)
  Definition narrow_candidates (o v : Z) (ec : ExposedCandidates) : ExposedCandidates :=
    if Z.eqb v o then ec else IM.add v [o] ec.

  (* May the pointer [p] access a byte of the object [aid]?  It may when
     its provenance is that of the object.  Otherwise its provenance may
     hold provenance variables: the access is allowed if every member
     of it can stand for the object, and from then on each of the
     variables stands for that object only. *)
  Definition check_access (p : ptr) (aid : allocationId) (msg : string) : memM unit :=
    if access_allowed (ptr_provenance p) aid then ret tt
    else
      match prov_keys (ptr_provenance p), allocation_id_key aid with
      | (_ :: _) as vs, Some o =>
          ec <- get_exposed_candidates ;;
          if forallb (can_stand_for ec o) vs
          then app_exposed_candidates (fun ec => fold_right (narrow_candidates o) ec vs)
          else mub msg
      | _, _ => mub msg
      end.

  (* The key of the heap block with no bytes at the address [z], if there
     is one.  There is at most one: no two blocks of the heap start at
     the same address. *)
  Definition empty_heap_block_at (z : Z) (al : Allocs) : option Z :=
    option_map fst
      (find (fun '(_, r) =>
               match r.(ar_kind) with
               | AK_Heap => (r.(ar_size) =? 0)%N && (r.(ar_base) =? z)%Z
               | _ => false
               end)
         (IM.elements al)).

  (* [check_access], for an object that has no byte to carry its
     allocation id: the object is given by its key [o], and the
     provenance of [p] is known not to be that of the object. *)
  Definition check_access_key (p : ptr) (o : Z) (msg : string) : memM unit :=
    match prov_keys (ptr_provenance p) with
    | (_ :: _) as vs =>
        ec <- get_exposed_candidates ;;
        if forallb (can_stand_for ec o) vs
        then app_exposed_candidates (fun ec => fold_right (narrow_candidates o) ec vs)
        else mub msg
    | [] => mub msg
    end.

  Definition Read_byte (p : ptr) : memM memory_byte :=
    '(byte,aid) <- read_byte_raw p "Reading from unallocated memory.";;
    check_access p aid "Read from memory with invalid provenance" ;;
    al <- get_allocs ;;
    match lookup_alloc aid al with
    | Some r =>
        match r.(ar_kind) with
        | AK_Function => mub "Read from a function."
        | _ => ret byte
        end
    | None => ret byte
    end.

  (** Writes *)
  Definition Write_byte (p : ptr) (byte : memory_byte) : memM unit :=
    let addr := ptr_to_int p in
    '(_,aid) <- read_byte_raw p "Writing to unallocated memory" ;;
    check_access p aid "Trying to write to memory with invalid provenance" ;;
    al <- get_allocs ;;
    match lookup_alloc aid al with
    | Some r =>
        match r.(ar_kind) with
        | AK_Function => mub "Write to a function."
        | _ =>
        if negb r.(ar_writable) then mub "Write to a constant."
        else if negb r.(ar_alive)
             then mub "Write to a stack object outside its lifetime."
             else set_byte_raw addr (byte,aid)
        end
    | None => set_byte_raw addr (byte,aid)
    end.

  (** Allocation.  The kind of the object decides three things.

      Where it is put:
      - a heap object, and a stack object of positive size, where the model
        chooses ([place]), or nowhere;
      - a global, a function, and a stack object of size 0 (which needs no memory:
        every call allocates one, for its variadic arguments, see
        [push_call_frame]), are always placed, as by [next_key].

      What happens when it is put nowhere (nothing was done yet but taking
      a fresh provenance): [malloc] returns null and the program carries
      on; a stack allocation fails.

      Where it is registered: a heap object in the heap, the others in the
      current frame, which for a global or a function is the bottom one. *)
  Definition place_alloc (kind : alloc_kind) (size align : N) : memM placement :=
    match kind with
    | AK_Heap => place PK_heap size align
    | AK_Stack =>
        if (size =? 0)%N
        then addr <- next_key size align ;; ret (Placed addr)
        else place PK_stack size align
    | AK_Global | AK_Function => addr <- next_key size align ;; ret (Placed addr)
    end.

  Definition add_block_of_kind (kind : alloc_kind) (aid : allocationId) (p : ptr)
    (ptrs : list ptr) (init_bytes : list memory_byte) : memM unit :=
    match kind with
    | AK_Heap => add_block_to_heap aid p ptrs init_bytes
    | AK_Stack | AK_Global | AK_Function => add_block_to_stack aid p ptrs init_bytes
    end.

  Definition Allocate_bytes_with_pr (kind : alloc_kind) (init_bytes : list memory_byte) (align : N) (pr : provenance) : memM ptr :=
    let size := N.length init_bytes in
    let aid := provenance_to_allocation_id pr in
    pl <- place_alloc kind size align ;;
    match pl with
    | Placed addr =>
        ptr <- lift (int_to_ptr addr (allocation_id_to_prov aid)) ;;
        ptrs <- lift (get_consecutive_ptrs ptr size);;
        add_block_of_kind kind aid ptr ptrs init_bytes;;
        app_allocs (set_alloc aid (mkAllocRecord (ptr_to_int ptr) size kind true true false));;
        ret ptr
    | NoPlace =>
        match kind with
        | AK_Heap => ret null
        | AK_Stack | AK_Global | AK_Function => moom "Out of stack memory."
        end
    end.

  Definition Mempush : memM unit :=
    app_frame_stack (push_frame_stack initial_frame).

  Definition free_byte (b : Z) (m : memory) : memory :=
    delete b m.

  Definition free_frame_memory (f : Frame) (m : memory) : memory :=
    fold_left (fun m key => free_byte (ptr_to_int key) m) f m.

  (* Drop the records of the objects the bytes at [ptrs] belong to; to be
     done before the bytes themselves are freed.  An object with no byte
     keeps its record. *)
  Definition drop_allocs_of (ptrs : list ptr) (m : memory) (al : Allocs) : Allocs :=
    fold_left
      (fun al p =>
         match read_byte_raw_mem m (ptr_to_int p) with
         | Some (_, aid) => drop_alloc aid al
         | None => al
         end)
      ptrs al.

  (** Stack free *)
  Definition Mempop : memM unit :=
    f <- get_frame ;;
    app_frame_stack_eob pop_frame_stack;;
    m <- get_mem ;;
    app_allocs (drop_allocs_of f m);;
    app_mem (free_frame_memory f).

  Definition free_block_memory (b : block) (m : memory) : memory :=
    fold_left (fun m key => free_byte (ptr_to_int key) m) b m.

  Definition free_block (p : ptr) : memM unit :=
    let raw_addr := ptr_to_int p in
    h <- get_heap ;;
    match lookup raw_addr h with
    | None => mub "Attempt to free non-heap allocated address."
    | Some block =>
        let h' := delete raw_addr h in
        m <- get_mem ;;
        app_allocs (drop_allocs_of block m);;
        app_mem (free_block_memory block);;
        upd_heap h'
    end.

  (* [free p].  LangRef: [p] must be the pointer [malloc] returned, so it
     is the start of a heap block and has the provenance of that block.

     - The provenance of [p] is that of a known object: that is the object
       freed, so it must be a heap object and [p] its start.  A pointer of
       another object that has been moved to the start of a block does not
       free the block.
     - Otherwise the provenance is that of no object (a freed one, none),
       or a variable ([inttoptr]).  The block is the one at the address,
       and [p] must be allowed to access it ([check_access]): for a
       variable this makes it stand for the block, as an access does.

     A heap block of size 0 has no bytes, but it is in the heap map, so
     it is freed as any other.  Through an [inttoptr] pointer it is not
     found by a byte at the address but among the allocation records
     ([empty_heap_block_at]).

     The record of the block is dropped, so a later use or a second
     [free] is UB.  [free_block] drops the records of the block's bytes,
     which leaves that of a block with no bytes. *)
  Definition Free (p : ptr) : memM unit :=
    al <- get_allocs ;;
    match alloc_of_ptr p al with
    | Some (aid, r) =>
        match r.(ar_kind) with
        | AK_Heap =>
            if (ptr_to_int p =? r.(ar_base))%Z
            then free_block p ;; app_allocs (drop_alloc aid)
            else mub "Attempt to free a pointer that is not the start of a heap block."
        | _ => mub "Attempt to free non-heap allocated address."
        end
    | None =>
        m <- get_mem ;;
        match read_byte_raw_mem m (ptr_to_int p) with
        | Some (_, aid) =>
            check_access p aid "Attempt to free a block with invalid provenance." ;;
            free_block p
        | None =>
            match empty_heap_block_at (ptr_to_int p) al with
            | Some o =>
                check_access_key p o "Attempt to free a block with invalid provenance." ;;
                free_block p ;;
                app_allocs (IM.remove o)
            | None => mub "Attempt to free non-heap allocated address."
            end
        end
    end.

  Definition Object_bounds (p : ptr) : memM (option (Z * N)) :=
    al <- get_allocs ;;
    ret (option_map (fun '(_, r) => (r.(ar_base), r.(ar_size))) (alloc_of_ptr p al)).

  (* The object [p] is based on becomes read-only.  A pointer based on
     no object is a failure: only the initialization of a constant global
     seals, with the pointer its allocation gave. *)
  Definition Seal_object (p : ptr) : memM unit :=
    al <- get_allocs ;;
    match alloc_of_ptr p al with
    | Some (aid, r) =>
        app_allocs (set_alloc aid
                      (mkAllocRecord r.(ar_base) r.(ar_size) r.(ar_kind) false r.(ar_alive)
                         r.(ar_exposed)))
    | None => merr "Sealing a pointer that is based on no object."
    end.

  (* LangRef (Object Lifetime): after [llvm.lifetime.start] the object is
     alive and its contents are uninitialized; after [llvm.lifetime.end]
     it is dead.  A store to a dead object is UB ([Write_byte]); a load
     from one is poison, which is why the contents are reset to poison in
     both cases rather than checked at each read.

     LangRef: the argument of a marker is poison or a variable defined by
     an [alloca], and the program is ill-formed otherwise.  That is a
     property of the syntax, which is not checked here.  What is checked
     is what holds of every result of an [alloca]: the pointer has the
     provenance of a stack object and is at its start.  Anything else is a
     failure, not undefined behaviour: an ill-formed program has no
     meaning that an optimization may rely on.  Some ill-formed programs
     pass, such as one that moves a pointer away from the start and back
     (notes/vellvm-refinement.md, decision 34). *)
  Definition Set_lifetime (alive : bool) (p : ptr) : memM unit :=
    al <- get_allocs ;;
    match alloc_of_ptr p al with
    | Some (aid, r) =>
        match r.(ar_kind) with
        | AK_Stack =>
            if (ptr_to_int p =? r.(ar_base))%Z
            then
              app_allocs (set_alloc aid
                            (mkAllocRecord r.(ar_base) r.(ar_size) r.(ar_kind) r.(ar_writable) alive
                               r.(ar_exposed)));;
              let bytes := memory_bytes_to_bytes aid (generate_num_poison_bytes r.(ar_size)) in
              app_mem (add_all_index_acc bytes r.(ar_base))
            else merr "lifetime marker: the pointer is not the result of an alloca."
        | AK_Heap | AK_Global | AK_Function =>
            merr "lifetime marker: the pointer is not the result of an alloca."
        end
    | None => merr "lifetime marker: the pointer is not the result of an alloca."
    end.

  (* A call through [p]: the object at its address must be a function,
     and [p] must be allowed to access it ([check_access]), as for a load.
     So a pointer made by [inttoptr] may call a function that is exposed,
     and from then on stands for it.  A function object has one byte, so
     a pointer that finds it points to its start. *)
  Definition Function_key (p : ptr) : memM Z :=
    '(_, aid) <- read_byte_raw p "Call through a pointer to no object." ;;
    check_access p aid "Call through a pointer with invalid provenance." ;;
    al <- get_allocs ;;
    match lookup_alloc aid al, allocation_id_key aid with
    | Some r, Some k =>
        match r.(ar_kind) with
        | AK_Function => ret k
        | _ => mub "Call through a pointer to an object that is not a function."
        end
    | _, _ => mub "Call through a pointer to an object that is not a function."
    end.

  (** ** Exposure

      [ptrtoint] exposes the object its argument is based on.  A pointer
      with no provenance, or with that of an object that no longer
      exists, has nothing to expose; nor has a pointer made by [inttoptr],
      since what its provenance can stand for is exposed already. *)
  Definition Expose (p : ptr) : memM unit :=
    al <- get_allocs ;;
    match alloc_of_ptr p al with
    | Some (aid, r) =>
        app_allocs (set_alloc aid
                      (mkAllocRecord r.(ar_base) r.(ar_size) r.(ar_kind) r.(ar_writable)
                         r.(ar_alive) true))
    | None => ret tt
    end.

  (* The provenance of the pointer that [inttoptr] makes is an angelic
     choice ([Aexposed_prov]): a provenance, or none.  What the choice ranges
     over is for the handlers to say. *)
  Definition Inttoptr_prov : memM prov :=
    a <- exposed_prov tt ;;
    ret match a with
        | Some p => provenance_to_prov p
        | None => nil_prov
        end.

  (* Late binding, a way to answer that choice: with a new provenance
     variable [v], whose candidates are the objects exposed now.  Which of
     them it stands for is decided by the first access ([check_access]).
     This is the state once [v] is given. *)
  Definition with_prov_variable (σ : State) (v : provenance) : State :=
    {| state_memory_stack := σ.(state_memory_stack) ;
       state_provenance := v ;
       state_allocs := σ.(state_allocs) ;
       state_exposed_candidates :=
         match allocation_id_key (provenance_to_allocation_id v) with
         | Some kv => IM.add kv (exposed_keys σ.(state_allocs)) σ.(state_exposed_candidates)
         | None => σ.(state_exposed_candidates)
         end |}.

  Instance MemoryModelPrimitivesV : @MemoryModelPrimitives Pa :=
    {|
      mm_state := MemoryModelStateV ;
      read_byte := Read_byte ;
      write_byte := Write_byte ;
      allocate_bytes_with_pr := Allocate_bytes_with_pr ;
      mempush := Mempush ;
      mempop := Mempop ;
      free := Free ;
      object_bounds := Object_bounds ;
      seal_object := Seal_object ;
      set_lifetime := Set_lifetime ;
      function_key := Function_key ;
      expose := Expose ;
      inttoptr_prov := Inttoptr_prov
    |}.
  
End Implementation.


