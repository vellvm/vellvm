(* begin hide *)
From Stdlib Require Import
     Setoid
     Morphisms
     Classes.RelationClasses.

From ExtLib Require Import
     Core.RelDec
     Programming.Eqv
     Structures.Monads
     Data.Monads.EitherMonad
     Data.Monads.IdentityMonad.

From CTree Require Import
     CTree
     Interp.Fold
     Interp.StatefulRecursion.

From Vellvm Require Import
     Utils
     Syntax
     Params
     DynamicValues
     EOU
     VellvmIntegers.

(* end hide *)

(****************************** LLVM Events *******************************)
(**
   Vellvm's semantics relies on _Choice Trees_ ([ctree E B R]), a generic data-structure
   allowing to model effectful computations with internal non-determinism.
   This file defined the interface provided to the trees, that is the set of
   events [E] that a LLVM program can trigger and the set of choices [B] it can make.
   These events are then concretely interpreted as a succession of handler, as defined in the
   _Handlers_ folder.  The smart constructors below are polymorphic in both signatures,
   so that handlers can add events and choices of their own.
   The possible events are:
   * Function calls                                                          [CallE]
   * External function calls                                                 [ExternalCallE]
   * Calls to intrinsics whose implementation _do not_ depends on the memory [IntrinsicE]
   * Interactions with the global environment                                [GlobalE]
   * Interactions with the local environment                                 [LocalE]
   * Manipulation of the frame stack for local environments                  [StackE]
   * Interactions with the memory                                            [MemoryE]
   * Undefined behaviour                                                     [UBE]
   * Failure                                                                 [FailureE]
   and the possible choices are:
   * An arbitrary value of a given type, for [freeze]                        [DrawB]
*)

Section withParams.
  Context {Pa : Params}.

  (* Exceptions are carried around as [dvalue]s *)
  Definition exc := dvalue.
  
  (* Interactions with global variables for the LLVM IR *)
  (* Note: Globals are read-only, except for the initialization. We could want to reflect this in the events themselves. *)
  Variant GlobalE : Type -> Type :=
    | GlobalWrite (id: raw_id) (dv: dvalue) : GlobalE unit
    | GlobalRead  (id: raw_id)              : GlobalE dvalue.
  Definition gwrite {E B} `{GlobalE -< E} id dv : ctree E B _ := trigger (GlobalWrite id dv).
  Definition gread  {E B} `{GlobalE -< E} id    : ctree E B _ := trigger (GlobalRead id).
  
  (* Interactions with local variables for the LLVM IR.

     A [dvalue] does not determine its type (poison, empty aggregates), so
     a local is written with the type of its definition, and read with
     the type of the use when the use has one.  A use at a type other than
     that of the definition fails, whatever the value is: otherwise it
     would fail for a number and not for poison in its place.

     One definition has no type: the payload that a [landingpad] binds,
     which is opaque.  It can be used only where no type is asked, by
     [resume]. *)
  Variant LocalE : Type -> Type :=
    | LocalWrite (id: raw_id) (t : option dtyp) (dv: dvalue) : LocalE unit
    | LocalRead  (id: raw_id) (t : option dtyp)              : LocalE dvalue.
  Definition lwrite {E B} `{LocalE -< E} id t dv : ctree E B _ := trigger (LocalWrite id (Some t) dv).
  Definition lwrite_opaque {E B} `{LocalE -< E} id dv : ctree E B _ := trigger (LocalWrite id None dv).
  Definition lread  {E B} `{LocalE -< E} id t    : ctree E B _ := trigger (LocalRead id t).

  Variant StackE : Type -> Type :=
    | StackPush (args : list (raw_id * (dtyp * dvalue)))
                      : StackE unit                   (* Pushes a fresh environment during a call: each
                                                         parameter with the type it is passed at *)
    | StackPop        : StackE unit                   (* Pops it back during a ret *)
    | StackRaise      : exc -> StackE unit             (* Place exception onto the stack, does not pop *)
    | StackGetExc     : StackE (option exc).          (* Fetches and clears the currently raised exception if there is one *)
  Definition stack_push        {E B} `{StackE -< E} args : ctree E B _ := trigger (StackPush args).
  Definition stack_pop         {E B} `{StackE -< E}      : ctree E B _ := trigger StackPop.
  Definition stack_raise       {E B} `{StackE -< E} e    : ctree E B _ := trigger (StackRaise e).
  Definition stack_get_exc     {E B} `{StackE -< E}      : ctree E B _ := trigger StackGetExc.

  (* The kinds of object the memory holds.  The kind says where an object
     is put, what happens when there is no room for it, and what may be
     done to it: see [Allocate_bytes_with_pr] in the
     implementation.
     - [AK_Stack]: made by [alloca]; it dies with its frame.
     - [AK_Heap]: made by [malloc]; it may be freed.
     - [AK_Global]: static storage (globals, the arguments of [main]).
     - [AK_Function]: a function.  It has an address and no contents: it
       is not read, written or freed. *)
  Variant alloc_kind : Set := AK_Stack | AK_Heap | AK_Global | AK_Function.

  (* Interactions with the memory *)
  Variant MemoryE : Type -> Type :=
    | MemPush : MemoryE unit
    | MemPop  : MemoryE unit
    | Alloca  (k : alloc_kind) (t : dtyp) (num_elements : N) (align : option N) :  MemoryE dvalue
    | Load   (t : dtyp) (a : dvalue) : MemoryE dvalue
    | Store (t : dtyp) (a : dvalue) (v : dvalue) : MemoryE unit
    | Conv (cv : impure_conversion) (t_from : dtyp) (v : dvalue) (t_to : dtyp) : MemoryE dvalue
    (* The part of [getelementptr inbounds] that depends on the memory:
       [r] is the result of the [getelementptr] of type [t] from [a] with
       indices [vs], computed without the bounds of the object [a] is based
       on.  The answer is [r], or poison if a step leaves the object. *)
    | InBounds (t : dtyp) (a : dvalue) (vs : list dvalue) (r : dvalue) : MemoryE dvalue
    (* The object [a] points to becomes read-only.  Not an instruction: it
       ends the initialization of a [constant] global (see TopLevel.v). *)
    | Seal (a : dvalue) : MemoryE unit
    (* The function that the pointer [a] may call: the key of the
       allocation id of its object, under which the functions of the
       program are found (see [denote_mcfg]).  Undefined behaviour unless
       [a] may access a function object. *)
    | Callee (a : dvalue) : MemoryE Z
  .
  
  Definition mem_push {E B} `{MemoryE -< E}                      : ctree E B _ := trigger MemPush.
  Definition mem_pop  {E B} `{MemoryE -< E}                      : ctree E B _ := trigger MemPop.
  Definition alloca   {E B} `{MemoryE -< E} k t num_elements align : ctree E B _ := trigger (Alloca k t num_elements align).
  Definition load     {E B} `{MemoryE -< E} t a                  : ctree E B _ := trigger (Load t a).
  Definition store    {E B} `{MemoryE -< E} t a v                : ctree E B _ := trigger (Store t a v).
  Definition conv  {E B} `{MemoryE -< E} cv t_from v t_to     : ctree E B _ := trigger (Conv cv t_from v t_to).
  Definition in_bounds {E B} `{MemoryE -< E} t a vs r         : ctree E B _ := trigger (InBounds t a vs r).
  Definition seal  {E B} `{MemoryE -< E} a                    : ctree E B _ := trigger (Seal a).
  Definition callee {E B} `{MemoryE -< E} a                   : ctree E B _ := trigger (Callee a).
  
  (* The choice resolving the non-determinism of [freeze]: an arbitrary value
     meant to be of type [dt].  It is a branching node of the tree, not an
     event.  The branch ranges over every [dvalue]; [freeze] prunes the
     ones that are not acceptable (see Operations/Freeze.v).  The executable
     semantics picks a canonical default (Handlers/Draw.v). *)
  Variant DrawB : Type -> Type :=
    | Draw (dt : dtyp) : DrawB dvalue.
  Definition draw {E B} `{DrawB -< B} dt : ctree E B dvalue := branch (Draw dt).

    (* Generic calls, refined by [denote_mcfg] *)
  Variant CallE : Type -> Type :=
    (* [cc]: the calling convention of the call site, which must match the
       callee's (LangRef: "The calling convention of any pair of dynamic
       caller/callee must match, or the behavior of the program is
       undefined.")
       [t] is the return type of the call, and each argument comes with the
       type the call site passes it at.  A [dvalue] does not determine its
       type (poison, empty aggregates), so the callee needs these, e.g. to lay
       out the variadic arguments. *)
    | Call        : forall (t:dtyp) (cc:cconv) (f:dvalue) (args:list (dtyp * dvalue)), CallE (exc + dvalue).
  Definition call {E B} `{CallE -< E} t cc f args : ctree E B _ := trigger (Call t cc f args).

  (* ExternalCallE values are the "observable" events by which one should compare the 
       equivalence of two LLVM IR programs.  These should never be interpreted away
       by the rocq semantics. However, for practicality, we _do_ interpet some calls that
       generate outputs to [stdout] (SAZ: and eventuall[stderr]).  The stream of bytes
       visible in [IO_stdout] events is the data printed to [stdout].

       - [ExternalCall] represents interactions with the OS
       - [IO_stdout] represents bytes sent to [stdout]
       - [IO_stderr] represents bytes sent to [stderr]

       The latter two are actually printed to the console by [interpreter.ml]

       [O] is what an external call observes of the state of the program:
       [ExternalCall o t f args] is the call made when the observable state
       is [o], and its answer is the observable state in which it returns,
       with the returned value.  The denotation has no state: its events
       are at [O := unit] ([CFGEtop], [MCFGEtop]).  The interpretation of
       the state re-asks them at the observation it is run with
       ([MCFGEbot O], see [fused_ext] in InterpretationStack.v).  The
       output events carry their bytes, and no state.
   *)
  Variant ExternalCallE (O : Type) : Type -> Type :=
    (* [t] and the argument types are as for [Call] *)
    | ExternalCall (o : O) (t : dtyp) (f : dvalue) (args : list (dtyp * dvalue)) :
      ExternalCallE O (O * dvalue)
    (* This event corresponds to writing to the [stdout] channel. ] *)                              
    | IO_stdout (str : list int8) :
      ExternalCallE O unit
    (* This event corresponds to writing to the [stderr] channel. ] *)
    | IO_stderr (str : list int8) :
      ExternalCallE O unit.
  #[global] Arguments ExternalCall {O} o t f args.
  #[global] Arguments IO_stdout {O} str.
  #[global] Arguments IO_stderr {O} str.
  Definition external_call {O E B} `{ExternalCallE O -< E} o t f args : ctree E B _ := trigger (ExternalCall o t f args).
  Definition io_stdout     {E B} `{ExternalCallE unit -< E} str      : ctree E B _ := trigger (IO_stdout (O := unit) str).
  Definition io_stderr     {E B} `{ExternalCallE unit -< E} str      : ctree E B _ := trigger (IO_stderr (O := unit) str).

  (* Call to an intrinsic whose implementation do not rely on the implementation of the memory model *)
  (* Intrinsics may raise an exception by returning inl *)
  Variant IntrinsicE : Type -> Type :=
    (* [t] and the argument types are as for [Call] *)
    | Intrinsic (t : dtyp) (f : string) (args : list (dtyp * dvalue)) (vararg : option ptr) :
      IntrinsicE (exc + dvalue).
  Definition intrinsic {E B} `{IntrinsicE -< E} t f args vararg : ctree E B _ := trigger (Intrinsic t f args vararg).
  
  (* LLVM exceptions *)
  Variant LLVMExcE : Type -> Type :=
    | LLVMExc : exc -> LLVMExcE void.

  Definition raiseLLVM {E B} {A} `{LLVMExcE -< E} (e : exc) : ctree E B A :=
    trigger_cast (LLVMExc e).

  (* See src/ml/Extract.v for the special handling of these operation. *)
  (* This function can be replaced with print operations  during extraction
     to print the error messages of Throw and (indirectly) ThrowUB.
      - set_loc imperatively records the current source location; it takes
        the raw [file_info] (not a formatted string) so that the hot path
        pays one pointer write — [get_loc] formats on demand
        ([AstLib.location_string]). It returns the empty string, but we
        need to use its result to force extraction
      - print_msg call `print_string`
   *)
  Record printer :=
    mk_printer {
        printer_set_loc : option file_info -> string ;
        printer_print_msg : string -> unit ;
        printer_get_loc : unit -> string ;
      }.

  Definition printer_object : printer :=
    mk_printer (fun (_:option file_info) => "") (fun (_:string) => tt) (fun (_:unit) => "").

  Definition set_loc : option file_info -> string := printer_object.(printer_set_loc).
  Definition print_msg : string -> unit := printer_object.(printer_print_msg).
  Definition get_loc : unit -> string := printer_object.(printer_get_loc).
 
  (* Undefined behaviour carries a string. *)
  Variant UBE : Type -> Type :=
    | ThrowUB : unit -> UBE void.

  (** Since the output type of [ThrowUB] is [void], we can make it an action
    with any return type. *)
  Definition raiseUB {E B : Type -> Type} `{UBE -< E} {X}
    (msg : string) : ctree E B X :=
    trigger_cast (ThrowUB (print_msg msg)).

  (* The kinds of failure.  A failure is an error of Vellvm or of its
     input, not of the program that runs:
     - ill-formed: the input is not a well-formed LLVM IR program;
     - unsupported: a feature of LLVM IR that Vellvm does not model;
     - internal: an invariant of Vellvm is broken ("should not happen");
     - unclassified: not sorted yet.  Every site starts here. *)
  Variant fail_kind : Set :=
    | FK_illformed
    | FK_unsupported
    | FK_internal
    | FK_unclassified.

  (* Failure. Carries its kind; the string of the message is printed and
     is not in the event. *)
  Variant FailureE : Type -> Type :=
    | Throw : fail_kind -> unit -> FailureE void.

  Definition raise {E B} {A} `{FailureE -< E} (k : fail_kind) (msg : string) : ctree E B A :=
    trigger_cast (Throw k (print_msg msg)).

  (* Out of memory / abort. Carries a string for a message. *)
  Variant OOME : Type -> Type :=
    | ThrowOOM : unit -> OOME void.

  (** Since the output type of [ThrowOOM] is [void], we can make it an action
    with any return type. *)
  Definition raiseOOM {E B : Type -> Type} `{OOME -< E} {X}
    (msg : string) : ctree E B X :=
    trigger_cast (ThrowOOM (print_msg msg)).

  (* Core effects. *)
  Definition CFGEtop  := CallE +' ExternalCallE unit +' IntrinsicE +' GlobalE +' (LocalE +' StackE) +' MemoryE +' OOME +' LLVMExcE +' UBE +' FailureE.
  Definition MCFGEtop :=          ExternalCallE unit +' IntrinsicE +' GlobalE +' (LocalE +' StackE) +' MemoryE +' OOME +' LLVMExcE +' UBE +' FailureE.
  (* The denotation's only choices are [freeze]'s. *)
  Definition CFGtop   := ctree CFGEtop DrawB.
  Definition MCFGtop  := ctree MCFGEtop DrawB.
  Definition withCall : MCFGtop ~> CFGtop := translate inr1.
  
  (* For multiple CFG, after interpreting [LocalE] and [MemoryE] and [IntrinsicE] that are memory intrinsics.
     The trees over these events ([MCFGbot], [MCFGexec]) are defined in
     InterpretationStack.v: their choices include the memory model's.
     [O]: what an external call observes of the state (see [ExternalCallE]). *)
  Definition MCFGEbot (O : Type) := ExternalCallE O +' OOME +' LLVMExcE +' UBE +' FailureE.
  (* With the calls of the program still to resolve, once the state [S] is
     interpreted: a call is made in a state and answers with the state in
     which it returns ([callS], CTree.Interp.StatefulRecursion).  This is
     the signature of a function body, or of a program that is not linked
     yet; see [interp_cfg] in InterpretationStack.v. *)
  Definition CFGEbot (S O : Type) := callS S CallE +' MCFGEbot O.

End withParams.

Arguments DrawB {_} _.
(* The signatures with a parameter are not unfolded by the resolution of
   [-<] by itself. *)
#[export] Hint Extern 1 (_ -< MCFGEbot _) => unfold MCFGEbot : typeclass_instances.
#[export] Hint Extern 1 (_ -< CFGEbot _ _) => unfold CFGEbot : typeclass_instances.

#[export] Hint Unfold CFGEtop CFGtop MCFGEtop MCFGtop MCFGEbot : core.

Definition EOU_to_ctree {E B} `{FailureE -< E} `{OOME -< E} `{UBE -< E} :
  EOU ~> ctree E B :=
  fun _ x => match x with
          | raise_error s => raise FK_unclassified s
          | raise_oom   s => raiseOOM s
          | raise_ub    s => raiseUB s
          | raise_ret   v => ret v
          end.

