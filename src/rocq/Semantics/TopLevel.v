(** * Plugging the pieces together: executable and propositional semantics for Vellvm *)

(* begin hide *)
From Stdlib Require Import Program.
From ExtLib Require Import Structures.Maps.
From CTree Require Import
  CTree.

From Vellvm Require Import Handlers.
From Vellvm Require Import
  Utils
  Syntax
  Params
  Interfaces.Memory
  Semantics.DynamicValues
  Semantics.LLVMEvents
  Semantics.Denotation
  Semantics.Operations
  Semantics.IntrinsicsDefinitions
  Semantics.InterpretationStack
  Semantics.VellvmIntegers
  Semantics.Libraries.
(* end hide *)

(** * Top Level
   This file ties things together to concretely defines the semantics of a [Vellvm]
   program. It covers two main tasks to do so: to initialize the memory, and to
   chain together the successive interpreters.
   As such, the raw denotation of a [Vellvm] program in terms of a [ctree] is
   progressively stripped out of its events.
   We provide two such chains of interpretations: a model, that handles the
   internal non-determinism due to under-defined values into the non-determinism
   monad; and an executable one, that arbitrarily interpret under-defined values
   by setting its bits to 0.
 *)

Section withParams.
  Context {Pa : Params}.


  (* SAZ: commenting this out for now, since it's trickier than we wanted *)
  (* Command-line arguments----------------------------------------------------------------------- *)

  (* To support command-line arguments we convert a list of Rocq strings into a preamble of
     global declarations with a form illustrated in tests/io/args_vellvm.ll.  Given N strings
     s_arg0, s_arg1, ..., s_argN.

     Arguments are parsed from the command line as (list (list Z)) where each Z is an i8.

     Note:
     - following C-style conventions, s_arg0 is the _name_ of the executable, so the
       (list (list Z)) should never be non-empty
     - we name the array of arguments argv itself [arg_gid (N+1)]
     Therefore, after initializing everything, we call main with
        UValue_r N) and whatever pointer we get from doing [u <- Load argv]
   *)
  (* TOPLEVEL Semantics  ------------------------------------------------------------------------- *)


  (** * Linking

    We first need to link external definitions. Currently, these definitions are
    only functions we hard-code into the environment for their usefulness.
    Linking occurs at the `toplevel_definition` level.

    NOTE: If we do not need to reason about these functions, linking can be done
    directly against the source .ll file via the `-L` flag of the interpreter.
   *)

  Definition ll_toplevel_entity := (toplevel_entity typ (block typ * list (block typ))).

  Definition ll_toplevel_entities := toplevel_entities typ (block typ * list (block typ)).

  Definition PREDEFINED_FUNCTIONS : ll_toplevel_entities := List.concat [].

  (* Example ensure_functions_defined : negb (Nat.eqb (List.length PREDEFINED_FUNCTIONS) O) .  *)
  (* Proof. reflexivity. Qed.   *)

  (* checks if `userdecl_n` is a name of a definition in `predefs`. *)
  Definition userdecl_defined_in (userdecl_n : string)
                                 (predefs    : ll_toplevel_entities) : bool :=
    existsb (fun predef =>
    match predef with
          TLE_Definition  {| df_prototype := {| dc_name := Name predef_n |}|}
             => String.eqb userdecl_n predef_n
      | _    => false
    end) predefs.

  Definition decl_defined_in (user_tle : ll_toplevel_entity)
                             (predefs  : ll_toplevel_entities) : bool :=
    match user_tle with
      | TLE_Declaration {| dc_name := Name n |} => userdecl_defined_in n predefs
      | _ => false
    end.

  Definition defines_decl :
    ll_toplevel_entities -> ll_toplevel_entity -> bool :=
    (Basics.flip decl_defined_in).

  (** Importantly, the linker _removes any declaration_ from the user's
     program that shares a name with a definition in `predefs`
     before joining the two programs.
     This is so that we can enforce our handcrafted declaration
     is the one referenced by their program.
  *)
  Definition link  (predefs  : ll_toplevel_entities)
                   (userprog : ll_toplevel_entities) : ll_toplevel_entities :=
      let predefined     := (defines_decl predefs) in
      let userprog'      := filter (negb ∘ predefined) userprog
        in List.app predefs userprog'.

  (** Numbered metadata ([!N]) and attribute group ([#N]) references are
      local to a module, so each module's are resolved before linking (see
      [resolve_module_refs]). *)
  Definition link_all
    (linked_files  : list ll_toplevel_entities)
    (userprog : ll_toplevel_entities) : ll_toplevel_entities :=
    fold_left (fun prog linked => link (resolve_module_refs linked) prog) linked_files
              (resolve_module_refs userprog).

  (** * Initialization

    The initialization phase allocates and initializes globals, and allocates
   function pointers. This initialization phase is internalized in [Vellvm], it
   is a [ctree] as any other.  *)

  (** Allocate space for a global *)
  Definition allocate_global (g:global dtyp) : MCFGtop unit :=
    if (g_alias g) then
      (* Aliases don't allocate new storage space. *)
      ret tt 
    else
      v <- alloca AK_Global (g_typ g) 1%N None;;
      gwrite (g_ident g) v.

  Definition allocate_globals (gs:list (global dtyp)) : MCFGtop unit :=
    loop_monad allocate_global gs.

  Definition i8 : dtyp := DTYPE_I 8%positive.

  Definition i8_array_of_string (s : string) : dvalue :=
    let len := N.of_nat (String.length s) + 1%N in
      DVALUE_Array false
          (List.app
            (map (DVALUE_Base ∘ (DVALUE_I 8%positive) ∘
            @Integers.repr 8%positive ∘
            Z.of_N ∘
            Stdlib.Strings.Ascii.N_of_ascii ) (Stdlib.Strings.String.list_ascii_of_string s))
            [DVALUE_Base (DVALUE_I 8%positive (@Integers.zero 8%positive))]).

  Definition allocate_arg (arg : string) : MCFGtop dvalue :=
    let len := N.of_nat (String.length arg) + 1%N in
    (* tl;dr allocating the string in a C-like manner; + 1 for null terminator *)
    v <- alloca AK_Global i8 len None;;
    store (DTYPE_Array false len i8) v (i8_array_of_string arg);;
    ret v.

  Definition allocate_args (args : list string) : MCFGtop dvalue :=
    let len := N.of_nat (Datatypes.length args) in
      v <- alloca AK_Global DTYPE_Pointer len None;;
      arg_addrs <- map_monad allocate_arg args;;
      (* what is stored is of the type: the addresses are answers of the
         memory, and an answer is tested before it is used *)
      let t := DTYPE_Array false len DTYPE_Pointer in
      arr <- EOU_to_ctree (assert_typed (Some t) (DVALUE_Array false arg_addrs));;
      store t v arr;;
      ret v.

  Definition build_main_args (args : list string) : MCFGtop (list (dtyp * dvalue)) :=
    v <- allocate_args args;;
    (* [argv] is passed at the type of pointers, so it is seen to be one *)
    match v with
    | DVALUE_Base (DVALUE_Pointer _) =>
        ret [(DTYPE_Base (DTYPE_I 32),
               DVALUE_Base (DVALUE_I 32 ((@Integers.repr 32%positive ∘ Z.of_nat) (List.length args))));
             (DTYPE_Base DTYPE_Pointer, v)]
    | _ => raise FK_unclassified "build_main_args: argv is not an address, should not happen."
    end.

  (* Who is in charge of allocating the addresses for external functions declared in this mcfg?
     - For now we assume that there is only one mcfg, so we allocate addresses for all declared
       and defined functions.
     - If we ever do some kind of "linking" we may need to revisit this, but it presumably
       would be resolved by an operation of type [link : mcfg -> mcfg -> mcfg] that
       combines two mcfgs coherently
   *)

  Definition allocate_declaration (d:declaration dtyp) : MCFGtop unit :=
    if is_intrinsic (dc_name d)
    then Ret tt (* Don't allocate pointers for LLVM intrinsics declarations *)
    else
      (* one byte, so that the function has an address of its own *)
      'v <- alloca AK_Function (DTYPE_I 8) 1%N None;;
      gwrite (dc_name d) v.

  Definition allocate_declarations (ds:list (declaration dtyp)) : MCFGtop unit :=
    loop_monad allocate_declaration ds.

  (* We have to initialize the global definitions after allocating them because they
     might be mutually recursive.  It is possible to declare cyclic data structures
     statically at the global level in LLVM.
   *)
  Definition initialize_global (g:global dtyp) : MCFGtop unit :=
    if (g_alias g) then
      (* aliases simply populate the global ID map *)
      match (g_exp g) with
      | Some (EXP_Ident (ID_Global g_source)) =>
          p <- gread g_source;;
          gwrite (g_ident g) p
      | Some _ => raiseUB ("alias " ++ (show_raw_id (g_ident g)) ++ " has bad initializer expression")
      | None => raiseUB ("alias " ++ (show_raw_id (g_ident g)) ++ " not initialized")
      end
    else
      (* non-aliases are intialized by storing values *)
    let dt := (g_typ g) in
    a <- gread (g_ident g);;
    uv <- match (g_exp g) with
         (* what is stored is of the type *)
         | None => EOU_to_ctree (assert_typed (Some dt) (poison_of_dtyp dt))
         | Some e => denote_exp (Some dt) e
         end ;;
    store dt a uv ;;
    (* LangRef (Global Variables): a [constant] is never modified once it
       is initialized *)
    if g_constant g then seal a else ret tt.

  Definition initialize_globals (gs:list (global dtyp)): MCFGtop unit :=
    loop_monad initialize_global gs.

  (** Each block address the module needs gets a 1-byte allocation of its
      own, under a reserved global name (see [blockaddress_id]). *)
  Definition allocate_block_address (fb : function_id * block_id) : MCFGtop unit :=
    let '(f, b) := fb in
    v <- alloca AK_Global (DTYPE_I 8) 1%N None;;
    gwrite (blockaddress_id f b) v.

  Definition allocate_block_addresses (fbs : list (function_id * block_id)) : MCFGtop unit :=
    loop_monad allocate_block_address fbs.

  Definition block_address_eq_dec : forall x y : function_id * block_id, {x = y} + {x <> y}.
  Proof. decide equality; apply RawIDOrd.eq_dec. Defined.

  Definition build_global_environment (CFGtop : CFG.mcfg dtyp) : MCFGtop unit :=
    allocate_declarations ((m_declarations CFGtop) ++ (List.map (df_prototype) (m_definitions CFGtop)));;
    (* before the globals, whose initializers may take block addresses *)
    allocate_block_addresses (nodup block_address_eq_dec (mcfg_block_addresses CFGtop));;
    allocate_globals (m_globals CFGtop) ;;
    initialize_globals (m_globals CFGtop).

  (**
   Denotes a function and returns its pointer.
   *)

  (* The entry of a function in the table of [denote_mcfg]: under the key
     of the allocation id of its object, which is the provenance of the
     pointer [build_global_environment] gave it. *)
  Definition function_entry (fid : function_id) (p : ptr) (den : function_denotation)
    : MCFGtop (Z * function_denotation) :=
    match prov_key (ptr_provenance p) with
    | Some k => ret (k, den)
    | None => raise FK_unclassified ("function_entry: the address of " ++ show_raw_id fid ++ " names no object, should not happen.")
    end.

  Definition address_one_function (df : definition dtyp (CFG.cfg dtyp))
    : MCFGtop (Z * function_denotation) :=
    let fid := (dc_name (df_prototype df)) in
    fv <- gread fid ;;
    match fv with
    | DVALUE_Base (DVALUE_Pointer p) =>
        function_entry fid p (denote_function df)
    | _ => raise FK_unclassified "address_one_function: invalid address, should not happen."
    end.

  (**
   Denotes a library function
   *)
  Definition address_one_library_function (libfun : function_id * function_denotation)
    : MCFGtop (Z * function_denotation) :=
    let (fid, den) := libfun in
    fv <- gread fid ;;
    match fv with
    | DVALUE_Base (DVALUE_Pointer p) =>
        function_entry fid p den
    | _ => raise FK_unclassified "address_one_library_function: invalid address, should not happen."
    end.

  (** The names of the functions that a program defines. *)
  Definition defined_functions (mcfg : CFG.mcfg dtyp) : list function_id :=
    List.map (fun df => dc_name (df_prototype df)) (m_definitions mcfg).

  (** The functions that a program declares and that are given a meaning
      by their name, not by a definition of the program: the library
      functions, and the intrinsics that are supported nowhere (see
      [unsupported_intrinsics]). *)
  Definition named_functions (mcfg : CFG.mcfg dtyp)
    : list (function_id * function_denotation) :=
    library_functions (m_declarations mcfg)
    ++ unsupported_intrinsics (defined_functions mcfg) (m_declarations mcfg).

  (**
   We are now ready to define our semantics. Guided by the events and handlers,
   we work in layers: the first layer is defined as the uninterpreted [ctree]
   resulting from the denotation of the LLVM program. Each successive handler
   then transform a tree at layer n to a tree at layer (n+1).
   *)
  (**
   In order to limit bloated type signature, we name the successive return types.
   *)

  (**
     Full denotation of a Vellvm program as an interaction tree:
     * initialize the global environment;
     * pointwise denote each function (and libraries)
     * retrieve the address of the entry point function;
     * tie the mutually recursive knot and run it starting from the
     * entry point
     *
     * This code should be semantically equivalent to running the following
     * LLVM snippet after initializing the global configuration:
     *
     *  %ans = call ret_typ entry (args)
     *  ret ret_typ %ans
     *)
  Definition denote_vellvm
             (ret_typ : dtyp)
             (entry : function_id)
             (args : list (dtyp * dvalue))
             (mcfg : CFG.mcfg dtyp) : MCFGtop dvalue :=
    build_global_environment mcfg ;;
    'defns <- map_monad address_one_function (m_definitions mcfg) ;;
    'libraries <- map_monad address_one_library_function (named_functions mcfg) ;;
    'addr <- gread entry ;;
    'rv <- denote_mcfg (fn_table_of_list (defns ++ libraries)) ret_typ addr args;;
    match rv with
    | inl exc => raiseLLVM exc
    | inr rv => ret rv
    end.

  (**
     Now that we know how to denote a whole llvm program, we can _interpret_
     the resulting [ctree].

     arg_gen is a ctree so that main args can be allocated prior to
     interpretation (on the correct interpretation level).

     [model_gen] interprets the events and keeps the choices: it is the
     model.  [interpreter_gen] is the executable semantics: the
     implementation of the model's angel by late binding, with the
     choices resolved (see [interp_mcfg_exec]).
   *)
  Definition denote_gen
    (ret_typ : dtyp)
    (entry : function_id)
    (arg_gen : MCFGtop (list (dtyp * dvalue)))
    (prog: ll_toplevel_entities) : MCFGtop dvalue :=
    args <- arg_gen;;
    denote_vellvm ret_typ entry args
      (convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS prog))).

  Definition initial_fused_state : FusedS :=
    (initial_state, ((Build_stack_frame Maps.empty None None,[]), Maps.empty)).

  (* What an external call observes of the state (see [ExtObs]). *)
  Context {Ob : ExtObs}.

  Definition model_gen
    (ret_typ : dtyp)
    (entry : function_id)
    (arg_gen : MCFGtop (list (dtyp * dvalue)))
    (prog: ll_toplevel_entities) : MCFGmodel (Res dvalue) :=
    interp_mcfg (denote_gen ret_typ entry arg_gen prog) initial_fused_state.

  Definition interpreter_gen
    (ss : stack_sched)
    (ret_typ : dtyp)
    (entry : function_id)
    (arg_gen : MCFGtop (list (dtyp * dvalue)))
    (prog: ll_toplevel_entities) : MCFGexec (ResL dvalue) :=
    interp_mcfg_exec ss (denote_gen ret_typ entry arg_gen prog)
      (late_init initial_fused_state).

  (**
     Finally, the reference interpreter assumes no user-defined intrinsics and starts
     from "main" using bogus initial inputs.
   *)
  Definition interpreter_param
             (ss : stack_sched)
             (args : list string)
             (prog : ll_toplevel_entities)
              : MCFGexec _
    := interpreter_gen ss (DTYPE_I 32%positive) (Name "main") (build_main_args args) prog.

End withParams.

From Vellvm Require Import ParamsV IPtrInfinite DataLayout.

(** ** The data layout of a program

    Sizes and alignments are those of the program's [target datalayout].
    The parameters of the semantics ([Params]) depend on it, so it is read
    off the program before anything is denoted.

    Of several modules, the first that declares a layout decides, as when
    LLVM links them; the others are not required to agree.  With no
    declaration at all the layout is LLVM's default. *)
Definition module_layout_string (m : ll_toplevel_entities) : option string :=
  find_option (@datalayout_of _ _) m.

(* For the driver, which warns when linked modules disagree. *)
Definition layout_eqb := data_layout_eqb.

Definition modules_layout (ms : list ll_toplevel_entities) : string + data_layout :=
  layout_of_string (find_option module_layout_string ms).

(* For the driver *)
Definition sched_place := SS_place.
Definition sched_fail := SS_fail.
Definition sched_heap_fail := SS_heap_fail.
(* The parameters of the executable semantics: the program's layout, in the
   finite or the infinite model. *)
Definition exec_params (finite : bool) (dl : data_layout) : Params :=
  if finite then ParamsFinite dl else ParamsInfinite dl.

(* The reference interpreter answers no external call (see interpreter.ml):
   it runs with [no_obs]. *)
Definition interpreter finite dl :=
  interpreter_param (Pa := exec_params finite dl) (Ob := no_obs).
Definition dvalue_eqb finite dl := @DynamicValues.dvalue_eqb (exec_params finite dl).
(* [dvalue_is_canonical t v]: [v] is a value of type [t] in canonical form;
   the test harness checks it of every result it compares. *)
Definition dvalue_is_canonical finite dl :=
  @DynamicValues.dvalue_is_canonical (exec_params finite dl).
