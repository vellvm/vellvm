(* -------------------------------------------------------------------------- *
 *                     Vellvm - the Verified LLVM project                     *
 *                                                                            *
 *     Copyright (c) 2017 Steve Zdancewic <stevez@cis.upenn.edu>              *
 *                                                                            *
 *   This file is distributed under the terms of the GNU General Public       *
 *   License as published by the Free Software Foundation, either version     *
 *   3 of the License, or (at your option) any later version.                 *
 ---------------------------------------------------------------------------- *)

module DV = DynamicValues

let iptr   = IPtrInfinite.coq_IPZ

(* The data layout of the program being run, and the parameters of the
   semantics for it.  Set by [set_layout] before a program is run; LLVM's
   default layout until then. *)
let layout = ref DataLayout.default_layout
(* Run in the finite model: addresses and [iptr] values are unsigned
   integers of the layout's pointer width.  Otherwise they are unbounded. *)
let finite = ref false
let params = ref (TopLevel.exec_params false DataLayout.default_layout)

(* [modules]: the program first, then what it is linked with.  The first
   module that declares a layout decides.  As LLVM's linker does, the others
   are not required to agree: the result is the layout strings of those
   that differ, for a warning. *)
let set_layout ?finite:(fin = !finite) modules : string list =
  match TopLevel.modules_layout modules with
  | Datatypes.Coq_inl msg -> failwith (Camlcoq.camlstring_of_coqstring msg)
  | Datatypes.Coq_inr dl ->
     layout := dl;
     finite := fin;
     params := TopLevel.exec_params fin dl;
     List.filter_map (fun m ->
         match TopLevel.modules_layout [m], TopLevel.module_layout_string m with
         | Datatypes.Coq_inr dl', Some s when not (TopLevel.layout_eqb dl dl') ->
            Some (Camlcoq.camlstring_of_coqstring s)
         | _ -> None) modules

let pointer_v = Pointer0.coq_PointerV iptr

open LLVMEvents

open Format
open CTreeDefinitions
open Result

let ocaml_str = Camlcoq.camlstring_of_coqstring

let string_of_dvalue (d : DV.dvalue) =
  ocaml_str (DV.show_dvalue !params d)

let string_of_function_id id : string =
  LLVMAst.( match id with
  | Name n -> "@" ^ (Camlcoq.camlstring_of_coqstring n)
  | Anon z -> "@" ^ (Camlcoq.Z.to_string z)
  | Raw z ->  "_RAW_" ^  (Camlcoq.Z.to_string z)
  )

(* Converts `float` to a `string` at max precision. Both OCaml `printf` and
   `string_of_float` truncate and do not print all significat digits. *)
let string_of_float_full f =
  (* Due to the limited number of bits in the representation of doubles, the
     maximal precision is 324. See Wikipedia. *)
  let s = sprintf "%.350f" f in
  Str.global_replace (Str.regexp "0+$") "" s

let char_of_I8 x =
  char_of_int (Camlcoq.Z.to_int (Integers.unsigned (Camlcoq.P.of_int 8) x))

(* Converts a list of VellvmIntegers.Int8 values to OCaml string *)
let string_of_bytes (bytes : Integers.bit_int list) : bytes =
  List.map char_of_I8 bytes |> List.to_seq |> Bytes.of_seq

let debug_flag = ref false

(* How the scheduler places objects (see [mem_sched] in
   Handlers/Memory.v): as usual; every alloca a ghost, or failing; every
   malloc a ghost, or returning null. *)
type stack_sched = Place | Ghost | Fail | HeapGhost | HeapFail
let stack_sched = ref Place
let coq_stack_sched = function
  | Place -> TopLevel.sched_place
  | Ghost -> TopLevel.sched_ghost
  | Fail -> TopLevel.sched_fail
  | HeapGhost -> TopLevel.sched_heap_ghost
  | HeapFail -> TopLevel.sched_heap_fail

(** Print a debug message to stdout if the `debug_flag` is enabled.

    This is used to implement `debugE` events.
*)
let debug (msg : string) =
  if !debug_flag then Printf.printf "DEBUG: %s\n%!" msg

(** The `step` function walks through a ctree and handles some
    remaining events.

    In particular, `step` handles `debugE`, `failE`, and
    `ExternalCallE` events, which are not handled by the
    TopLevel.interpreter function extracted from Coq.

    Calling `step` could either loop forever, return an error,
    or return the dvalue result returned from the ctree.

    The tree is the executable semantics ([InterpretationStack.MCFGexec]):
    its choices have been resolved, so it has no branching node.
 *)

let current_line = ref (Camlcoq.camlstring_of_coqstring (LLVMEvents.printer_object.printer_get_loc ()))

(* Mirrors [InterpretationStack.Res dvalue] = [FusedS * dvalue]. *)
type interp_state =
  (Memory.state * ((Stack.stack_frame * Stack.stack) * Global.global_env)) * DV.dvalue

type exec_tree = (__ coq_MCFGEbot, __, interp_state) ctree

let single_step (m : exec_tree)
    : (exec_tree, (DV.dvalue, exit_condition) result) Either.t =
  let open CTreeDefinitions in
  match observe m with
  (* No choice is left in the executable semantics *)
  | BrF (_, _) ->
     failwith "single_step: unresolved choice in the executable semantics"
  (* A stuck tree: no behaviour.  The executable semantics only gets here
     under a scheduler that makes ghosts (Theory/Progress/ExecProgress.v) *)
  | StuckF ->
     let loc_str = Camlcoq.camlstring_of_coqstring (LLVMEvents.printer_object.printer_get_loc ()) in
     print_string (loc_str ^ ": stuck: no behaviour (an access through a ghost pointer)\n");
     Either.right (Error (Stuck loc_str))
  (* Internal steps compute as nothing *)
  | StepF x | GuardF x ->
     if !debug_flag then begin
         let loc_str = Camlcoq.camlstring_of_coqstring (LLVMEvents.printer_object.printer_get_loc ()) in
         if loc_str <> !current_line then begin
             Printf.printf "%s\n%!" loc_str;
             current_line := loc_str
           end
     end;
     Either.left x
  (* SAZ: Could inspect the memory or stack here too. *)
  (* We finished the computation *)
  | RetF (_, v) -> Either.right (Ok v)
  (* The ExternalCallE effect *)
  | VisF (Sum.Coq_inl1 (ExternalCall (t, _, dvs)), _) ->
     let loc_str = Camlcoq.camlstring_of_coqstring (LLVMEvents.printer_object.printer_get_loc ()) in
     let typ_str = Camlcoq.camlstring_of_coqstring (ReprAST.repr_dtyp t) in
     let args_str = string_of_int (List.length dvs) in
     Either.right
       (Error (UninterpretedCall
                 (Printf.sprintf "%s: Call with return type %s, %s dvalues."
                    loc_str typ_str args_str)))
  (* Still TODO: Integrate 2nd argument *)
  (* The IO_stdout effect *)
  | VisF (Sum.Coq_inl1 (IO_stdout bytes), k) ->
      let str = string_of_bytes bytes in
      output_bytes stdout str ;
      Either.left (k (Obj.magic ()))
  (* The IO_stderr effect *)
  | VisF (Sum.Coq_inl1 (IO_stderr bytes), k) ->
      let str = string_of_bytes bytes in
      output_bytes stderr str ;
      Either.left (k (Obj.magic ()))
  (* The OOME effect *)
  | VisF (Sum.Coq_inr1 (Sum.Coq_inl1 _msg), _k) ->
     let loc_str = Camlcoq.camlstring_of_coqstring (LLVMEvents.printer_object.printer_get_loc ()) in
     Either.right (Error (OutOfMemory loc_str))

  (* LLVM Exception event *)
  | VisF (Sum.Coq_inr1 (Sum.Coq_inr1 (Sum.Coq_inl1 _uv)), _k) ->
     let loc_str = Camlcoq.camlstring_of_coqstring (LLVMEvents.printer_object.printer_get_loc ()) in
     Either.right (Error (LLVMException loc_str))

  (* UBE event *)
  | VisF (Sum.Coq_inr1 (Sum.Coq_inr1 (Sum.Coq_inr1 (Sum.Coq_inl1 _msg))), _k) ->
     let loc_str = Camlcoq.camlstring_of_coqstring (LLVMEvents.printer_object.printer_get_loc ()) in
     Either.right (Error (UndefinedBehavior loc_str))

  (* The DebugE effect *)
  | VisF (Sum.Coq_inr1 (Sum.Coq_inr1 (Sum.Coq_inr1 (Sum.Coq_inr1 (Sum.Coq_inl1 _msg)))), k) ->
     let loc_str = Camlcoq.camlstring_of_coqstring (LLVMEvents.printer_object.printer_get_loc ()) in
     (debug loc_str;
      Either.left ((k (Obj.magic DV.DVALUE_None))))

  (* The FailureE effect is a failure *)
  | VisF (Sum.Coq_inr1 (Sum.Coq_inr1 (Sum.Coq_inr1 (Sum.Coq_inr1 (Sum.Coq_inr1 _msg)))), _) ->
     let loc_str = Camlcoq.camlstring_of_coqstring (LLVMEvents.printer_object.printer_get_loc ()) in
     Either.right (Error (Failed loc_str))

let rec step (m : exec_tree)
    : (DV.dvalue, exit_condition) result =
  match single_step m with
  | Either.Left x -> step x
  | Either.Right res -> res

(** Interpret an LLVM program, returning a result that contains either the
    dvalue result returned by the LLVM program, or an error message.

    Note: programs consist of a non-empty list of blocks, represented by a
    tuple of a single block, and a possibly empty list of blocks.
 *)
let interpret
      (args : string list)
      (prog :
         ( LLVMAst.typ
         , LLVMAst.typ LLVMAst.block * LLVMAst.typ LLVMAst.block list )
           LLVMAst.toplevel_entity
           list )
    : (DV.dvalue, exit_condition) result =
  Out_channel.set_buffered stdout false;
  Out_channel.set_buffered stderr false;
  step (TopLevel.interpreter !finite !layout (coq_stack_sched !stack_sched) (List.map Camlcoq.coqstring_of_camlstring args) prog)
