(* -------------------------------------------------------------------------- *
 *                     Vellvm - the Verified LLVM project                     *
 *                                                                            *
 *     Copyright (c) 2017 Steve Zdancewic <stevez@cis.upenn.edu>              *
 *                                                                            *
 *   This file is distributed under the terms of the GNU General Public       *
 *   License as published by the Free Software Foundation, either version     *
 *   3 of the License, or (at your option) any later version.                 *
 ---------------------------------------------------------------------------- *)

(* Vellvm top level user interface ------------------------------------------ *)
open VellvmLib
open Arg

(* Main flags for controlling driver behavior ------------------------------- *)
let interpret = ref false
let debugger = ref false
let optimize = ref false
let emit_llvm = ref false

(* Linking ------------------------------------------------------------------ *)

(* Files linked by reference to a directory via -L *)
let link_files : TopLevel.ll_toplevel_entities list ref = ref []

let add_link_ast ast =
  link_files := ast :: !link_files

let link_file path =
  let _ = Platform.verb @@ Printf.sprintf "* linking file: %s" path in
  add_link_ast (IO.parse_file path)

(* Include all .ll files from the given directory *)
let link_dir dir =
  let files = Platform.ll_files_of_dir dir in
  List.iter link_file files


(* Optimization / Transformation pipeline ----------------------------------- *)
let transform
    (prog :
      ( LLVMAst.typ
      , LLVMAst.typ LLVMAst.block * LLVMAst.typ LLVMAst.block list )
      LLVMAst.toplevel_entity
      list ) :
    ( LLVMAst.typ
    , LLVMAst.typ LLVMAst.block * LLVMAst.typ LLVMAst.block list )
    LLVMAst.toplevel_entity list =
  prog


(* Processiing of one file -------------------------------------------------- *)
let process_file path =
  let basename, _ = Platform.path_to_basename_ext path in
  let _ = Platform.verb @@ Printf.sprintf "* processing file: %s\n" path in
  (* Parse the file *)
  let ll_ast = IO.parse_file path in
  (* Optimize it *)
  let ll_opt = if !optimize then begin
                   Platform.verb @@ Printf.sprintf " - optimizing file: %s\n" path;
                   transform ll_ast
                 end
               else ll_ast
  in
  let _  =
    if !emit_llvm then
      (* Output the resulting processed file *)
      let vll_file = Platform.gen_name !Platform.output_path basename ".v.ll" in
      let _ = Platform.verb @@ Printf.sprintf " - emitting   file: %s\n" vll_file in
      IO.output_file vll_file ll_opt
    else ()
  in
  (* Add the result to the link files list *)    
  let _ = add_link_ast ll_opt in
  ()

let command_line_args = ref ["todo"]

let test_file file = Test.test_file !link_files file

let test_all () = Test.test_all !link_files

let test_dir dir = Test.test_dir !link_files dir

let args =
  [ ( "-test"
    , Unit test_all
    , "run comprehensive test suite\n\
       \tequivalent to running:\n\
       \t -test-pp-dir ../tests, then\n\
       \t -test-dir ../tests"
    )

  ; ( "-test-file"
    , String test_file
    , "run the assertions in a given file"
    )

  ; ( "-test-dir"
    , String test_dir
    , "run all .ll files in the given directory"
    )

  ; ( "-test-pp-file"
    , String FrontendTest.test_pp_file
    , "run the parsing/pretty-printing tests on the given .ll"
    )
  ; ( "-test-pp-dir"
    , String FrontendTest.test_pp_dir
    , "run the parsing/pretty-printing tests on all .ll files in the given \
       directory"
    )

  ; ( "-print-ast"
    , String FrontendTest.ast_pp_file
    , "run the parsing on the given .ll file and write its internal ast \
       representation to a .v.ast file in the output directory."
    )

  ; ( "-args"
    , Rest_all (fun args -> command_line_args := args)
    , "interpret the rest of the command line arguments as 'argv' for 
       EACH .ll file that vellvm interprets. Note that all strings after 
       -args will be interpreted as members of argv, and not arguments to vellvm."
    )

  ; ( "-O"
    , Set optimize
    , "transform the source")
  ; ( "-emit-llvm"
    , Set emit_llvm
    , "save the resulting .ll as .v.ll in the output directory")
  ; ( "-op"
    , Set_string Platform.output_path
    , "set the path to the output files directory  [default='output']" )

  ; ( "-l"
    , String link_file
    , "link one .ll file" )
  ; ( "-L"
    , String link_dir
    , "link all .ll files in the given directory" )

  ; ( "-interpret"
    , Set interpret
    , "interpret ll program starting from 'main'"
    )
  ; ( "-i"
    , Set interpret
    , "interpret ll program starting from 'main' (same as -interpret)"
    )

  ; ( "-debug"
    , Set Interpreter.debug_flag
    , "enable debugging trace output"
    )

  ; ( "-ghost-allocas"
    , Unit (fun () -> Interpreter.stack_sched := Interpreter.Ghost)
    , "make every alloca a ghost: it takes no memory, and accessing it is stuck"
    )

  ; ( "-finite"
    , Unit (fun () -> Interpreter.finite := true; Test.finite_flag := true)
    , "run in the finite model: addresses are bounded by the layout's pointer width"
    )

  ; ( "-ghost-mallocs"
    , Unit (fun () -> Interpreter.stack_sched := Interpreter.HeapGhost)
    , "make every malloc a ghost: it takes no memory, and accessing it is stuck"
    )

  ; ( "-fail-mallocs"
    , Unit (fun () -> Interpreter.stack_sched := Interpreter.HeapFail)
    , "make every malloc return null"
    )

  ; ( "-fail-allocas"
    , Unit (fun () -> Interpreter.stack_sched := Interpreter.Fail)
    , "make every alloca fail: the program stops, out of memory"
    )

  ; ( "-debugger"
    , Set debugger
    , "debug an ll program (use `h` at prompt to get help)"
    )

  ; ( "-v"
    , Set Platform.verbose
    , "enables more verbose compilation output"
    )
 ]

let main () =
  (* Files specified directly on the command line *)
  Platform.configure () ;
  Printf.printf "(* -------- Vellvm Test Harness -------- *)\n%!" ;
  try
    Arg.parse args process_file
      "USAGE: ./vellvm [options] <files>\n" ;
    let prog = TopLevel.link_all !link_files [] in
    (* the files, last named first: the layout is that of the first of
       them that declares one *)
    if !interpret || !debugger then
      List.iter (fun s -> Platform.verb (Printf.sprintf "warning: linked module has a different datalayout: %s\n" s))
        (Interpreter.set_layout !link_files) ;
    if !interpret then
      match Interpreter.interpret !command_line_args prog with
      | Ok dv ->
         Printf.printf "Program terminated with: %s\n" (Interpreter.string_of_dvalue dv)
      | Error e -> failwith (Result.string_of_exit_condition e)
    else if !debugger then
      (Interpreter.debug_flag := true;
       match Debugger.vellvm_debugger !command_line_args prog with
       | Ok dv ->
          Printf.printf "Program terminated with: %s\n" (Interpreter.string_of_dvalue dv)
       | Error e -> failwith (Result.string_of_exit_condition e))
  with
  | Assert.Ran_tests true -> exit 0
  | Assert.Ran_tests false -> exit 1

;; main ()
