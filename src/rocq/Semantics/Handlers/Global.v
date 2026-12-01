(* begin hide *)
From Stdlib Require Import
  Morphisms
  String.

From ExtLib Require Import
  Structures.Maps.

From ITree Require Import
  Basics.CategoryOps.

From CTree Require Import
  CTree
  Interp.Fold.

From Vellvm Require Import
  Utils
  Syntax
  Params
  Semantics.LLVMEvents
  Semantics.DynamicValues.

Import ITree.Basics.Basics.Monads.
(* end hide *)

(** * Global handler
  Interpretation of the [GlobalE] events into a state monad.
*)

Section Globals.
  Context {Pa : Params}.
  Definition global_env := rmap dvalue.
  #[local] Abbreviation map := (global_env).
  
  Definition handle_global {E B} `{FailureE -< E} : GlobalE ~> stateT map (ctree E B) :=
    fun _ e env =>
      match e with
      | GlobalWrite k v => ret (Maps.add k v env, tt)
      | GlobalRead k =>
          match Maps.lookup k env with
          | Some v => ret (env, v)
          | None => raise ("Could not look up global id " ++ show k)
          end
      end.

  (* See [src/ml/extracted/Extract.v] for the OCaml-side patching: in
     extraction [globals_set]/[globals_get] become a mutable ref-cell that
     gives the OCaml debugger live access to the current globals. The
     Rocq-level defaults below are pure no-ops. *)
  Record debug_globals := mk_debug_globals {
      globals_set : map -> unit ;
      globals_get : unit -> map;
    }.

  Definition globals_object : debug_globals :=
    mk_debug_globals (fun (_:map) => tt) (fun (_:unit) => (Maps.empty : map)).

  Definition update_globals_ref {E B} `{FailureE -< E} [T] (e : GlobalE T) : stateT map (ctree E B) unit :=
    fun gs => ret (gs, globals_object.(globals_set) gs).

  Definition handle_global_debug {E B} `{FailureE -< E} : GlobalE ~> stateT map (ctree E B) :=
    fun _ e =>
      (res <- handle_global e;;
      update_globals_ref e;;
      ret res)%monad.

  Section PARAMS.
    Variable (E F G B : Type -> Type).
    Context `{FailureE -< G}.
    Abbreviation Effin := (E +' F +' GlobalE +' G).
    Abbreviation Effout := (E +' F +' G).

    Definition E_trigger {M} : forall R, E R -> (stateT M (ctree Effout B) R) :=
      fun R e m => r <- trigger e ;; ret (m, r).

    Definition F_trigger {M} : forall R, F R -> (stateT M (ctree Effout B) R) :=
      fun R e m => r <- trigger e ;; ret (m, r).

    Definition G_trigger {M} : forall R , G R -> (stateT M (ctree Effout B) R) :=
      fun R e m => r <- trigger e ;; ret (m, r).

    Definition interp_global_h := (case_ E_trigger (case_ F_trigger (case_ handle_global_debug G_trigger))).
    Definition interp_global  : ctree Effin B ~> stateT map (ctree Effout B) :=
      interp_state interp_global_h.


    (* The structural lemmas about this interpreter (unfolding on [bind],
       [Ret], [Tau], [Vis], and its [eutt] congruence) were statements about
       itrees.  Their ctree counterparts are instances of the library's
       [interp_state] lemmas (CTree.Interp.FoldStateT); they are to be
       restated with the theory (see notes/ctrees-port.md). *)

  End PARAMS.

End Globals.

