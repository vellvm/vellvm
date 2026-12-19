(* begin hide *)
From Stdlib Require Import
  String
  Morphisms.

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

(** * Local handler
  Interpretation of the [LocalE] events into a state monad.
*)

Section Locals.
  Context {Pa : Params}.
  (* each local with the type of its definition, if it has one *)
  Definition local_env := rmap (option dtyp * dvalue).
  #[local] Abbreviation map := (local_env).

  Definition handle_local {E B} `{FailureE -< E} : LocalE ~> stateT map (ctree E B) :=
    fun _ e env =>
      match e with
      | LocalWrite k t v => ret (Maps.add k (t, v) env, tt)
      | LocalRead k top =>
        match Maps.lookup k env with
        | Some (t0, v) =>
            match top, t0 with
            | Some t, Some t0 =>
                if dtyp_eqb t t0 then ret (env, v)
                else raise FK_unclassified
                       ("Local " ++ show k ++ " is used at a type other than that of its definition")
            | Some _, None =>
                raise FK_unclassified ("Local " ++ show k ++ " has no type and is used at one")
            | None, _ => ret (env, v)
            end
        | None => raise FK_unclassified ("Could not look up id " ++ show k)
        end
      end.

  (* See [src/ml/extracted/Extract.v] for the OCaml-side patching: in
     extraction [locals_set]/[locals_get] become a mutable ref-cell that
     gives the OCaml debugger live access to the current locals. The
     Rocq-level defaults below are pure no-ops, so non-extracted reasoning
     is unaffected. *)
  Record debug_locals := mk_debug_locals {
      locals_set : map -> unit ;
      locals_get : unit -> map;
    }.

  Definition locals_object : debug_locals :=
    mk_debug_locals (fun (_:map) => tt) (fun (_:unit) => (Maps.empty : map)).

  Definition update_locals_ref {E B} `{FailureE -< E} [T] (e : LocalE T) : stateT map (ctree E B) unit :=
    fun gs => ret (gs,locals_object.(locals_set) gs).

  Definition handle_local_debug {E B} `{FailureE -< E} : LocalE ~> stateT map (ctree E B) :=
    fun _ e =>
      (res <- handle_local e;;
      update_locals_ref e;;
      ret res)%monad.

  Open Scope monad_scope.
  Section PARAMS.
    Variable (E F G B : Type -> Type).
    Context `{FailureE -< G}.
    Abbreviation Effin := (E +' F +' LocalE +' G).
    Abbreviation Effout := (E +' F +' G).

    Definition E_trigger {M} : forall R, E R -> (stateT M (ctree Effout B) R) :=
      fun R e m => r <- trigger e ;; ret (m, r).

    Definition F_trigger {M} : forall R, F R -> (stateT M (ctree Effout B) R) :=
      fun R e m => r <- trigger e ;; ret (m, r).

    Definition G_trigger {M} : forall R , G R -> (stateT M (ctree Effout B) R) :=
      fun R e m => r <- trigger e ;; ret (m, r).

    Definition interp_local_h := (case_ E_trigger (case_ F_trigger (case_ handle_local_debug G_trigger))).
    Definition interp_local : ctree Effin B ~> stateT map (ctree Effout B) :=
      interp_state interp_local_h.

    (* The structural lemmas about this interpreter (unfolding on [bind],
       [Ret], [Tau], [Vis], and its [eutt] congruence) were statements about
       itrees.  Their ctree counterparts are instances of the library's
       [interp_state] lemmas (CTree.Interp.FoldStateT), which apply
       directly; they are not restated. *)

  End PARAMS.

End Locals.

