(* begin hide *)
From Stdlib Require Import
  Morphisms.

From ExtLib Require Import
  Programming.Eqv
  Data.String.

From Vellvm Require Import
  Utils
  Utils.Assoc
  Syntax
  Params
  Semantics.LLVMEvents
  Semantics.DynamicValues
  Semantics.IntrinsicsDefinitions.

From ITree Require Import
  Basics.CategoryOps.

From CTree Require Import
  CTree
  Interp.Fold.
(* end hide *)

(** * Handler for intrinsics

   LLVM _intrinsic_ functions are used like ordinary function calls, but
   they have a special interpretation.

     - any global identifier that starts with the prefix "llvm." is
       considered to be an intrinsic function

     - intrinsic functions must be delared in the global scope (to ascribe them types)

     - it is _illegal_ to take the address of an intrinsic function (they do not
       always map directly to external functions, e.g. arithmetic intrinsics may
       be lowered directly to in-lined assembly on platforms that support the
       operations natively.

   As a consequence of the above, it is possible to _statically_ determine
   that a call is an invocation of an intrinsic by looking for instructions
   of the form:
        call t @llvm._ (args...)
*)


(* (Pure) Intrinsics -------------------------------------------------------- *)

(* The intrinsics interpreter looks for Calls to intrinsics defined by its
   argument and runs their semantic function, raising an error in case of
   exception.  Unknown Calls (either to other intrinsics or external calls) are
   passed through unchanged.
*)
Section Intrinsics.
  Context {Pa : Params}.
  Context {E B : Type -> Type} `{FailureE -< E} `{UBE -< E} `{OOME -< E} `{MemoryE -< E} `{IntrinsicE -< E}.

  Definition handle_intrinsics :
    IntrinsicE ~> ctree E B :=
    fun X (e : IntrinsicE X) =>
      match e in IntrinsicE Y return X = Y -> ctree E B Y with
      | Intrinsic t fname args varargs =>
          match named_intrinsic_semantics t fname with
          | Some f => fun pf => f (List.map snd args) varargs
          | None => fun pf => (eq_rect X (fun a => ctree E B a) (trigger e)) _ pf
          end
      end eq_refl.

End Intrinsics.

Section PARAMS.
  Context {Pa : Params}.
  Variable (E F B : Type -> Type).
  Context `{MemoryE -< F} `{FailureE -< F} `{UBE -< F} `{OOME -< F} `{LLVMExcE -< F}.
  Abbreviation Eff := (E +' IntrinsicE +' F).

  Definition E_trigger : E ~> ctree Eff B := fun _ e => trigger e.
  Definition F_trigger : F ~> ctree Eff B := fun _ e => trigger e.

  Definition interp_intrinsics_h : Eff ~> ctree Eff B :=
    fun _ e =>
      match e with
      | inl1 e => E_trigger e
      | inr1 (inl1 e) => handle_intrinsics e
      | inr1 (inr1 e) => F_trigger e
      end.

  Definition interp_intrinsics : ctree Eff B ~> ctree Eff B :=
    interp (fun T e => CTree.bind (interp_intrinsics_h e) (fun x : T => Step (Ret x))).

  (* The structural lemmas about this interpreter (unfolding on [bind],
     [Ret], [Tau], [Vis], and its [eutt] congruence) were statements about
     itrees.  Their ctree counterparts are instances of the library's
     [interp] lemmas (CTree.Interp.FoldCTree); they are to be restated
     with the theory (see notes/ctrees-port.md). *)

End PARAMS.

