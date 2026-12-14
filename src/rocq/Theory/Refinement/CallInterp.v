(** * The calls, after the state is interpreted

    The model ties the knot of the calls first ([denote_mcfg]) and
    interprets the state afterwards ([interp_mcfg]).  The other order:
    interpret the state of each body, leaving its calls in the tree with
    the state they are made in ([interp_cfg]), and tie the knot of these
    stateful calls.  The two agree, up to strong bisimulation.

    So a refinement between two bodies stated after [interp_cfg], where
    the states of the two sides are visible and may differ, is a statement
    about the model.  The facts that are not about LLVM IR are in
    CTree.Interp.StatefulRecursion. *)

From ITree Require Import
  Basics.Basics.

From CTree Require Import
  CTree
  Eq
  Interp.Fold
  Interp.FoldStateT
  Interp.WSimInterp
  Interp.WSimRec
  Interp.StatefulRecursion.

From Vellvm Require Import
  Utils
  Syntax
  Params
  Semantics.DynamicValues
  Semantics.LLVMEvents
  Semantics.Handlers
  Semantics.Denotation
  Semantics.InterpretationStack
  Theory.Refinement.InterpRefinement.

Section withParams.
  Context {Pa : Params} {Ob : ExtObs}.

  (** The bodies of the stateful calls: the body of the call, run from
      the state the call is made in. *)
  Definition call_bodyS (fundefs : fn_table function_denotation) :
    callS FusedS CallE ~> CFGbot :=
    ctxS (ctxI (call_body fundefs) intrinsics_h) stepping_h.

  Lemma call_bodyS_eq fundefs {T} (d : CallE T) σ :
    call_bodyS fundefs (CallS σ d) = interp_cfg (call_body fundefs d) σ.
  Proof. reflexivity. Qed.

  Theorem interp_mcfg_denote_mcfg fundefs dt fv args σ :
    interp_mcfg (denote_mcfg fundefs dt fv args) σ
      ≃ mrecS (call_bodyS fundefs) (CallS σ (Call dt CC_Ccc fv args)).
  Proof.
    change (interp_mcfg (denote_mcfg fundefs dt fv args) σ)
      with (interp_state stepping_h
              (interp intrinsics_h
                 (mrecS (call_body fundefs) (Call dt CC_Ccc fv args))) σ).
    rewrite (interp_mrecS_knot (call_body fundefs) intrinsics_h).
    unfold call_bodyS.
    apply (interp_state_mrecS (ctxI (call_body fundefs) intrinsics_h) stepping_h).
  Qed.

End withParams.
