(** * The executable semantics refines the model

    [interp_mcfg_exec] is [interp_mcfg] with its [Draw] choices resolved by
    a scheduler, so it is strongly simulated by it: every behaviour of the
    executable semantics is a behaviour of the model.

    This file depends on [CTree.Interp.Refine], which the ctree library
    compiles with [Unset Universe Checking]; requiring it with universe
    checking on fails.  So universe checking is off here too.  The
    definitions this theorem is about are universe-checked (see
    Utils/CTreeUtil.v). *)

Unset Universe Checking.

From CTree Require Import
  CTree
  Eq
  Eq.Main.SSim
  Interp.Fold
  Interp.Refine.

From Vellvm Require Import
  Utils
  Syntax
  Params
  Semantics.EOU
  Semantics.DynamicValues
  Semantics.LLVMEvents
  Semantics.Handlers
  Semantics.InterpretationStack.

Import SSimNotations.

Section withParams.
  Context {Pa : Params}.

  (** The scheduler answers each choice with one of its branches, or not
      at all. *)
  Lemma draw_default_ssim {E} Z (c : DrawB Z) :
    (draw_default c : ctree E void1 Z) ≲ (branch c : ctree E DrawB Z).
  Proof.
    destruct c as [dt]. cbn.
    destruct (default_dvalue_of_dtyp dt) as [s | s | s | v];
      try apply ssim_stuck.
    eapply ssim_br_r with (x := v).
    now apply ssim_ret.
  Qed.

  Theorem refine_draw_ssim {E R} (t : ctree E DrawB R) :
    refine_draw t ≲ t.
  Proof.
    apply refine_ctree_ssim. intros. apply draw_default_ssim.
  Qed.

  Theorem interp_mcfg_exec_refines {R} (t : MCFGtop R) s :
    interp_mcfg_exec t s ≲ interp_mcfg t s.
  Proof.
    apply refine_draw_ssim.
  Qed.

End withParams.
