(** * Infinite to finite: the denotation

    The two denotations of one program are related.  This file goes
    top down: the control structure first (blocks, the loop of the
    jumps, the function body), each from the refinement of its parts.
    The leaves (expressions, instructions, terminators) are hypotheses
    here until they are proved. *)

From Stdlib Require Import Program.Equality List String ZArith.

From CTree Require Import
  CTree
  Eq
  Eq.WSim
  Interp.Fold
  Interp.Recursion
  Interp.WSimInterp
  Interp.WSimRec.

From ITree Require Import
  Basics.Basics.

From Vellvm Require Import
  Utils
  Syntax
  Params
  EOU
  Implementations.DataLayout
  Implementations.ParamsV
  Semantics.DynamicValues
  Semantics.LLVMEvents
  Semantics.Handlers
  Semantics.Denotation
  Semantics.InterpretationStack
  Theory.CTree.InterpRefinement
  Theory.CTree.I2FRelations
  Theory.CTree.I2FBasics.

Import ListNotations.

Section I2F.
  Variable dl : data_layout.

  Abbreviation PI := (PInf dl).
  Abbreviation PF := (PFin dl).

  (* what a block returns: the block to jump to, or the returned value *)
  Definition blk_rel : rel (block_id + @dvalue PF) (block_id + @dvalue PI) :=
    sum_rel Logic.eq (@F2I_dvalue dl).

  Definition unit_rel : rel unit unit := fun _ _ => True.

  (** A block, from its phi nodes, its code and its terminator; the
      code, from its instructions. *)
  Section Block.
    Variable v1 : option (@ptr _ (@PTR PF)).
    Variable v2 : option (@ptr _ (@PTR PI)).

    Lemma F2I_denote_code (c : code dtyp) :
      Forall (fun i => F2I_cfg (dl := dl) unit_rel
                      (denote_instr (Pa := PF) i v1) (denote_instr (Pa := PI) i v2)) c ->
      F2I_cfg (dl := dl) unit_rel
        (denote_code (Pa := PF) c v1) (denote_code (Pa := PI) c v2).
    Proof.
      unfold denote_code. induction 1 as [| i c Hi _ IH]; cbn.
      - apply F2I_cfg_ret. exact I.
      - eapply F2I_cfg_bind; [exact Hi |]. intros _ _ _. exact IH.
    Qed.

    Lemma F2I_denote_block (b : block dtyp) from :
      F2I_cfg (dl := dl) unit_rel
        (denote_phis (Pa := PF) from (blk_phis b))
        (denote_phis (Pa := PI) from (blk_phis b)) ->
      F2I_cfg (dl := dl) unit_rel
        (denote_code (Pa := PF) (blk_code b) v1)
        (denote_code (Pa := PI) (blk_code b) v2) ->
      F2I_cfg (dl := dl) blk_rel
        (denote_terminator (Pa := PF) (blk_term b))
        (denote_terminator (Pa := PI) (blk_term b)) ->
      F2I_cfg (dl := dl) blk_rel
        (denote_block (Pa := PF) b from v1) (denote_block (Pa := PI) b from v2).
    Proof.
      intros HP HC HT. unfold denote_block.
      eapply F2I_cfg_bind; [exact HP |]. intros _ _ _.
      eapply F2I_cfg_bind; [exact HC |]. intros _ _ _. exact HT.
    Qed.

  End Block.

  Section Body.
    Variable bmap : rmap (block dtyp).
    Variable v1 : option (@ptr _ (@PTR PF)).
    Variable v2 : option (@ptr _ (@PTR PI)).

    (** The blocks of the function are related, whatever the block they
        are entered from. *)
    Hypothesis H_block : forall b from,
        F2I_cfg (dl := dl) blk_rel
          (denote_block (Pa := PF) b from v1) (denote_block (Pa := PI) b from v2).

    Definition ocfg_rel :
      rel (block_id * block_id + @dvalue PF) (block_id * block_id + @dvalue PI) :=
      sum_rel Logic.eq (@F2I_dvalue dl).

    Theorem F2I_denote_ocfg_map x :
      F2I_cfg (dl := dl) ocfg_rel
        (denote_ocfg_map (Pa := PF) bmap v1 x) (denote_ocfg_map (Pa := PI) bmap v2 x).
    Proof.
      unfold F2I_cfg, denote_ocfg_map.
      eapply wsim_iterS with (Ra := Logic.eq) (Rb := ocfg_rel);
        [auto | | reflexivity].
      intros [from src] ? <-.
      destruct (RM.find src bmap) as [b |].
      - eapply wsim_bind with (SS := blk_rel); [| apply H_block].
        intros [bid | dv] [bid' | dv'] HR; cbn in HR; try contradiction.
        + subst. apply wsim_ret. cbn. reflexivity.
        + apply wsim_ret. cbn. exact HR.
      - apply wsim_ret. cbn. reflexivity.
    Qed.

    Theorem F2I_denote_cfg_map (f : cfg dtyp) :
      F2I_cfg (dl := dl) (@F2I_dvalue dl)
        (denote_cfg_map (Pa := PF) bmap f v1) (denote_cfg_map (Pa := PI) bmap f v2).
    Proof.
      unfold denote_cfg_map.
      eapply F2I_cfg_bind; [apply F2I_denote_ocfg_map |].
      intros [bid | dv] [bid' | dv'] HR; cbn in HR; try contradiction.
      - refine (F2I_cfg_lift (dl := dl) (c := raise_error _) (c' := raise_error _) _).
        constructor.
      - apply F2I_cfg_ret. exact HR.
    Qed.

  End Body.

End I2F.
