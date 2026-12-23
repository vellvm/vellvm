(** * Examples of refinement *)

From Stdlib Require Import Program.Equality List String.

From CTree Require Import
  CTree
  Eq
  Eq.WSim
  Interp.Fold
  Interp.WSimInterp.

From ITree Require Import
  Basics.Basics.

From ExtLib Require Import
  Structures.Monads.

From Vellvm Require Import
  Utils
  Syntax
  Syntax.ScopeTheory
  Params
  Semantics.DynamicValues
  Semantics.LLVMEvents
  Semantics.Attributes
  Semantics.Handlers
  Semantics.Denotation
  Semantics.InterpretationStack
  Theory.Refinement.InterpRefinement Theory.WSimK.WSimK.

From CTree Require Import
  Eq.IterSFacts.

Import ListNotations.
Import MonadNotation.

Ltac norm :=
  repeat ((setoid_rewrite Equ.bind_bind || setoid_rewrite Equ.bind_ret_l
           || setoid_rewrite Equ.bind_step);
          cbn -[denote_ocfg_map]).

Ltac dec :=
  match goal with
  | |- context [if ?d then true else false] => destruct d as [e | n]
  end.

Section Unfold.
  Context {Pa : Params} {Ob : ExtObs}.
  Lemma denote_ocfg_map_unfold (bmap : rmap (block dtyp)) varg from src :
    denote_ocfg_map bmap varg (from, src)
    ≅ CTree.bind
        (match RM.find src bmap with
         | None => Ret (inr (inl (from, src)))
         | Some block_src =>
             CTree.bind (denote_block block_src from varg)
               (fun bd => match bd with
                       | inr dv => Ret (inr (inr dv))
                       | inl bid_target => Ret (inl (src, bid_target))
                       end)
         end)
        (fun lr => match lr with
                | inl l => Step (denote_ocfg_map bmap varg l)
                | inr r => Ret r
                end).
  Proof. unfold denote_ocfg_map. apply unfold_iterS. Qed.

End Unfold.

(** ** A jump is removed

    The source jumps from the block [a] to a block [b] that returns; the
    target returns from [a].  Each refines the other: the refinement is
    weak in silent steps, and a jump is one. *)
Section JumpRemoved.
  Context {Pa : Params} {Ob : ExtObs}.
  Variables (a b : block_id).
  Variable ps : list (local_id * phi dtyp * list (metadata dtyp)).
  Variable c : code dtyp.
  Variables (iid1 iid2 : instr_id) (md1 md2 : list (metadata dtyp)).
  Variables (dt : dtyp) (op : exp dtyp).

  Definition blkA_jump : block dtyp := mk_block a ps c (iid1, TERM_Br_1 b, md1) None.
  Definition blkB : block dtyp := mk_block b [] [] (iid2, TERM_Ret (dt, op), md2) None.
  Definition blkA_ret : block dtyp := mk_block a ps c (iid2, TERM_Ret (dt, op), md2) None.

  Section Maps.
  Variables bmap1 bmap2 : rmap (block dtyp).
  Variables f1 f2 : cfg dtyp.
  Variable varg : option ptr.
  Hypothesis I1 : init f1 = a.
  Hypothesis I2 : init f2 = a.
  Hypothesis F1a : RM.find a bmap1 = Some blkA_jump.
  Hypothesis F1b : RM.find b bmap1 = Some blkB.
  Hypothesis F2a : RM.find a bmap2 = Some blkA_ret.

  (* the body of the block [a], and the returned value *)
  Definition prefix : CFGtop unit := denote_phis a ps;; denote_code c varg.
  Definition result : CFGtop (dtyp * dvalue) :=
    CTree.bind (denote_exp' (Some dt) op) (fun dv => Ret (dt, dv)).

  Lemma eq_ret :
    denote_cfg_map bmap2 f2 varg ≅ CTree.bind prefix (fun _ => result).
  Proof.
    unfold denote_cfg_map, prefix, result. rewrite I2.
    rewrite denote_ocfg_map_unfold, F2a. cbn -[denote_ocfg_map].
    norm. reflexivity.
  Qed.

  Lemma eq_b :
    denote_ocfg_map bmap1 varg (a, b)
    ≅ CTree.bind (denote_exp' (Some dt) op) (fun dv => Ret (inr (dt, dv))).
  Proof.
    rewrite denote_ocfg_map_unfold, F1b. cbn -[denote_ocfg_map].
    norm. reflexivity.
  Qed.

  Lemma eq_jump :
    denote_cfg_map bmap1 f1 varg ≅ CTree.bind prefix (fun _ => Step result).
  Proof.
    unfold denote_cfg_map, prefix, result. rewrite I1.
    rewrite denote_ocfg_map_unfold, F1a. cbn -[denote_ocfg_map].
    norm. setoid_rewrite eq_b. norm. reflexivity.
  Qed.

  (** Removing the jump: the target takes one silent step less. *)
  Theorem jump_removed :
    refine_cfg eq (denote_cfg_map bmap2 f2 varg) (denote_cfg_map bmap1 f1 varg).
  Proof.
    unfold refine_cfg, wsim_unit.
    eapply wsimK_Seq_l; unit_ord; [apply equ_Seq_active; symmetry; apply eq_ret |].
    eapply wsimK_Seq_r; unit_ord; [apply equ_Seq_active; symmetry; apply eq_jump |].
    unit_bind eq; [| apply wsim_Lvrel_refl_upd; intros ?; reflexivity].
    intros [] [] ? <-. apply wsimK_step_r; unit_ord.
    apply refine_cfg_refl. intros ?; reflexivity.
  Qed.

  (** Adding it: one more. *)
  Theorem jump_added :
    refine_cfg eq (denote_cfg_map bmap1 f1 varg) (denote_cfg_map bmap2 f2 varg).
  Proof.
    unfold refine_cfg, wsim_unit.
    eapply wsimK_Seq_l; unit_ord; [apply equ_Seq_active; symmetry; apply eq_jump |].
    eapply wsimK_Seq_r; unit_ord; [apply equ_Seq_active; symmetry; apply eq_ret |].
    unit_bind eq; [| apply wsim_Lvrel_refl_upd; intros ?; reflexivity].
    intros [] [] ? <-. apply wsimK_step_l; unit_ord.
    apply refine_cfg_refl. intros ?; reflexivity.
  Qed.

  End Maps.

  (** The same for two functions, and for two programs that differ by
      this function. *)
  Hypothesis NE : a <> b.
  Variable proto : declaration dtyp.
  Variable params : list local_id.
  Variable cargs : list raw_id.

  Definition cfg_jump : cfg dtyp := mkCFG a [blkA_jump; blkB] cargs.
  Definition cfg_ret : cfg dtyp := mkCFG a [blkA_ret] cargs.
  Definition df_jump : definition dtyp (cfg dtyp) := mk_definition proto params cfg_jump.
  Definition df_ret : definition dtyp (cfg dtyp) := mk_definition proto params cfg_ret.

  Lemma find_jump_a : RM.find a (ocfg_map [blkA_jump; blkB]) = Some blkA_jump.
  Proof.
    rewrite ocfg_map_find_block. unfold find_block. cbn.
    dec; [reflexivity | now elim n].
  Qed.

  Lemma find_jump_b : RM.find b (ocfg_map [blkA_jump; blkB]) = Some blkB.
  Proof.
    rewrite ocfg_map_find_block. unfold find_block. cbn.
    dec; [now elim NE |]. clear n. cbn.
    dec; [reflexivity | now elim n].
  Qed.

  Lemma find_ret_a : RM.find a (ocfg_map [blkA_ret]) = Some blkA_ret.
  Proof.
    rewrite ocfg_map_find_block. unfold find_block. cbn.
    dec; [reflexivity | now elim n].
  Qed.

  Theorem fn_jump_removed :
    fd_refine (denote_function df_ret) (denote_function df_jump).
  Proof.
    apply denote_function_mono; [reflexivity | reflexivity |].
    intros varg.
    exact (jump_removed _ _ cfg_jump cfg_ret (Some varg) eq_refl eq_refl
             find_jump_a find_jump_b find_ret_a).
  Qed.

  Theorem fn_jump_added :
    fd_refine (denote_function df_jump) (denote_function df_ret).
  Proof.
    apply denote_function_mono; [reflexivity | reflexivity |].
    intros varg.
    exact (jump_added _ _ cfg_jump cfg_ret (Some varg) eq_refl eq_refl
             find_jump_a find_jump_b find_ret_a).
  Qed.

  Lemma table_refl (l : list (Z * function_denotation)) :
    Forall2 (fun x y => fst x = fst y /\ fd_refine (snd x) (snd y)) l l.
  Proof.
    induction l as [| x l IH]; constructor; [| exact IH].
    split; [reflexivity |].
    intros ? ? ?. apply refine_cfg_refl. intros ?; reflexivity.
  Qed.

  (** The models of two programs that differ by this function, run from
      the same state: the program without the jump refines the program
      with it. *)
  Theorem model_jump_removed z rest dt' fv args σ :
    refine_bot (res_rel eq)
      (interp_mcfg
         (denote_mcfg (fn_table_of_list ((z, denote_function df_ret) :: rest))
            dt' fv args) σ)
      (interp_mcfg
         (denote_mcfg (fn_table_of_list ((z, denote_function df_jump) :: rest))
            dt' fv args) σ).
  Proof.
    apply model_mono, table_refine_of_list. constructor; [| apply table_refl].
    split; [reflexivity | apply fn_jump_removed].
  Qed.

End JumpRemoved.

(** ** Undefined behaviour in the source

    A source whose entry block is [unreachable] is refined by every
    target. *)
Section Unreachable.
  Context {Pa : Params} {Ob : ExtObs}.
  Variable a : block_id.
  Variables (iid : instr_id) (md : list (metadata dtyp)).
  Variable bmap : rmap (block dtyp).
  Variable f : cfg dtyp.
  Variable varg : option ptr.
  Hypothesis If : init f = a.
  Hypothesis Fa :
    RM.find a bmap = Some (mk_block a [] [] (iid, TERM_Unreachable, md) None).

  Lemma reaches_ub_bind {X Y} (t : CFGtop X) (k : X -> CFGtop Y) :
    reaches_ub ub_cfg (@no_ang CFGEtop) (Active t) ->
    reaches_ub ub_cfg (@no_ang CFGEtop) (Active (CTree.bind t k)).
  Proof.
    intros H.
    change (reaches_ub ub_cfg (@no_ang CFGEtop) (WBisim.bindS (Active t) k)).
    now apply reaches_ub_bindS.
  Qed.

  Definition blkU : block dtyp :=
    mk_block a [] [] (iid, TERM_Unreachable, md) None.

  Lemma eq_unreachable from :
    denote_block blkU from varg ≅ denote_terminator (iid, TERM_Unreachable, md).
  Proof. unfold denote_block. cbn. norm. reflexivity. Qed.

  Theorem unreachable_refined (RR : rel (dtyp * dvalue) (dtyp * dvalue)) (t : CFGtop (dtyp * dvalue)) :
    refine_cfg RR t (denote_cfg_map bmap f varg).
  Proof.
    unfold refine_cfg, wsim_unit. apply wsimK_ub; unit_ord.
    unfold denote_cfg_map. rewrite If.
    apply reaches_ub_bind.
    eapply reaches_ub_Seq;
      [apply equ_Seq_active; symmetry; apply denote_ocfg_map_unfold |].
    rewrite Fa. apply reaches_ub_bind, reaches_ub_bind.
    eapply reaches_ub_Seq;
      [apply equ_Seq_active; symmetry; apply eq_unreachable |].
    cbn. unfold raiseUB, trigger_cast'.
    apply reaches_ub_vis. exact I.
  Qed.

End Unreachable.
