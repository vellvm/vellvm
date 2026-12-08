(** * P6a: the dominator sets computed by [dominators] are exact. *)

From Stdlib Require Import List String Bool PArith Arith Lia.
From Stdlib Require Import FSets.FMapPositive MSets.MSetPositive.
From Vellvm.Codegen Require Import Lib.Res Sem.FunSem IR.MIR Analysis.Dom.
Import ListNotations.

Module PS := PositiveSet.
Module PM := PositiveMap.

(** ** Generic facts about the finite-map / finite-set helpers. *)

Lemma set_of_In (l : list positive) x : PS.In x (set_of l) <-> In x l.
Proof.
  unfold set_of.
  enough (forall s, PS.In x (fold_left (fun s y => PS.add y s) l s) <-> PS.In x s \/ In x l)
    by (rewrite H; split; [intros [H1|H1]; [inversion H1|auto]|auto]).
  induction l as [|y l IH]; intros s; simpl.
  - tauto.
  - rewrite IH, PS.add_spec. intuition (subst; auto).
Qed.

Lemma find_fold_add {A} (h : positive -> A) (l : list positive) (m : PM.tree A) b :
  PM.find b (fold_left (fun acc k => PM.add k (h k) acc) l m) =
  if existsb (Pos.eqb b) l then Some (h b) else PM.find b m.
Proof.
  revert m; induction l as [|k l IH]; intros m; simpl; [reflexivity|].
  rewrite IH. destruct (Pos.eqb b k) eqn:E; simpl.
  - apply Pos.eqb_eq in E; subst. destruct existsb; [reflexivity|]. apply PM.gss.
  - destruct existsb; [reflexivity|]. rewrite PM.gso; [reflexivity|].
    intros ->; rewrite Pos.eqb_refl in E; discriminate.
Qed.

Lemma existsb_eqb_In (b : positive) l : existsb (Pos.eqb b) l = true <-> In b l.
Proof.
  rewrite existsb_exists. split.
  - intros [x [H E]]. apply Pos.eqb_eq in E; subst; auto.
  - intros H; exists b; rewrite Pos.eqb_refl; auto.
Qed.

Lemma inter_fold_In {A} (g : A -> PS.t) (ps : list A) s0 a :
  PS.In a (fold_left (fun s q => PS.inter s (g q)) ps s0) <->
  PS.In a s0 /\ forall q, In q ps -> PS.In a (g q).
Proof.
  revert s0; induction ps as [|q ps IH]; intros s0; simpl.
  - intuition.
  - rewrite IH, PS.inter_spec. intuition (subst; auto).
Qed.

Section DomProof.
  Context {opc R : Type} (f : mfun opc R).

  Lemma block_ids_spec b : In b (block_ids f) <-> exists blk, PM.find b (mf_blocks f) = Some blk.
  Proof.
    unfold block_ids. rewrite in_map_iff. split.
    - intros [[k blk] [<- H]]. exists blk. now apply PM.elements_complete.
    - intros [blk H]. exists (b, blk). split; [reflexivity|]. now apply PM.elements_correct.
  Qed.

  (** ** Paths in the control-flow graph. *)

  Definition edge (x y : bid) : Prop :=
    exists blk, PM.find x (mf_blocks f) = Some blk /\ In y (mterm_succs (mb_term blk)).

  (** [cfg_path x l y]: [l] lists the blocks visited from [x] to [y], both included. *)
  Inductive cfg_path : bid -> list bid -> bid -> Prop :=
  | path_nil x : cfg_path x [x] x
  | path_cons x y z l : edge x y -> cfg_path y l z -> cfg_path x (x :: l) z.

  Definition reachable (b : bid) : Prop := exists l, cfg_path (mf_entry f) l b.

  (** [a] dominates [b]: every path from the entry to [b] passes through [a]. *)
  Definition dom_path (a b : bid) : Prop := forall l, cfg_path (mf_entry f) l b -> In a l.

  Lemma preds_spec x y : In x (preds f y) <-> edge x y.
  Proof.
    unfold preds, fun_blocks, edge. rewrite in_map_iff. split.
    - intros [[k blk] [<- H]]. apply filter_In in H as [H1 H2].
      exists blk. split; [now apply PM.elements_complete|]. now apply existsb_eqb_In.
    - intros [blk [H1 H2]]. exists (x, blk). split; [reflexivity|].
      apply filter_In. split; [now apply PM.elements_correct|]. now apply existsb_eqb_In.
  Qed.

  Lemma path_head x l z : cfg_path x l z -> In x l.
  Proof. destruct 1; simpl; auto. Qed.

  Lemma path_tail x l z : cfg_path x l z -> In z l.
  Proof. induction 1; simpl; auto. Qed.

  Lemma path_snoc x l y z : cfg_path x l y -> edge y z -> cfg_path x (l ++ [z]) z.
  Proof.
    induction 1; intros E; simpl.
    - econstructor; [eauto|constructor].
    - econstructor; eauto.
  Qed.

  Lemma path_last x l z : cfg_path x l z -> x <> z -> exists w l', edge w z /\ cfg_path x l' w.
  Proof.
    induction 1 as [|x y z l E P IH]; intros Hne; [congruence|].
    destruct (Pos.eq_dec y z) as [->|Hyz].
    - exists x, [x]. split; [auto|constructor].
    - destruct (IH Hyz) as (w & l' & E' & P'). exists w, (x :: l'). split; [auto|econstructor; eauto].
  Qed.

  Lemma edge_block x y : edge x y -> In x (block_ids f).
  Proof. intros [blk [H _]]. apply block_ids_spec; eauto. Qed.

  Lemma path_blocks x l z : cfg_path x l z -> In z (block_ids f) -> forall y, In y l -> In y (block_ids f).
  Proof.
    induction 1 as [|x y z l E P IH]; intros Hz w Hw; simpl in Hw.
    - destruct Hw as [<-|[]]; auto.
    - destruct Hw as [<-|Hw]; [eapply edge_block; eauto|auto].
  Qed.

  Lemma dom_path_refl b : dom_path b b.
  Proof. intros l P. eapply path_tail; eauto. Qed.

  Lemma dom_path_entry a : dom_path a (mf_entry f) -> a = mf_entry f.
  Proof. intros H. specialize (H _ (path_nil _)). destruct H as [->|[]]; auto. Qed.

  Lemma dom_path_pred a b q : a <> b -> edge q b -> dom_path a b -> dom_path a q.
  Proof.
    intros Hne E H l P. specialize (H _ (path_snoc _ _ _ _ P E)).
    apply in_app_or in H as [H|[H|[]]]; [auto|congruence].
  Qed.

  (** ** The computed sets. *)

  Lemma dget_dom_step all D b :
    In b (block_ids f) ->
    dget (dom_step f all D) b =
      if Pos.eqb b (mf_entry f) then PS.singleton b
      else PS.add b (match preds f b with
                     | [] => PS.empty
                     | p :: ps => fold_left (fun s q => PS.inter s (dget D q)) ps (dget D p)
                     end).
  Proof.
    intros Hb. unfold dget at 1, dom_step.
    rewrite (find_fold_add (fun b => if Pos.eqb b (mf_entry f) then PS.singleton b else
      PS.add b (match preds f b with
                | [] => PS.empty
                | p :: ps => fold_left (fun s q => PS.inter s (dget D q)) ps (dget D p) end))).
    apply existsb_eqb_In in Hb. now rewrite Hb.
  Qed.

  Lemma In_preds_fold a b D :
    PS.In a (match preds f b with
             | [] => PS.empty
             | p :: ps => fold_left (fun s q => PS.inter s (dget D q)) ps (dget D p) end) <->
    preds f b <> [] /\ forall q, edge q b -> PS.In a (dget D q).
  Proof.
    setoid_rewrite <- preds_spec. destruct (preds f b) as [|p ps].
    - split; [intros H; inversion H|intros [H _]; congruence].
    - rewrite inter_fold_In. simpl. split.
      + intros [H1 H2]. split; [congruence|]. intros q [<-|Hq]; auto.
      + intros [_ H]. auto.
  Qed.

  Section Exact.
    Hypothesis all_reach : forall b, In b (block_ids f) -> reachable b.

    Definition dom_inv (D : domset) : Prop :=
      forall b a, In b (block_ids f) -> dom_path a b -> PS.In a (dget D b).

    Lemma dom_inv_step all D : dom_inv D -> dom_inv (dom_step f all D).
    Proof.
      intros Inv b a Hb Ha. rewrite dget_dom_step by auto.
      destruct (Pos.eqb_spec b (mf_entry f)) as [->|Hne].
      - apply dom_path_entry in Ha; subst. now apply PS.singleton_spec.
      - apply PS.add_spec. destruct (Pos.eq_dec a b) as [->|Hab]; [auto|right].
        apply In_preds_fold. destruct (all_reach b Hb) as [l P].
        destruct (path_last _ _ _ P (not_eq_sym Hne)) as (w & l' & E & _). split.
        + intros Hn. apply (proj2 (preds_spec w b)) in E. rewrite Hn in E. inversion E.
        + intros q Eq. apply Inv; [eapply edge_block; eauto|]. eapply dom_path_pred; eauto.
    Qed.

    Lemma dom_inv_init :
      dom_inv (fold_left (fun acc b => PM.add b (if Pos.eqb b (mf_entry f) then PS.singleton b
                                                   else set_of (block_ids f)) acc)
                 (block_ids f) (PM.empty _)).
    Proof.
      intros b a Hb Ha. unfold dget.
      rewrite (find_fold_add (fun b => if Pos.eqb b (mf_entry f) then PS.singleton b
                                       else set_of (block_ids f))).
      apply existsb_eqb_In in Hb as Hb'. rewrite Hb'.
      destruct (Pos.eqb_spec b (mf_entry f)) as [->|Hne].
      - apply dom_path_entry in Ha; subst. now apply PS.singleton_spec.
      - apply set_of_In. destruct (all_reach b Hb) as [l P].
        eapply path_blocks; eauto.
    Qed.

    Lemma dom_iter_spec fuel all D D' :
      dom_iter fuel f all D = OK D' -> dom_inv D ->
      dom_inv D' /\ dom_eq f D' (dom_step f all D') = true.
    Proof.
      revert D; induction fuel as [|fuel IH]; intros D H Inv; simpl in H; [discriminate|].
      destruct (dom_eq f D (dom_step f all D)) eqn:E.
      - injection H as <-. auto.
      - eapply IH; eauto. now apply dom_inv_step.
    Qed.

    Lemma dom_fix_sound all D :
      dom_eq f D (dom_step f all D) = true ->
      forall a x l z, cfg_path x l z -> In z (block_ids f) -> ~ In a l ->
        ~ PS.In a (dget D x) -> ~ PS.In a (dget D z).
    Proof.
      intros Hfix a. unfold dom_eq in Hfix. rewrite forallb_forall in Hfix.
      induction 1 as [|x y z l E P IH]; intros Hz Hal Hx; [auto|].
      apply IH; auto; [intros H; apply Hal; right; auto|].
      assert (Hy : In y (block_ids f)) by (eapply path_blocks; eauto using path_head).
      assert (Hay : a <> y) by (intros ->; apply Hal; right; eapply path_head; eauto).
      specialize (Hfix y Hy). apply PS.equal_spec in Hfix. rewrite (Hfix a).
      rewrite dget_dom_step by auto.
      destruct (Pos.eqb_spec y (mf_entry f)).
      - rewrite PS.singleton_spec. auto.
      - rewrite PS.add_spec, In_preds_fold. intros [H|[_ H]]; [auto|]. apply Hx, H, E.
    Qed.

    Theorem dominators_exact D :
      dominators f = OK D ->
      forall a b, In b (block_ids f) -> (PS.In a (dget D b) <-> dom_path a b).
    Proof.
      unfold dominators. intros H.
      destruct (dom_iter_spec _ _ _ _ H dom_inv_init) as [Inv Hfix].
      intros a b Hb. split; [|auto].
      intros Ha l P. destruct (in_dec Pos.eq_dec a l) as [|Hn]; [auto|exfalso].
      refine (dom_fix_sound _ _ Hfix a _ _ _ P Hb Hn _ Ha).
      assert (He : In (mf_entry f) (block_ids f)) by (eapply path_blocks; eauto using path_head).
      unfold dom_eq in Hfix. rewrite forallb_forall in Hfix.
      specialize (Hfix _ He). apply PS.equal_spec in Hfix. rewrite (Hfix a).
      rewrite dget_dom_step, Pos.eqb_refl, PS.singleton_spec by auto.
      intros ->. apply Hn. eapply path_head; eauto.
    Qed.

    Corollary dominates_exact D :
      dominators f = OK D ->
      forall a b, In b (block_ids f) -> (dominates D a b = true <-> dom_path a b).
    Proof.
      intros H a b Hb. unfold dominates. rewrite PS.mem_spec. now apply dominators_exact.
    Qed.
  End Exact.
End DomProof.
