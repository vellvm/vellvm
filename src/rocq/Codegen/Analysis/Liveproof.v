(** * P6b: [liveness] computes the least solution of the dataflow equations,
    which is liveness by use-paths (Hack–Goos, Definitions 1–3). *)

From Stdlib Require Import List String Bool PArith Arith Lia.
From Stdlib Require Import FSets.FMapPositive MSets.MSetPositive.
From Vellvm.Codegen Require Import Lib.Res Lib.Lists Sem.FunSem IR.MIR Analysis.Dom Analysis.Live
  Analysis.Domproof.
Import ListNotations.

Lemma find_fold_add_pair {A B} (h : positive -> B -> A) (l : list (positive * B)) (m : PM.tree A) b :
  (forall v1 v2, In (b, v1) l -> In (b, v2) l -> v1 = v2) ->
  PM.find b (fold_left (fun acc '(k, v) => PM.add k (h k v) acc) l m) =
  match find (fun '(k, _) => Pos.eqb k b) l with Some (_, v) => Some (h b v) | None => PM.find b m end.
Proof.
  revert m; induction l as [|[k v] l IH]; intros m U; simpl; [reflexivity|].
  rewrite IH by (intros; apply U; right; auto).
  destruct (Pos.eqb_spec k b) as [->|Hne].
  - destruct (find _ l) as [[k' v']|] eqn:F.
    + apply find_some in F as [F E]. apply Pos.eqb_eq in E; subst.
      f_equal. f_equal. symmetry. apply U; [left|right]; auto.
    + apply PM.gss.
  - destruct (find _ l) as [[k' v']|]; [reflexivity|]. rewrite PM.gso; auto.
Qed.

Section LiveProof.
  Context {opc : Type} (f : mfun opc vreg).

  (** ** Liveness by use-paths.
      [live_at v b i]: there is a path from the point before instruction [i] of block [b]
      ([i] = length of the body: before the terminator) to a use of [v] with no definition
      of [v] on it. A phi argument is used at the end of its predecessor; the phis of a block
      define their targets on entry, so [live_at v b 0] is liveness after the phis. *)
  Inductive live_at (v : vreg) : bid -> nat -> Prop :=
  | la_use b blk i ins : block_of f b = Some blk -> nth_error (mb_body blk) i = Some ins ->
      In v (instr_uses ins) -> live_at v b i
  | la_pass b blk i ins : block_of f b = Some blk -> nth_error (mb_body blk) i = Some ins ->
      ~ In v (instr_defs ins) -> live_at v b (S i) -> live_at v b i
  | la_term b blk : block_of f b = Some blk -> In v (term_uses (mb_term blk)) ->
      live_at v b (List.length (mb_body blk))
  | la_phi b blk s : block_of f b = Some blk -> In s (mterm_succs (mb_term blk)) ->
      PS.In v (phiargs f s b) -> live_at v b (List.length (mb_body blk))
  | la_succ b blk s : block_of f b = Some blk -> In s (mterm_succs (mb_term blk)) ->
      ~ PS.In v (phidefs f s) -> live_at v s 0 -> live_at v b (List.length (mb_body blk)).

  (** Live at the exit of [b] (after its terminator). *)
  Definition live_out_at (v : vreg) (b : bid) : Prop :=
    exists blk s, block_of f b = Some blk /\ In s (mterm_succs (mb_term blk)) /\
      (PS.In v (phiargs f s b) \/ (~ PS.In v (phidefs f s) /\ live_at v s 0)).

  Lemma live_at_block v b i : live_at v b i -> exists blk, block_of f b = Some blk.
  Proof. destruct 1; eauto. Qed.

  (** ** Dataflow equations. *)
  Definition live_solution (L : live_info) : Prop :=
    forall b, PS.Equal (sget (l_out L) b) (live_out_of f (l_in L) b) /\
              PS.Equal (sget (l_in L) b)
                (match block_of f b with Some blk => live_in_of blk (sget (l_out L) b) | None => PS.empty end).

  (** Live set before instruction [i] of a block, given its live-out set. *)
  Definition pos_set (blk : mblock opc vreg) (out : vset) (i : nat) : vset :=
    fold_right transfer (PS.union out (set_of (term_uses (mb_term blk)))) (skipn i (mb_body blk)).

  Lemma skipn_nth_error {A} (l : list A) i x : nth_error l i = Some x -> skipn i l = x :: skipn (S i) l.
  Proof.
    revert i; induction l as [|y l IH]; intros [|i] H; simpl in *; try discriminate.
    - congruence.
    - apply IH in H. rewrite H. destruct i; reflexivity.
  Qed.

  Lemma pos_set_step blk out i ins : nth_error (mb_body blk) i = Some ins ->
    pos_set blk out i = transfer ins (pos_set blk out (S i)).
  Proof. intros H. unfold pos_set. now rewrite (skipn_nth_error _ _ _ H). Qed.

  Lemma pos_set_len blk out :
    pos_set blk out (List.length (mb_body blk)) = PS.union out (set_of (term_uses (mb_term blk))).
  Proof. unfold pos_set. now rewrite skipn_all. Qed.

  Lemma transfer_In (ins : minstr opc vreg) s v :
    PS.In v (transfer ins s) <-> In v (instr_uses ins) \/ (PS.In v s /\ ~ In v (instr_defs ins)).
  Proof. unfold transfer. rewrite PS.union_spec, PS.diff_spec, !set_of_In. tauto. Qed.

  Lemma live_out_of_In Lin b v :
    PS.In v (live_out_of f Lin b) <->
    exists blk s, block_of f b = Some blk /\ In s (mterm_succs (mb_term blk)) /\
      (PS.In v (phiargs f s b) \/ (~ PS.In v (phidefs f s) /\ PS.In v (sget Lin s))).
  Proof.
    unfold live_out_of. destruct (block_of f b) as [blk|].
    - enough (forall acc, PS.In v (fold_left (fun acc s => PS.union acc
                (PS.union (PS.diff (sget Lin s) (phidefs f s)) (phiargs f s b))) (mterm_succs (mb_term blk)) acc)
              <-> PS.In v acc \/ exists s, In s (mterm_succs (mb_term blk)) /\
                  (PS.In v (phiargs f s b) \/ (~ PS.In v (phidefs f s) /\ PS.In v (sget Lin s)))) as ->.
      { split.
        - intros [H|[s H]]; [inversion H|]. exists blk, s. tauto.
        - intros (blk' & s & E & H). injection E as <-. right. eauto. }
      induction (mterm_succs (mb_term blk)) as [|s l IH]; intros acc; simpl.
      + split; [auto|intros [H|[? [[] _]]]; auto].
      + rewrite IH, !PS.union_spec, PS.diff_spec. split.
        * intros [[H|H]|[s' [Hs H]]]; eauto. right. exists s. tauto.
        * intros [H|[s' [[<-|Hs] H]]]; [auto|left; right; tauto|right; eauto].
    - split; [intros H; inversion H|intros (? & ? & ? & _); discriminate].
  Qed.

  (** Any solution contains the path liveness. *)
  Lemma solution_complete L : live_solution L ->
    forall v b i, live_at v b i -> forall blk, block_of f b = Some blk -> PS.In v (pos_set blk (sget (l_out L) b) i).
  Proof.
    intros HL v. induction 1 as [b blk i ins B N U|b blk i ins B N D _ IH|b blk B U|b blk s B S P|b blk s B S P Ls IH];
      intros blk' B'; rewrite B' in B; injection B as <-.
    - rewrite (pos_set_step _ _ _ _ N), transfer_In. auto.
    - rewrite (pos_set_step _ _ _ _ N), transfer_In. right. eauto.
    - rewrite pos_set_len, PS.union_spec, set_of_In. auto.
    - rewrite pos_set_len, PS.union_spec. left.
      rewrite (proj1 (HL b) v), live_out_of_In. eauto 7.
    - rewrite pos_set_len, PS.union_spec. left.
      destruct (live_at_block _ _ _ Ls) as [blks Bs].
      rewrite (proj1 (HL b) v), live_out_of_In. exists blk', s. do 2 (split; [auto|]). right. split; [auto|].
      rewrite (proj2 (HL s) v), Bs. now apply IH.
  Qed.

  Lemma pos_set_sound v b blk out : block_of f b = Some blk ->
    (PS.In v out -> live_out_at v b) ->
    forall i, i <= List.length (mb_body blk) -> PS.In v (pos_set blk out i) -> live_at v b i.
  Proof.
    intros B Hout.
    enough (forall k i, i + k = List.length (mb_body blk) -> PS.In v (pos_set blk out i) -> live_at v b i)
      by (intros i Hi; apply (H (List.length (mb_body blk) - i)); lia).
    induction k as [|k IH]; intros i Hi H.
    - rewrite Nat.add_0_r in Hi. subst. rewrite pos_set_len, PS.union_spec, set_of_In in H.
      destruct H as [H|H]; [|eapply la_term; eauto].
      destruct (Hout H) as (blk' & s & B' & S & [P|[P Q]]); rewrite B in B'; injection B' as <-.
      + eapply la_phi; eauto.
      + eapply la_succ; eauto.
    - destruct (nth_error (mb_body blk) i) as [ins|] eqn:N.
      2:{ apply nth_error_None in N. lia. }
      rewrite (pos_set_step _ _ _ _ N), transfer_In in H. destruct H as [H|[H D]].
      + eapply la_use; eauto.
      + eapply la_pass; eauto. apply IH; [lia|auto].
  Qed.

  (** ** The iteration. *)

  Definition live_inv (L : live_info) : Prop :=
    (forall b v, PS.In v (sget (l_in L) b) -> live_at v b 0) /\
    (forall b v, PS.In v (sget (l_out L) b) -> live_out_at v b).

  Lemma sget_outs Lin b :
    sget (fold_left (fun acc b => PM.add b (live_out_of f Lin b) acc) (block_ids f) (PM.empty _)) b =
    live_out_of f Lin b.
  Proof.
    unfold sget. rewrite (find_fold_add (fun b => live_out_of f Lin b)).
    destruct existsb eqn:E; [reflexivity|]. rewrite PM.gempty.
    unfold live_out_of. destruct (block_of f b) eqn:B; [|reflexivity].
    exfalso. assert (In b (block_ids f)) as H by (apply block_ids_spec; eauto).
    apply existsb_eqb_In in H. congruence.
  Qed.

  Lemma sget_ins (outs : PM.tree vset) b :
    sget (fold_left (fun acc '(b, blk) => PM.add b (live_in_of blk (sget outs b)) acc)
            (PM.elements (mf_blocks f)) (PM.empty _)) b =
    match block_of f b with Some blk => live_in_of blk (sget outs b) | None => PS.empty end.
  Proof.
    unfold sget at 1. rewrite (find_fold_add_pair (fun b blk => live_in_of blk (sget outs b))).
    2:{ intros v1 v2 H1 H2. apply PM.elements_complete in H1, H2. congruence. }
    unfold block_of. destruct (find _ _) as [[k blk]|] eqn:F.
    - apply find_some in F as [F E]. apply Pos.eqb_eq in E; subst.
      apply PM.elements_complete in F. now rewrite F.
    - rewrite PM.gempty. destruct (PM.find b (mf_blocks f)) as [blk|] eqn:B; [|reflexivity].
      apply PM.elements_correct in B. eapply find_none in B; eauto. simpl in B.
      now rewrite Pos.eqb_refl in B.
  Qed.

  Lemma live_step_out L b : sget (l_out (live_step f L)) b = live_out_of f (l_in L) b.
  Proof. apply sget_outs. Qed.

  Lemma live_step_in L b : sget (l_in (live_step f L)) b =
    match block_of f b with Some blk => live_in_of blk (live_out_of f (l_in L) b) | None => PS.empty end.
  Proof. unfold live_step; simpl. rewrite sget_ins. destruct block_of; [now rewrite sget_outs|reflexivity]. Qed.

  Lemma live_inv_step L : live_inv L -> live_inv (live_step f L).
  Proof.
    intros [Hin _].
    assert (Hout : forall b v, PS.In v (live_out_of f (l_in L) b) -> live_out_at v b).
    { intros b v H. apply live_out_of_In in H as (blk & s & B & S & H).
      exists blk, s. do 2 (split; [auto|]). destruct H as [H|[H1 H2]]; auto. }
    split; intros b v H.
    - rewrite live_step_in in H. destruct (block_of f b) as [blk|] eqn:B; [|inversion H].
      eapply pos_set_sound; eauto. lia.
    - rewrite live_step_out in H. auto.
  Qed.

  Lemma live_iter_spec fuel L L' : live_iter fuel f L = OK L' -> live_inv L ->
    live_inv L' /\ live_eq f L' (live_step f L') = true.
  Proof.
    revert L; induction fuel as [|fuel IH]; intros L H Inv; simpl in H; [discriminate|].
    destruct (live_eq f L (live_step f L)) eqn:E.
    - injection H as <-. auto.
    - eapply IH; eauto. now apply live_inv_step.
  Qed.

  Lemma live_in_of_ext (blk : mblock opc vreg) out out' : PS.Equal out out' -> PS.Equal (live_in_of blk out) (live_in_of blk out').
  Proof.
    intros E. unfold live_in_of. induction (mb_body blk) as [|ins l IH]; simpl.
    - intros v. rewrite !PS.union_spec, (E v). tauto.
    - intros v. rewrite !transfer_In, (IH v). tauto.
  Qed.

  Lemma live_inv_solution L : live_inv L -> live_eq f L (live_step f L) = true -> live_solution L.
  Proof.
    intros [Hin Hout] Heq. unfold live_eq in Heq. rewrite forallb_forall in Heq.
    intros b. rewrite <- live_step_out.
    destruct (block_of f b) as [blk|] eqn:B.
    - assert (Hb : In b (block_ids f)) by (apply block_ids_spec; eauto).
      apply Heq in Hb. apply andb_prop in Hb as [H1 H2]. apply PS.equal_spec in H1, H2.
      split; [auto|]. intros v. rewrite (H1 v), live_step_in, B, <- live_step_out.
      apply (live_in_of_ext blk _ _ (fun x => iff_sym (H2 x)) v).
    - split; intros v; split; intros H.
      + destruct (Hout _ _ H) as (blk' & _ & B' & _). congruence.
      + rewrite live_step_out in H. unfold live_out_of in H. rewrite B in H. inversion H.
      + apply Hin, live_at_block in H as [? B']. congruence.
      + inversion H.
  Qed.

  (** ** Main results. *)

  Lemma solution_in S : live_solution S -> forall v b, live_at v b 0 -> PS.In v (sget (l_in S) b).
  Proof.
    intros HS v b H. destruct (live_at_block _ _ _ H) as [blk B].
    rewrite (proj2 (HS b) v), B. exact (solution_complete S HS v b 0 H blk B).
  Qed.

  Lemma solution_out S : live_solution S -> forall v b, live_out_at v b -> PS.In v (sget (l_out S) b).
  Proof.
    intros HS v b (blk & s & B & Hs & H). rewrite (proj1 (HS b) v), live_out_of_In.
    exists blk, s. do 2 (split; [auto|]). destruct H as [H|[H1 H2]]; [auto|right; split; auto].
    now apply solution_in.
  Qed.

  Theorem liveness_exact L : liveness f = OK L ->
    live_solution L /\
    (forall b v, PS.In v (sget (l_in L) b) <-> live_at v b 0) /\
    (forall b v, PS.In v (sget (l_out L) b) <-> live_out_at v b) /\
    (forall S, live_solution S -> forall b,
        PS.Subset (sget (l_in L) b) (sget (l_in S) b) /\ PS.Subset (sget (l_out L) b) (sget (l_out S) b)).
  Proof.
    unfold liveness. intros H.
    assert (Hinit : live_inv {| l_in := PM.empty _; l_out := PM.empty _ |}).
    { split; intros b v Hv; unfold sget in Hv; simpl in Hv; rewrite PM.gempty in Hv; inversion Hv. }
    destruct (live_iter_spec _ _ _ H Hinit) as [[Hin Hout] Heq].
    assert (HL : live_solution L) by (apply live_inv_solution; [split|]; auto).
    split; [auto|]. split; [|split].
    - split; [auto|]. now apply solution_in.
    - split; [auto|]. now apply solution_out.
    - intros S HS b. split; intros v Hv; [apply solution_in|apply solution_out]; auto.
  Qed.

  (** Liveness at every point of a block. *)
  Theorem liveness_pos_exact L : liveness f = OK L ->
    forall b blk i v, block_of f b = Some blk -> i <= List.length (mb_body blk) ->
    (PS.In v (pos_set blk (sget (l_out L) b) i) <-> live_at v b i).
  Proof.
    intros H b blk i v B Hi. destruct (liveness_exact L H) as (HL & _ & Hout & _). split.
    - apply pos_set_sound; auto. intros Hv. now apply Hout.
    - intros Hv. eapply solution_complete; eauto.
  Qed.

  Lemma live_afters_fold X (l : list (minstr opc vreg)) :
    snd (fold_right (fun i '(acc, live) => (live :: acc, transfer i live)) ([], X) l) = fold_right transfer X l /\
    forall j, j < List.length l ->
      nth_error (fst (fold_right (fun i '(acc, live) => (live :: acc, transfer i live)) ([], X) l)) j =
      Some (fold_right transfer X (skipn (S j) l)).
  Proof.
    induction l as [|a l [IH1 IH2]]; simpl; [split; [auto|intros; lia]|].
    destruct (fold_right _ ([], X) l) as [acc live]. simpl in *. subst. split; [auto|].
    intros [|j] Hj; simpl; [auto|]. apply IH2. lia.
  Qed.

  Theorem live_afters_exact L : liveness f = OK L ->
    forall b blk i v, block_of f b = Some blk -> i < List.length (mb_body blk) ->
    (PS.In v (nth i (live_afters L b blk) PS.empty) <-> live_at v b (S i)).
  Proof.
    intros H b blk i v B Hi. rewrite <- (liveness_pos_exact L H b blk (S i) v B) by lia.
    unfold live_afters. rewrite (nth_error_nth _ _ _ (proj2 (live_afters_fold _ _) i Hi)).
    reflexivity.
  Qed.

  Theorem live_after_exact L : liveness f = OK L ->
    forall b blk i v, block_of f b = Some blk -> i < List.length (mb_body blk) ->
    (PS.In v (live_after L f b i) <-> live_at v b (S i)).
  Proof.
    intros H b blk i v B Hi. unfold live_after. rewrite B. now apply live_afters_exact.
  Qed.
End LiveProof.
