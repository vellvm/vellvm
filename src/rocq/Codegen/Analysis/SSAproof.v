(** * Soundness of [check_mssa]: the machine-SSA well-formedness facts it establishes. *)

From Stdlib Require Import List String Bool PArith Arith Lia SetoidList.
From Stdlib Require Import FSets.FMapPositive MSets.MSetPositive.
From Vellvm.Codegen Require Import Lib.Res Lib.Lists Sem.FunSem IR.MIR Analysis.Dom Analysis.SSA Analysis.Domproof.
Import ListNotations.

Lemma nodup_pos_NoDup l : nodup_pos l = true -> NoDup l.
Proof.
  induction l as [|x l IH]; simpl; intros H; constructor.
  - apply andb_prop in H as [H _]. apply negb_true_iff in H.
    intros Hx. apply existsb_eqb_In in Hx. congruence.
  - apply andb_prop in H as [_ H]. auto.
Qed.

Section SSAProof.
  Context {opc : Type} (f : mfun opc vreg).

  Abbreviation blocks := (mf_blocks f).

  (** A definition at [s] dominates the point before instruction [i] of block [b]
      ([i] = body length: the terminator; [S] body length: after the terminator). *)
  Definition def_dom (s : defsite) (b : bid) (i : nat) : Prop :=
    match s with
    | DParam => True
    | DPhi b' => dom_path f b' b
    | DInstr b' j => (b = b' /\ j < i) \/ (b <> b' /\ dom_path f b' b)
    end.

  Record wf_mssa_props : Prop := {
    ssa_entry : In (mf_entry f) (block_ids f);
    ssa_targets : forall b blk s, PM.find b blocks = Some blk -> In s (mterm_succs (mb_term blk)) ->
                  In s (block_ids f);
    ssa_unique : NoDup (map fst (def_sites f));
    ssa_reach : forall b, In b (block_ids f) -> reachable f b;
    ssa_entry_preds : forall b, ~ edge f b (mf_entry f);
    ssa_entry_nophi : forall blk, PM.find (mf_entry f) blocks = Some blk -> mb_phis blk = [];
    ssa_phi_args : forall b blk d args, PM.find b blocks = Some blk -> In (d, args) (mb_phis blk) ->
                   NoDup (map fst args) /\ forall p, In p (map fst args) <-> edge f p b;
    ssa_phi_dom : forall b blk d args p r, PM.find b blocks = Some blk -> In (d, args) (mb_phis blk) ->
                  In (p, r) args ->
                  exists s pblk, site_of f r = Some s /\ PM.find p blocks = Some pblk /\
                                 def_dom s p (S (List.length (mb_body pblk)));
    ssa_instr_dom : forall b blk i ins u, PM.find b blocks = Some blk -> nth_error (mb_body blk) i = Some ins ->
                    In u (instr_uses ins) -> exists s, site_of f u = Some s /\ def_dom s b i;
    ssa_term_dom : forall b blk u, PM.find b blocks = Some blk -> In u (term_uses (mb_term blk)) ->
                   exists s, site_of f u = Some s /\ def_dom s b (List.length (mb_body blk)) }.

  (** [site_of] is exactly the definition site, given unique definitions. *)
  Lemma site_of_spec v s : NoDup (map fst (def_sites f)) -> (site_of f v = Some s <-> In (v, s) (def_sites f)).
  Proof.
    unfold site_of. induction (def_sites f) as [|[x t] l IH]; simpl; intros ND.
    - split; [discriminate|intros []].
    - inversion ND as [|? ? Hx ND']; subst. destruct (Pos.eqb_spec x v) as [->|Hne]; simpl.
      + split; [intros [= ->]; auto|intros [[= ->]|H]; [auto|]].
        exfalso. apply Hx. apply in_map_iff. exists (v, s). auto.
      + rewrite IH by auto. split; [auto|intros [[= -> ->]|H]; [congruence|auto]].
  Qed.

  Lemma NoDup_preds b : NoDup (preds f b).
  Proof.
    unfold preds, fun_blocks. pose proof (PM.elements_3w blocks) as ND.
    induction ND as [|[k blk] l Hk ND IH]; simpl; [constructor|].
    destruct existsb; simpl; [|auto]. constructor; [|auto].
    intros Hin. apply in_map_iff in Hin as [[k' blk'] [Heq Hin]]. simpl in Heq.
    apply filter_In in Hin as [Hin _]. apply Hk. apply InA_alt. exists (k', blk'). split; [exact (eq_sym Heq)|auto].
  Qed.

  Lemma reach_sound fuel seen work :
    (forall b, PS.In b seen -> reachable f b) -> (forall b, In b work -> reachable f b) ->
    forall b, PS.In b (reach fuel f seen work) -> reachable f b.
  Proof.
    revert seen work; induction fuel as [|fuel IH]; intros seen work Hs Hw; simpl; [auto|].
    destruct work as [|b work]; [auto|]. destruct (PS.mem b seen).
    - apply IH; [auto|intros; apply Hw; right; auto].
    - apply IH.
      + intros x Hx. apply PS.add_spec in Hx as [->|Hx]; [apply Hw; left|]; auto.
      + intros x Hx. apply in_app_or in Hx as [Hx|Hx]; [|apply Hw; right; auto].
        destruct (PM.find b blocks) as [blk|] eqn:B; [|destruct Hx].
        destruct (Hw b (or_introl eq_refl)) as [l P]. exists (l ++ [x]).
        eapply path_snoc; eauto. exists blk; auto.
  Qed.

  Lemma dom_use_sound D s b i :
    dominators f = OK D -> (forall b, In b (block_ids f) -> reachable f b) -> In b (block_ids f) ->
    dom_use D (Some s) b i = true -> def_dom s b i.
  Proof.
    intros HD Hr Hb H. destruct s as [|b'|b' j]; simpl in *; [auto| |].
    - eapply dominates_exact; eauto.
    - destruct (Pos.eqb_spec b b') as [->|Hne].
      + left. split; [auto|]. now apply Nat.ltb_lt.
      + right. split; [auto|]. eapply dominates_exact; eauto.
  Qed.

  Lemma dom_use_site D o b i : dom_use D o b i = true -> exists s, o = Some s.
  Proof. destruct o; [eauto|discriminate]. Qed.

  Theorem check_mssa_sound : check_mssa f = OK tt -> wf_mssa_props.
  Proof.
    unfold check_mssa. cbv zeta. intros H.
    destruct (existsb (Pos.eqb (mf_entry f)) (block_ids f)) eqn:E1; cbn [negb res_bind] in H; [|discriminate].
    match type of H with (if negb ?c then _ else _) = _ => destruct c eqn:E2; cbn [negb res_bind] in H; [|discriminate] end.
    destruct (nodup_pos (map fst (def_sites f))) eqn:E3; cbn [negb res_bind] in H; [|discriminate].
    match type of H with (if negb ?c then _ else _) = _ => destruct c eqn:E4; cbn [negb res_bind] in H; [|discriminate] end.
    destruct (preds f (mf_entry f)) eqn:E5; cbn [negb res_bind] in H; [|discriminate].
    match type of H with (if negb ?c then _ else _) = _ => destruct c eqn:E5b; cbn [negb res_bind] in H; [|discriminate] end.
    assert (Hnophi : forall blk, PM.find (mf_entry f) blocks = Some blk -> mb_phis blk = []).
    { intros blk B. rewrite B in E5b. destruct (mb_phis blk); [auto|discriminate]. }
    destruct (dominators f) as [|D] eqn:HD; cbn [negb res_bind] in H; [discriminate|].
    match type of H with (if ?c then _ else _) = _ => destruct c eqn:E6; [clear H|discriminate] end.
    assert (Hreach : forall b, In b (block_ids f) -> reachable f b).
    { intros b Hb. rewrite forallb_forall in E4. apply E4, PS.mem_spec in Hb.
      eapply reach_sound; eauto.
      - intros x Hx. inversion Hx.
      - intros x [<-|[]]. exists [mf_entry f]. constructor. }
    rewrite forallb_forall in E2, E6.
    assert (Hblk : forall b blk, PM.find b blocks = Some blk -> In b (block_ids f))
      by (intros b blk B; apply block_ids_spec; eauto).
    split.
    - now apply existsb_eqb_In.
    - intros b blk s B Hs. apply PM.elements_correct in B. specialize (E2 _ B). simpl in E2.
      rewrite forallb_forall in E2. now apply existsb_eqb_In, E2.
    - now apply nodup_pos_NoDup.
    - auto.
    - intros b Hb. apply preds_spec in Hb. rewrite E5 in Hb. destruct Hb.
    - exact Hnophi.
    - intros b blk d args B Hd. apply PM.elements_correct in B. specialize (E6 _ B). simpl in E6.
      apply andb_prop in E6 as [E6 _]. apply andb_prop in E6 as [E6 _].
      rewrite forallb_forall in E6. specialize (E6 _ Hd). simpl in E6.
      apply andb_prop in E6 as [E6 _]. apply andb_prop in E6 as [E6 E8].
      apply andb_prop in E6 as [E6 E7]. apply nodup_pos_NoDup in E6. apply Nat.eqb_eq in E7.
      rewrite forallb_forall in E8.
      assert (Hincl : incl (preds f b) (map fst args)).
      { intros p Hp. specialize (E8 p Hp). apply existsb_exists in E8 as [[q r] [Hq E]].
        apply Pos.eqb_eq in E; subst. apply in_map_iff. exists (q, r); auto. }
      split; [auto|]. intros p. rewrite <- preds_spec. split; [|apply Hincl].
      apply (NoDup_length_incl (NoDup_preds b)).
      + rewrite length_map. apply Nat.eq_le_incl. exact E7.
      + exact Hincl.
    - intros b blk d args p r B Hd Hp. pose proof (Hblk _ _ B) as Hb.
      apply PM.elements_correct in B. specialize (E6 _ B). simpl in E6.
      apply andb_prop in E6 as [E6 _]. apply andb_prop in E6 as [E6 _].
      rewrite forallb_forall in E6. specialize (E6 _ Hd). simpl in E6.
      apply andb_prop in E6 as [E6 E9]. apply andb_prop in E6 as [E6 E8].
      apply andb_prop in E6 as [_ E7]. apply Nat.eqb_eq in E7.
      rewrite forallb_forall in E8, E9. specialize (E9 _ Hp). simpl in E9.
      assert (Hkeys : In p (map fst args)) by (apply in_map_iff; exists (p, r); auto).
      apply (NoDup_length_incl (NoDup_preds b)) in Hkeys.
      2:{ rewrite length_map. apply Nat.eq_le_incl. exact E7. }
      2:{ intros q Hq. specialize (E8 q Hq). apply existsb_exists in E8 as [[q' r'] [Hq' E]].
          apply Pos.eqb_eq in E; subst. apply in_map_iff. exists (q', r'); auto. }
      apply preds_spec in Hkeys as Hedge. destruct Hedge as [pblk [Hpblk _]].
      rewrite Hpblk in E9. destruct (dom_use_site _ _ _ _ E9) as [s Hs]. rewrite Hs in E9.
      exists s, pblk. do 2 (split; [auto|]). eapply dom_use_sound; eauto.
    - intros b blk i ins u B N Hu. pose proof (Hblk _ _ B) as Hb.
      apply PM.elements_correct in B. specialize (E6 _ B). simpl in E6.
      apply andb_prop in E6 as [E6 _]. apply andb_prop in E6 as [_ E6].
      rewrite forallb_forall in E6. specialize (E6 _ (In_combine_seq _ 0 _ _ N)). simpl in E6.
      rewrite forallb_forall in E6. specialize (E6 _ Hu).
      destruct (dom_use_site _ _ _ _ E6) as [s Hs]. rewrite Hs in E6.
      exists s. split; [auto|]. eapply dom_use_sound; eauto.
    - intros b blk u B Hu. pose proof (Hblk _ _ B) as Hb.
      apply PM.elements_correct in B. specialize (E6 _ B). simpl in E6.
      apply andb_prop in E6 as [_ E6].
      rewrite forallb_forall in E6. specialize (E6 _ Hu).
      destruct (dom_use_site _ _ _ _ E6) as [s Hs]. rewrite Hs in E6.
      exists s. split; [auto|]. eapply dom_use_sound; eauto.
  Qed.
End SSAProof.

Lemma fst_def_sites {opc} (h : mfun opc vreg) : map fst (def_sites h) = mf_params h ++
  flat_map (fun '(_, blk) => map fst (mb_phis blk) ++ flat_map instr_defs (mb_body blk))
           (PositiveMap.elements (mf_blocks h)).
Proof.
  unfold def_sites. rewrite List.map_app, List.map_map. cbn. rewrite List.map_id. f_equal.
  induction (PositiveMap.elements (mf_blocks h)) as [|[b blk] l IH]; cbn; [auto|].
  rewrite !List.map_app, IH, List.map_map. f_equal. f_equal.
  - apply List.map_ext. now intros [? ?].
  - generalize 0%nat. induction (mb_body blk) as [|i body IHb]; intros k; cbn; [auto|].
    rewrite List.map_app, List.map_map, IHb. cbn. now rewrite List.map_id.
Qed.

Ltac cond_true E := match goal with |- (if negb ?c then _ else _) = _ =>
  let X := fresh in assert (X : c = true) by (rewrite <- E; reflexivity); rewrite X; cbn [negb] end.
