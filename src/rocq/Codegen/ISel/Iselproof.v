(** * P3 per function: Combine before LegalizeTypes, and [isel_dag] after it. *)

From Stdlib Require Import ZArith List String Bool PArith Program Lia SetoidList.
From Stdlib Require Import FSets.FMapPositive.
From ITree Require Import ITree Eq HeterogeneousRelations Props.Leaf.
From Vellvm Require Import Utils.rutt_cutoff Numeric.Integers.
From Vellvm.Codegen Require Import Lib.Res Lib.Refine Sem.Events Sem.Word Sem.CMem Sem.FunSem
  IR.SDag IR.SDagSem ISel.Rewrite ISel.Combine ISel.LegalizeTypes ISel.LegalizeOps ISel.Selection
  ISel.Build Target.Desc Target.Proofs ISel.Rewriteproof ISel.Combineproof.
From Vellvm.Codegen Require ISel.LegalizeTypesproof Correctness.Middle RISCV.Lowering RISCV.Targetproof.
Import ListNotations ITreeNotations LeafNotations.
Local Open Scope itree_scope.
Open Scope Z_scope.

(** A tree related to itself, with a postcondition every leaf satisfies. *)
Lemma frefines_leaf {D R} (Q : R -> Prop) : forall (t : itree (D +' CgE) R),
  (forall x, Leaf x t -> Q x) -> frefines (@call_eq D) (@ans_eq D) (fun x y => x = y /\ Q x) t t.
Proof.
  unfold frefines. coinduction c cih. intros t HQ. rccbn.
  destruct (observe t) as [r|u|A [d|ce] k] eqn:Ho.
  - constructor. split; auto. apply HQ. now apply LeafRet.
  - constructor; apply cih. intros x Hx. apply HQ. eapply LeafTau; eauto.
  - constructor; [now do 2 constructor|].
    intros a b H. inv_sums. apply ans_eq_inv in H. subst. apply cih.
    intros x Hx. apply HQ. eapply LeafVis; eauto.
  - destruct ce; [apply EqCutL|apply EqCutR|apply EqCutL]; now do 2 constructor.
Qed.

(** ** Vregs hold 64-bit values *)

Definition rinv (regs : PositiveMap.tree Z) : Prop :=
  forall r v, PositiveMap.find r regs = Some v -> 0 <= v < 2 ^ 64.

Lemma rinv_add regs r v : rinv regs -> 0 <= v < 2 ^ 64 -> rinv (PositiveMap.add r v regs).
Proof.
  intros H Hv x w Hx. destruct (Pos.eq_dec x r) as [->|Ne].
  - rewrite PositiveMap.gss in Hx. now inversion Hx; subst.
  - rewrite PositiveMap.gso in Hx by auto. eauto.
Qed.

Lemma bind_params_rinv ps : forall vs regs regs',
  rinv regs -> bind_params ps vs regs = Some regs' -> rinv regs'.
Proof.
  induction ps as [|p ps IH]; intros [|v vs] regs regs' H Hb; cbn in Hb; try discriminate.
  - now inversion Hb; subst.
  - eapply IH; [|exact Hb]. apply rinv_add; auto. apply unsigned64_range.
Qed.

Lemma opt_all_in {A B} (g : A -> option B) l : forall vs y,
  opt_all (map g l) = Some vs -> In y vs -> exists a, In a l /\ g a = Some y.
Proof.
  induction l as [|a l IH]; cbn; intros vs y H Hy.
  - inversion H; subst; easy.
  - destruct (g a) eqn:Ea; [|discriminate].
    destruct (opt_all (map g l)) eqn:E; inversion H; subst.
    destruct Hy as [<-|Hy]; [eauto|]. destruct (IH _ _ eq_refl Hy) as (a' & ? & ?). eauto.
Qed.

Lemma fold_add_rinv (vs : list (vreg * Z)) : forall regs,
  rinv regs -> (forall x v, In (x, v) vs -> 0 <= v < 2 ^ 64) ->
  rinv (fold_left (fun rs '(x, v) => PositiveMap.add x v rs) vs regs).
Proof.
  induction vs as [|[x v] vs IH]; cbn; intros regs H Hv; auto.
  apply IH; [apply rinv_add; eauto|]. intros; eauto.
Qed.

Lemma phi_assign_rinv p phis regs regs' :
  rinv regs -> phi_assign p phis regs = Some regs' -> rinv regs'.
Proof.
  unfold phi_assign. intros H Hp.
  destruct (opt_all _) as [vs|] eqn:E; [|discriminate]. inversion Hp; subst; clear Hp.
  apply fold_add_rinv; auto. intros x v Hin.
  destruct (opt_all_in _ _ _ _ E Hin) as ([y args] & _ & Hg).
  destruct (find _ args) as [[q r]|]; [|discriminate].
  destruct (PositiveMap.find r regs) eqn:Er; inversion Hg; subst. eauto.
Qed.

(** ** The checks of [isel] *)

Lemma bits_le64 t : bits t <= 64.
Proof. destruct t; cbn; lia. Qed.

Lemma pow_bits_le64 t : 2 ^ bits t <= 2 ^ 64.
Proof. apply Z.pow_le_mono_r; [lia|apply bits_le64]. Qed.

Section Checks.
  Context (T : TargetData).
  Abbreviation node := (snode (opc T)).
  Abbreviation dag := (sdag (opc T)).

  Lemma sel_node_ok_spec (n : node) : sel_node_ok T n = true -> Target.Proofs.node_ok T n.
  Proof.
    destruct n as [op args ty]; unfold sel_node_ok, Target.Proofs.node_ok; cbn [n_op n_args n_ty].
    destruct op; intros H; try discriminate; auto.
    - destruct args; [|discriminate]. apply andb_true_iff in H as [H1 H2].
      apply Z.leb_le in H1. apply Z.ltb_lt in H2. auto.
    - destruct args; [|discriminate]. split; auto. now apply mvt_eqb_eq.
    - now apply Nat.eqb_eq.
    - now apply Nat.eqb_eq.
    - now apply Nat.eqb_eq.
    - destruct ty; cbn in *; congruence.
    - now apply mvt_eqb_eq.
  Qed.

  Lemma sel_node_reg (n : node) r : sel_node_ok T n = true -> n_op n = SCopyFromReg r -> n_ty n = I64.
  Proof. destruct n as [op args ty]; unfold sel_node_ok; cbn; intros H ->. now apply mvt_eqb_eq. Qed.

  Lemma dag_regs_in (d : dag) sel j n r :
    In j (d_order d) -> PositiveMap.find j (d_nodes d) = Some n -> sel (n_op n) = Some r ->
    In r (dag_regs T d sel).
  Proof.
    intros Hj Hn Hs. unfold dag_regs. apply in_flat_map. exists j. split; auto.
    rewrite Hn, Hs. now left.
  Qed.

  Context (Pb : node -> bool) (PTb : sterm (opc T) -> bool).

  Lemma sel_dag_ok_nodes (d : dag) j n : sel_dag_ok T Pb PTb d = true ->
    In j (d_order d) -> PositiveMap.find j (d_nodes d) = Some n -> sel_node_ok T n = true /\ Pb n = true.
  Proof.
    unfold sel_dag_ok. intros H Hj Hn. apply andb_true_iff in H as [_ H].
    rewrite forallb_forall in H. specialize (H j Hj). rewrite Hn in H. now apply andb_true_iff.
  Qed.

  Lemma sel_dag_ok_wf (P : node -> Prop) (PT : sterm (opc T) -> Prop) (d : dag) :
    (forall n, Pb n = true -> P n) -> (forall t, PTb t = true -> PT t) ->
    sel_dag_ok T Pb PTb d = true -> dag_wf T P PT d.
  Proof.
    intros HP HPT H0. pose proof (sel_dag_ok_nodes d) as Hn.
    pose proof H0 as H. unfold sel_dag_ok in H. apply andb_true_iff in H as [H _].
    apply andb_true_iff in H as [H Hrd]. apply andb_true_iff in H as [Hw Ht].
    split; [exact Hw|split; [|split; [auto|]]].
    - intros j n Hj Hf. destruct (Hn j n H0 Hj Hf) as [H1 H2].
      split; [now apply sel_node_ok_spec|auto].
    - intros j k nj nk r Hj Hk Hfj Hfk Hop Hop'. rewrite forallb_forall in Hrd.
      assert (Hr : In r (dag_regs T d (reg_read T)))
        by (apply (dag_regs_in d (reg_read T) j nj r Hj Hfj); unfold reg_read; now rewrite Hop).
      assert (Hw' : In r (dag_regs T d (reg_write T)))
        by (apply (dag_regs_in d (reg_write T) k nk r Hk Hfk); unfold reg_write; now rewrite Hop').
      specialize (Hrd r Hr). apply negb_true_iff in Hrd.
      assert (existsb (Pos.eqb r) (dag_regs T d (reg_write T)) = true) by
        (apply existsb_exists; exists r; split; auto; apply Pos.eqb_refl).
      congruence.
  Qed.

  Lemma sel_dag_ok_regs (d : dag) regs : sel_dag_ok T Pb PTb d = true -> rinv regs -> regs_ok T d regs.
  Proof.
    intros H Hr j nj r v Hj Hf Hop Hv.
    destruct (sel_dag_ok_nodes d j nj H Hj Hf) as [Hn _].
    rewrite (sel_node_reg nj r Hn Hop). exact (Hr r v Hv).
  Qed.

  Lemma sel_ok_block (f : sfun (opc T)) cur b : sel_ok T Pb PTb f = true ->
    PositiveMap.find cur (sf_blocks f) = Some b -> sel_dag_ok T Pb PTb (sb_dag b) = true.
  Proof.
    intros H Hb. unfold sel_ok in H. rewrite forallb_forall in H.
    apply (H (cur, b)), PositiveMap.elements_correct, Hb.
  Qed.
End Checks.

(** ** Leaves of a block keep vregs 64-bit *)

Section Leaves.
  Context (T : TargetData) (e : env).
  Abbreviation node := (snode (opc T)).
  Abbreviation dag := (sdag (opc T)).

  Lemma copy_to_leaf fc objs sp (d : dag) ne st (n : node) r v st1 :
    n_op n = SCopyToReg r -> Leaf (v, st1) (eval_node T e fc objs sp d ne st n) ->
    exists a x, PositiveMap.find a ne = Some x /\ s_regs st1 = PositiveMap.add r x (s_regs st).
  Proof.
    destruct n as [op args ty]; cbn [n_op]; intros -> H. unfold eval_node in H; cbn [n_op n_args] in H.
    destruct (opt_all _) as [vs|] eqn:Ev; cbn [of_opt] in H; [|leaf_step H].
    apply leaf_ret_bind in H. cbv beta in H.
    destruct vs as [|x [|]]; cbn in H; repeat leaf_step H.
    inversion H; subst. cbn.
    destruct args as [|a args]; cbn in Ev; [discriminate|].
    destruct (PositiveMap.find a ne) as [x'|] eqn:Ea; [|discriminate].
    destruct (opt_all _); inversion Ev; subst. eauto.
  Qed.

  Lemma eval_node_rinv fc objs sp (d : dag) ne st (n : node) v st1 :
    sel_node_ok T n = true -> Leaf (v, st1) (eval_node T e fc objs sp d ne st n) ->
    rinv ne -> rinv (s_regs st) -> 0 <= v < 2 ^ 64 /\ rinv (s_regs st1).
  Proof.
    intros Hok H Hne Hr.
    destruct (eval_leaf_info T e fc objs sp d ne st n v st1 (sel_node_ok_spec T n Hok) H) as [Hv Hs].
    { intros r x Hop Hx. rewrite (sel_node_reg T n r Hok Hop). eauto. }
    pose proof (pow_bits_le64 (n_ty n)). split; [lia|].
    destruct Hs as [-> | (r & x & Hop & _)]; auto.
    destruct (copy_to_leaf fc objs sp d ne st n r v st1 Hop H) as (a & x' & Ha & ->).
    apply rinv_add; eauto.
  Qed.

  Lemma eval_nodes_rinv fc objs sp (d : dag) l : forall ne st ne' st',
    Leaf (ne', st') (eval_nodes T e fc objs sp d l ne st) ->
    (forall j n, In j l -> PositiveMap.find j (d_nodes d) = Some n -> sel_node_ok T n = true) ->
    rinv ne -> rinv (s_regs st) -> rinv (s_regs st').
  Proof.
    induction l as [|j l IH]; intros ne st ne' st' H Hok Hne Hr; cbn [eval_nodes] in H.
    - apply Leaf_Ret_inv in H. now inversion H; subst.
    - destruct (PositiveMap.find j (d_nodes d)) as [n|] eqn:Hn; cbn [of_opt] in H; [|leaf_step H].
      apply leaf_ret_bind in H. cbv beta in H.
      apply Leaf_bind_inv in H as ([v st1] & Hy & H). cbv beta iota in H.
      destruct (eval_node_rinv fc objs sp d ne st n v st1) as [Hv Hr1]; auto.
      { apply (Hok j); auto. now left. }
      eapply IH; eauto.
      + intros; eapply Hok; eauto. now right.
      + now apply rinv_add.
  Qed.

  Definition Qb (x : (bid * sstate) + (i64 * cmem)) : Prop :=
    match x with inl (_, st) => rinv (s_regs st) | inr _ => True end.

  Lemma dag_tree_rinv Pb PTb fc objs sp (d : dag) st x :
    sel_dag_ok T Pb PTb d = true -> rinv (s_regs st) ->
    Leaf x (dag_tree T e fc objs sp d st) -> Qb x.
  Proof.
    intros Hok Hr H. unfold dag_tree in H.
    apply Leaf_bind_inv in H as ([ne st1] & Hy & H). cbv beta iota in H.
    assert (Hr1 : rinv (s_regs st1)).
    { eapply eval_nodes_rinv; eauto.
      - intros j n Hj Hn. exact (proj1 (sel_dag_ok_nodes T Pb PTb d j n Hok Hj Hn)).
      - intros r v Hv. now rewrite PositiveMap.gempty in Hv. }
    unfold eval_term, get in H.
    destruct (d_term d); repeat leaf_step H; inversion H; subst; cbn; auto.
  Qed.
End Leaves.

(** ** Lifting a block simulation to a function *)

Section Lift.
  Context (T : TargetData) (e : env).
  Abbreviation dag := (sdag (opc T)).

  Lemma sd_block_eq fc (f : sfun (opc T)) sp p cur st : sd_block T e fc f sp p cur st =
    (b <- of_opt "missing block" (PositiveMap.find cur (sf_blocks f));;
     regs <- of_opt "phi" (phi_assign p (sb_phis b) (s_regs st));;
     dag_tree T e fc (sf_objs f) sp (sb_dag b) (mkSt regs (s_mem st))).
  Proof. reflexivity. Qed.

  (** Every block of [g] passes the check and has a counterpart in [h] with the same φs and an
      equivalent tree whenever the vregs it reads are normalised. *)
  Definition blk_rel Pb PTb (g h : sfun (opc T)) : Prop :=
    forall cur b, PositiveMap.find cur (sf_blocks g) = Some b ->
      sel_dag_ok T Pb PTb (sb_dag b) = true /\
      exists b', PositiveMap.find cur (sf_blocks h) = Some b' /\ sb_phis b' = sb_phis b /\
        forall fc objs sp st, regs_ok T (sb_dag b) (s_regs st) ->
          dag_tree T e fc objs sp (sb_dag b') st ≈ dag_tree T e fc objs sp (sb_dag b) st.

  Lemma sd_block_lift Pb PTb fc (g h : sfun (opc T)) sp p cur st :
    sf_objs h = sf_objs g -> blk_rel Pb PTb g h -> rinv (s_regs st) ->
    frefines (@call_eq CallC) (@ans_eq CallC) (fun x y => x = y /\ Qb x)
      (sd_block T e fc g sp p cur st) (sd_block T e fc h sp p cur st).
  Proof.
    intros Ho Hrel Hr. rewrite !sd_block_eq, Ho.
    destruct (PositiveMap.find cur (sf_blocks g)) as [b|] eqn:Hb; cbn [of_opt]; [|fail_l].
    destruct (Hrel _ _ Hb) as (Hok & b' & Hb' & Hph & Heq). rewrite Hb'. cbn [of_opt].
    unfold frefines. rewrite !bind_ret_l, Hph.
    destruct (phi_assign p (sb_phis b) (s_regs st)) as [regs|] eqn:Hpa; cbn [of_opt]; [|fail_l].
    rewrite !bind_ret_l.
    assert (Hr' : rinv regs) by (eapply phi_assign_rinv; eauto).
    eapply ruttc_eutt_r.
    { symmetry. apply Heq. cbn [s_regs]. exact (sel_dag_ok_regs T Pb PTb _ _ Hok Hr'). }
    apply frefines_leaf. intros x Hx.
    exact (dag_tree_rinv T e Pb PTb _ _ _ _ (mkSt regs (s_mem st)) x Hok Hr' Hx).
  Qed.

  Lemma sd_one_lift Pb PTb fn (g h : sfun (opc T)) args m s :
    sf_params h = sf_params g -> sf_objs h = sf_objs g -> sf_entry h = sf_entry g ->
    blk_rel Pb PTb g h ->
    frefines_id (Middle.sd_one T e fn g args m s) (Middle.sd_one T e fn h args m s).
  Proof.
    intros Hp Ho He Hrel. unfold Middle.sd_one, sd_fun. rewrite !PositiveMap.gss. cbn [of_opt].
    unfold frefines_id, frefines. rewrite !bind_ret_l, Hp, Ho, He.
    eapply ruttc_bind; [apply frefines_id_refl|]. intros m1 _ <-.
    destruct (bind_params (sf_params g) args (PositiveMap.empty _)) as [regs|] eqn:Hb;
      cbn [of_opt]; [|fail_l].
    rewrite !bind_ret_l. unfold run_cfg.
    eapply ruttc_iter with (II := fun a b => a = b /\ rinv (s_regs (snd a))).
    2: { split; auto. cbn. eapply bind_params_rinv; eauto. intros r v Hv.
         now rewrite PositiveMap.gempty in Hv. }
    intros [[p0 c0] s0] _ [<- Hi]. cbn [snd] in Hi.
    eapply ruttc_bind; [eapply sd_block_lift; eauto|].
    intros r _ [<- Hq]. destruct r as [[nx st']|x]; apply ruttc_ret; constructor; auto.
  Qed.
End Lift.

(** ** Composing rewrites *)

Section Rw.
  Context (T : TargetData).
  Abbreviation node := (snode (opc T)).
  Abbreviation dag := (sdag (opc T)).

  Lemma rw_sweep P PT rs tr (d : dag) :
    Forall (rule_sound T P) rs -> trule_sound T P PT tr -> dag_wf T P PT d ->
    rw_ok T P PT (sweep (pure_mach T) (rewrite_dag 8 rs tr d)) d.
  Proof.
    intros Hrs Htr Hwf. pose proof (rewrite_dag_ok T P PT 8 rs tr d Hrs Htr Hwf) as H.
    eapply rw_ok_trans; [apply sweep_ok, (proj1 H)|exact H].
  Qed.

  Lemma rw_combine P PT (d : dag) : (forall n m, n_ty m = n_ty n -> P n -> P m) ->
    dag_wf T P PT d -> rw_ok T P PT (combine (pure_mach T) d) d.
  Proof. intros HP Hwf. apply rw_sweep; auto using combine_rules_sound, no_trule_sound. Qed.

  Context (TP : TargetProofs T).

  Lemma P_legal_ty (n m : node) : n_ty m = n_ty n -> P_legal T n -> P_legal T m.
  Proof. unfold P_legal. congruence. Qed.

  Lemma isel_dag_ok (d d' : dag) : dag_wf T (P_legal T) (PT_legal T) d -> isel_dag T d = OK d' ->
    rw_ok T (P_legal T) (PT_legal T) d' d.
  Proof.
    intros Hwf H. unfold isel_dag in H. apply res_bind_ok in H as (d2 & H2 & H).
    unfold legalize_ops in H2. destruct (ops_legal T _); inversion H2; subst d2; clear H2.
    unfold select in H. destruct (all_machine _); inversion H; subst d'; clear H.
    pose proof (rw_combine _ _ d (P_legal_ty) Hwf) as H1.
    pose proof (rw_sweep _ _ _ _ _ (tp_lops_rules T TP) (tp_lops_term T TP) (proj1 H1)) as H2.
    pose proof (rw_combine _ _ _ (P_legal_ty) (proj1 H2)) as H3.
    pose proof (rw_sweep _ _ _ _ _ (tp_select_rules T TP) (tp_select_term T TP) (proj1 H3)) as H4.
    eapply rw_ok_trans; [exact H4|]. eapply rw_ok_trans; [exact H3|].
    eapply rw_ok_trans; [exact H2|exact H1].
  Qed.
End Rw.

(** ** The block map [isel] rebuilds *)

Lemma fold_add_notin {B} (bs : list (positive * B)) k : forall m,
  (forall b, ~ In (k, b) bs) ->
  PositiveMap.find k (fold_left (fun m '(k, b) => PositiveMap.add k b m) bs m) = PositiveMap.find k m.
Proof.
  induction bs as [|[k' b'] bs IH]; cbn; intros m H; auto.
  rewrite IH by (intros b Hb; eapply H; right; eauto).
  rewrite PositiveMap.gso; auto. intros ->. eapply H. now left.
Qed.

Lemma fold_add_find {A B} (R : A -> B -> Prop) (l : list (positive * A)) bs :
  Forall2 (fun x y => fst y = fst x /\ R (snd x) (snd y)) l bs ->
  NoDupA (@PositiveMap.eq_key A) l ->
  forall m k a, In (k, a) l ->
    exists b, PositiveMap.find k (fold_left (fun m '(k, b) => PositiveMap.add k b m) bs m) = Some b /\ R a b.
Proof.
  induction 1 as [|[kx ax] [ky by_] l bs [Hk Hr] HF IH]; intros Hnd m k a Hin; [easy|].
  cbn [fst snd] in Hk, Hr; subst ky. inversion Hnd as [|? ? Hnot Hnd']; subst.
  cbn [fold_left]. destruct Hin as [Heq|Hin].
  - inversion Heq; subst. exists by_. split; auto.
    rewrite fold_add_notin, PositiveMap.gss; auto.
    intros b Hb. apply Hnot. clear -Hb HF. revert Hb.
    induction HF as [|[kx' ax'] [ky' by'] l bs [Hk' _] _ IHf]; intros Hb; [easy|].
    cbn in Hk'. subst ky'. destruct Hb as [Hb|Hb].
    + inversion Hb; subst. apply InA_cons_hd. reflexivity.
    + apply InA_cons_tl. auto.
  - eapply IH; eauto.
Qed.

(** What [isel] succeeding tells about its input. *)
Lemma isel_inv T f f' : isel T f = OK f' ->
  sel_ok T (fun _ => true) (fun _ => true) f = true /\
  let lf := legalize_types T (LegalizeTypesproof.isel_pre T f) in
  sel_ok T (legal_node T) (legal_term T) lf = true /\
  exists bs,
    res_map (fun '(k, b) => do d <- isel_dag T (sb_dag b); OK (k, mkSBlock (sb_phis b) d))
      (PositiveMap.elements (sf_blocks lf)) = OK bs /\
    f' = mkSFun (sf_params lf) (sf_vty lf) (sf_objs lf) (sf_entry lf)
           (fold_left (fun m '(k, b) => PositiveMap.add k b m) bs (PositiveMap.empty _)).
Proof.
  unfold isel, LegalizeTypesproof.isel_pre. cbv zeta.
  destruct (lt_ok T _); [|discriminate]. cbn [negb].
  destruct (sel_ok T _ _ f); [|discriminate]. cbn [negb].
  destruct (sel_ok T (legal_node T) (legal_term T) _); [|discriminate]. cbn [negb].
  intros H. apply res_bind_ok in H as (bs & Hbs & H). inversion H; subst.
  repeat split; eauto.
Qed.

(** ** P3 *)

Section Isel.
  Context (T : TargetData) (TP : TargetProofs T) (e : env).

  Theorem isel_combine_correct : forall lp sdp nm fn f f' args m s,
    @build (opc T) lp = OK (sdp, nm) -> PositiveMap.find fn sdp = Some f -> isel T f = OK f' ->
    frefines_id (Middle.sd_one T e fn f args m s)
                (Middle.sd_one T e fn (LegalizeTypesproof.isel_pre T f) args m s).
  Proof.
    intros lp sdp nm fn f f' args m s _ _ Hi.
    destruct (isel_inv T f f' Hi) as [Hok _].
    apply (sd_one_lift T e (fun _ => true) (fun _ => true)); auto.
    intros cur b Hb. pose proof (sel_ok_block T _ _ f cur b Hok Hb) as Hd. split; [exact Hd|].
    eexists. unfold LegalizeTypesproof.isel_pre. cbn [sf_blocks]. rewrite find_map, Hb.
    split; [reflexivity|split; [reflexivity|]]. cbn [sb_dag].
    intros fc objs sp st Hregs.
    eapply (combine_correct T (fun _ => True) (fun _ => True)); auto.
    eapply sel_dag_ok_wf; eauto.
  Qed.

  Theorem isel_dag_correct : forall lp sdp nm fn f f' args m s,
    @build (opc T) lp = OK (sdp, nm) -> PositiveMap.find fn sdp = Some f -> isel T f = OK f' ->
    frefines_id (Middle.sd_one T e fn (legalize_types T (LegalizeTypesproof.isel_pre T f)) args m s)
                (Middle.sd_one T e fn f' args m s).
  Proof.
    intros lp sdp nm fn f f' args m s _ _ Hi.
    destruct (isel_inv T f f' Hi) as (_ & Hok & bs & Hbs & ->).
    set (lf := legalize_types T (LegalizeTypesproof.isel_pre T f)) in *. clearbody lf.
    apply (sd_one_lift T e (legal_node T) (legal_term T)); auto.
    intros cur b Hb. pose proof (sel_ok_block T _ _ lf cur b Hok Hb) as Hd. split; [exact Hd|].
    apply res_map_ok in Hbs.
    assert (H2 : Forall2 (fun x y => fst y = fst x /\
                   (exists d', isel_dag T (sb_dag (snd x)) = OK d' /\ snd y = mkSBlock (sb_phis (snd x)) d'))
                   (PositiveMap.elements (sf_blocks lf)) bs).
    { eapply Forall2_impl; [|exact Hbs]. intros [k x] y Hy.
      apply res_bind_ok in Hy as (d' & Hd' & Hy). inversion Hy; subst. cbn. eauto. }
    destruct (fold_add_find (fun a b' => exists d', isel_dag T (sb_dag a) = OK d' /\ b' = mkSBlock (sb_phis a) d')
                _ _ H2 (PositiveMap.elements_3w _) (PositiveMap.empty _) cur b
                (PositiveMap.elements_correct _ _ Hb)) as (b' & Hb' & d' & Hd' & ->).
    exists (mkSBlock (sb_phis b) d'). cbn [sf_blocks sb_phis sb_dag]. split; [exact Hb'|split; [reflexivity|]].
    intros fc objs sp st Hregs.
    apply (isel_dag_ok T TP); auto.
    eapply sel_dag_ok_wf; eauto.
    - intros n Hn. exact Hn.
    - intros t Ht c a b0 bt bf ->. exact Ht.
  Qed.
End Isel.

(** The RISC-V instances, for every environment. *)
Theorem rv_isel_combine_correct : forall e lp sdp nm fn f f' args m s,
  @build (opc Lowering.T_rv) lp = OK (sdp, nm) -> PositiveMap.find fn sdp = Some f ->
  isel Lowering.T_rv f = OK f' ->
  frefines_id (Middle.sd_one Lowering.T_rv e fn f args m s)
              (Middle.sd_one Lowering.T_rv e fn (LegalizeTypesproof.isel_pre Lowering.T_rv f) args m s).
Proof. intros e. exact (isel_combine_correct Lowering.T_rv e). Qed.

Theorem rv_isel_dag_correct : forall e lp sdp nm fn f f' args m s,
  @build (opc Lowering.T_rv) lp = OK (sdp, nm) -> PositiveMap.find fn sdp = Some f ->
  isel Lowering.T_rv f = OK f' ->
  frefines_id (Middle.sd_one Lowering.T_rv e fn
                 (legalize_types Lowering.T_rv (LegalizeTypesproof.isel_pre Lowering.T_rv f)) args m s)
              (Middle.sd_one Lowering.T_rv e fn f' args m s).
Proof. intros e. exact (isel_dag_correct Lowering.T_rv Targetproof.rv_target_proofs e). Qed.
