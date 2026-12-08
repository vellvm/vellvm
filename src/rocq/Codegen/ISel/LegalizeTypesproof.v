(** * P4: correctness of LegalizeTypes. *)

From Stdlib Require Import ZArith List String Bool PArith Program Lia.
From Stdlib Require Import FSets.FMapPositive.
From ITree Require Import ITree Eq HeterogeneousRelations.
From Vellvm Require Import Utils.rutt_cutoff.
From Vellvm.Codegen Require Import Sem.Events Sem.FunSem IR.SDag IR.SDagSem Target.Desc
  Lib.Refine Lib.Res ISel.LegalizeTypes ISel.Selection ISel.Combine.
Import ListNotations ITreeNotations.
Local Open Scope itree_scope.
Open Scope Z_scope.

Lemma frefines_id_refl' {D R} (P : R -> Prop) (t : itree (D +' CgE) R) :
  (forall x, P x) -> frefines (@call_eq D) (@ans_eq D) (fun x y => x = y /\ P x) t t.
Proof.
  intros HP. eapply ruttc_weaken; [..| apply frefines_id_refl]; intros; subst; auto.
Qed.

Section P.
  Context (T : TargetData) (e : env).

  Local Abbreviation ty_kept := (ty_kept T).
  Local Abbreviation fa_kept := (fa_kept T).
  Local Abbreviation safe_node := (safe_node T).
  Local Abbreviation is_bool := (is_bool T).
  Local Abbreviation node_ok := (node_ok T).
  Local Abbreviation dag_ok := (dag_ok T).
  Local Abbreviation lt_ok := (lt_ok T).
  Lemma promote_kept t : ty_kept t = true -> promote T t = t.
  Proof. unfold ty_kept, promote; destruct (legal_ty T t), t; simpl; congruence. Qed.

  Lemma promote_I64 : promote T I64 = I64.
  Proof. unfold promote; now destruct (legal_ty T I64). Qed.

  Lemma find_lt d i : (i < d_next d)%positive ->
    PositiveMap.find i (d_nodes (lt_dag T d)) = option_map (lt_node T) (PositiveMap.find i (d_nodes d)).
  Proof.
    intros H. unfold lt_dag. destruct (d_term d); simpl; try destruct (legal_ty T _); simpl; rewrite ?find_map; auto.
    rewrite !PositiveMap.gso, find_map; auto; lia.
  Qed.

  Lemma node_ty_lt d i : (i < d_next d)%positive -> node_ty T (lt_dag T d) i = promote T (node_ty T d i).
  Proof.
    intros H. unfold node_ty. rewrite find_lt by auto.
    destruct (PositiveMap.find i (d_nodes d)); simpl; auto using promote_I64.
  Qed.

  Lemma const_ok ty c : ty_kept ty || ((0 <=? c) && (c <? 2 ^ bits ty)) = true ->
    norm (bits ty) c = norm (bits (promote T ty)) c.
  Proof.
    destruct (ty_kept ty) eqn:K; [now rewrite promote_kept|].
    cbn; intros H; apply andb_true_iff in H as [H1 H2]; apply Z.leb_le in H1; apply Z.ltb_lt in H2.
    unfold norm. assert (2 ^ bits ty <= 2 ^ bits (promote T ty)).
    { apply Z.pow_le_mono_r; [lia|]. unfold promote; destruct (legal_ty T ty), ty; cbn; lia. }
    rewrite !Z.mod_small; lia.
  Qed.

  Lemma eval_node_lt fc objs sp d ne st n :
    forallb (fun a => Pos.ltb a (d_next d)) (n_args n) = true -> safe_node d n = true ->
    frefines (@call_eq CallC) (@ans_eq CallC)
      (fun x y => x = y /\ (is_bool n = true -> fst x = 0 \/ fst x = 1))
      (eval_node T e fc objs sp d ne st n)
      (eval_node T e fc objs sp (lt_dag T d) ne st (lt_node T n)).
  Proof.
    destruct n as [op args ty]. unfold eval_node, lt_node; cbn [n_op n_args n_ty].
    intros Hargs Hsafe.
    destruct (opt_all _) as [vs|] eqn:Hvs; cbn [of_opt]; [|fail_l].
    unfold frefines; rewrite !bind_ret_l.
    destruct args as [|a l].
    1: cbn in Hvs; injection Hvs; intros; subst.
    2: cbn [forallb] in Hargs; apply andb_true_iff in Hargs as [Ha _]; apply Pos.ltb_lt in Ha;
       rewrite (node_ty_lt d a Ha).
    all: destruct op; unfold safe_node, fa_kept, is_bool in *; cbn [n_op n_args n_ty hd] in *.
    all: repeat match goal with H : _ && _ = true |- _ => apply andb_true_iff in H as [? ?] end.
    all: repeat match goal with H : ty_kept ?t = true |- context [promote T ?t] =>
                  rewrite (promote_kept _ H) end.
    all: try (apply frefines_id_refl'; discriminate).
    all: try destruct vs as [|v1 [|v2 [|v3 vs]]]; cbn [sd_pure n_op n_ty n_args of_opt].
    all: try fail_l.
    all: try (rewrite (node_ty_lt d a Ha);
              match goal with H : ty_kept ?t = true |- _ => rewrite (promote_kept _ H) end;
              apply frefines_id_refl'; discriminate).
    all: rewrite !bind_ret_l; apply ruttc_ret; cbn [fst]; split; try reflexivity.
    all: try (intros _; match goal with |- context [eval_cond ?a ?b ?c ?d] => destruct (eval_cond a b c d) end; cbn; auto).
    all: try (f_equal; apply const_ok; assumption).
    all: intros HI; destruct ty; try discriminate; unfold norm; cbn [bits];
         pose proof (Z.mod_pos_bound c (2 ^ 1)); cbn in *; lia.
  Qed.

  Definition binv (d : sdag (opc T)) (ne : PositiveMap.tree Z) : Prop :=
    forall i v n, PositiveMap.find i ne = Some v -> PositiveMap.find i (d_nodes d) = Some n ->
    is_bool n = true -> v = 0 \/ v = 1.

  Lemma eval_nodes_lt fc objs sp d l : forallb (node_ok d) l = true ->
    forall ne st, binv d ne ->
    frefines (@call_eq CallC) (@ans_eq CallC) (fun x y => x = y /\ binv d (fst x))
      (eval_nodes T e fc objs sp d l ne st) (eval_nodes T e fc objs sp (lt_dag T d) l ne st).
  Proof.
    induction l as [|i l IH]; intros Hok ne st Hinv; cbn [eval_nodes].
    - now apply ruttc_ret.
    - cbn [forallb] in Hok. apply andb_true_iff in Hok as [Hi Hok].
      unfold node_ok in Hi. apply andb_true_iff in Hi as [Hi Hn]. apply Pos.ltb_lt in Hi.
      rewrite (find_lt d i Hi).
      destruct (PositiveMap.find i (d_nodes d)) as [n|] eqn:Hfn; cbn [option_map of_opt]; [|fail_l].
      apply andb_true_iff in Hn as [Ha Hs].
      unfold frefines; rewrite !bind_ret_l.
      eapply ruttc_bind; [apply eval_node_lt; auto|].
      intros [v st'] y [<- Hb]. apply IH; auto.
      intros j w n' Hj Hn' Hbn. destruct (Pos.eq_dec j i) as [->|Hne].
      + rewrite PositiveMap.gss in Hj. injection Hj as <-. rewrite Hfn in Hn'. injection Hn' as <-.
        now apply Hb.
      + rewrite PositiveMap.gso in Hj by auto. eapply Hinv; eauto.
  Qed.

  Lemma eval_nodes_app fc objs sp d l1 l2 ne st :
    eval_nodes T e fc objs sp d (l1 ++ l2) ne st ≅
    ITree.bind (eval_nodes T e fc objs sp d l1 ne st) (fun x => eval_nodes T e fc objs sp d l2 (fst x) (snd x)).
  Proof.
    revert ne st. induction l1 as [|i l1 IH]; intros ne st; cbn [eval_nodes app].
    - now rewrite bind_ret_l.
    - rewrite bind_bind. eapply eqit_bind; [reflexivity|]. intros n.
      rewrite bind_bind. eapply eqit_bind; [reflexivity|]. intros [v st']. apply IH.
  Qed.

  Lemma lt_ok_block f cur b : lt_ok f = true -> PositiveMap.find cur (sf_blocks f) = Some b ->
    dag_ok (sb_dag b) = true.
  Proof.
    intros H Hb. unfold lt_ok in H. rewrite forallb_forall in H.
    apply (H (cur, b)), PositiveMap.elements_correct, Hb.
  Qed.

  Lemma lt_dag_other d : (forall c bt bf, d_term d <> STBrCond c bt bf) ->
    d_order (lt_dag T d) = d_order d /\ d_term (lt_dag T d) = d_term d.
  Proof. intros H; unfold lt_dag; destruct (d_term d); cbn; auto; exfalso; eapply H; eauto. Qed.

  Lemma lt_dag_legal d c bt bf : d_term d = STBrCond c bt bf -> legal_ty T (node_ty T d c) = true ->
    d_order (lt_dag T d) = d_order d /\ d_term (lt_dag T d) = d_term d.
  Proof. intros H L; unfold lt_dag; rewrite H, L; cbn. auto. Qed.

  Lemma lt_dag_brcond d c bt bf : d_term d = STBrCond c bt bf -> legal_ty T (node_ty T d c) = false ->
    d_order (lt_dag T d) = d_order d ++ [d_next d; Pos.succ (d_next d)] /\
    d_term (lt_dag T d) = STBrCond (Pos.succ (d_next d)) bt bf /\
    PositiveMap.find (d_next d) (d_nodes (lt_dag T d)) = Some (mkNode (SConst 1) [] I64) /\
    PositiveMap.find (Pos.succ (d_next d)) (d_nodes (lt_dag T d)) =
      Some (mkNode (SBin SAnd) [c; d_next d] I64).
  Proof.
    intros H L; unfold lt_dag; rewrite H, L; cbn. repeat split.
    - rewrite PositiveMap.gso, PositiveMap.gss; auto. lia.
    - now rewrite PositiveMap.gss.
  Qed.

  Lemma sd_block_lt fc f sp p cur st : lt_ok f = true ->
    frefines_id (sd_block T e fc f sp p cur st) (sd_block T e fc (legalize_types T f) sp p cur st).
  Proof.
    intros Hf. unfold sd_block, legalize_types; cbn [sf_blocks sf_objs].
    rewrite find_map.
    destruct (PositiveMap.find cur (sf_blocks f)) as [b|] eqn:Hb; cbn [option_map of_opt]; [|fail_l].
    pose proof (lt_ok_block _ _ _ Hf Hb) as Hok. cbn [sb_phis sb_dag].
    unfold frefines_id, frefines; rewrite !bind_ret_l.
    destruct (phi_assign _ _ _) as [regs|]; cbn [of_opt]; [|fail_l]. rewrite !bind_ret_l.
    cbn [sb_dag]. set (d := sb_dag b) in *. clearbody d.
    unfold dag_ok in Hok. apply andb_true_iff in Hok as [Hord Ht].
    destruct (d_term d) as [v|bb|c bt bf|cc a b' bt bf|o args bt bf] eqn:Hterm.
    3: { apply andb_true_iff in Ht as [Hc Hbool]; apply Pos.ltb_lt in Hc.
         destruct (legal_ty T (node_ty T d c)) eqn:Hleg.
         { destruct (lt_dag_legal _ _ _ _ Hterm Hleg) as [-> ->].
           eapply ruttc_bind; [apply eval_nodes_lt; auto; intros ? ? ? Hx; now rewrite PositiveMap.gempty in Hx|].
           intros [ne st'] y [<- _]; rewrite Hterm. apply frefines_id_refl. }
         destruct (lt_dag_brcond _ _ _ _ Hterm Hleg) as (-> & -> & Hone & Hmsk).
         unfold node_ty in Hleg.
         rewrite eval_nodes_app, bind_bind.
         eapply ruttc_bind; [apply eval_nodes_lt; auto; intros ? ? ? Hx; now rewrite PositiveMap.gempty in Hx|].
         intros [ne st'] y [<- Hinv]. cbn [fst snd] in *.
         unfold get. destruct (PositiveMap.find c ne) as [x|] eqn:Hx; cbn [of_opt]; [|fail_l].
         destruct (PositiveMap.find c (d_nodes d)) as [n|] eqn:Hn; [|discriminate].
         assert (Hx01 : x = 0 \/ x = 1) by (eapply Hinv; eauto; rewrite Hleg, orb_false_r in Hbool; exact Hbool).
         cbn [eval_nodes]. rewrite Hone. cbn [of_opt]. rewrite !bind_ret_l.
         unfold eval_node; cbn. rewrite !bind_ret_l. cbn. rewrite !bind_ret_l.
         rewrite Hmsk. cbn [of_opt]. rewrite !bind_ret_l. unfold eval_node. cbn [n_args n_op map].
         rewrite PositiveMap.gso, Hx by lia. rewrite PositiveMap.gss. cbn. rewrite !bind_ret_l.
         cbn [of_opt]. repeat (rewrite bind_ret_l; cbn beta iota).
         rewrite PositiveMap.gss. cbn [of_opt]. rewrite bind_ret_l.
         apply ruttc_ret. destruct Hx01 as [-> | ->]; reflexivity. }
    all: destruct (lt_dag_other d) as [-> ->]; [rewrite Hterm; discriminate|].
    all: eapply ruttc_bind; [apply eval_nodes_lt; auto; intros ? ? ? Hx; now rewrite PositiveMap.gempty in Hx|].
    all: intros [ne st'] y [<- _]; rewrite Hterm.
    3: { apply andb_true_iff in Ht as [Ha Hk]; apply Pos.ltb_lt in Ha.
         rewrite (node_ty_lt d a Ha), (promote_kept _ Hk). apply frefines_id_refl. }
    all: apply frefines_id_refl.
  Qed.

  (** P4. *)
  Theorem legalize_types_correct (p : sprog (opc T)) fn args m sp :
    (forall f, PositiveMap.find fn p = Some f -> lt_ok f = true) ->
    frefines_id (sd_fun T e p fn args m sp)
                (sd_fun T e (PositiveMap.map (legalize_types T) p) fn args m sp).
  Proof.
    intros Hp. unfold sd_fun. rewrite find_map.
    destruct (PositiveMap.find fn p) as [f|] eqn:Hf; cbn [option_map of_opt]; [|fail_l].
    specialize (Hp f eq_refl).
    unfold frefines_id, frefines; rewrite !bind_ret_l. cbn [legalize_types sf_objs sf_params sf_entry].
    eapply ruttc_bind; [apply frefines_id_refl|]. intros m1 _ <-.
    destruct (bind_params _ _ _); cbn [of_opt]; [|fail_l]. rewrite !bind_ret_l.
    unfold run_cfg. eapply ruttc_iter with (II := eq); [|reflexivity].
    intros [[p0 c0] s0] _ <-.
    eapply ruttc_bind; [apply sd_block_lt; auto|]. intros r _ <-.
    destruct r as [[nx st']|x]; apply ruttc_ret; now constructor.
  Qed.

  (** Postcondition. *)
  Lemma fold_and {B} (g : positive -> B -> bool) (m : PositiveMap.tree B) :
    (forall k v, PositiveMap.find k m = Some v -> g k v = true) ->
    PositiveMap.fold (fun k v acc => acc && g k v) m true = true.
  Proof.
    intros H. rewrite PositiveMap.fold_1.
    assert (Hl : forall kv, In kv (PositiveMap.elements m) -> g (fst kv) (snd kv) = true).
    { intros [k v] Hin. apply H, PositiveMap.elements_complete, Hin. }
    generalize (PositiveMap.elements m) Hl. clear.
    intros l; induction l as [|[k v] l IH]; intros Hl; cbn; auto.
    pose proof (Hl (k, v) (or_introl eq_refl)) as Hk; cbn in Hk; rewrite Hk. apply IH. intros; apply Hl; now right.
  Qed.

  Lemma legalize_types_legal f : legal_ty T I64 = true -> types_legal T (legalize_types T f) = true.
  Proof.
    intros H64.
    assert (Hp : forall t, legal_ty T (promote T t) = true).
    { intros t; unfold promote; destruct (legal_ty T t) eqn:E; auto. }
    unfold types_legal, legalize_types; cbn. apply andb_true_iff; split.
    - apply (fold_and (fun _ t => legal_ty T t)). intros k v Hk.
      rewrite find_map in Hk. destruct (PositiveMap.find k _); inversion Hk; auto.
    - apply (fold_and (fun _ b => PositiveMap.fold (fun _ n acc => acc && legal_ty T (n_ty n))
                                    (d_nodes (sb_dag b)) true)).
      intros k b Hk. rewrite find_map in Hk.
      destruct (PositiveMap.find k (sf_blocks f)) as [b0|]; inversion Hk; subst; clear Hk.
      apply (fold_and (fun _ n => legal_ty T (n_ty n))). intros i n Hi. cbn in Hi.
      unfold lt_dag in Hi; destruct (d_term (sb_dag b0));
        try match type of Hi with context [if ?b then _ else _] => destruct b end; cbn in Hi;
        repeat match goal with Hi : PositiveMap.find ?i (PositiveMap.add ?j _ _) = _ |- _ =>
          destruct (Pos.eq_dec i j) as [->|?];
          [rewrite PositiveMap.gss in Hi | rewrite PositiveMap.gso in Hi by auto] end;
        try (inversion Hi; subst; now cbn);
        rewrite find_map in Hi; destruct (PositiveMap.find i _); inversion Hi; subst; apply Hp.
  Qed.
End P.

(** The input [isel] hands to [legalize_types]; [isel] succeeds only if it passes [lt_ok]. *)
Definition isel_pre (T : TargetData) (f : sfun (opc T)) : sfun (opc T) :=
  mkSFun (sf_params f) (sf_vty f) (sf_objs f) (sf_entry f)
    (PositiveMap.map (fun b => mkSBlock (sb_phis b) (combine (pure_mach T) (sb_dag b))) (sf_blocks f)).

Lemma isel_lt_ok T f f' : isel T f = OK f' -> lt_ok T (isel_pre T f) = true.
Proof.
  unfold isel, isel_pre. destruct (lt_ok T _); auto. cbn. discriminate.
Qed.
