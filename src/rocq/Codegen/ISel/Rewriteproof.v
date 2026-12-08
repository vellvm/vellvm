(** * Correctness of the DAG rewriting engine (P3). *)

From Stdlib Require Import ZArith List String Bool PArith Lia.
From Stdlib Require Import FSets.FMapPositive MSets.MSetPositive.
From ITree Require Import ITree Eq Props.Leaf.
From Vellvm Require Import Numeric.Integers.
From Vellvm.Codegen Require Import Sem.Events Sem.Word Sem.CMem Sem.FunSem IR.SDag IR.SDagSem
  ISel.Rewrite Target.Desc Target.Proofs.
Import ListNotations ITreeNotations LeafNotations.
Local Open Scope itree_scope.
Open Scope Z_scope.

(** ** Generic facts *)

Lemma opt_all_map_length {A B} (f : A -> option B) l vs :
  opt_all (map f l) = Some vs -> List.length vs = List.length l.
Proof.
  revert vs; induction l as [|a l IH]; cbn; intros vs H.
  - now inversion H.
  - destruct (f a); [|discriminate]. destruct (opt_all (map f l)) eqn:E; inversion H; subst.
    cbn. now rewrite (IH l0).
Qed.

Lemma opt_all_map_some {A B} (f : A -> option B) l :
  (forall a, In a l -> f a <> None) -> exists vs, opt_all (map f l) = Some vs.
Proof.
  induction l as [|a l IH]; cbn; intros H; [eauto|].
  destruct (f a) eqn:Ea; [|exfalso; eapply H; eauto].
  destruct IH as [vs ->]; eauto.
Qed.

Lemma opt_all_map_in {A B} (f : A -> option B) l vs a :
  opt_all (map f l) = Some vs -> In a l -> f a <> None.
Proof.
  revert vs; induction l as [|b l IH]; cbn; intros vs H Hin; [easy|].
  destruct (f b) eqn:Eb; [|discriminate].
  destruct (opt_all (map f l)) eqn:E; inversion H; subst.
  destruct Hin as [<-|Hin]; [congruence|eauto].
Qed.

Abbreviation E := (CallC +' CgE).

Lemma leaf_fail {A} m (x : A) : ~ Leaf x (fail m : itree E A).
Proof. unfold fail, cg_abort. intros H. apply Leaf_bind_inv in H as ([] & _). Qed.

Lemma leaf_ub {A} m (x : A) : ~ Leaf x (ub m : itree E A).
Proof. unfold ub, cg_abort. intros H. apply Leaf_bind_inv in H as ([] & _). Qed.

Lemma leaf_fail_bind {A B} m (k : B -> itree E A) x : ~ Leaf x (fail m >>= k).
Proof. intros H. apply Leaf_bind_inv in H as (y & H & _). exact (leaf_fail m y H). Qed.

Lemma leaf_ub_bind {A B} m (k : B -> itree E A) x : ~ Leaf x (ub m >>= k).
Proof. intros H. apply Leaf_bind_inv in H as (y & H & _). exact (leaf_ub m y H). Qed.

Lemma leaf_ret_bind {A B} (y : B) (k : B -> itree E A) x : Leaf x (Ret y >>= k) -> Leaf x (k y).
Proof. now rewrite bind_ret_l. Qed.

(** Peel binds off a [Leaf] hypothesis. *)
Ltac leaf_step H :=
  match type of H with
  | Leaf _ (ITree.bind (fail _) _) => exfalso; eapply leaf_fail_bind; exact H
  | Leaf _ (ITree.bind (ub _) _) => exfalso; eapply leaf_ub_bind; exact H
  | Leaf _ (fail _) => exfalso; eapply leaf_fail; exact H
  | Leaf _ (ub _) => exfalso; eapply leaf_ub; exact H
  | Leaf _ (ITree.bind (Ret _) _) => apply leaf_ret_bind in H; cbv beta iota in H
  | Leaf _ (Ret _) => apply Leaf_Ret_inv in H
  | Leaf _ (ITree.bind (of_opt _ ?o) _) => destruct o eqn:?; cbn [of_opt] in H
  | Leaf _ (ITree.bind (of_opt_ub _ ?o) _) => destruct o eqn:?; cbn [of_opt_ub] in H
  | Leaf _ (ITree.bind (ITree.bind _ _) _) => rewrite bind_bind in H
  | Leaf _ (ITree.bind _ _) =>
      let y := fresh "y" in let Hy := fresh "Hy" in
      apply Leaf_bind_inv in H as (y & Hy & H);
      match type of y with (_ * _)%type => destruct y; cbv beta iota in H | _ => idtac end
  end.

Lemma st_eta (st : sstate) : mkSt (s_regs st) (s_mem st) = st.
Proof. now destruct st. Qed.

Ltac finish :=
  subst; cbn;
  repeat match goal with Hx : ?o = Some _ |- context [?o] => rewrite Hx end;
  cbn; rewrite ?st_eta; auto.

Section Proof.
  Context (T : TargetData).
  Abbreviation node := (snode (opc T)).
  Abbreviation dag := (sdag (opc T)).


  (** ** Stable nodes *)

  Lemma eval_stable_ret e fcur objs sp (d : dag) ne st n v :
    stable T n = true -> sval T objs sp d ne (s_regs st) n = Some v ->
    eval_node T e fcur objs sp d ne st n ≈ Ret (v, st).
  Proof.
    destruct n as [op args ty]; unfold stable, sval, eval_node; cbn [n_op n_args n_ty].
    destruct (opt_all _) as [vs|]; [|discriminate]. cbn [of_opt]. rewrite bind_ret_l.
    intros Hs Hv.
    destruct op; try discriminate.
    all: try (destruct vs as [|? [|? [|]]]; cbn in Hv |- *; try discriminate;
              rewrite ?Hv; cbn [of_opt]; rewrite ?bind_ret_l; inversion Hv; subst; reflexivity).
    unfold mach_eval, pure_mach in *.
    destruct (ld_spec T o) as [[[]]|]; destruct (st_spec T o) as [[]|]; try discriminate.
    destruct (op_sem T o (map u64 vs)); inversion Hv; subst. cbn.
    rewrite ?bind_ret_l. cbn. rewrite ?bind_ret_l, st_eta. reflexivity.
  Qed.

  Lemma eval_stable_leaf e fcur objs sp (d : dag) ne st n v st' :
    stable T n = true -> Leaf (v, st') (eval_node T e fcur objs sp d ne st n) ->
    sval T objs sp d ne (s_regs st) n = Some v /\ st' = st.
  Proof.
    destruct n as [op args ty]; unfold stable, sval, eval_node; cbn [n_op n_args n_ty].
    intros Hs H.
    destruct (opt_all _) as [vs|] eqn:Ev; cbn [of_opt] in H; [|leaf_step H].
    apply leaf_ret_bind in H. cbv beta in H.
    destruct op; try discriminate.
    all: try (lazymatch goal with o : opc T |- _ => fail | _ => idtac end;
              destruct vs as [|? [|? [|]]]; cbn in H; repeat leaf_step H; inversion H; subst; finish).
    unfold mach_eval, pure_mach in *.
    destruct (ld_spec T o) as [[[]]|]; destruct (st_spec T o) as [[]|]; try discriminate.
    repeat leaf_step H. inversion H; subst. finish.
  Qed.

  Lemma eval_node_ext e fcur objs sp (d1 d2 : dag) ne1 ne2 st n :
    (forall a, In a (n_args n) ->
       PositiveMap.find a ne1 = PositiveMap.find a ne2 /\ node_ty T d1 a = node_ty T d2 a) ->
    eval_node T e fcur objs sp d1 ne1 st n ≈ eval_node T e fcur objs sp d2 ne2 st n.
  Proof.
    destruct n as [op args ty]; cbn [n_args]; intros H.
    unfold eval_node; cbn [n_op n_args n_ty].
    replace (map (fun a => PositiveMap.find a ne1) args)
      with (map (fun a => PositiveMap.find a ne2) args)
      by (apply map_ext_in; intros a Ha; symmetry; apply H, Ha).
    destruct args as [|a args].
    - cbn [map opt_all of_opt]. rewrite !bind_ret_l. destruct op; reflexivity.
    - cbn [hd]. destruct (H a (or_introl eq_refl)) as [_ Hty]. rewrite Hty. reflexivity.
  Qed.

  Lemma sval_ext objs sp (d1 d2 : dag) ne1 ne2 regs n :
    (forall a, In a (n_args n) ->
       PositiveMap.find a ne1 = PositiveMap.find a ne2 /\ node_ty T d1 a = node_ty T d2 a) ->
    sval T objs sp d1 ne1 regs n = sval T objs sp d2 ne2 regs n.
  Proof.
    intros H. unfold sval, first_ty.
    replace (map (fun a => PositiveMap.find a ne1) (n_args n))
      with (map (fun a => PositiveMap.find a ne2) (n_args n))
      by (apply map_ext_in; intros a Ha; symmetry; apply H, Ha).
    destruct (n_args n) as [|a args] eqn:E; [reflexivity|].
    rewrite (proj2 (H a (or_introl eq_refl))). reflexivity.
  Qed.

  Lemma sval_regs objs sp (d : dag) ne regs1 regs2 n :
    (forall r, n_op n = SCopyFromReg r -> PositiveMap.find r regs1 = PositiveMap.find r regs2) ->
    sval T objs sp d ne regs1 n = sval T objs sp d ne regs2 n.
  Proof.
    intros H. unfold sval. destruct (opt_all _); [|reflexivity].
    destruct n as [op args ty]; cbn in *. destruct op; try reflexivity.
    destruct l; [|reflexivity]. now apply H.
  Qed.

  Lemma removable_stable n : removable (pure_mach T) n = true -> stable T n = true.
  Proof. destruct n as [[] ? ?]; cbn; auto. Qed.

  Lemma removable_total objs sp (d : dag) ne regs n :
    removable (pure_mach T) n = true -> node_ok T n ->
    (forall a, In a (n_args n) -> PositiveMap.find a ne <> None) ->
    exists v, sval T objs sp d ne regs n = Some v.
  Proof.
    intros Hr Hok Ha. destruct (opt_all_map_some _ _ Ha) as [vs Hvs].
    pose proof (opt_all_map_length _ _ _ Hvs) as Hl.
    unfold sval. destruct (opt_all _) as [vs'|] eqn:E.
    2:{ assert (Hc : (None : option (list Z)) = Some vs) by (rewrite <- Hvs, <- E; reflexivity).
        discriminate. }
    assert (Hc : Some vs' = Some vs) by (rewrite <- Hvs, <- E; reflexivity).
    inversion Hc; subst vs'; clear Hc E.
    destruct n as [op args ty]; unfold node_ok in Hok; cbn in *.
    destruct op; try discriminate.
    - destruct Hok as [-> _]. destruct vs; cbn in *; try discriminate; try (exfalso; lia); eauto.
    - destruct Hok as [-> _]. destruct vs; cbn in *; try discriminate; try (exfalso; lia); eauto.
    - destruct vs as [|? [|? [|]]]; cbn in *; try discriminate; try (exfalso; lia); eauto.
    - destruct vs as [|? [|? [|]]]; cbn in *; try discriminate; try (exfalso; lia); eauto.
    - destruct vs as [|? [|]]; cbn in *; try discriminate; try (exfalso; lia); eauto.
    - destruct Hok as (_ & _ & Hok).
      destruct (op_sem T o (map u64 vs)) eqn:Eo; [eauto|].
      exfalso. refine (Hok Hr (map u64 vs) _ Eo). now rewrite length_map.
  Qed.

  Lemma norm_range w x : 0 <= w -> 0 <= norm w x < 2 ^ w.
  Proof. intros. unfold norm. apply Z.mod_pos_bound. now apply Z.pow_pos_nonneg. Qed.

  Lemma bits_ge1 t : 1 <= bits t.
  Proof. destruct t; cbn; lia. Qed.

  Lemma bits_nonneg t : 0 <= bits t.
  Proof. destruct t; cbn; lia. Qed.

  Lemma pow_bits_ge2 t : 2 <= 2 ^ bits t.
  Proof.
    pose proof (bits_ge1 t). replace 2 with (2 ^ 1) at 1 by reflexivity.
    apply Z.pow_le_mono_r; lia.
  Qed.

  Lemma b2z_range b t : 0 <= b2z b < 2 ^ bits t.
  Proof. pose proof (pow_bits_ge2 t). destruct b; cbn; lia. Qed.

  Lemma decode_le_range bs : 0 <= decode_le bs < 2 ^ (8 * Z.of_nat (List.length bs)).
  Proof.
    induction bs as [|b bs IH]; cbn [decode_le List.length]; [lia|].
    pose proof (unsigned_range b) as Hb. change (@modulus 8) with 256 in Hb.
    replace (8 * Z.of_nat (S (List.length bs))) with (8 + 8 * Z.of_nat (List.length bs)) by lia.
    rewrite Z.pow_add_r by lia. change (2 ^ 8) with 256. lia.
  Qed.

  Lemma load_range m a k v : load m a k = Some v -> 0 <= v < 2 ^ (8 * Z.of_nat k).
  Proof.
    unfold load, peek. destruct all_acc; intros H; inversion H; subst.
    pose proof (decode_le_range (map (byte_at m) (range a k))) as R.
    unfold range in R. now rewrite !length_map, length_seq in R.
  Qed.

  Lemma unsigned64_range (x : i64) : 0 <= unsigned x < 2 ^ 64.
  Proof. pose proof (unsigned_range x) as H. exact H. Qed.

  Lemma eval_leaf_info e fcur objs sp (d : dag) ne st n v st' :
    node_ok T n -> Leaf (v, st') (eval_node T e fcur objs sp d ne st n) ->
    (forall r x, n_op n = SCopyFromReg r -> PositiveMap.find r (s_regs st) = Some x ->
       0 <= x < 2 ^ bits (n_ty n)) ->
    0 <= v < 2 ^ bits (n_ty n) /\
    (s_regs st' = s_regs st \/
     exists r x, n_op n = SCopyToReg r /\ s_regs st' = PositiveMap.add r x (s_regs st)).
  Proof.
    destruct n as [op args ty]; unfold node_ok, eval_node; cbn [n_op n_args n_ty].
    intros Hok H Hr.
    destruct (opt_all _) as [vs|] eqn:Ev; cbn [of_opt] in H; [|leaf_step H].
    apply leaf_ret_bind in H. cbv beta in H.
    destruct op.
    all: try (lazymatch goal with o : opc T |- _ => fail | _ => idtac end;
              destruct vs as [|? [|? [|]]]; cbn in H; repeat leaf_step H; inversion H; subst; cbn;
              split; [| first [left; reflexivity | right; eauto]]).
    all: try (apply norm_range, bits_nonneg).
    all: try apply b2z_range.
    all: try (pose proof (pow_bits_ge2 ty); lia).
    - destruct Hok as [_ ->]. apply norm_range; cbn; lia.
    - eapply Hr; [reflexivity | eassumption].
    - destruct k; apply norm_range, bits_nonneg.
    - match goal with Hl : load _ _ _ = Some _ |- _ => apply load_range in Hl end.
      destruct ty; cbn in *; try congruence; lia.
    - cbn in H. repeat leaf_step H. inversion H; subst. cbn. split; [|left; reflexivity].
      subst; apply unsigned64_range.
    - destruct Hok as (-> & Hk & _). unfold mach_eval in H.
      destruct (ld_spec T o) as [[[k sx] off]|] eqn:El;
        [| destruct (st_spec T o) as [[k off]|]];
        destruct vs as [|? [|? [|]]]; cbn in H; repeat leaf_step H; inversion H; subst; cbn;
        (split; [|left; reflexivity]).
      all: try (apply unsigned64_range).
      all: try (cbn; lia).
      all: destruct sx; [apply norm_range; lia|].
      all: match goal with Hl : load _ _ _ = Some _ |- _ => apply load_range in Hl end.
      all: specialize (Hk _ _ _ eq_refl).
      all: assert (2 ^ (8 * Z.of_nat k) <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia); cbn; lia.
  Qed.

  (** ** Well-formed evaluation orders *)

  Fixpoint wfo (ns : PositiveMap.tree node) (S : nid -> Prop) (l : list nid) : Prop :=
    match l with
    | [] => True
    | j :: l =>
        ~ S j /\ (exists n, PositiveMap.find j ns = Some n /\ forall a, In a (n_args n) -> S a) /\
        wfo ns (fun x => S x \/ x = j) l
    end.

  Lemma wfo_ext ns1 ns2 l : forall S1 S2,
    wfo ns1 S1 l -> (forall x, S1 x <-> S2 x) ->
    (forall j, In j l -> PositiveMap.find j ns2 = PositiveMap.find j ns1) -> wfo ns2 S2 l.
  Proof.
    induction l as [|j l IH]; cbn; intros S1 S2 H HS Hn; [easy|].
    destruct H as (Hj & (n & Hf & Ha) & Hw). split; [|split].
    - intros Hs; apply Hj, HS, Hs.
    - exists n; split; [rewrite Hn; auto|]. intros a Hin; apply HS; auto.
    - eapply IH; [exact Hw| |auto]. intros x; specialize (HS x); cbn; tauto.
  Qed.

  Lemma wfo_app ns l1 : forall S l2,
    wfo ns S (l1 ++ l2) <-> wfo ns S l1 /\ wfo ns (fun x => S x \/ In x l1) l2.
  Proof.
    induction l1 as [|j l1 IH]; cbn; intros S l2.
    - split; [intros H; split; [easy|] | intros [_ H]];
        (eapply wfo_ext; [exact H| |auto]); cbn; tauto.
    - rewrite IH. split.
      + intros (A & B & C & D). repeat split; auto. eapply wfo_ext; [exact D| |auto].
        intros x; split; intros Hx; repeat destruct Hx as [Hx|Hx]; subst; auto.
      + intros ((A & B & C) & D). repeat split; auto. eapply wfo_ext; [exact D| |auto].
        intros x; split; intros Hx; repeat destruct Hx as [Hx|Hx]; subst; auto.
  Qed.

  Lemma wfo_notin ns l : forall S j, wfo ns S l -> In j l -> ~ S j.
  Proof.
    induction l as [|k l IH]; cbn; intros S j H Hin; [easy|].
    destruct H as (Hk & _ & Hw). destruct Hin as [<-|Hin]; auto.
    intros Hj. apply (IH _ j Hw Hin). now left.
  Qed.

  Lemma wfo_node ns l : forall S j, wfo ns S l -> In j l ->
    exists n, PositiveMap.find j ns = Some n /\ forall a, In a (n_args n) -> S a \/ In a l.
  Proof.
    induction l as [|k l IH]; cbn; intros S j H Hin; [easy|].
    destruct H as (Hk & (n & Hf & Ha) & Hw). destruct Hin as [<-|Hin].
    - exists n; split; auto.
    - destruct (IH _ j Hw Hin) as (n' & Hf' & Ha'). exists n'; split; auto.
      intros a Hin'. destruct (Ha' a Hin') as [[|<-]|]; auto.
  Qed.

  Lemma wfo_nodup ns l : forall S, wfo ns S l -> NoDup l.
  Proof.
    induction l as [|j l IH]; cbn; intros S H; constructor.
    - destruct H as (_ & _ & Hw). intros Hin. apply (wfo_notin _ _ _ _ Hw Hin). now right.
    - destruct H as (_ & _ & Hw). eauto.
  Qed.

  Lemma wf_order_sound ns l : forall seen s, wf_order ns seen l = Some s ->
    wfo ns (fun x => PositiveSet.In x seen) l /\
    (forall x, PositiveSet.In x s <-> PositiveSet.In x seen \/ In x l).
  Proof.
    induction l as [|j l IH]; cbn; intros seen s H.
    - inversion H; subst. split; [easy|]. tauto.
    - destruct (PositiveMap.find j ns) as [n|] eqn:Ef; [|discriminate].
      destruct (negb (PositiveSet.mem j seen) && _) eqn:Eb; [|discriminate].
      apply andb_true_iff in Eb as [Hm Ha]. apply negb_true_iff in Hm.
      apply IH in H as [Hw Hs]. split; [split; [|split]|].
      + intros Hin. apply PositiveSet.mem_spec in Hin. congruence.
      + exists n; split; auto. intros a Hin. rewrite forallb_forall in Ha.
        apply PositiveSet.mem_spec, Ha, Hin.
      + eapply wfo_ext; [exact Hw| |auto]. intros x. rewrite PositiveSet.add_spec. tauto.
      + intros x. rewrite Hs, PositiveSet.add_spec.
        split; intros Hx; repeat destruct Hx as [Hx|Hx]; subst; auto.
  Qed.

  Lemma wf_order_complete ns l : forall S seen, wfo ns S l ->
    (forall x, S x <-> PositiveSet.In x seen) ->
    exists s, wf_order ns seen l = Some s /\
      (forall x, PositiveSet.In x s <-> PositiveSet.In x seen \/ In x l).
  Proof.
    induction l as [|j l IH]; cbn; intros S seen H HS.
    - exists seen; split; auto. tauto.
    - destruct H as (Hj & (n & Hf & Ha) & Hw). rewrite Hf.
      assert (Hm : PositiveSet.mem j seen = false).
      { destruct (PositiveSet.mem j seen) eqn:E; auto.
        apply PositiveSet.mem_spec, HS in E. contradiction. }
      assert (Hall : forallb (fun a => PositiveSet.mem a seen) (n_args n) = true).
      { apply forallb_forall; intros a Hin. apply PositiveSet.mem_spec, HS, Ha, Hin. }
      rewrite Hm, Hall. cbn.
      destruct (IH _ (PositiveSet.add j seen) Hw) as (s & Hs & Hss).
      { intros x. rewrite PositiveSet.add_spec, <- HS. tauto. }
      exists s; split; auto. intros x. rewrite Hss, PositiveSet.add_spec.
      split; intros Hx; repeat destruct Hx as [Hx|Hx]; subst; auto.
  Qed.

  Definition wfP (d : dag) : Prop :=
    wfo (d_nodes d) (fun _ => False) (d_order d) /\
    (forall a, In a (term_args (d_term d)) -> In a (d_order d)) /\
    (forall j, In j (d_order d) -> (j < d_next d)%positive).

  Lemma wf_dag_spec (d : dag) : wf_dag d = true <-> wfP d.
  Proof.
    unfold wf_dag, wfP. split.
    - destruct (wf_order _ _ _) as [seen|] eqn:E; [|discriminate].
      apply wf_order_sound in E as [Hw Hs].
      intros H. apply andb_true_iff in H as [Ht Hn]. rewrite forallb_forall in Ht, Hn.
      split; [|split].
      + eapply wfo_ext; [exact Hw| |auto]. intros x. split; [|easy].
        intros Hx. now apply PositiveSet.empty_spec in Hx.
      + intros a Ha. apply Ht, PositiveSet.mem_spec, Hs in Ha.
        destruct Ha as [Ha|]; auto. now apply PositiveSet.empty_spec in Ha.
      + intros j Hj. apply Pos.ltb_lt, Hn, Hj.
    - intros (Hw & Ht & Hn).
      destruct (wf_order_complete _ _ _ PositiveSet.empty Hw) as (s & -> & Hs).
      { intros x. split; [easy|]. intros Hx. now apply PositiveSet.empty_spec in Hx. }
      apply andb_true_iff; split; apply forallb_forall.
      + intros a Ha. apply PositiveSet.mem_spec, Hs. right. auto.
      + intros j Hj. apply Pos.ltb_lt, Hn, Hj.
  Qed.

  (** ** Evaluation of node lists *)

  Lemma eutt_weaken {A B} (R R' : A -> B -> Prop) (t : itree E A) (u : itree E B) :
    (forall a b, R a b -> R' a b) -> eutt R t u -> eutt R' t u.
  Proof. intros H. apply eqit_mono; auto. Qed.

  Lemma eval_nodes_app e fcur objs sp (d : dag) l1 l2 ne st :
    eval_nodes T e fcur objs sp d (l1 ++ l2) ne st ≈
    (p <- eval_nodes T e fcur objs sp d l1 ne st;; eval_nodes T e fcur objs sp d l2 (fst p) (snd p)).
  Proof.
    revert ne st; induction l1 as [|j l1 IH]; intros ne st; cbn [app eval_nodes].
    - rewrite bind_ret_l. reflexivity.
    - rewrite !bind_bind. apply eutt_eq_bind; intros n. rewrite !bind_bind.
      apply eutt_eq_bind; intros [v st']. cbv beta iota. apply IH.
  Qed.

  Lemma eval_nodes_agree e fcur objs sp (d1 d2 : dag) l : forall X ne1 ne2 st,
    wfo (d_nodes d1) X l ->
    (forall j, In j l -> PositiveMap.find j (d_nodes d2) = PositiveMap.find j (d_nodes d1)) ->
    (forall a, X a \/ In a l -> node_ty T d1 a = node_ty T d2 a) ->
    (forall a, X a -> PositiveMap.find a ne1 = PositiveMap.find a ne2) ->
    eutt (fun p1 p2 => snd p1 = snd p2 /\
            forall a, X a \/ In a l -> PositiveMap.find a (fst p1) = PositiveMap.find a (fst p2))
      (eval_nodes T e fcur objs sp d1 l ne1 st) (eval_nodes T e fcur objs sp d2 l ne2 st).
  Proof.
    induction l as [|j l IH]; intros X ne1 ne2 st Hw Hn Hty Hne; cbn [eval_nodes].
    - apply eutt_Ret. split; auto. intros a [Ha|[]]; auto.
    - destruct Hw as (Hj & (n & Hf & Ha) & Hw).
      rewrite (Hn j (or_introl eq_refl)), Hf. cbn [of_opt]. rewrite !bind_ret_l.
      eapply eutt_bind_eutt with (UU := Logic.eq).
      { apply eval_node_ext. intros a Hin. split; auto. }
      intros [v st'] ? <-. cbv beta iota.
      eapply eutt_weaken; [|apply (IH (fun x => X x \/ x = j))]; auto.
      + intros [n1 s1] [n2 s2] [Hs Ha']; split; auto. intros a Hx. apply Ha'.
        cbn in Hx. intuition (subst; auto).
      + intros a Hx. apply Hn. now right.
      + intros a Hx. apply Hty. cbn. intuition (subst; auto).
      + intros a [Hx| ->].
        * destruct (Pos.eq_dec a j) as [->|Ne]; [contradiction|].
          rewrite !PositiveMap.gso by auto. auto.
        * now rewrite !PositiveMap.gss.
  Qed.

  Lemma inv_mono objs sp (d : dag) (S S' : nid -> Prop) ne regs :
    inv T objs sp d S ne regs -> (forall x, S' x -> S x) -> inv T objs sp d S' ne regs.
  Proof. intros H HS x Hx. apply H, HS, Hx. Qed.

  Lemma inv_add objs sp (d : dag) S ne regs j v :
    inv T objs sp d S ne regs -> ~ S j -> closed T S (fun x => PositiveMap.find x (d_nodes d)) ->
    inv T objs sp d S (PositiveMap.add j v ne) regs.
  Proof.
    intros H Hj Hc x Hx. destruct (H x Hx) as (nx & w & Hf & Hw & Hr & Hs).
    assert (Ne : x <> j) by (intros ->; contradiction).
    exists nx, w. rewrite PositiveMap.gso by auto. split; [auto|split; [auto|split; [auto|]]].
    intros Hst. rewrite <- (Hs Hst). apply sval_ext. intros a Ha. split; auto.
    assert (a <> j) by (intros ->; apply Hj, (Hc x nx); auto).
    now rewrite PositiveMap.gso.
  Qed.

  Lemma inv_regs objs sp (d : dag) S ne regs regs' :
    inv T objs sp d S ne regs ->
    (forall x nx r, S x -> PositiveMap.find x (d_nodes d) = Some nx -> n_op nx = SCopyFromReg r ->
       PositiveMap.find r regs' = PositiveMap.find r regs) ->
    inv T objs sp d S ne regs'.
  Proof.
    intros H Hr x Hx. destruct (H x Hx) as (nx & w & Hf & Hw & Hb & Hs).
    exists nx, w. split; [auto|split; [auto|split; [auto|]]]. intros Hst. rewrite <- (Hs Hst).
    apply sval_regs. intros r Hop. eapply Hr; eauto.
  Qed.

  Definition rdO (O : nid -> Prop) (d : dag) : Prop :=
    forall j k nj nk r, O j -> O k ->
      PositiveMap.find j (d_nodes d) = Some nj -> PositiveMap.find k (d_nodes d) = Some nk ->
      n_op nj = SCopyFromReg r -> n_op nk <> SCopyToReg r.

  Definition regsO (O : nid -> Prop) (d : dag) (regs : PositiveMap.tree Z) : Prop :=
    forall j nj r v, O j -> PositiveMap.find j (d_nodes d) = Some nj ->
      n_op nj = SCopyFromReg r -> PositiveMap.find r regs = Some v -> 0 <= v < 2 ^ bits (n_ty nj).

  Lemma eval_nodes_inv e fcur objs sp (d : dag) (O : nid -> Prop) l : forall S ne st ne' st',
    Leaf (ne', st') (eval_nodes T e fcur objs sp d l ne st) ->
    wfo (d_nodes d) S l -> closed T S (fun x => PositiveMap.find x (d_nodes d)) ->
    (forall j, S j -> O j) -> (forall j, In j l -> O j) ->
    (forall j n, In j l -> PositiveMap.find j (d_nodes d) = Some n -> node_ok T n) ->
    rdO O d -> regsO O d (s_regs st) ->
    inv T objs sp d S ne (s_regs st) ->
    inv T objs sp d (fun x => S x \/ In x l) ne' (s_regs st') /\ regsO O d (s_regs st').
  Proof.
    induction l as [|j l IH]; intros S ne st ne' st' H Hw Hc HSO HlO Hok Hrd Hreg Hinv;
      cbn [eval_nodes] in H.
    - apply Leaf_Ret_inv in H. inversion H; subst. split; auto.
      eapply inv_mono; [exact Hinv|]. intros x [|[]]; auto.
    - destruct Hw as (Hj & (n & Hf & Ha) & Hw). rewrite Hf in H. cbn [of_opt] in H.
      apply leaf_ret_bind in H. apply Leaf_bind_inv in H as ([v st1] & Hv & H). cbv beta iota in H.
      assert (HokN : node_ok T n) by (eapply Hok; eauto; now left).
      assert (HjO : O j) by (apply HlO; now left).
      destruct (eval_leaf_info _ _ _ _ _ _ _ _ _ _ HokN Hv) as [Hrange Hst].
      { intros r x Hop Hx. eapply Hreg; eauto. }
      assert (Hregs1 : forall x nx r, O x -> PositiveMap.find x (d_nodes d) = Some nx ->
                n_op nx = SCopyFromReg r -> PositiveMap.find r (s_regs st1) = PositiveMap.find r (s_regs st)).
      { intros x nx r Hx Hfx Hop. destruct Hst as [-> | (r' & x' & Hop' & ->)]; auto.
        rewrite PositiveMap.gso; auto. intros <-. eapply (Hrd x j); eauto. }
      edestruct (IH (fun x => S x \/ x = j) (PositiveMap.add j v ne) st1 ne' st') as [Hi Hr];
        [exact H | exact Hw | | | | | exact Hrd | | |].
      + intros x nx a [Hx| ->] Hfx Hin.
        * left. eapply Hc; eauto.
        * left. rewrite Hf in Hfx. inversion Hfx; subst. auto.
      + intros x [ | -> ]; auto.
      + intros x Hx; apply HlO; now right.
      + intros x nx Hx; apply Hok; now right.
      + intros x nx r w Hx Hfx Hop Hw'. rewrite (Hregs1 x nx r) in Hw' by auto. eapply Hreg; eauto.
      + intros x [Hx| ->].
        * refine (inv_regs objs sp d S (PositiveMap.add j v ne) (s_regs st) (s_regs st1) _ _ x Hx); [apply inv_add; auto|]. intros y ny r Hy Hfy Hop.
          apply (Hregs1 y ny r); auto.
        * exists n, v. rewrite PositiveMap.gss. split; [auto|split; [auto|split; [auto|]]]. intros Hs.
          destruct (eval_stable_leaf _ _ _ _ _ _ _ _ _ _ Hs Hv) as [Hsv ->].
          rewrite <- Hsv. apply sval_ext. intros a Hin. split; auto.
          assert (a <> j) by (intros ->; apply Hj, Ha, Hin). now rewrite PositiveMap.gso.
      + split; auto. eapply inv_mono; [exact Hi|]. cbn. intros x Hx. intuition (subst; auto).
  Qed.

  Lemma eval_aux e fcur objs sp (d : dag) P aux : forall A next ne st,
    aux_ok T P A next aux -> aux_at T (fun j => PositiveMap.find j (d_nodes d)) next aux ->
    (forall a, A a -> PositiveMap.find a ne <> None) ->
    exists ne', eval_nodes T e fcur objs sp d (aux_ids next (List.length aux)) ne st ≈ Ret (ne', st) /\
      (forall a, ~ In a (aux_ids next (List.length aux)) -> PositiveMap.find a ne' = PositiveMap.find a ne).
  Proof.
    induction aux as [|m aux IH]; intros A next ne st Hok Hat Hne; cbn [List.length aux_ids eval_nodes].
    - exists ne; split; [reflexivity|auto].
    - destruct Hok as (Ha & Hr & Hnok & HP & Hok). destruct Hat as [Hf Hat].
      cbv beta in Hf.
      destruct (removable_total objs sp d ne (s_regs st) m Hr Hnok) as [v Hv].
      { intros a Hin; apply Hne, Ha, Hin. }
      destruct (IH _ _ (PositiveMap.add next v ne) st Hok Hat) as (ne' & Heq & Hne').
      { intros a [Ha'| ->]; [|now rewrite PositiveMap.gss].
        destruct (Pos.eq_dec a next) as [->|Ne]; [now rewrite PositiveMap.gss|].
        rewrite PositiveMap.gso by auto. auto. }
      exists ne'; split.
      + rewrite Hf. cbn [of_opt]. rewrite bind_ret_l.
        rewrite (eval_stable_ret e fcur objs sp d ne st m v (removable_stable _ Hr) Hv), bind_ret_l.
        exact Heq.
      + intros a Hin. rewrite Hne' by (intros H'; apply Hin; now right).
        rewrite PositiveMap.gso; auto. intros ->; apply Hin; now left.
  Qed.

  Lemma eval_term_ext objs sp (d1 d2 : dag) t ne1 ne2 st :
    (forall a, In a (term_args t) ->
       PositiveMap.find a ne1 = PositiveMap.find a ne2 /\ node_ty T d1 a = node_ty T d2 a) ->
    eval_term T objs sp d1 t ne1 st ≈ eval_term T objs sp d2 t ne2 st.
  Proof.
    intros H. destruct t; cbn [term_args eval_term] in *; unfold get.
    - rewrite (proj1 (H v (or_introl eq_refl))). reflexivity.
    - reflexivity.
    - rewrite (proj1 (H c (or_introl eq_refl))). reflexivity.
    - destruct (H a (or_introl eq_refl)) as [Ha Hta].
      destruct (H b (or_intror (or_introl eq_refl))) as [Hb _].
      rewrite Ha, Hb, Hta. reflexivity.
    - replace (map (fun a => PositiveMap.find a ne1) args)
        with (map (fun a => PositiveMap.find a ne2) args)
        by (apply map_ext_in; intros a Ha; symmetry; apply H, Ha).
      reflexivity.
  Qed.

  Lemma wfo_weaken ns1 ns2 l : forall S1 S2,
    wfo ns1 S1 l -> (forall x, S1 x -> S2 x) -> (forall j, In j l -> ~ S2 j) ->
    (forall j, In j l -> PositiveMap.find j ns2 = PositiveMap.find j ns1) -> wfo ns2 S2 l.
  Proof.
    induction l as [|j l IH]; cbn; intros S1 S2 H HS Hn Hf; [easy|].
    destruct H as (Hj & (n & Hfj & Ha) & Hw). split; [|split].
    - apply Hn; auto.
    - exists n; split; [rewrite Hf; auto|]. intros a Hin; apply HS; auto.
    - eapply IH; [exact Hw| | |auto].
      + intros x [Hx|Hx]; [left; auto|right; auto].
      + intros y Hy [Hy'|Hy'].
        * apply (Hn y); auto.
        * apply (wfo_notin _ _ _ _ Hw Hy). now right.
  Qed.

  (** ** Auxiliary nodes *)

  Lemma aux_ids_spec next k j :
    In j (aux_ids next k) <-> Zpos next <= Zpos j < Zpos next + Z.of_nat k.
  Proof.
    revert next; induction k as [|k IH]; intros next; cbn [aux_ids In]; [split; [easy|lia]|].
    rewrite IH, Pos2Z.inj_succ. split.
    - intros [<-|H]; lia.
    - intros H. destruct (Pos.eq_dec next j) as [<-|Ne]; [now left|right].
      assert (Zpos next <> Zpos j) by congruence. lia.
  Qed.

  Lemma add_aux_spec (ns : PositiveMap.tree node) next aux ns' next' ids :
    add_aux ns next aux = (ns', next', ids) ->
    ids = aux_ids next (List.length aux) /\
    Zpos next' = Zpos next + Z.of_nat (List.length aux) /\
    aux_at T (fun j => PositiveMap.find j ns') next aux /\
    (forall j, ~ In j ids -> PositiveMap.find j ns' = PositiveMap.find j ns).
  Proof.
    revert ns next ns' next' ids; induction aux as [|a aux IH]; intros ns next ns' next' ids H;
      cbn in H.
    - inversion H; subst. cbn. split; [reflexivity|split; [lia|split; [exact I|auto]]].
    - destruct (add_aux (PositiveMap.add next a ns) (Pos.succ next) aux) as [[ns1 next1] ids1] eqn:E.
      inversion H; subst. apply IH in E as (-> & Hn & Hat & Hf).
      cbn [List.length aux_ids]. split; [reflexivity|split; [|split]].
      + rewrite Hn, Pos2Z.inj_succ. lia.
      + split; auto. cbv beta. rewrite Hf; [apply PositiveMap.gss|].
        rewrite aux_ids_spec. lia.
      + intros j Hj. rewrite Hf by (intros H'; apply Hj; now right).
        apply PositiveMap.gso. intros ->; apply Hj; now left.
  Qed.

  Lemma aux_at_ext look look' next aux :
    aux_at T look next aux ->
    (forall j, In j (aux_ids next (List.length aux)) -> look' j = look j) -> aux_at T look' next aux.
  Proof.
    revert next; induction aux as [|a aux IH]; cbn; intros next H Hl; auto.
    destruct H as [H1 H2]. split.
    - rewrite Hl; auto.
    - apply IH; auto.
  Qed.

  Lemma aux_wfo P (ns : PositiveMap.tree node) aux : forall A next,
    aux_ok T P A next aux -> aux_at T (fun j => PositiveMap.find j ns) next aux ->
    (forall j, In j (aux_ids next (List.length aux)) -> ~ A j) ->
    wfo ns A (aux_ids next (List.length aux)).
  Proof.
    induction aux as [|a aux IH]; cbn; intros A next Hok Hat Hn; auto.
    destruct Hok as (Ha & _ & _ & _ & Hok). destruct Hat as [Hf Hat]. split; [|split].
    - apply Hn; auto.
    - exists a; split; auto.
    - apply IH; auto. intros j Hj [Hj'| ->].
      + apply (Hn j); auto.
      + apply aux_ids_spec in Hj. lia.
  Qed.

  Lemma aux_nodes P look aux : forall A next,
    aux_ok T P A next aux -> aux_at T look next aux ->
    forall j m, In j (aux_ids next (List.length aux)) -> look j = Some m ->
      removable (pure_mach T) m = true /\ node_ok T m /\ P m.
  Proof.
    induction aux as [|a aux IH]; cbn; intros A next Hok Hat j m Hj Hf; [easy|].
    destruct Hok as (_ & Hr & Hn & HP & Hok). destruct Hat as [Ha Hat].
    destruct Hj as [<-|Hj].
    - rewrite Ha in Hf. inversion Hf; subst. auto.
    - eapply IH; eauto.
  Qed.

  (** ** Vreg operations of a rewritten DAG come from the original *)

  Definition reg_op (m : node) : bool :=
    match n_op m with SCopyFromReg _ | SCopyToReg _ => true | _ => false end.

  Definition reg_from (d' d : dag) : Prop :=
    forall j m, In j (d_order d') -> PositiveMap.find j (d_nodes d') = Some m -> reg_op m = true ->
      exists k, In k (d_order d) /\ PositiveMap.find k (d_nodes d) = Some m.

  Lemma reg_from_refl d : reg_from d d.
  Proof. intros j m Hj Hf _. eauto. Qed.

  Lemma reg_from_trans d1 d2 d3 : reg_from d1 d2 -> reg_from d2 d3 -> reg_from d1 d3.
  Proof.
    intros H12 H23 j m Hj Hf Hr. destruct (H12 j m Hj Hf Hr) as (k & Hk & Hfk). eauto.
  Qed.

  Lemma rd_from d' d : reg_from d' d -> rd_disjoint T d -> rd_disjoint T d'.
  Proof.
    intros H Hd j k nj nk r Hj Hk Hfj Hfk Hop Hop'.
    destruct (H j nj Hj Hfj) as (j' & Hj' & Hfj'); [unfold reg_op; now rewrite Hop|].
    destruct (H k nk Hk Hfk) as (k' & Hk' & Hfk'); [unfold reg_op; now rewrite Hop'|].
    exact (Hd j' k' nj nk r Hj' Hk' Hfj' Hfk' Hop Hop').
  Qed.

  Lemma regs_from d' d regs : reg_from d' d -> regs_ok T d regs -> regs_ok T d' regs.
  Proof.
    intros H Hd j nj r v Hj Hf Hop Hv.
    destruct (H j nj Hj Hf) as (j' & Hj' & Hfj'); [unfold reg_op; now rewrite Hop|].
    eapply Hd; eauto.
  Qed.

  Lemma removable_reg_op m : removable (pure_mach T) m = true -> reg_op m = false.
  Proof. destruct m as [[] ? ?]; cbn; auto. Qed.

  Lemma node_ty_eq (d1 d2 : dag) a :
    PositiveMap.find a (d_nodes d1) = PositiveMap.find a (d_nodes d2) -> node_ty T d1 a = node_ty T d2 a.
  Proof. unfold node_ty. now intros ->. Qed.

  (** ** One rewrite of a node *)

  Lemma rewrite_step P PT r ns pre i post t next n aux n' ns1 next1 ids :
    rule_sound T P r ->
    dag_wf T P PT (mkDag ns (pre ++ i :: post) t next) ->
    PositiveMap.find i ns = Some n ->
    r_fire r (fun j => PositiveMap.find j ns) next n = Some (aux, n') ->
    add_aux ns next aux = (ns1, next1, ids) ->
    dag_wf T P PT (mkDag (PositiveMap.add i n' ns1) (pre ++ ids ++ i :: post) t next1) /\
    reg_from (mkDag (PositiveMap.add i n' ns1) (pre ++ ids ++ i :: post) t next1)
             (mkDag ns (pre ++ i :: post) t next) /\
    (forall e fcur objs sp st, regs_ok T (mkDag ns (pre ++ i :: post) t next) (s_regs st) ->
       dag_tree T e fcur objs sp (mkDag (PositiveMap.add i n' ns1) (pre ++ ids ++ i :: post) t next1) st
       ≈ dag_tree T e fcur objs sp (mkDag ns (pre ++ i :: post) t next) st).
  Proof.
    intros Hr Hwf Hfi Hfire Hadd.
    set (d := mkDag ns (pre ++ i :: post) t next).
    set (ns' := PositiveMap.add i n' ns1).
    set (d' := mkDag ns' (pre ++ ids ++ i :: post) t next1).
    destruct Hwf as (Hwd & Hok & HPT & Hrd).
    apply wf_dag_spec in Hwd as (Hw & Hta & Hlt). cbn [d_nodes d_order d_term d_next] in *.
    apply add_aux_spec in Hadd as (-> & Hnext1 & Hat1 & Hf1).
    pose proof (wfo_nodup _ _ _ Hw) as Hnd.
    apply wfo_app in Hw as [Hwpre Hw']. destruct Hw' as (Hi & (n0 & Hfi0 & Hargs) & Hwpost).
    rewrite Hfi in Hfi0; inversion Hfi0; subst n0; clear Hfi0.
    assert (Hord : forall j, In j (pre ++ i :: post) -> Zpos j < Zpos next).
    { intros j Hj. specialize (Hlt j Hj). lia. }
    assert (Hnids : forall j, In j (pre ++ i :: post) -> ~ In j (aux_ids next (List.length aux))).
    { intros j Hj Hj'. apply Hord in Hj. apply aux_ids_spec in Hj'. lia. }
    assert (Hipre : ~ In i pre) by (intros H; apply (NoDup_remove_2 _ _ _ Hnd), in_or_app; auto).
    assert (Hipost : ~ In i post) by (intros H; apply (NoDup_remove_2 _ _ _ Hnd), in_or_app; auto).
    assert (Hiids : ~ In i (aux_ids next (List.length aux)))
      by (apply Hnids, in_or_app; right; now left).
    assert (Hf' : forall j, j <> i -> ~ In j (aux_ids next (List.length aux)) ->
              PositiveMap.find j ns' = PositiveMap.find j ns).
    { intros j Hj Hj'. unfold ns'. rewrite PositiveMap.gso by auto. auto. }
    assert (Hfpre : forall j, In j pre -> PositiveMap.find j ns' = PositiveMap.find j ns).
    { intros j Hj. apply Hf'; [intros ->; contradiction|apply Hnids, in_or_app; auto]. }
    assert (Hfpost : forall j, In j post -> PositiveMap.find j ns' = PositiveMap.find j ns).
    { intros j Hj. apply Hf'; [intros ->; contradiction|apply Hnids, in_or_app; right; now right]. }
    assert (Hat' : aux_at T (fun j => PositiveMap.find j ns') next aux).
    { eapply aux_at_ext; [exact Hat1|]. intros j Hj. unfold ns'.
      rewrite PositiveMap.gso; auto. intros ->; contradiction. }
    assert (Hpre_args : forall j nj a, In j pre -> PositiveMap.find j ns = Some nj -> In a (n_args nj) ->
              In a pre).
    { intros j nj a Hj Hfj Ha. destruct (wfo_node _ _ _ j Hwpre Hj) as (nj' & Hfj' & Ha').
      rewrite Hfj in Hfj'; inversion Hfj'; subst. destruct (Ha' a Ha) as [[]|]; auto. }
    assert (Hokn : node_ok T n /\ P n) by (eapply Hok; eauto; apply in_or_app; right; now left).
    destruct (Hr _ _ _ _ _ (fun x => In x pre) Hfire) as
      (Haux & Hargs' & Hok' & HP' & Hty' & Hread & Hwrite & Hsem).
    { intros j nj a Hj Hfj Ha. eapply Hpre_args; eauto. }
    { intros j Hj. apply Hlt, in_or_app; auto. }
    { intros j nj Hj Hfj. eapply Hok; eauto. apply in_or_app; auto. }
    { intros a Ha. destruct (Hargs a Ha) as [[]|H]; exact H. }
    { apply Hokn. }
    { apply Hokn. }
    set (ids := aux_ids next (List.length aux)) in *.
    assert (Hrf : reg_from d' d).
    { intros j m Hj Hfj Hrop. cbn [d_order d_nodes d d'] in *.
      destruct (Pos.eq_dec j i) as [->|Nei].
      - unfold ns' in Hfj. rewrite PositiveMap.gss in Hfj. inversion Hfj; subst m.
        unfold reg_op in Hrop. destruct (n_op n') eqn:Eop; try discriminate.
        + destruct (Hread _ eq_refl) as [->|(k & Hk & Hfk)].
          * exists i; split; auto. apply in_or_app; right; now left.
          * exists k; split; auto. apply in_or_app; auto.
        + rewrite (Hwrite _ eq_refl). exists i; split; auto. apply in_or_app; right; now left.
      - destruct (In_dec Pos.eq_dec j ids) as [Hjid|Hjid].
        + unfold ns' in Hfj. rewrite PositiveMap.gso in Hfj by auto.
          destruct (aux_nodes _ _ _ _ _ Haux Hat1 j m Hjid Hfj) as (Hrm & _).
          rewrite removable_reg_op in Hrop by auto. discriminate.
        + rewrite Hf' in Hfj by auto. exists j; split; auto.
          apply in_app_iff in Hj as [Hj|Hj]; [apply in_or_app; auto|].
          apply in_app_iff in Hj as [Hj|Hj]; [contradiction|apply in_or_app; auto]. }
    assert (Hwf' : dag_wf T P PT d').
    { split; [|split; [|split]].
      - apply wf_dag_spec. cbn [d' d_nodes d_order d_term d_next]. split; [|split].
        + apply wfo_app. split.
          { eapply wfo_ext; [exact Hwpre| |exact Hfpre]. tauto. }
          apply wfo_app. split.
          { eapply wfo_ext; [eapply aux_wfo; [exact Haux|exact Hat'|]| |].
            - intros j Hj Hj'. eapply Hnids; [apply in_or_app; left; exact Hj'|exact Hj].
            - cbn. tauto.
            - auto. }
          split; [|split].
          { intros [[[]|H]|H]; contradiction. }
          { exists n'. cbn [d' d_nodes]. unfold ns'. rewrite PositiveMap.gss. split; auto.
            intros a Ha. destruct (Hargs' a Ha); auto. }
          eapply wfo_weaken; [exact Hwpost| | |].
          { intros x [[[]|Hx]| ->]; auto. }
          { intros j Hj [[[[]|Hj']|Hj']| ->].
            - apply (wfo_notin _ _ _ _ Hwpost Hj). left; right; auto.
            - apply (Hnids j); auto. apply in_or_app; right; right; auto.
            - contradiction. }
          { exact Hfpost. }
        + intros a Ha. apply Hta in Ha. apply in_app_iff in Ha as [Ha|Ha]; apply in_or_app; auto.
          right; apply in_or_app; auto.
        + intros j Hj. cbn [d' d_order d_next] in *. enough (Zpos j < Zpos next1) by lia. rewrite Hnext1.
          apply in_app_iff in Hj as [Hj|Hj]; [assert (Hj2 := Hord j (in_or_app _ _ _ (or_introl Hj))); lia|].
          apply in_app_iff in Hj as [Hj|Hj]; [apply aux_ids_spec in Hj; lia|].
          assert (In j (pre ++ i :: post)) by (apply in_or_app; auto). apply Hord in H. lia.
      - intros j m Hj Hfj. cbn [d' d_nodes d_order] in Hj, Hfj.
        destruct (Pos.eq_dec j i) as [->|Nei].
        + unfold ns' in Hfj. rewrite PositiveMap.gss in Hfj. inversion Hfj; subst m. auto.
        + destruct (In_dec Pos.eq_dec j ids) as [Hjid|Hjid].
          * unfold ns' in Hfj. rewrite PositiveMap.gso in Hfj by auto.
            destruct (aux_nodes _ _ _ _ _ Haux Hat1 j m Hjid Hfj) as (_ & ? & ?). auto.
          * rewrite Hf' in Hfj by auto. eapply Hok; [|exact Hfj].
            apply in_app_iff in Hj as [Hj|Hj]; [apply in_or_app; auto|].
            apply in_app_iff in Hj as [Hj|Hj]; [contradiction|apply in_or_app; auto].
      - exact HPT.
      - eapply rd_from; [exact Hrf|exact Hrd]. }
    split; [exact Hwf'|split; [exact Hrf|]].
    intros e fcur objs sp st Hregs.
    assert (Hregs' : regs_ok T d' (s_regs st)) by (eapply regs_from; eauto).
    destruct Hwf' as (_ & Hok2 & _ & Hrd2).
    unfold dag_tree. fold d d'. cbn [d d' d_order].
    rewrite (eval_nodes_app _ _ _ _ d' pre (ids ++ i :: post)),
            (eval_nodes_app _ _ _ _ d pre (i :: post)), !bind_bind.
    eapply eutt_bind_eutt_gen.
    { apply (eval_nodes_agree e fcur objs sp d' d pre (fun _ => False)).
      - eapply wfo_ext; [exact Hwpre| |exact Hfpre]. tauto.
      - intros j Hj. symmetry. now apply Hfpre.
      - intros a [[]|Ha]. apply node_ty_eq. cbn. now apply Hfpre.
      - intros a []. }
    intros [ne1 st1] [ne1' st1'] Hl1 _ [Hs1 Hag1]. cbn [fst snd] in Hs1, Hag1. subst st1'.
    destruct (eval_nodes_inv e fcur objs sp d' (fun x => In x (d_order d')) pre
                (fun _ => False) _ _ _ _ Hl1) as [Hinv1 Hreg1].
    { eapply wfo_ext; [exact Hwpre| |exact Hfpre]. tauto. }
    { intros x nx a []. }
    { intros j []. }
    { intros j Hj. cbn. apply in_or_app; auto. }
    { intros j m Hj Hfj. eapply Hok2; [|exact Hfj]. cbn. apply in_or_app; auto. }
    { exact Hrd2. }
    { exact Hregs'. }
    { intros x []. }
    cbn [fst snd].
    rewrite (eval_nodes_app _ _ _ _ d' ids (i :: post)), bind_bind.
    destruct (eval_aux e fcur objs sp d' P aux (fun x => In x pre) next ne1 st1 Haux Hat')
      as (ne2 & Hae & Hne2).
    { intros a Ha. destruct (Hinv1 a (or_intror Ha)) as (? & ? & _ & -> & _). discriminate. }
    fold ids in Hae, Hne2.
    assert (Hinv2 : inv T objs sp d' (fun x => In x pre \/ In x ids) ne2 (s_regs st1)).
    { destruct (eval_nodes_inv e fcur objs sp d' (fun x => In x (d_order d')) ids
                  (fun x => In x pre) ne1 st1 ne2 st1) as [Hinv2' _].
      - rewrite Hae. apply Leaf_Ret.
      - eapply aux_wfo; [exact Haux|exact Hat'|]. intros j Hj Hj'.
        eapply Hnids; [apply in_or_app; left; exact Hj'|exact Hj].
      - intros j nj a Hj Hfj Ha. cbn in Hfj. rewrite Hfpre in Hfj by auto. eapply Hpre_args; eauto.
      - intros j Hj. cbn. apply in_or_app; auto.
      - intros j Hj. cbn. apply in_or_app; right; apply in_or_app; auto.
      - intros j m Hj Hfj. eapply Hok2; [|exact Hfj]. cbn. apply in_or_app; right; apply in_or_app; auto.
      - exact Hrd2.
      - exact Hreg1.
      - eapply inv_mono; [exact Hinv1|]. cbv beta; auto.
      - exact Hinv2'. }
    rewrite Hae, bind_ret_l. cbn [fst snd eval_nodes].
    replace (PositiveMap.find i (d_nodes d')) with (Some n')
      by (cbn; unfold ns'; now rewrite PositiveMap.gss).
    replace (PositiveMap.find i (d_nodes d)) with (Some n) by (cbn; now rewrite Hfi).
    cbn [of_opt]. rewrite !bind_ret_l, !bind_bind.
    eapply eutt_bind_eutt_gen with (UU := Logic.eq).
    { rewrite (Hsem e fcur objs sp d' ne2 st1); [| | exact Hat' | exact Hinv2].
      - apply eval_node_ext. intros a Ha. destruct (Hargs a Ha) as [[]|Ha']. split.
        + rewrite Hne2 by (intros H'; eapply Hnids; [apply in_or_app; left; exact Ha'|exact H']).
          apply Hag1. now right.
        + apply node_ty_eq. cbn. now apply Hfpre.
      - intros j Hj. cbn. now apply Hfpre. }
    intros [v st2] [v' st2'] _ _ Heq. inversion Heq; subst v' st2'. cbv beta iota.
    eapply eutt_bind_eutt.
    { apply (eval_nodes_agree e fcur objs sp d' d post (fun x => In x pre \/ x = i)).
      - eapply wfo_ext; [exact Hwpost| |exact Hfpost]. intros x. cbn. tauto.
      - intros j Hj. symmetry. now apply Hfpost.
      - intros a [[Ha| ->]|Ha].
        + apply node_ty_eq. cbn. now apply Hfpre.
        + unfold node_ty. cbn. unfold ns'. rewrite PositiveMap.gss, Hfi. auto.
        + apply node_ty_eq. cbn. now apply Hfpost.
      - intros a [Ha| ->]; [|now rewrite !PositiveMap.gss].
        assert (a <> i) by (intros ->; contradiction).
        rewrite !PositiveMap.gso by auto.
        rewrite Hne2 by (intros H'; eapply Hnids; [apply in_or_app; left; exact Ha|exact H']).
        apply Hag1. now right. }
    intros [ne3 st3] [ne3' st3'] [Hs3 Hag3]. cbn [fst snd] in Hs3, Hag3. subst st3'.
    cbv beta iota. cbn [d d' d_term].
    apply eval_term_ext. intros a Ha. apply Hta in Ha. split.
    - apply Hag3. apply in_app_iff in Ha as [Ha|[<-|Ha]]; auto.
    - apply in_app_iff in Ha as [Ha|[<-|Ha]].
      + apply node_ty_eq. cbn. now apply Hfpre.
      + unfold node_ty. cbn. unfold ns'. rewrite PositiveMap.gss, Hfi. auto.
      + apply node_ty_eq. cbn. now apply Hfpost.
  Qed.
  (** ** Composing rewrites *)

  Definition rw_ok P PT (d' d : dag) : Prop :=
    dag_wf T P PT d' /\ reg_from d' d /\
    (forall e fcur objs sp st, regs_ok T d (s_regs st) ->
       dag_tree T e fcur objs sp d' st ≈ dag_tree T e fcur objs sp d st).

  Lemma rw_ok_refl P PT d : dag_wf T P PT d -> rw_ok P PT d d.
  Proof. intros H. split; [exact H|split; [apply reg_from_refl|intros; reflexivity]]. Qed.

  Lemma rw_ok_trans P PT d1 d2 d3 : rw_ok P PT d1 d2 -> rw_ok P PT d2 d3 -> rw_ok P PT d1 d3.
  Proof.
    intros (Hw1 & Hr12 & He12) (_ & Hr23 & He23). split; [exact Hw1|split].
    - eapply reg_from_trans; eauto.
    - intros e fcur objs sp st Hregs. etransitivity.
      + apply He12. eapply regs_from; eauto.
      + apply He23, Hregs.
  Qed.

  Lemma fire_sound (P : node -> Prop) rs look next n x :
    Forall (rule_sound T P) rs -> fire rs look next n = Some x ->
    exists r, rule_sound T P r /\ r_fire r look next n = Some x.
  Proof.
    induction rs as [|r rs IH]; cbn; intros Hf H; [discriminate|].
    inversion Hf; subst. destruct (r_fire r look next n) eqn:E.
    - inversion H; subst. eauto.
    - eauto.
  Qed.

  Lemma rw_list_ok P PT rs t fuel : forall ns next work done ns' next' order,
    Forall (rule_sound T P) rs ->
    dag_wf T P PT (mkDag ns (rev done ++ work) t next) ->
    rw_list fuel rs ns next work done = (ns', next', order) ->
    rw_ok P PT (mkDag ns' order t next') (mkDag ns (rev done ++ work) t next).
  Proof.
    induction fuel as [|fuel IH]; intros ns next work done ns' next' order Hrs Hwf Hrw;
      cbn [rw_list] in Hrw.
    - inversion Hrw; subst. now apply rw_ok_refl.
    - destruct work as [|i work].
      + inversion Hrw; subst. rewrite app_nil_r in *. now apply rw_ok_refl.
      + assert (Hskip : rw_list fuel rs ns next work (i :: done) = (ns', next', order) ->
                        rw_ok P PT (mkDag ns' order t next') (mkDag ns (rev done ++ i :: work) t next)).
        { intros H. replace (rev done ++ i :: work) with (rev (i :: done) ++ work) in *
            by (cbn; now rewrite <- app_assoc).
          eapply IH; eauto. }
        destruct (PositiveMap.find i ns) as [n|] eqn:Ef; [|apply Hskip; exact Hrw].
        destruct (fire rs (fun j => PositiveMap.find j ns) next n) as [[aux n']|] eqn:Efire;
          [|apply Hskip; exact Hrw].
        destruct (add_aux ns next aux) as [[ns1 next1] ids] eqn:Ea.
        apply (fire_sound P) in Efire as (r & Hr & Hfire); [|exact Hrs].
        destruct (rewrite_step P PT r ns (rev done) i work t next n aux n' ns1 next1 ids
                    Hr Hwf Ef Hfire Ea) as (Hwf' & Hrf & Heq).
        eapply rw_ok_trans; [|split; [exact Hwf'|split; [exact Hrf|exact Heq]]].
        exact (IH _ _ _ _ _ _ _ Hrs Hwf' Hrw).
  Qed.

  (** ** One rewrite of the terminator *)

  Lemma term_step P PT tr ns order t next aux t' ns1 next1 ids :
    trule_sound T P PT tr -> dag_wf T P PT (mkDag ns order t next) ->
    t_fire tr (fun j => PositiveMap.find j ns) next t = Some (aux, t') ->
    add_aux ns next aux = (ns1, next1, ids) ->
    rw_ok P PT (mkDag ns1 (order ++ ids) t' next1) (mkDag ns order t next).
  Proof.
    intros Htr Hwf Hfire Hadd.
    set (d := mkDag ns order t next).
    set (d' := mkDag ns1 (order ++ ids) t' next1).
    destruct Hwf as (Hwd & Hok & HPT & Hrd).
    apply wf_dag_spec in Hwd as (Hw & Hta & Hlt). cbn [d_nodes d_order d_term d_next] in *.
    apply add_aux_spec in Hadd as (-> & Hnext1 & Hat1 & Hf1).
    assert (Hord : forall j, In j order -> Zpos j < Zpos next).
    { intros j Hj. specialize (Hlt j Hj). lia. }
    assert (Hnids : forall j, In j order -> ~ In j (aux_ids next (List.length aux))).
    { intros j Hj Hj'. apply Hord in Hj. apply aux_ids_spec in Hj'. lia. }
    assert (Hclosed : closed T (fun x => In x order) (fun j => PositiveMap.find j ns)).
    { intros j nj a Hj Hfj Ha. destruct (wfo_node _ _ _ j Hw Hj) as (nj' & Hfj' & Ha').
      rewrite Hfj in Hfj'; inversion Hfj'; subst. destruct (Ha' a Ha) as [[]|]; auto. }
    destruct (Htr _ _ _ _ _ (fun x => In x order) Hfire) as (Haux & Hargs' & HPT' & Hsem).
    { exact Hclosed. }
    { intros j Hj. apply Hlt, Hj. }
    { intros j nj Hj Hfj. eapply Hok; eauto. }
    { exact Hta. }
    { exact HPT. }
    set (ids := aux_ids next (List.length aux)) in *.
    assert (Hfo : forall j, In j order -> PositiveMap.find j ns1 = PositiveMap.find j ns).
    { intros j Hj. apply Hf1, Hnids, Hj. }
    assert (Hrf : reg_from d' d).
    { intros j m Hj Hfj Hrop. cbn [d_order d_nodes d d'] in *.
      destruct (In_dec Pos.eq_dec j ids) as [Hjid|Hjid].
      - destruct (aux_nodes _ _ _ _ _ Haux Hat1 j m Hjid Hfj) as (Hrm & _).
        rewrite removable_reg_op in Hrop by auto. discriminate.
      - rewrite Hf1 in Hfj by auto. exists j; split; auto.
        apply in_app_iff in Hj as [Hj|Hj]; [auto|contradiction]. }
    assert (Hwf' : dag_wf T P PT d').
    { split; [|split; [|split]].
      - apply wf_dag_spec. unfold wfP. cbn [d' d_nodes d_order d_term d_next]. split; [|split].
        + apply wfo_app. split.
          { eapply wfo_ext; [exact Hw| |exact Hfo]. tauto. }
          eapply wfo_ext; [eapply aux_wfo; [exact Haux|exact Hat1|]| |].
          * intros j Hj Hj'. eapply Hnids; [exact Hj'|exact Hj].
          * cbn. tauto.
          * auto.
        + intros a Ha. destruct (Hargs' a Ha); apply in_or_app; auto.
        + intros j Hj. enough (Zpos j < Zpos next1) by lia. rewrite Hnext1.
          apply in_app_iff in Hj as [Hj|Hj]; [apply Hord in Hj; lia|].
          apply aux_ids_spec in Hj. lia.
      - intros j m Hj Hfj. cbn [d' d_nodes d_order] in Hj, Hfj.
        destruct (In_dec Pos.eq_dec j ids) as [Hjid|Hjid].
        + destruct (aux_nodes _ _ _ _ _ Haux Hat1 j m Hjid Hfj) as (_ & ? & ?). auto.
        + rewrite Hf1 in Hfj by auto. eapply Hok; [|exact Hfj].
          apply in_app_iff in Hj as [Hj|Hj]; [auto|contradiction].
      - exact HPT'.
      - eapply rd_from; [exact Hrf|exact Hrd]. }
    split; [exact Hwf'|split; [exact Hrf|]].
    intros e fcur objs sp st Hregs.
    assert (Hregs' : regs_ok T d' (s_regs st)) by (eapply regs_from; eauto).
    destruct Hwf' as (_ & Hok2 & _ & Hrd2).
    unfold dag_tree. fold d d'. cbn [d d' d_order d_term].
    rewrite (eval_nodes_app _ _ _ _ d' order ids), bind_bind.
    eapply eutt_bind_eutt_gen.
    { apply (eval_nodes_agree e fcur objs sp d' d order (fun _ => False)).
      - eapply wfo_ext; [exact Hw| |exact Hfo]. tauto.
      - intros j Hj. symmetry. now apply Hfo.
      - intros a [[]|Ha]. apply node_ty_eq. cbn. now apply Hfo.
      - intros a []. }
    intros [ne1 st1] [ne1' st1'] Hl1 _ [Hs1 Hag1]. cbn [fst snd] in Hs1, Hag1. subst st1'.
    destruct (eval_nodes_inv e fcur objs sp d' (fun x => In x (d_order d')) order
                (fun _ => False) _ _ _ _ Hl1) as [Hinv1 Hreg1].
    { eapply wfo_ext; [exact Hw| |exact Hfo]. tauto. }
    { intros x nx a []. }
    { intros j []. }
    { intros j Hj. cbn. apply in_or_app; auto. }
    { intros j m Hj Hfj. eapply Hok2; [|exact Hfj]. cbn. apply in_or_app; auto. }
    { exact Hrd2. }
    { exact Hregs'. }
    { intros x []. }
    cbn [fst snd].
    destruct (eval_aux e fcur objs sp d' P aux (fun x => In x order) next ne1 st1 Haux Hat1)
      as (ne2 & Hae & Hne2).
    { intros a Ha. destruct (Hinv1 a (or_intror Ha)) as (? & ? & _ & -> & _). discriminate. }
    fold ids in Hae, Hne2.
    assert (Hinv2 : inv T objs sp d' (fun x => In x order \/ In x ids) ne2 (s_regs st1)).
    { destruct (eval_nodes_inv e fcur objs sp d' (fun x => In x (d_order d')) ids
                  (fun x => In x order) ne1 st1 ne2 st1) as [Hinv2' _].
      - rewrite Hae. apply Leaf_Ret.
      - eapply aux_wfo; [exact Haux|exact Hat1|]. intros j Hj Hj'.
        eapply Hnids; [exact Hj'|exact Hj].
      - intros j nj a Hj Hfj Ha. cbn in Hfj. rewrite Hfo in Hfj by auto. eapply Hclosed; eauto.
      - intros j Hj. cbn. apply in_or_app; auto.
      - intros j Hj. cbn. apply in_or_app; auto.
      - intros j m Hj Hfj. eapply Hok2; [|exact Hfj]. cbn. apply in_or_app; auto.
      - exact Hrd2.
      - exact Hreg1.
      - eapply inv_mono; [exact Hinv1|]. cbv beta; auto.
      - exact Hinv2'. }
    rewrite Hae, bind_ret_l. cbv beta iota.
    rewrite (Hsem objs sp d' ne2 st1); [| | exact Hat1 | exact Hinv2].
    - apply eval_term_ext. intros a Ha. apply Hta in Ha. split.
      + rewrite Hne2 by (apply Hnids, Ha). apply Hag1. now right.
      + apply node_ty_eq. cbn. now apply Hfo.
    - intros j Hj. cbn. now apply Hfo.
  Qed.

  Lemma rw_term_ok P PT tr fuel : forall d, trule_sound T P PT tr -> dag_wf T P PT d ->
    rw_ok P PT (rw_term fuel tr d) d.
  Proof.
    induction fuel as [|fuel IH]; intros [ns order t next] Htr Hwf;
      cbn [rw_term d_nodes d_next d_term d_order].
    - now apply rw_ok_refl.
    - destruct (t_fire tr (fun j => PositiveMap.find j ns) next t) as [[aux t']|] eqn:Ef;
        [|now apply rw_ok_refl].
      destruct (add_aux ns next aux) as [[ns1 next1] ids] eqn:Ea.
      pose proof (term_step P PT tr ns order t next aux t' ns1 next1 ids Htr Hwf Ef Ea) as Hs.
      eapply rw_ok_trans; [apply IH; [exact Htr|exact (proj1 Hs)]|exact Hs].
  Qed.

  Lemma rewrite_dag_ok P PT fuel rs tr (d : dag) :
    Forall (rule_sound T P) rs -> trule_sound T P PT tr -> dag_wf T P PT d ->
    rw_ok P PT (rewrite_dag fuel rs tr d) d.
  Proof.
    intros Hrs Htr Hwf. unfold rewrite_dag. cbv zeta.
    pose proof (rw_term_ok P PT tr fuel d Htr Hwf) as H1.
    destruct (rw_term fuel tr d) as [ns order t next]. cbn [d_nodes d_order d_term d_next].
    match goal with |- context [rw_list ?f rs ns next order []] =>
      destruct (rw_list f rs ns next order []) as [[ns' next'] order'] eqn:E end.
    eapply rw_ok_trans; [|exact H1].
    exact (rw_list_ok P PT rs t _ ns next order [] ns' next' order' Hrs (proj1 H1) E).
  Qed.

  (** ** Sweep *)

  Lemma fold_add_spec xs : forall s a,
    PositiveSet.In a (fold_left (fun s a => PositiveSet.add a s) xs s) <-> PositiveSet.In a s \/ In a xs.
  Proof.
    induction xs as [|x xs IH]; cbn; intros s a; [tauto|].
    rewrite IH, PositiveSet.add_spec. intuition (subst; auto).
  Qed.

  Fixpoint swp (ns : PositiveMap.tree node) (l : list nid) (live : PositiveSet.t)
    : PositiveSet.t * list nid :=
    match l with
    | [] => (live, [])
    | i :: l =>
        let '(live1, kept1) := swp ns l live in
        match PositiveMap.find i ns with
        | Some n =>
            if PositiveSet.mem i live1 || negb (removable (pure_mach T) n)
            then (fold_left (fun s a => PositiveSet.add a s) (n_args n) live1, i :: kept1)
            else (live1, kept1)
        | None => (live1, kept1)
        end
    end.

  Lemma sweep_fold ns l live kept0 :
    fold_left (fun '(live, kept) i =>
        match PositiveMap.find i ns with
        | Some n =>
            if PositiveSet.mem i live || negb (removable (pure_mach T) n)
            then (fold_left (fun s a => PositiveSet.add a s) (n_args n) live, i :: kept)
            else (live, kept)
        | None => (live, kept)
        end) (rev l) (live, kept0) =
    let '(lv, k) := swp ns l live in (lv, k ++ kept0).
  Proof.
    revert live kept0; induction l as [|i l IH]; intros live kept0; [reflexivity|].
    cbn [rev swp]. rewrite fold_left_app, IH. cbn [fold_left].
    destruct (swp ns l live) as [lv1 k1]. cbv beta iota.
    destruct (PositiveMap.find i ns); [|reflexivity].
    destruct (_ || _); reflexivity.
  Qed.

  Inductive subseq : list nid -> list nid -> Prop :=
  | ss_nil : subseq [] []
  | ss_skip x l1 l2 : subseq l1 l2 -> subseq l1 (x :: l2)
  | ss_take x l1 l2 : subseq l1 l2 -> subseq (x :: l1) (x :: l2).

  Lemma subseq_in l1 l2 a : subseq l1 l2 -> In a l1 -> In a l2.
  Proof. induction 1; cbn; intuition. Qed.

  Lemma swp_spec ns l : forall S live live' kept',
    swp ns l live = (live', kept') -> wfo ns S l ->
    (forall a, PositiveSet.In a live -> PositiveSet.In a live') /\
    subseq kept' l /\
    (forall k nk a, In k kept' -> PositiveMap.find k ns = Some nk -> In a (n_args nk) ->
       PositiveSet.In a live') /\
    (forall a, PositiveSet.In a live' -> In a l -> In a kept').
  Proof.
    induction l as [|i l IH]; cbn [swp]; intros S live live' kept' Hs Hw.
    - inversion Hs; subst. split; [auto|split; [constructor|split]]; intros; contradiction.
    - destruct Hw as (Hi & (n & Hf & Ha) & Hw).
      destruct (swp ns l live) as [live1 kept1] eqn:E.
      destruct (IH _ _ _ _ E Hw) as (H1 & H2 & H3 & H4).
      rewrite Hf in Hs.
      assert (Hnl : forall a, In a (n_args n) -> ~ In a (i :: l)).
      { intros a Ha' [<-|Hin]; [apply Hi, Ha, Ha'|].
        apply (wfo_notin _ _ _ _ Hw Hin). left. apply Ha, Ha'. }
      destruct (PositiveSet.mem i live1 || negb (removable (pure_mach T) n)) eqn:Ek;
        inversion Hs; subst; clear Hs.
      + split; [|split; [|split]].
        * intros a Hl. apply fold_add_spec. left. auto.
        * apply ss_take, H2.
        * intros k nk a [<-|Hk] Hfk Hin; apply fold_add_spec.
          -- rewrite Hf in Hfk; inversion Hfk; subst. now right.
          -- left. eapply H3; eauto.
        * intros a Ha' [<-|Hin]; [now left|right].
          apply fold_add_spec in Ha' as [Ha'|Ha']; [auto|].
          exfalso. apply (Hnl a Ha'). now right.
      + split; [auto|split; [|split; [auto|]]].
        * apply ss_skip, H2.
        * intros a Ha' [<-|Hin]; [|auto].
          apply orb_false_iff in Ek as [Ek _]. apply PositiveSet.mem_spec in Ha'. congruence.
  Qed.

  Lemma wfo_subseq ns sub l : subseq sub l -> forall S S',
    wfo ns S l -> (forall x, S' x -> S x) ->
    (forall k nk a, In k sub -> PositiveMap.find k ns = Some nk -> In a (n_args nk) -> S a -> S' a) ->
    (forall k nk a, In k sub -> PositiveMap.find k ns = Some nk -> In a (n_args nk) -> In a l -> In a sub) ->
    wfo ns S' sub.
  Proof.
    induction 1 as [|x l1 l2 Hs IH|x l1 l2 Hs IH]; cbn; intros S S' Hw HS H1 H2; [easy| |].
    - destruct Hw as (Hx & _ & Hw).
      apply (IH _ S' Hw).
      + intros y Hy; left; auto.
      + intros k nk a Hk Hfk Ha [Ha'| ->].
        * eapply H1; eauto.
        * exfalso. assert (Hin : In x l1) by (eapply H2; eauto; now left).
          apply (wfo_notin _ _ _ _ Hw (subseq_in _ _ _ Hs Hin)). now right.
      + intros k nk a Hk Hfk Ha Hin. eapply H2; [exact Hk|exact Hfk|exact Ha|now right].
    - destruct Hw as (Hx & (n & Hf & Ha) & Hw). split; [|split].
      + intros Hx'. apply Hx, HS, Hx'.
      + exists n; split; auto. intros a Hin. eapply H1; [now left|exact Hf|exact Hin|]. apply Ha, Hin.
      + apply (IH _ _ Hw).
        * intros y [Hy| ->]; [left; auto|now right].
        * intros k nk a Hk Hfk Ha' Hor. destruct Hor as [Ha''|Hax]; [left; apply (H1 k nk a); [now right|exact Hfk|exact Ha'|exact Ha'']|subst; now right].
        * intros k nk a Hk Hfk Ha' Hin.
          destruct (H2 k nk a (or_intror Hk) Hfk Ha' (or_intror Hin)) as [<-|]; auto.
          exfalso. apply (wfo_notin _ _ _ _ Hw Hin). now right.
  Qed.

  Lemma sweep_find_kept (ns : PositiveMap.tree node) order kept j : In j kept ->
    PositiveMap.find j (fold_left (fun ns i => if existsb (Pos.eqb i) kept then ns else PositiveMap.remove i ns)
                          order ns) = PositiveMap.find j ns.
  Proof.
    intros Hj. revert ns; induction order as [|i order IH]; intros ns; cbn [fold_left]; [reflexivity|].
    rewrite IH. destruct (existsb (Pos.eqb i) kept) eqn:E; [reflexivity|].
    rewrite PositiveMap.gro; [reflexivity|]. intros Heq. rewrite <- Heq in E.
    rewrite (proj2 (existsb_exists _ _)) in E; [discriminate|].
    exists j; split; [auto|apply Pos.eqb_refl].
  Qed.

  Lemma sweep_eval e fcur objs sp (d d' : dag) l : forall S live live1 kept1 ne ne' st,
    swp (d_nodes d) l live = (live1, kept1) ->
    wfo (d_nodes d) S l ->
    (forall j n, In j l -> PositiveMap.find j (d_nodes d) = Some n -> node_ok T n) ->
    (forall j, In j kept1 -> PositiveMap.find j (d_nodes d') = PositiveMap.find j (d_nodes d)) ->
    (forall k nk a, In k kept1 -> PositiveMap.find k (d_nodes d) = Some nk -> In a (n_args nk) ->
       node_ty T d' a = node_ty T d a) ->
    (forall a, S a -> PositiveMap.find a ne <> None) ->
    (forall a, PositiveSet.In a live1 -> PositiveMap.find a ne' = PositiveMap.find a ne) ->
    eutt (fun p1 p2 => snd p1 = snd p2 /\
            forall a, PositiveSet.In a live -> PositiveMap.find a (fst p1) = PositiveMap.find a (fst p2))
      (eval_nodes T e fcur objs sp d' kept1 ne' st) (eval_nodes T e fcur objs sp d l ne st).
  Proof.
    induction l as [|i l IH]; intros S live live1 kept1 ne ne' st Hs Hw Hok Hfk Hty HS Hag;
      cbn [swp] in Hs.
    - inversion Hs; subst. cbn [eval_nodes]. apply eutt_Ret. split; auto.
    - destruct Hw as (Hi & (n & Hf & Ha) & Hw).
      destruct (swp (d_nodes d) l live) as [live2 kept2] eqn:E.
      rewrite Hf in Hs.
      assert (Hokn : node_ok T n) by (apply (Hok i n); [now left|exact Hf]).
      assert (Hok' : forall j n, In j l -> PositiveMap.find j (d_nodes d) = Some n -> node_ok T n)
        by (intros j m Hj Hm; apply (Hok j m); [now right|exact Hm]).
      assert (HS' : forall v a, S a \/ a = i -> PositiveMap.find a (PositiveMap.add i v ne) <> None).
      { intros v a [Ha'| ->]; [|now rewrite PositiveMap.gss].
        destruct (Pos.eq_dec a i) as [->|Ne]; [now rewrite PositiveMap.gss|].
        rewrite PositiveMap.gso by auto. auto. }
      destruct (PositiveSet.mem i live2 || negb (removable (pure_mach T) n)) eqn:Ek;
        inversion Hs; subst live1 kept1; clear Hs.
      + cbn [eval_nodes]. rewrite (Hfk i (or_introl eq_refl)), Hf. cbn [of_opt]. rewrite !bind_ret_l.
        eapply eutt_bind_eutt with (UU := Logic.eq).
        { apply eval_node_ext. intros a Hin. split.
          - apply Hag, fold_add_spec. now right.
          - eapply Hty; [now left|exact Hf|exact Hin]. }
        intros [v st'] ? <-. cbv beta iota.
        apply (IH (fun x => S x \/ x = i) live live2 kept2 (PositiveMap.add i v ne)
                 (PositiveMap.add i v ne') st' E Hw Hok').
        * intros j Hj. apply Hfk. now right.
        * intros k nk a Hk. apply Hty. now right.
        * apply HS'.
        * intros a Ha'. destruct (Pos.eq_dec a i) as [->|Ne]; [now rewrite !PositiveMap.gss|].
          rewrite !PositiveMap.gso by auto. apply Hag, fold_add_spec. now left.
      + apply orb_false_iff in Ek as [Em Er]. apply negb_false_iff in Er.
        destruct (removable_total objs sp d ne (s_regs st) n Er Hokn) as [v Hv].
        { intros a Hin. apply HS, Ha, Hin. }
        cbn [eval_nodes]. rewrite Hf. cbn [of_opt]. rewrite bind_ret_l.
        rewrite (eval_stable_ret e fcur objs sp d ne st n v (removable_stable _ Er) Hv), bind_ret_l.
        cbv beta iota.
        apply (IH (fun x => S x \/ x = i) live live2 kept2 (PositiveMap.add i v ne) ne' st E Hw Hok');
          auto.
        intros a Ha'. assert (a <> i) by (intros ->; apply PositiveSet.mem_spec in Ha'; congruence).
        rewrite PositiveMap.gso by auto. auto.
  Qed.

  Lemma sweep_ok P PT (d : dag) : dag_wf T P PT d -> rw_ok P PT (sweep (pure_mach T) d) d.
  Proof.
    intros Hwf. destruct d as [ns order t next].
    unfold sweep. cbv zeta. cbn [d_nodes d_order d_term d_next].
    rewrite sweep_fold.
    set (init := fold_left (fun s a => PositiveSet.add a s) (term_args t) PositiveSet.empty).
    destruct (swp ns order init) as [live K] eqn:Esw. rewrite app_nil_r.
    destruct Hwf as (Hwd & Hok & HPT & Hrd).
    apply wf_dag_spec in Hwd as (Hw & Hta & Hlt). cbn [d_nodes d_order d_term d_next] in *.
    destruct (swp_spec ns order (fun _ => False) init live K Esw Hw) as (H1 & H2 & H3 & H4).
    assert (HKo : forall j, In j K -> In j order) by (intros j Hj; eapply subseq_in; eauto).
    set (ns' := fold_left (fun ns i => if existsb (Pos.eqb i) K then ns else PositiveMap.remove i ns)
                  order ns).
    assert (Hfk : forall j, In j K -> PositiveMap.find j ns' = PositiveMap.find j ns)
      by (intros; apply sweep_find_kept; auto).
    assert (Hargs : forall k nk a, In k K -> PositiveMap.find k ns = Some nk -> In a (n_args nk) -> In a K).
    { intros k nk a Hk Hfk' Ha. apply H4; [eapply H3; eauto|].
      destruct (wfo_node _ _ _ k Hw (HKo k Hk)) as (nk' & Hf' & Ha').
      rewrite Hfk' in Hf'. inversion Hf'; subst.
      destruct (Ha' a Ha) as [[]|]; auto. }
    assert (Htk : forall a, In a (term_args t) -> In a K).
    { intros a Ha. apply H4; [apply H1, fold_add_spec; right; auto|apply Hta, Ha]. }
    set (d' := mkDag ns' K t next). set (d := mkDag ns order t next).
    assert (Hrf : reg_from d' d).
    { intros j m Hj Hf Hr. cbn [d d' d_nodes d_order] in *. exists j.
      split; [now apply HKo|]. now rewrite <- Hfk. }
    assert (Hwf' : dag_wf T P PT d').
    { split; [|split; [|split]].
      - apply wf_dag_spec. unfold wfP. cbn [d' d_nodes d_order d_term d_next]. split; [|split].
        + apply (wfo_ext ns ns' K (fun _ => False) (fun _ => False)); [|tauto|exact Hfk].
          apply (wfo_subseq ns K order H2 (fun _ => False) (fun _ => False) Hw).
          * intros x [].
          * intros k nk a _ _ _ [].
          * intros k nk a Hk Hf Ha _. eapply Hargs; eauto.
        + exact Htk.
        + intros j Hj. apply Hlt, HKo, Hj.
      - intros j m Hj Hf. cbn [d' d_nodes d_order] in Hj, Hf. rewrite Hfk in Hf by auto.
        apply (Hok j m); auto.
      - exact HPT.
      - eapply rd_from; [exact Hrf|exact Hrd]. }
    split; [exact Hwf'|split; [exact Hrf|]].
    intros e fcur objs sp st _.
    unfold dag_tree. fold d d'. cbn [d d' d_order d_term].
    eapply eutt_bind_eutt.
    { eapply (sweep_eval e fcur objs sp d d' order (fun _ => False) init live K);
        [exact Esw|exact Hw| | | | |].
      - intros j n Hj Hf. apply (Hok j n); auto.
      - exact Hfk.
      - intros k nk a Hk Hf Ha. apply node_ty_eq. cbn. apply Hfk. eapply Hargs; eauto.
      - intros a [].
      - intros a _. reflexivity. }
    intros [ne1 st1] [ne2 st2] [Hs Hag]. cbn [fst snd] in Hs, Hag. subst st2. cbv beta iota.
    apply eval_term_ext. intros a Ha. split.
    - apply Hag, fold_add_spec. right. exact Ha.
    - apply node_ty_eq. cbn. apply Hfk, Htk, Ha.
  Qed.

  (** ** Main theorem (P3) *)

  Theorem rewrite_correct P PT fuel rs tr (d : dag) :
    Forall (rule_sound T P) rs -> trule_sound T P PT tr -> dag_wf T P PT d ->
    dag_wf T P PT (sweep (pure_mach T) (rewrite_dag fuel rs tr d)) /\
    (forall e fcur objs sp st, regs_ok T d (s_regs st) ->
       dag_tree T e fcur objs sp (sweep (pure_mach T) (rewrite_dag fuel rs tr d)) st
       ≈ dag_tree T e fcur objs sp d st).
  Proof.
    intros Hrs Htr Hwf.
    pose proof (rewrite_dag_ok P PT fuel rs tr d Hrs Htr Hwf) as H.
    destruct (rw_ok_trans P PT _ _ _ (sweep_ok P PT _ (proj1 H)) H) as (Hw & _ & Heq).
    split; [exact Hw|exact Heq].
  Qed.

  Corollary rewrite_wf_dag P PT fuel rs tr (d : dag) :
    Forall (rule_sound T P) rs -> trule_sound T P PT tr -> dag_wf T P PT d ->
    wf_dag (sweep (pure_mach T) (rewrite_dag fuel rs tr d)) = true.
  Proof. intros Hrs Htr Hwf. apply (rewrite_correct P PT fuel rs tr d Hrs Htr Hwf). Qed.
End Proof.
