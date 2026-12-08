(** * P19, second half: spilling preserves machine SSA ([check_mssa]). *)
From Stdlib Require Import ZArith List String Bool PArith Arith Lia.
From Stdlib Require Import FSets.FMapPositive MSets.MSetPositive SetoidList.
From Vellvm.Codegen Require Import Lib.Res Lib.Refine Sem.FunSem IR.MIR Target.Desc Analysis.Dom Analysis.Domproof
  Analysis.SSA Analysis.SSAproof RegAlloc.Interface RegAlloc.Spill RegAlloc.Spillproof.
Import ListNotations.

(** ** [spill_set] preserves machine SSA. *)

Lemma elements_mapi {A B} (h : positive -> A -> B) (m : PositiveMap.tree A) :
  PositiveMap.elements (PositiveMap.mapi h m) = map (fun '(k, v) => (k, h k v)) (PositiveMap.elements m).
Proof.
  unfold PositiveMap.elements, PositiveMap.mapi. generalize xH.
  induction m as [|l IHl o r IHr]; intros i; cbn; [auto|].
  destruct o; cbn; rewrite map_app, IHl, IHr; reflexivity.
Qed.

Lemma filter_flat_map {A B} (p : B -> bool) (F : A -> list B) l :
  filter p (flat_map F l) = flat_map (fun x => filter p (F x)) l.
Proof. induction l as [|x l IH]; cbn; [auto|]. now rewrite filter_app, IH. Qed.

Lemma NoDup_split (p : positive -> bool) l :
  NoDup (filter p l) -> NoDup (filter (fun x => negb (p x)) l) -> NoDup l.
Proof.
  induction l as [|x l IH]; cbn; intros H1 H2; [constructor|].
  destruct (p x) eqn:Px; cbn in *.
  - inversion_clear H1 as [|? ? Hx H1']. constructor; auto.
    intros Hin. apply Hx, filter_In. auto.
  - inversion_clear H2 as [|? ? Hx H2']. constructor; auto.
    intros Hin. apply Hx, filter_In. rewrite Px. auto.
Qed.

Lemma NoDup_app' {A} (l1 l2 : list A) :
  NoDup l1 -> NoDup l2 -> (forall x, In x l1 -> In x l2 -> False) -> NoDup (l1 ++ l2).
Proof.
  induction l1 as [|a l1 IH]; cbn; intros N1 N2 D; auto. inversion_clear N1 as [|? ? Ha N1'].
  constructor; [|apply IH; eauto]. intros [H|H]%in_app_iff; [auto|eapply D; eauto].
Qed.

Lemma NoDup_flat_map_key {A B} (F : A -> list B) l :
  NoDup l -> (forall a, In a l -> NoDup (F a)) ->
  (forall a a' x, In a l -> In a' l -> In x (F a) -> In x (F a') -> a = a') -> NoDup (flat_map F l).
Proof.
  induction l as [|a l IH]; cbn; intros N H K; [constructor|]. inversion_clear N as [|? ? Ha N'].
  apply NoDup_app'; [auto| apply IH; eauto |].
  intros x Hx (a' & Ha' & Hx')%in_flat_map. assert (a = a') by eauto. subst. auto.
Qed.

Lemma NoDup_concat_mapi {A B} (G : nat -> A -> list B) l : forall n,
  (forall j a, nth_error l j = Some a -> NoDup (G (n + j)%nat a)) ->
  (forall j j' a a' x, nth_error l j = Some a -> nth_error l j' = Some a' ->
     In x (G (n + j)%nat a) -> In x (G (n + j')%nat a') -> j = j') ->
  NoDup (List.concat (mapi G n l)).
Proof.
  induction l as [|a l IH]; intros n H K; cbn; [constructor|].
  apply NoDup_app'.
  - specialize (H O a eq_refl). now rewrite Nat.add_0_r in H.
  - apply IH.
    + intros j b Hj. replace (Datatypes.S n + j)%nat with (n + Datatypes.S j)%nat by lia. exact (H (Datatypes.S j) _ Hj).
    + intros j j' b b' x Hj Hj' H1 H2.
      replace (Datatypes.S n + j)%nat with (n + Datatypes.S j)%nat in H1 by lia.
      replace (Datatypes.S n + j')%nat with (n + Datatypes.S j')%nat in H2 by lia.
      specialize (K (Datatypes.S j) (Datatypes.S j') _ _ _ Hj Hj' H1 H2). lia.
  - intros x Hx (j & b & Hj & Hx')%In_concat_mapi.
    rewrite <- (Nat.add_0_r n) in Hx.
    replace (Datatypes.S n + j)%nat with (n + Datatypes.S j)%nat in Hx' by lia.
    specialize (K O (Datatypes.S j) a b x eq_refl Hj Hx Hx'). discriminate.
Qed.

Lemma nth_error_concat_mapi {A B} (G : nat -> A -> list B) l : forall n k x,
  nth_error (List.concat (mapi G n l)) k = Some x ->
  exists i a m, nth_error l i = Some a /\ nth_error (G (n + i)%nat a) m = Some x /\
    k = (List.length (List.concat (mapi G n (firstn i l))) + m)%nat.
Proof.
  induction l as [|a l IH]; intros n k x H; cbn in H; [destruct k; discriminate|].
  destruct (Nat.ltb_spec k (List.length (G n a))).
  - rewrite nth_error_app1 in H by auto. exists O, a, k. rewrite Nat.add_0_r. auto.
  - rewrite nth_error_app2 in H by auto. apply IH in H as (i & b & m & Hi & Hm & Hk).
    exists (Datatypes.S i), b, m. replace (n + Datatypes.S i)%nat with (Datatypes.S n + i)%nat by lia.
    split; [auto|split; [auto|]]. cbn. rewrite length_app. lia.
Qed.

Lemma concat_mapi_split {A B} (G : nat -> A -> list B) l : forall n i a,
  nth_error l i = Some a ->
  List.concat (mapi G n l) =
    List.concat (mapi G n (firstn i l)) ++ G (n + i)%nat a ++ List.concat (mapi G (Datatypes.S (n + i)) (skipn (Datatypes.S i) l)).
Proof.
  induction l as [|b l IH]; intros n [|i] a H; cbn in H; try discriminate.
  - injection H as <-. cbn. now rewrite Nat.add_0_r.
  - cbn. rewrite (IH (Datatypes.S n) i a H), app_assoc. replace (n + Datatypes.S i)%nat with (Datatypes.S n + i)%nat by lia. reflexivity.
Qed.

Lemma In_nth_lt {A} (l : list A) x : In x l -> exists k, (k < List.length l)%nat /\ nth_error l k = Some x.
Proof.
  intros (k & Hk)%In_nth_error. exists k. split; auto. apply nth_error_Some. congruence.
Qed.

Lemma nodup_pos_complete l : NoDup l -> nodup_pos l = true.
Proof.
  induction 1 as [|x l Hx _ IH]; cbn; auto. rewrite IH, andb_true_r.
  apply negb_true_iff. destruct (existsb (Pos.eqb x) l) eqn:E; auto.
  apply existsb_eqb_In in E. contradiction.
Qed.

Lemma nth_app_at {A} (l1 l2 : list A) k : nth_error (l1 ++ l2) (List.length l1 + k) = nth_error l2 k.
Proof. rewrite nth_error_app2 by lia. f_equal. lia. Qed.

Lemma combine_seq_nth {A} (l : list A) k i x :
  In (i, x) (combine (seq k (List.length l)) l) -> exists j, i = (k + j)%nat /\ nth_error l j = Some x.
Proof.
  revert k; induction l as [|a l IH]; intros k; cbn; [intros []|].
  intros [H|H].
  - injection H as <- <-. exists 0%nat. split; [lia|auto].
  - destruct (IH _ H) as (j & -> & Hj). exists (Datatypes.S j). split; [lia|auto].
Qed.

Lemma filter_all {A} (p : A -> bool) l : (forall x, In x l -> p x = true) -> filter p l = l.
Proof. induction l as [|x l IH]; cbn; intros H; auto. rewrite H by auto. f_equal. auto. Qed.

Lemma filter_none {A} (p : A -> bool) l : (forall x, In x l -> p x = false) -> filter p l = [].
Proof. induction l as [|x l IH]; cbn; intros H; auto. rewrite H by auto. auto. Qed.

Lemma map_mapi {A B C} (h : B -> C) (G : nat -> A -> B) l : forall n,
  map h (mapi G n l) = mapi (fun j x => h (G j x)) n l.
Proof. induction l as [|x l IH]; intros n; cbn; [auto|]. now rewrite IH. Qed.

Lemma flat_map_concat {A B} (F : A -> list B) L : flat_map F (List.concat L) = List.concat (map (flat_map F) L).
Proof. induction L as [|x L IH]; cbn; [auto|]. now rewrite flat_map_app, IH. Qed.

Lemma filter_concat {A} (p : A -> bool) L : filter p (List.concat L) = List.concat (map (filter p) L).
Proof. induction L as [|x L IH]; cbn; [auto|]. now rewrite filter_app, IH. Qed.

Lemma NoDup_fst_concat_mapi {A B C} (G : nat -> A -> list (B * C)) l n :
  (forall j a, nth_error l j = Some a -> NoDup (map fst (G (n + j)%nat a))) ->
  (forall j j' a a' x, nth_error l j = Some a -> nth_error l j' = Some a' ->
     In x (map fst (G (n + j)%nat a)) -> In x (map fst (G (n + j')%nat a')) -> j = j') ->
  NoDup (map fst (List.concat (mapi G n l))).
Proof.
  intros H K. rewrite concat_map, map_mapi.
  apply (NoDup_concat_mapi (fun j x => map fst (G j x))); auto.
Qed.

Lemma NoDup_le1 {A} (l : list A) : (List.length l <= 1)%nat -> NoDup l.
Proof. destruct l as [|x [|y l]]; cbn; intros H; [constructor|repeat constructor; auto|lia]. Qed.

Lemma mapi_ext_nth {A B} (G G' : nat -> A -> B) l : forall n,
  (forall j a, nth_error l j = Some a -> G (n + j)%nat a = G' (n + j)%nat a) -> mapi G n l = mapi G' n l.
Proof.
  induction l as [|x l IH]; intros n H; cbn; [auto|]. f_equal.
  - specialize (H O x eq_refl). now rewrite Nat.add_0_r in H.
  - apply IH. intros j a Hj. replace (Datatypes.S n + j)%nat with (n + Datatypes.S j)%nat by lia. exact (H (Datatypes.S j) a Hj).
Qed.

Lemma concat_mapi_const {A B} (F : A -> list B) l : forall n, List.concat (mapi (fun _ a => F a) n l) = flat_map F l.
Proof. induction l as [|x l IH]; intros n; cbn; [auto|]. now rewrite IH. Qed.

Section WF.
  Context {opc : Type} (S : PositiveSet.t) (f : mfun opc vreg).
  Abbreviation g := (spill_set S f).
  Abbreviation sb := (spill_block S f).

  Lemma elements_g : PositiveMap.elements (mf_blocks g) =
    map (fun '(k, v) => (k, sb k v)) (PositiveMap.elements (mf_blocks f)).
  Proof. apply elements_mapi. Qed.

  Lemma find_g b : PositiveMap.find b (mf_blocks g) = option_map (sb b) (PositiveMap.find b (mf_blocks f)).
  Proof. apply PositiveMap.gmapi. Qed.

  Lemma succs_sb k v : mterm_succs (mb_term (sb k v)) = mterm_succs (mb_term v).
  Proof. unfold spill_block. cbn [mb_term]. destruct (mb_term v); reflexivity. Qed.

  Lemma ids_g : block_ids g = block_ids f.
  Proof. unfold block_ids. rewrite elements_g, List.map_map. apply List.map_ext. now intros [? ?]. Qed.

  Lemma preds_g b : preds g b = preds f b.
  Proof.
    unfold preds, fun_blocks. rewrite elements_g.
    induction (PositiveMap.elements (mf_blocks f)) as [|[k v] l IH]; cbn -[spill_block]; [auto|].
    rewrite succs_sb. destruct (existsb (Pos.eqb b) (mterm_succs (mb_term v))); cbn; now rewrite IH.
  Qed.

  Lemma reach_g fuel seen work : reach fuel g seen work = reach fuel f seen work.
  Proof.
    revert seen work; induction fuel as [|fuel IH]; intros seen work; cbn; [auto|].
    destruct work as [|b work]; [auto|]. destruct (PositiveSet.mem b seen); [auto|].
    rewrite find_g. destruct (PositiveMap.find b (mf_blocks f)); cbn [option_map]; [rewrite succs_sb|]; apply IH.
  Qed.

  Lemma dom_g : dominators g = dominators f.
  Proof.
    assert (Hs : forall all D, dom_step g all D = dom_step f all D).
    { intros all D. unfold dom_step. rewrite ids_g. cbn [mf_entry spill_set]. generalize (PositiveMap.empty PositiveSet.t).
      induction (block_ids f) as [|a l IH]; intros acc; cbn -[preds]; [auto|]. rewrite preds_g. apply IH. }
    assert (He : forall D D', dom_eq g D D' = dom_eq f D D') by (intros; unfold dom_eq; now rewrite ids_g).
    unfold dominators. rewrite ids_g. cbn [mf_entry spill_set].
    match goal with |- dom_iter ?n g ?a ?D = _ => generalize n D end.
    intros n; induction n as [|n IH]; intros D; cbn -[dom_step dom_eq]; [auto|]. rewrite Hs, He. destruct dom_eq; auto.
  Qed.

  Lemma forallb_g (P : bid * mblock opc vreg -> bool) : (forall k v, P (k, sb k v) = P (k, v)) ->
    forallb P (PositiveMap.elements (mf_blocks g)) = forallb P (PositiveMap.elements (mf_blocks f)).
  Proof.
    intros HP. rewrite elements_g. induction (PositiveMap.elements (mf_blocks f)) as [|[k v] l IH];
      cbn [map forallb]; [reflexivity|]. now rewrite HP, IH.
  Qed.

  (** Structure of a spilled block. *)
  Definition hd b (blk : mblock opc vreg) : list (minstr opc vreg) :=
    (if is_entry f b then entry_prefix S f else []) ++ stores S f (map fst (mb_phis blk)).
  Definition Gi b (blk : mblock opc vreg) : nat -> minstr opc vreg -> list (minstr opc vreg) :=
    fun i ins => spill_instr S f b (List.length (mb_phis blk) + i) ins.
  Definition tl b (blk : mblock opc vreg) : list (minstr opc vreg) :=
    List.concat (map (edge_loads S f b) (uniq_succs (mb_term blk))) ++
    reloads S f b (List.length (mb_phis blk) + List.length (mb_body blk)) (term_uses (mb_term blk)).

  Lemma body_sb b blk : mb_body (sb b blk) = hd b blk ++ List.concat (mapi (Gi b blk) 0 (mb_body blk)) ++ tl b blk.
  Proof. unfold spill_block, hd, tl, Gi. cbn [mb_body]. now rewrite <- app_assoc. Qed.

  Definition pos b blk j : nat :=
    List.length (hd b blk) + List.length (List.concat (mapi (Gi b blk) 0 (firstn j (mb_body blk)))) +
    match nth_error (mb_body blk) j with
    | Some ins => List.length (reloads S f b (List.length (mb_phis blk) + j) (instr_uses ins))
    | None => 0 end.

  Lemma pos_spec b blk j ins : nth_error (mb_body blk) j = Some ins ->
    nth_error (mb_body (sb b blk)) (pos b blk j) = Some (ren_uses (rn S f b (List.length (mb_phis blk) + j)) ins).
  Proof.
    intros Hj. rewrite body_sb. unfold pos. rewrite Hj, (concat_mapi_split _ _ 0 j ins Hj).
    unfold Gi at 2, spill_instr. rewrite <- !app_assoc. cbn [app]. rewrite <- ?app_assoc.
    cbn [Nat.add]. rewrite <- (Nat.add_0_r (List.length (reloads _ _ _ _ _))), <- !Nat.add_assoc, !nth_app_at. reflexivity.
  Qed.

  Lemma pos_lt b blk j ins : nth_error (mb_body blk) j = Some ins -> (pos b blk j < List.length (mb_body (sb b blk)))%nat.
  Proof. intros Hj. apply nth_error_Some. rewrite (pos_spec b blk j ins Hj). discriminate. Qed.

  Lemma Gi_len b blk i ins :
    (List.length (reloads S f b (List.length (mb_phis blk) + i) (instr_uses ins)) < List.length (Gi b blk i ins))%nat.
  Proof. unfold Gi, spill_instr. rewrite length_app. cbn. lia. Qed.

  Lemma pos_mono b blk j' j a' a : (j' < j)%nat -> nth_error (mb_body blk) j' = Some a' ->
    nth_error (mb_body blk) j = Some a -> (pos b blk j' < pos b blk j)%nat.
  Proof.
    intros Hlt Ha' Ha. unfold pos. rewrite Ha, Ha'.
    assert (H' : nth_error (firstn j (mb_body blk)) j' = Some a') by (rewrite nth_error_firstn; destruct (Nat.ltb_spec j' j); [auto|lia]).
    rewrite (concat_mapi_split _ _ 0 j' a' H'), firstn_firstn, Nat.min_l by lia.
    rewrite !length_app. pose proof (Gi_len b blk j' a'). cbn in H |- *. lia.
  Qed.

  (** Definition sites in the spilled function. *)
  Lemma elem_g b blk : PositiveMap.find b (mf_blocks f) = Some blk ->
    In (b, sb b blk) (PositiveMap.elements (mf_blocks g)).
  Proof. intros H. apply PositiveMap.elements_correct. rewrite find_g, H. reflexivity. Qed.

  Lemma site_instr_g b blk k ins u : PositiveMap.find b (mf_blocks f) = Some blk ->
    nth_error (mb_body (sb b blk)) k = Some ins -> In u (instr_defs ins) -> In (u, DInstr b k) (def_sites g).
  Proof.
    intros Hb Hk Hu. unfold def_sites. apply in_or_app; right. apply in_flat_map.
    exists (b, sb b blk). split; [now apply elem_g|]. apply in_or_app; right. apply in_flat_map.
    exists (k, ins). split; [apply (In_combine_seq _ 0 k ins Hk)|]. apply in_map_iff. eauto.
  Qed.

  Lemma phis_sb_fst b blk : map fst (mb_phis (sb b blk)) = map fst (mb_phis blk).
  Proof.
    unfold spill_block, spill_phis. cbn [mb_phis]. destruct (is_entry f b); [auto|].
    apply map_mapi_ext. now intros j [d args] _.
  Qed.

  Lemma site_phi_g b blk d args : PositiveMap.find b (mf_blocks f) = Some blk ->
    In (d, args) (mb_phis blk) -> In (d, DPhi b) (def_sites g).
  Proof.
    intros Hb Hd. unfold def_sites. apply in_or_app; right. apply in_flat_map.
    exists (b, sb b blk). split; [now apply elem_g|]. apply in_or_app; left.
    assert (Hm : In d (map fst (mb_phis (sb b blk)))) by (rewrite phis_sb_fst; apply in_map_iff; exists (d, args); auto).
    apply in_map_iff in Hm as ([d' a'] & <- & Hm). apply in_map_iff. exists (d', a'). auto.
  Qed.

  Lemma site_param_g u : In u (mf_params f) -> In (u, DParam) (def_sites g).
  Proof. intros H. unfold def_sites. apply in_or_app; left. apply in_map_iff. eauto. Qed.

  Definition sigma (s : defsite) : defsite :=
    match s with
    | DInstr b j => match PositiveMap.find b (mf_blocks f) with Some blk => DInstr b (pos b blk j) | None => s end
    | s => s end.

  Lemma sigma_in u s : In (u, s) (def_sites f) -> In (u, sigma s) (def_sites g).
  Proof.
    unfold def_sites at 1. intros [H|H]%in_app_or.
    - apply in_map_iff in H as (x & [= -> <-] & Hx). now apply site_param_g.
    - apply in_flat_map in H as ([b blk] & Hin & H). apply PositiveMap.elements_complete in Hin.
      apply in_app_or in H as [H|H].
      + apply in_map_iff in H as ([d a] & [= -> <-] & Hd). eapply site_phi_g; eauto.
      + apply in_flat_map in H as ([j ins] & Hj & H). apply in_map_iff in H as (d & [= -> <-] & Hd).
        apply combine_seq_nth in Hj as (j' & -> & Hj). cbn. rewrite Hin.
        apply (site_instr_g b blk _ _ u Hin (pos_spec b blk j' ins Hj)). now rewrite defs_ren.
  Qed.
End WF.

Section Fresh.
  Context {opc : Type} (S : PositiveSet.t) (f : mfun opc vreg).
  Abbreviation g := (spill_set S f).
  Abbreviation sb := (spill_block S f).

  Definition ell (p s0 : bid) : list (vreg * nat) :=
    if is_entry f s0 then [] else
    match PositiveMap.find s0 (mf_blocks f) with
    | None => []
    | Some blk =>
        List.concat (mapi (fun i '(_, args) =>
          List.concat (mapi (fun j '(q, v) =>
            if Pos.eqb q p && spilled S v then [(vname f s0 i j, slot S f v)] else []) 0 args))
          0 (mb_phis blk))
    end.

  Lemma edge_ell p s0 : edge_loads S f p s0 = map ld (ell p s0).
  Proof. unfold edge_loads, ell. destruct (is_entry f s0); auto. destruct PositiveMap.find; auto. Qed.

  Lemma ell_in p s0 r k : In (r, k) (ell p s0) ->
    exists blk i j d args v, PositiveMap.find s0 (mf_blocks f) = Some blk /\ is_entry f s0 = false /\
      nth_error (mb_phis blk) i = Some (d, args) /\ nth_error args j = Some (p, v) /\
      spilled S v = true /\ r = vname f s0 i j.
  Proof.
    unfold ell. destruct (is_entry f s0) eqn:He; [intros []|]. destruct (PositiveMap.find s0 _) as [blk|] eqn:Hb; [|intros []].
    intros (i & [d args] & Hi & Hin)%In_concat_mapi. apply In_concat_mapi in Hin as (j & [q v] & Hj & Hin).
    destruct (Pos.eqb_spec q p), (spilled S v) eqn:Hs; cbn in Hin; try (exfalso; exact Hin).
    destruct Hin as [[= <- <-]|[]]. subst q. exists blk, i, j, d, args, v. repeat split; auto.
  Qed.

  Lemma rl_in' b site us r k : In (r, k) (rl S f b site us) ->
    exists j u, nth_error us j = Some u /\ spilled S u = true /\ r = vname f b site j.
  Proof.
    unfold rl. intros (j & u & Hj & Hin)%In_concat_mapi. exists j, u.
    destruct (spilled S u) eqn:Hs; [|destruct Hin]. destruct Hin as [[= <- <-]|[]]. auto.
  Qed.

  Lemma rl_nodup b site us : NoDup (map fst (rl S f b site us)).
  Proof.
    unfold rl. apply NoDup_fst_concat_mapi.
    - intros j u _. apply NoDup_le1. destruct (spilled S u); cbn; lia.
    - intros j j' u u' x _ _ H1 H2. destruct (spilled S u), (spilled S u'); cbn in H1, H2; try tauto.
      destruct H1 as [<-|[]], H2 as [H2|[]]. apply vname_inj in H2. lia.
  Qed.

  Lemma ell_nodup p s0 : NoDup (map fst (ell p s0)).
  Proof.
    unfold ell. destruct (is_entry f s0); [constructor|]. destruct PositiveMap.find as [blk|]; [|constructor].
    apply NoDup_fst_concat_mapi.
    - intros i [d args] _. apply NoDup_fst_concat_mapi.
      + intros j [q v] _. apply NoDup_le1. destruct (_ && _); cbn; lia.
      + intros j j' [q v] [q' v'] x _ _ H1 H2. destruct (_ && _) in H1; destruct (_ && _) in H2;
          cbn in H1, H2; try tauto. destruct H1 as [<-|[]], H2 as [H2|[]]. apply vname_inj in H2. lia.
    - intros i i' [d args] [d' args'] x _ _ H1 H2.
      rewrite concat_map, map_mapi in H1, H2.
      apply In_concat_mapi in H1 as (j & [q v] & _ & H1). apply In_concat_mapi in H2 as (j' & [q' v'] & _ & H2).
      destruct (_ && _) in H1; destruct (_ && _) in H2; cbn in H1, H2; try tauto.
      destruct H1 as [<-|[]], H2 as [H2|[]]. apply vname_inj in H2. lia.
  Qed.

  Lemma defs_st L : flat_map instr_defs (map (@st opc) L) = [].
  Proof. induction L; cbn; auto. Qed.

  Lemma defs_stores ds : flat_map instr_defs (stores S f ds) = [].
  Proof. apply defs_st. Qed.

  Lemma defs_ld L : flat_map instr_defs (map (@ld opc) L) = map fst L.
  Proof. induction L as [|[r k] L IH]; cbn; [auto|]. now rewrite IH. Qed.

  Definition jd (b : bid) : list vreg :=
    if is_entry f b then match junk_set S f with [] => [] | _ => [jreg f] end else [].

  Lemma defs_hd b blk : flat_map instr_defs (hd S f b blk) = jd b.
  Proof.
    unfold hd, jd. rewrite flat_map_app, defs_stores, app_nil_r.
    destruct (is_entry f b); [|reflexivity]. unfold entry_prefix.
    rewrite flat_map_app, defs_stores, app_nil_r. destruct (junk_set S f); [reflexivity|].
    cbn [flat_map instr_defs app]. now rewrite defs_st.
  Qed.

  Lemma defs_Gi b blk i a : flat_map instr_defs (Gi S f b blk i a) =
    map fst (rl S f b (List.length (mb_phis blk) + i) (instr_uses a)) ++ instr_defs a.
  Proof.
    unfold Gi, spill_instr, reloads. rewrite flat_map_app, defs_ld. cbn [flat_map].
    now rewrite defs_stores, app_nil_r, defs_ren.
  Qed.

  Lemma defs_tl b blk : flat_map instr_defs (tl S f b blk) =
    map fst (List.concat (map (ell b) (uniq_succs (mb_term blk)))) ++
    map fst (rl S f b (List.length (mb_phis blk) + List.length (mb_body blk)) (term_uses (mb_term blk))).
  Proof.
    unfold tl, reloads. rewrite flat_map_app, defs_ld. f_equal.
    induction (uniq_succs (mb_term blk)) as [|x l IH]; cbn; [auto|].
    now rewrite flat_map_app, IH, edge_ell, defs_ld, map_app.
  Qed.

  Abbreviation K := (fun v : vreg => Pos.leb v (vmax f)).

  Lemma rl_gt b site us x : In x (map fst (rl S f b site us)) -> (vmax f < x)%positive.
  Proof. intros ([r k] & <- & (j & u & _ & _ & ->)%rl_in')%in_map_iff. apply vname_gt. Qed.

  Lemma ell_gt p l x : In x (map fst (List.concat (map (ell p) l))) -> (vmax f < x)%positive.
  Proof.
    intros ([r k] & <- & (L & (s0 & <- & _)%in_map_iff & Hin)%in_concat)%in_map_iff.
    apply ell_in in Hin as (? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & ->). apply vname_gt.
  Qed.

  Lemma jd_gt b x : In x (jd b) -> (vmax f < x)%positive.
  Proof.
    unfold jd. destruct (is_entry f b); [|intros []]. destruct (junk_set S f); [intros []|].
    intros [<-|[]]. apply jreg_gt.
  Qed.

  Lemma Kgt_false x : (vmax f < x)%positive -> K x = false.
  Proof. intros H. apply Pos.leb_gt, H. Qed.

  Lemma concat_Gi_defs b blk :
    flat_map instr_defs (List.concat (mapi (Gi S f b blk) 0 (mb_body blk))) =
    List.concat (mapi (fun i a => map fst (rl S f b (List.length (mb_phis blk) + i) (instr_uses a)) ++ instr_defs a) 0 (mb_body blk)).
  Proof.
    rewrite flat_map_concat, map_mapi. f_equal. apply mapi_ext_nth. intros j a _. apply defs_Gi.
  Qed.

  Lemma orig_defs b blk : PositiveMap.find b (mf_blocks f) = Some blk ->
    filter K (flat_map instr_defs (mb_body (sb b blk))) = flat_map instr_defs (mb_body blk).
  Proof.
    intros Hb. rewrite body_sb, !flat_map_app, defs_hd, concat_Gi_defs, defs_tl, !filter_app.
    rewrite (filter_none _ (jd b)) by (intros x Hx; apply Kgt_false, (jd_gt b), Hx).
    rewrite (filter_none _ (map fst (List.concat _))) by (intros x Hx; apply Kgt_false; eapply ell_gt; eauto).
    rewrite (filter_none _ (map fst (rl _ _ _ _ _))) by (intros x Hx; apply Kgt_false; eapply rl_gt; eauto).
    rewrite filter_concat, map_mapi, !app_nil_r. cbn [app].
    rewrite <- (concat_mapi_const instr_defs _ 0). f_equal. apply mapi_ext_nth. intros j a Hj.
    rewrite filter_app, filter_none by (intros x Hx; apply Kgt_false; eapply rl_gt; eauto).
    apply filter_all. intros x Hx. apply Pos.leb_le. eapply (instr_vmax f b blk a); eauto.
    - eapply nth_error_In; eauto.
    - apply in_or_app; now left.
  Qed.

  Lemma fresh_defs b blk : PositiveMap.find b (mf_blocks f) = Some blk ->
    filter (fun x => negb (K x)) (flat_map instr_defs (mb_body (sb b blk))) =
    jd b ++ List.concat (mapi (fun i a => map fst (rl S f b (List.length (mb_phis blk) + i) (instr_uses a))) 0 (mb_body blk)) ++
    flat_map instr_defs (tl S f b blk).
  Proof.
    intros Hb. rewrite body_sb, !flat_map_app, defs_hd, concat_Gi_defs, !filter_app.
    rewrite (filter_all _ (jd b)) by (intros x Hx; now rewrite Kgt_false by (eapply jd_gt; eauto)).
    rewrite (filter_all _ (flat_map _ (tl _ _ _ _))).
    2:{ intros x Hx. rewrite defs_tl in Hx. apply in_app_or in Hx as [Hx|Hx];
        rewrite Kgt_false; auto; [eapply ell_gt|eapply rl_gt]; eauto. }
    f_equal. f_equal. rewrite filter_concat, map_mapi. f_equal. apply mapi_ext_nth. intros j a Hj.
    rewrite filter_app, (filter_none _ (instr_defs a)), app_nil_r.
    - apply filter_all. intros x Hx. now rewrite Kgt_false by (eapply rl_gt; eauto).
    - intros x Hx. apply negb_false_iff, Pos.leb_le. eapply (instr_vmax f b blk a); eauto.
      + eapply nth_error_In; eauto.
      + apply in_or_app; now left.
  Qed.

  Lemma uniq_succs_nodup (t : mterm opc vreg) : NoDup (uniq_succs t).
  Proof.
    destruct t; cbn; try (repeat constructor; auto; fail).
    destruct (Pos.eqb_spec bt bf); repeat constructor; auto. intros [H|[]]; auto.
  Qed.

  Definition Own (b : bid) (x : vreg) : Prop :=
    (x = jreg f /\ is_entry f b = true) \/
    (exists (blk : mblock opc vreg) site j, PositiveMap.find b (mf_blocks f) = Some blk /\ x = vname f b site j /\
       (List.length (mb_phis blk) <= site)%nat) \/
    (exists s0 (blk : mblock opc vreg) i j d args v, PositiveMap.find s0 (mf_blocks f) = Some blk /\
       nth_error (mb_phis blk) i = Some (d, args) /\ nth_error args j = Some (b, v) /\ x = vname f s0 i j).

  Lemma ell_fst_in p l x : In x (map fst (List.concat (map (ell p) l))) ->
    exists s0 (blk : mblock opc vreg) i j d args v, In s0 l /\ PositiveMap.find s0 (mf_blocks f) = Some blk /\
       nth_error (mb_phis blk) i = Some (d, args) /\ nth_error args j = Some (p, v) /\ x = vname f s0 i j.
  Proof.
    intros ([r k] & <- & (L & (s0 & <- & Hs)%in_map_iff & Hin)%in_concat)%in_map_iff.
    apply ell_in in Hin as (blk & i & j & d & args & v & ? & _ & ? & ? & _ & ->). exists s0, blk, i, j, d, args, v. auto.
  Qed.

  Lemma C_in b (blk : mblock opc vreg) x :
    In x (List.concat (mapi (fun i a => map fst (rl S f b (List.length (mb_phis blk) + i) (instr_uses a))) 0 (mb_body blk))) ->
    exists i j, (i < List.length (mb_body blk))%nat /\ x = vname f b (List.length (mb_phis blk) + i) j.
  Proof.
    intros (i & a & Hi & Hx)%In_concat_mapi. apply in_map_iff in Hx as ([r k] & <- & (j & u & _ & _ & ->)%rl_in').
    exists i, j. split; [apply nth_error_Some; congruence|auto].
  Qed.

  Lemma rlf_in b site us x : In x (map fst (rl S f b site us)) -> exists j, x = vname f b site j.
  Proof. intros ([r k] & <- & (j & u & _ & _ & ->)%rl_in')%in_map_iff. eauto. Qed.

  Lemma fresh_own b blk x : PositiveMap.find b (mf_blocks f) = Some blk ->
    In x (filter (fun x => negb (K x)) (flat_map instr_defs (mb_body (sb b blk)))) -> Own b x.
  Proof.
    intros Hb. rewrite fresh_defs, defs_tl by auto. intros [Hx|[Hx|[Hx|Hx]%in_app_or]%in_app_or]%in_app_or.
    - left. unfold jd in Hx. destruct (is_entry f b); [|destruct Hx]. destruct (junk_set S f); [destruct Hx|].
      destruct Hx as [<-|[]]; auto.
    - apply C_in in Hx as (i & j & _ & ->). right; left. exists blk, (List.length (mb_phis blk) + i)%nat, j. split; [auto|split; [eauto|lia]].
    - apply ell_fst_in in Hx as (s0 & blk' & i & j & d & args & v & _ & H1 & H2 & H3 & ->). right; right. exists s0, blk', i, j, d, args, v. auto.
    - apply rlf_in in Hx as (j & ->). right; left. exists blk, (List.length (mb_phis blk) + List.length (mb_body blk))%nat, j. split; [auto|split; [eauto|lia]].
  Qed.

  Lemma own_uniq b b' x : Own b x -> Own b' x -> b = b'.
  Proof.
    unfold is_entry.
    intros [(-> & E1)|[(blk & site & j & Hb & -> & Hle)|(s0 & blk & i & j & d & args & v & Hb & Hi & Hj & ->)]]
           [(H & E2)|[(blk' & site' & j' & Hb' & H & Hle')|(s0' & blk' & i' & j' & d' & args' & v' & Hb' & Hi' & Hj' & H)]].
    - apply Pos.eqb_eq in E1, E2. congruence.
    - exfalso. now apply (vname_jreg f b' site' j').
    - exfalso. now apply (vname_jreg f s0' i' j').
    - exfalso. now apply (vname_jreg f b site j).
    - now apply vname_inj in H as (-> & _).
    - apply vname_inj in H as (-> & -> & ->). rewrite Hb in Hb'. injection Hb' as <-.
      assert (i' < List.length (mb_phis blk))%nat by (apply nth_error_Some; congruence). lia.
    - exfalso. now apply (vname_jreg f s0 i j).
    - apply vname_inj in H as (<- & <- & <-). rewrite Hb in Hb'. injection Hb' as <-.
      assert (i < List.length (mb_phis blk))%nat by (apply nth_error_Some; congruence). lia.
    - apply vname_inj in H as (<- & <- & <-). rewrite Hb in Hb'. injection Hb' as <-.
      rewrite Hi in Hi'. injection Hi' as <- <-. congruence.
  Qed.

  Lemma fresh_nodup b blk : PositiveMap.find b (mf_blocks f) = Some blk ->
    NoDup (filter (fun x => negb (K x)) (flat_map instr_defs (mb_body (sb b blk)))).
  Proof.
    intros Hb. rewrite fresh_defs, defs_tl by auto.
    assert (NJ : forall x, In x (jd b) -> x = jreg f).
    { unfold jd. destruct (is_entry f b); [|intros _ []]. destruct (junk_set S f); [intros _ []|]. now intros x [<-|[]]. }
    apply NoDup_app'; [| apply NoDup_app'; [| apply NoDup_app' |] |].
    - apply NoDup_le1. unfold jd. destruct (is_entry f b); [destruct (junk_set S f)|]; cbn; lia.
    - apply NoDup_concat_mapi.
      + intros. apply rl_nodup.
      + intros i i' a a' x _ _ (j & ->)%rlf_in (j' & H)%rlf_in. apply vname_inj in H. lia.
    - rewrite concat_map, map_map, <- flat_map_concat_map. apply NoDup_flat_map_key.
      + apply uniq_succs_nodup.
      + intros. apply ell_nodup.
      + intros s0 s1 x _ _ ([r k] & <- & Hx)%in_map_iff ([r' k'] & H & Hx')%in_map_iff. cbn in H. subst r'.
        apply ell_in in Hx as (? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & ->).
        apply ell_in in Hx' as (? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & H). now apply vname_inj in H as (-> & _).
    - apply rl_nodup.
    - intros x (s0 & blk' & i & j & d & args & v & _ & H1 & H2 & _ & ->)%ell_fst_in (j' & H)%rlf_in.
      apply vname_inj in H as (-> & Hii & _). rewrite Hb in H1. injection H1 as <-.
      assert (i < List.length (mb_phis blk))%nat by (apply nth_error_Some; congruence). lia.
    - intros x (i & j & Hi & ->)%C_in [H|H]%in_app_or.
      + apply ell_fst_in in H as (s0 & blk' & i' & j' & d & args & v & _ & H1 & H2 & _ & H).
        apply vname_inj in H as (-> & Hii & _). rewrite Hb in H1. injection H1 as <-.
        assert (i' < List.length (mb_phis blk))%nat by (apply nth_error_Some; congruence). lia.
      + apply rlf_in in H as (j' & H). apply vname_inj in H. lia.
    - intros x Hx%NJ. subst x. intros [H|[H|H]%in_app_or]%in_app_or.
      + apply C_in in H as (i & j & _ & H). exact (vname_jreg f _ _ _ (eq_sym H)).
      + apply ell_fst_in in H as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & H). exact (vname_jreg f _ _ _ (eq_sym H)).
      + apply rlf_in in H as (j & H). exact (vname_jreg f _ _ _ (eq_sym H)).
  Qed.

  Lemma fst_def_sites (h : mfun opc vreg) : map fst (def_sites h) = mf_params h ++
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

  Lemma elements_nodup : NoDup (PositiveMap.elements (mf_blocks f)).
  Proof.
    pose proof (PositiveMap.elements_3w (mf_blocks f)) as H. induction H as [|x l Hx _ IH]; constructor; auto.
    intros Hin. apply Hx. apply InA_alt. exists x. split; [reflexivity|auto].
  Qed.

  Lemma flat_map_map' {A B C} (F : B -> list C) (h : A -> B) l : flat_map F (map h l) = flat_map (fun x => F (h x)) l.
  Proof. induction l; cbn; congruence. Qed.

  Lemma flat_map_ext_in {A B} (F G : A -> list B) l : (forall x, In x l -> F x = G x) -> flat_map F l = flat_map G l.
  Proof. induction l as [|x l IH]; cbn; intros H; [auto|]. rewrite H by auto. f_equal. auto. Qed.

  Lemma nodup_g : NoDup (map fst (def_sites f)) -> NoDup (map fst (def_sites g)).
  Proof.
    intros ND. apply (NoDup_split K).
    - match goal with |- NoDup ?L => enough (E : L = map fst (def_sites f)) by (rewrite E; auto) end.
      rewrite !fst_def_sites, elements_g, filter_app, filter_flat_map, flat_map_map'. cbn [mf_params spill_set].
      rewrite filter_all by (intros x Hx; apply Pos.leb_le, param_vmax, Hx). f_equal.
      apply flat_map_ext_in. intros [b blk] Hin. apply PositiveMap.elements_complete in Hin.
      rewrite filter_app, orig_defs, phis_sb_fst by auto. f_equal. apply filter_all.
      intros x ([d args] & <- & Hd)%in_map_iff. apply Pos.leb_le. exact (proj1 (phi_vmax f b blk d args Hin Hd)).
    - rewrite fst_def_sites, elements_g, filter_app, filter_flat_map, flat_map_map'. cbn [mf_params spill_set].
      rewrite filter_none by (intros x Hx; apply negb_false_iff, Pos.leb_le, param_vmax, Hx). cbn [app].
      replace (flat_map _ (PositiveMap.elements (mf_blocks f))) with
        (flat_map (fun '(b, blk) => filter (fun x => negb (K x)) (flat_map instr_defs (mb_body (sb b blk))))
           (PositiveMap.elements (mf_blocks f))).
      2:{ apply flat_map_ext_in. intros [b blk] Hin. apply PositiveMap.elements_complete in Hin.
          rewrite filter_app, phis_sb_fst, (filter_none _ (map fst (mb_phis blk))); [reflexivity|].
          intros x ([d args] & <- & Hd)%in_map_iff. apply negb_false_iff, Pos.leb_le.
          exact (proj1 (phi_vmax f b blk d args Hin Hd)). }
      apply NoDup_flat_map_key.
      + apply elements_nodup.
      + intros [b blk] Hin. apply PositiveMap.elements_complete in Hin. now apply fresh_nodup.
      + intros [b blk] [b' blk'] x Hin Hin' Hx Hx'.
        apply PositiveMap.elements_complete in Hin, Hin'.
        pose proof (own_uniq b b' x (fresh_own b blk x Hin Hx) (fresh_own b' blk' x Hin' Hx')). subst b'.
        congruence.
  Qed.
End Fresh.

Section Uses.
  Context {opc : Type} (S : PositiveSet.t) (f : mfun opc vreg).
  Abbreviation g := (spill_set S f).
  Abbreviation sb := (spill_block S f).

  Lemma body_class b blk k x : nth_error (mb_body (sb b blk)) k = Some x ->
    nth_error (hd S f b blk) k = Some x \/
    (exists i a m, nth_error (mb_body blk) i = Some a /\ nth_error (Gi S f b blk i a) m = Some x /\
       k = (List.length (hd S f b blk) + List.length (List.concat (mapi (Gi S f b blk) 0 (firstn i (mb_body blk)))) + m)%nat) \/
    In x (tl S f b blk).
  Proof.
    rewrite body_sb. intros H. destruct (Nat.ltb_spec k (List.length (hd S f b blk))).
    - left. now rewrite nth_error_app1 in H.
    - rewrite nth_error_app2 in H by auto. right.
      destruct (Nat.ltb_spec (k - List.length (hd S f b blk)) (List.length (List.concat (mapi (Gi S f b blk) 0 (mb_body blk))))).
      + left. rewrite nth_error_app1 in H by auto. apply nth_error_concat_mapi in H as (i & a & m & K1 & K2 & K3).
        exists i, a, m. split; [auto|split; [auto|lia]].
      + right. rewrite nth_error_app2 in H by auto. eapply nth_error_In; eauto.
  Qed.

  Lemma reload_before b blk i a y : nth_error (mb_body blk) i = Some a ->
    In y (reloads S f b (List.length (mb_phis blk) + i) (instr_uses a)) ->
    exists k, (k < pos S f b blk i)%nat /\ nth_error (mb_body (sb b blk)) k = Some y.
  Proof.
    intros Hi Hy. apply In_nth_lt in Hy as (m & Hm & Hy).
    exists (List.length (hd S f b blk) + (List.length (List.concat (mapi (Gi S f b blk) 0 (firstn i (mb_body blk)))) + m))%nat.
    split; [unfold pos; rewrite Hi; lia|].
    rewrite body_sb, (concat_mapi_split _ _ 0 i a Hi), <- !app_assoc, !nth_app_at.
    cbn [Nat.add]. unfold Gi at 1. unfold spill_instr. rewrite <- app_assoc, nth_error_app1 by lia. exact Hy.
  Qed.

  Lemma in_body_idx b blk x : In x (mb_body (sb b blk)) ->
    exists k, (k < List.length (mb_body (sb b blk)))%nat /\ nth_error (mb_body (sb b blk)) k = Some x.
  Proof. apply In_nth_lt. Qed.

  Lemma site_f_instr u b j : In (u, DInstr b j) (def_sites f) ->
    exists blk ins, PositiveMap.find b (mf_blocks f) = Some blk /\ nth_error (mb_body blk) j = Some ins.
  Proof.
    unfold def_sites. intros [H|H]%in_app_or.
    - apply in_map_iff in H as (? & [= _ ] & _).
    - apply in_flat_map in H as ([b' blk] & Hin & H). apply PositiveMap.elements_complete in Hin.
      apply in_app_or in H as [H|H].
      + apply in_map_iff in H as ([d a] & [=] & _).
      + apply in_flat_map in H as ([j' ins] & Hj & H). apply in_map_iff in H as (d & [= -> <- <-] & _).
        apply combine_seq_nth in Hj as (j0 & -> & Hj). eauto.
  Qed.

  Lemma dom_sigma D u s b i i' : In (u, s) (def_sites f) -> dom_use D (Some s) b i = true ->
    (forall j blk ins, s = DInstr b j -> PositiveMap.find b (mf_blocks f) = Some blk ->
       nth_error (mb_body blk) j = Some ins -> (j < i)%nat -> (pos S f b blk j < i')%nat) ->
    dom_use D (Some (sigma S f s)) b i' = true.
  Proof.
    intros Hin H Hc. destruct s as [|b'|b' j]; cbn in *; auto.
    destruct (site_f_instr _ _ _ Hin) as (blk & ins & Hb & Hj). rewrite Hb. cbn.
    destruct (Pos.eqb_spec b b'); [subst|exact H]. apply Nat.ltb_lt. apply Nat.ltb_lt in H. eauto.
  Qed.
End Uses.

Lemma combine_seq_in {A} (l : list A) i a : nth_error l i = Some a -> In (i, a) (combine (seq 0 (List.length l)) l).
Proof.
  enough (forall k, nth_error l i = Some a -> In (k + i, a)%nat (combine (seq k (List.length l)) l)) by (apply (H 0%nat)).
  revert i; induction l as [|x l IH]; intros [|i] k H; cbn in H |- *; try discriminate.
  - injection H as ->. left. f_equal. lia.
  - right. replace (k + S i)%nat with (S k + i)%nat by lia. auto.
Qed.

Lemma uses_term_ren {opc} (r : nat -> vreg -> vreg) (t : mterm opc vreg) :
  term_uses (ren_term r t) = mapi r 0 (term_uses t).
Proof. destruct t; reflexivity. Qed.

Lemma existsb_fst {A} (F : bid -> bool) (l : list (bid * A)) : existsb (fun '(q, _) => F q) l = existsb F (map fst l).
Proof. induction l as [|[q a] l IH]; cbn; congruence. Qed.

Section Main.
  Context {opc : Type} (S : PositiveSet.t) (f : mfun opc vreg).
  Abbreviation g := (spill_set S f).
  Abbreviation sb := (spill_block S f).

  Lemma stores_in ds x : In x (stores S f ds) -> exists d, In d ds /\ x = MSlotStore d (slot S f d).
  Proof.
    unfold stores. intros ([r k] & <- & (d & [= <- <-] & Hd)%in_map_iff)%in_map_iff.
    apply filter_In in Hd as [Hd _]. eauto.
  Qed.

  Lemma rl_mem b site us j u : nth_error us j = Some u -> spilled S u = true ->
    In (vname f b site j, slot S f u) (rl S f b site us).
  Proof. intros Hj Hs. unfold rl. apply In_concat_mapi. exists j, u. rewrite Hs. split; [auto|now left]. Qed.

  Lemma ld_nouse L x u : In x (map (@ld opc) L) -> In u (instr_uses x) -> False.
  Proof. intros (? & <- & _)%in_map_iff []. Qed.

  Lemma tl_nouse b blk x u : In x (tl S f b blk) -> In u (instr_uses x) -> False.
  Proof.
    unfold tl, reloads. rewrite in_app_iff. intros [H|H]; [|eapply ld_nouse; eauto].
    apply in_concat in H as (L & (s0 & <- & _)%in_map_iff & H). rewrite edge_ell in H. eapply ld_nouse; eauto.
  Qed.

  Ltac cond_true E := match goal with |- (if negb ?c then _ else _) = _ =>
    let X := fresh in assert (X : c = true) by (rewrite <- E; reflexivity); rewrite X; cbn [negb] end.

  Ltac rwf H := match type of H with PositiveMap.find ?k _ = ?R =>
    match goal with |- context [PositiveMap.find k ?m] => replace (PositiveMap.find k m) with R by (symmetry; exact H) end end.

  Theorem spill_set_wf_check : check_mssa f = OK tt -> check_mssa g = OK tt.
  Proof.
    intros H. pose proof (check_mssa_sound f H) as P.
    pose proof (ssa_unique _ P) as NDf. pose proof (nodup_g S f NDf) as NDg.
    assert (SG : forall v s, In (v, s) (def_sites g) -> site_of g v = Some s) by (intros; now apply site_of_spec).
    assert (SF : forall v s, site_of f v = Some s -> In (v, s) (def_sites f)) by (intros; now apply site_of_spec).
    unfold check_mssa in *. cbv zeta in *.
    change (mf_entry g) with (mf_entry f).
    rewrite (ids_g S f), (reach_g S f), (preds_g S f), (find_g S f), (dom_g S f).
    destruct (existsb (Pos.eqb (mf_entry f)) (block_ids f)) eqn:E1; cbn [negb res_bind] in *; [|discriminate].
    rewrite (forallb_g S f) by (intros k v; cbn beta iota; now rewrite (succs_sb S f)).
    match type of H with (if negb ?c then _ else _) = _ => destruct c eqn:E2; cbn [negb res_bind] in H; [|discriminate] end.
    try cond_true E2.
    destruct (nodup_pos (map fst (def_sites f))) eqn:E3; cbn [negb res_bind] in H; [|discriminate].
    rewrite (nodup_pos_complete _ NDg). cbn [negb].
    match type of H with (if negb ?c then _ else _) = _ => destruct c eqn:E4; cbn [negb res_bind] in H; [|discriminate] end.
    try cond_true E4.
    destruct (preds f (mf_entry f)); cbn [negb] in *; [|discriminate].
    match type of H with (if negb ?c then _ else _) = _ => destruct c eqn:E5; cbn [negb] in H; [|discriminate] end.
    match goal with |- (if negb ?c then _ else _) = _ => assert (E5g : c = true); [|rewrite E5g; cbn [negb]] end.
    { destruct (PositiveMap.find (mf_entry f) (mf_blocks f)) as [eb|]; cbn [option_map]; [|reflexivity].
      unfold spill_block, spill_phis, is_entry. cbn [mb_phis]. now rewrite Pos.eqb_refl. }
    destruct (dominators f) as [|D] eqn:HD; cbn [res_bind] in *; [discriminate|].
    match type of H with (if ?c then _ else _) = _ => destruct c eqn:E6; [clear H|discriminate] end.
    match goal with |- (if ?c then _ else _) = _ => assert (Eg : c = true); [|now rewrite Eg] end.
    assert (Hreach : forall b, In b (block_ids f) -> reachable f b) by (apply (ssa_reach _ P)).
    apply forallb_forall. intros [b bg] Hin. rewrite (elements_g S f) in Hin.
    apply in_map_iff in Hin as ([b0 blk] & E & Hin). injection E as <- <-.
    pose proof (PositiveMap.elements_complete _ _ _ Hin) as Hb.
    rewrite forallb_forall in E6. specialize (E6 _ Hin). cbn beta iota in E6 |- *.
    rewrite !andb_true_iff in E6 |- *. destruct E6 as [[Eph Ebody] Eterm].
    rewrite forallb_forall in Eph, Ebody, Eterm.
    split; [split|].
    - (* phis *)
      apply forallb_forall. intros [d' args'] Hd'.
      destruct (is_entry f b0) eqn:Ent.
      { exfalso. unfold spill_block, spill_phis in Hd'. cbn [mb_phis] in Hd'. rewrite Ent in Hd'.
        unfold is_entry in Ent. apply Pos.eqb_eq in Ent. subst b0.
        rewrite (ssa_entry_nophi _ P blk Hb) in Hd'. destruct Hd'. }
      unfold spill_block, spill_phis in Hd'. cbn [mb_phis] in Hd'. rewrite Ent in Hd'.
      apply In_nth_error in Hd' as (i & Hd'). rewrite nth_error_mapi in Hd'.
      destruct (nth_error (mb_phis blk) i) as [[d args]|] eqn:Hi; cbn in Hd'; [|discriminate].
      injection Hd' as <- <-. pose proof (nth_error_In _ _ Hi) as Hdin.
      specialize (Eph _ Hdin). cbn beta iota in Eph |- *. rewrite !andb_true_iff in Eph |- *.
      destruct Eph as [[[N1 N2] N3] N4]. rewrite forallb_forall in N4.
      assert (Hfst : map fst (mapi (fun j '(p, v) => (p, rn S f b0 i j v)) 0 args) = map fst args)
        by (apply map_mapi_ext; now intros j [p v] _).
      rewrite (preds_g S f).
      split; [split; [split|]|].
      + unfold vreg, bid in *. now rewrite Hfst.
      + unfold vreg, bid in *. now rewrite <- (length_map fst), Hfst, length_map.
      + rewrite forallb_forall in N3 |- *. intros p Hp. specialize (N3 p Hp).
        apply existsb_exists in N3 as ([q v] & Hq & Hpq). apply existsb_exists. apply In_nth_error in Hq as (j & Hj). exists (q, rn S f b0 i j v). split; [|exact Hpq]. apply nth_error_In with j. rewrite nth_error_mapi. unfold vreg, bid in *. rewrite Hj. reflexivity.
      + apply forallb_forall. intros [p r'] Hpr. apply In_nth_error in Hpr as (j & Hpr).
        rewrite nth_error_mapi in Hpr. destruct (nth_error args j) as [[p0 v]|] eqn:Hj; cbn in Hpr; [|discriminate].
        injection Hpr as <- <-. pose proof (nth_error_In _ _ Hj) as Hjin.
        specialize (N4 _ Hjin). cbn beta iota in N4 |- *.
        destruct (proj1 (proj2 (ssa_phi_args _ P b0 blk d args Hb Hdin) p0) (in_map fst _ _ Hjin)) as (pblk & Hp & Hsucc).
        assert (Hp1 : PositiveMap.find p0 (mf_blocks f) = Some pblk) by exact Hp. rewrite Hp1 in N4. rewrite (find_g S f). rwf Hp1. cbn [option_map].
        unfold rn. destruct (spilled S v) eqn:Sp.
        * assert (Hx : In (@ld opc (vname f b0 i j, slot S f v)) (mb_body (sb p0 pblk))).
          { rewrite (body_sb S f). apply in_or_app; right. apply in_or_app; right. unfold tl.
            apply in_or_app; left. apply in_concat. exists (edge_loads S f p0 b0). split.
            - apply in_map. now apply uniq_succs_in.
            - rewrite edge_ell. apply in_map. unfold ell. rewrite Ent. rwf Hb. apply In_concat_mapi.
              exists i, (d, args). split; [auto|]. apply In_concat_mapi. exists j, (p0, v). split; [auto|].
              rewrite Pos.eqb_refl, Sp. now left. }
          apply in_body_idx in Hx as (k & Hk & Hx).
          rewrite (SG _ _ (site_instr_g S f p0 pblk k _ (vname f b0 i j) Hp Hx (or_introl eq_refl))).
          unfold dom_use. rewrite Pos.eqb_refl. apply Nat.ltb_lt. lia.
        * destruct (dom_use_site _ _ _ _ N4) as [s0 Hs0]. rewrite Hs0 in N4.
          rewrite (SG _ _ (sigma_in S f _ _ (SF _ _ Hs0))).
          eapply dom_sigma; eauto. intros j0 blk0 ins _ Hb0 Hj0 _. rewrite Hp in Hb0. injection Hb0 as <-.
          pose proof (pos_lt S f p0 pblk j0 ins Hj0). lia.
    - (* body *)
      apply forallb_forall. intros [k x] Hk. apply combine_seq_nth in Hk as (k0 & -> & Hk). cbn [Nat.add].
      apply forallb_forall. intros u Hu. cbn beta iota.
      destruct (body_class S f b0 blk k0 x Hk) as [Hh | [(i & a & m & Ha & Hm & ->) | Ht]].
      + assert (Hbid : In b0 (block_ids f)) by (apply block_ids_spec; eauto).
        pose proof (nth_error_In _ _ Hh) as Hx. unfold hd in Hx. apply in_app_or in Hx as [Hx|Hx].
        * destruct (is_entry f b0) eqn:Ent; [|destruct Hx].
          unfold entry_prefix in Hx. apply in_app_or in Hx as [Hx|Hx].
          -- destruct (junk_set S f) as [|w0 J] eqn:EJ; [destruct Hx|].
             destruct Hx as [<-|Hx]; [destruct Hu|].
             apply in_map_iff in Hx as ([r kk] & <- & Hx). apply in_map_iff in Hx as (w & [= <- <-] & _).
             cbn in Hu. destruct Hu as [<-|[]].
             unfold is_entry in Ent; apply Pos.eqb_eq in Ent; subst b0.
             assert (HJ0 : nth_error (mb_body (sb (mf_entry f) blk)) 0 = Some (MFrameAddr (jreg f) 0)).
             { rewrite body_sb. unfold hd, is_entry. rewrite Pos.eqb_refl. unfold entry_prefix. rewrite EJ. reflexivity. }
             rewrite (SG _ _ (site_instr_g S f _ blk 0 _ (jreg f) Hb HJ0 (or_introl eq_refl))).
             unfold dom_use. rewrite Pos.eqb_refl. apply Nat.ltb_lt.
             destruct k0; [|lia]. exfalso. unfold hd, is_entry in Hh. rewrite Pos.eqb_refl in Hh.
             unfold entry_prefix in Hh. rewrite EJ in Hh. cbn in Hh. discriminate.
          -- apply stores_in in Hx as (d & Hd & ->). cbn in Hu. destruct Hu as [<-|[]].
             rewrite (SG _ _ (site_param_g S f d Hd)). reflexivity.
        * apply stores_in in Hx as (d & Hd & ->). cbn in Hu. destruct Hu as [<-|[]].
          apply in_map_iff in Hd as ([d' args] & <- & Hd).
          cbn [fst]. rewrite (SG _ _ (site_phi_g S f b0 blk d' args Hb Hd)). unfold dom_use.
          apply (dominates_exact f Hreach D HD); [auto|apply dom_path_refl].
      + assert (Hbid : In b0 (block_ids f)) by (apply block_ids_spec; eauto).
        set (R := reloads S f b0 (List.length (mb_phis blk) + i) (instr_uses a)) in *.
        assert (Hpos : pos S f b0 blk i = (List.length (hd S f b0 blk) + List.length (List.concat (mapi (Gi S f b0 blk) 0 (firstn i (mb_body blk)))) + List.length R)%nat)
          by (unfold pos; now rewrite Ha).
        unfold Gi, spill_instr in Hm. fold R in Hm.
        destruct (Nat.ltb_spec m (List.length R)) as [Hlt|Hge].
        * rewrite nth_error_app1 in Hm by auto. apply nth_error_In in Hm.
          exfalso. unfold R, reloads in Hm. eapply ld_nouse; eauto.
        * rewrite nth_error_app2 in Hm by auto. destruct (m - List.length R)%nat as [|m'] eqn:Em; cbn in Hm.
          -- injection Hm as <-. rewrite uses_ren in Hu. apply In_nth_error in Hu as (j & Hj).
             rewrite nth_error_mapi in Hj. destruct (nth_error (instr_uses a) j) as [u0|] eqn:Hj0; cbn in Hj; [|discriminate].
             injection Hj as <-. unfold rn. destruct (spilled S u0) eqn:Sp.
             ++ destruct (reload_before S f b0 blk i a _ Ha (in_map _ _ _ (rl_mem _ _ _ _ _ Hj0 Sp))) as (kk & Hkk & Hy).
                rewrite (SG _ _ (site_instr_g S f b0 blk kk _ (vname f b0 (List.length (mb_phis blk) + i) j) Hb Hy (or_introl eq_refl))).
                unfold dom_use. rewrite Pos.eqb_refl. apply Nat.ltb_lt. lia.
             ++ specialize (Ebody _ (combine_seq_in _ _ _ Ha)). cbn beta iota in Ebody. rewrite forallb_forall in Ebody.
                specialize (Ebody _ (nth_error_In _ _ Hj0)).
                destruct (dom_use_site _ _ _ _ Ebody) as [s0 Hs0]. rewrite Hs0 in Ebody.
                rewrite (SG _ _ (sigma_in S f _ _ (SF _ _ Hs0))).
                eapply dom_sigma; eauto. intros j0 blk0 ins _ Hb0 Hj0' Hlt.
                assert (blk0 = blk) by congruence. subst blk0.
                pose proof (pos_mono S f b0 blk j0 i ins a Hlt Hj0' Ha). lia.
          -- apply nth_error_In, stores_in in Hm as (d & Hd & ->). cbn in Hu. destruct Hu as [<-|[]].
             pose proof (pos_spec S f b0 blk i a Ha) as Hp.
             rewrite (SG _ _ (site_instr_g S f b0 blk _ _ d Hb Hp ltac:(now rewrite defs_ren))).
             unfold dom_use. rewrite Pos.eqb_refl. apply Nat.ltb_lt. lia.
      + exfalso. eapply tl_nouse; eauto.
    - apply forallb_forall. intros u Hu.
      assert (Ht : mb_term (sb b0 blk) = ren_term (rn S f b0 (List.length (mb_phis blk) + List.length (mb_body blk))) (mb_term blk)) by reflexivity.
      rewrite Ht, uses_term_ren in Hu. apply In_nth_error in Hu as (j & Hj).
      rewrite nth_error_mapi in Hj. destruct (nth_error (term_uses (mb_term blk)) j) as [u0|] eqn:Hj0; cbn in Hj; [|discriminate].
      injection Hj as <-. unfold rn. destruct (spilled S u0) eqn:Sp.
      + assert (Hx : In (@ld opc (vname f b0 (List.length (mb_phis blk) + List.length (mb_body blk)) j, slot S f u0)) (mb_body (sb b0 blk))).
        { rewrite body_sb. apply in_or_app; right. apply in_or_app; right. unfold tl. apply in_or_app; right.
          apply in_map, rl_mem; auto. }
        apply in_body_idx in Hx as (kk & Hkk & Hx).
        rewrite (SG _ _ (site_instr_g S f b0 blk kk _ (vname f b0 (List.length (mb_phis blk) + List.length (mb_body blk)) j) Hb Hx (or_introl eq_refl))).
        unfold dom_use. rewrite Pos.eqb_refl. apply Nat.ltb_lt. lia.
      + specialize (Eterm _ (nth_error_In _ _ Hj0)).
        destruct (dom_use_site _ _ _ _ Eterm) as [s0 Hs0]. rewrite Hs0 in Eterm.
        rewrite (SG _ _ (sigma_in S f _ _ (SF _ _ Hs0))).
        eapply dom_sigma; eauto. intros j0 blk0 ins _ Hb0 Hj0' _.
        assert (blk0 = blk) by congruence. subst blk0. exact (pos_lt S f b0 blk j0 ins Hj0').
  Qed.
End Main.

Theorem spill_set_wf T S (f : mfun (opc T) vreg) : wf_mssa T f -> wf_mssa T (spill_set S f).
Proof. apply spill_set_wf_check. Qed.

Lemma hg_spill_wf T f f' : wf_mssa T f -> hg_spill T f = OK f' -> wf_mssa T f'.
Proof. intros H (S & ->)%hg_spill_spec. now apply spill_set_wf. Qed.

Lemma hg_spill_sound T e name f f' args m sp : wf_mssa T f -> hg_spill T f = OK f' ->
  frefines_id (mir_v T e name f args m sp) (mir_v T e name f' args m sp).
Proof. intros H (S & ->)%hg_spill_spec. now apply spill_set_correct. Qed.
