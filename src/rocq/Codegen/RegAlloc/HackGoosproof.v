(** * P9: the Hack–Goos allocator is sound, complete and optimal (IPL 2006, Lemmas 5, 11, 12). *)

From Stdlib Require Import List String Bool PArith Arith Lia Sorting.Permutation Sorting.Sorted SetoidList.
From Stdlib Require Import FSets.FMapPositive MSets.MSetPositive MSets.MSetProperties.
From ITree Require Import ITree Eq HeterogeneousRelations.
From Vellvm Require Import Utils.rutt_cutoff.
From Vellvm.Codegen Require Import Lib.Res Lib.Refine Sem.Events Sem.FunSem IR.MIR Target.Desc
  Analysis.Dom Analysis.Live Analysis.SSA Analysis.Domproof Analysis.Liveproof Analysis.SSAproof
  RegAlloc.Interface RegAlloc.HackGoos RegAlloc.Spill RegAlloc.Spillproof RegAlloc.SpillWF.
Import ListNotations.

Module PSP := MSetProperties.Properties PositiveSet.

(** ** Generic list facts. *)

Lemma split_first (x : positive) l : In x l -> exists l1 l2, l = l1 ++ x :: l2 /\ ~ In x l1.
Proof.
  induction l as [|y l IH]; [intros []|]. intros H.
  destruct (Pos.eq_dec y x) as [->|Hne].
  - exists [], l. simpl. auto.
  - destruct H as [H|H]; [congruence|]. destruct (IH H) as (l1 & l2 & -> & Hn).
    exists (y :: l1), l2. simpl. split; [auto|]. intros [H'|H']; auto.
Qed.

Lemma split_last (x : positive) l : In x l -> exists l1 l2, l = l1 ++ x :: l2 /\ ~ In x l2.
Proof.
  induction l as [|y l IH]; [intros []|]. intros H.
  destruct (in_dec Pos.eq_dec x l) as [Hi|Hn].
  - destruct (IH Hi) as (l1 & l2 & -> & H2). exists (y :: l1), l2. auto.
  - destruct H as [<-|H]; [|contradiction]. exists [], l. auto.
Qed.

Lemma NoDup_app_not_in {A} (l1 l2 : list A) a : NoDup (l1 ++ l2) -> In a l1 -> ~ In a l2.
Proof.
  induction l1 as [|x l1 IH]; simpl; intros ND H; [destruct H|]. inversion ND; subst.
  destruct H as [<-|H]; auto. intros Hi; apply H2, in_or_app; auto.
Qed.

Lemma nth_error_combine {A B} (l1 : list A) (l2 : list B) k a b :
  nth_error (combine l1 l2) k = Some (a, b) -> nth_error l1 k = Some a /\ nth_error l2 k = Some b.
Proof.
  revert l2 k; induction l1 as [|x l1 IH]; intros [|y l2] [|k]; simpl; try discriminate; auto.
  intros [= -> ->]; auto.
Qed.

Lemma combine_nth_error {A B} (l1 : list A) (l2 : list B) k a b :
  nth_error l1 k = Some a -> nth_error l2 k = Some b -> nth_error (combine l1 l2) k = Some (a, b).
Proof.
  revert l2 k; induction l1 as [|x l1 IH]; intros [|y l2] [|k]; simpl; try discriminate; auto.
  intros [= ->] [= ->]; auto.
Qed.

Lemma map_fst_combine {A B} (l1 : list A) (l2 : list B) :
  List.length l1 = List.length l2 -> map fst (combine l1 l2) = l1.
Proof. revert l2; induction l1; intros [|]; simpl; intros; try discriminate; f_equal; auto. Qed.

(** ** Running a list of assignment events. *)

Section Run.
  Context (T : TargetData).
  Abbreviation coloring := (PositiveMap.tree (preg T)).

  Definition runev (evs : list (vreg * vset)) (σ : coloring) : res coloring :=
    fold_left (fun acc p => do σ <- acc; hg_assign T σ (fst p) (snd p)) evs (OK σ).

  Lemma fold_err (evs : list (vreg * vset)) msg :
    fold_left (fun acc p => do σ <- acc; hg_assign T σ (fst p) (snd p)) evs (inl msg) = inl msg.
  Proof. induction evs; simpl; auto. Qed.

  Lemma runev_cons e evs σ : runev (e :: evs) σ = do σ' <- hg_assign T σ (fst e) (snd e); runev evs σ'.
  Proof. unfold runev. simpl. destruct (hg_assign T σ _ _); simpl; [apply fold_err|reflexivity]. Qed.

  Lemma runev_app e1 e2 σ : runev (e1 ++ e2) σ = do σ' <- runev e1 σ; runev e2 σ'.
  Proof.
    revert σ; induction e1 as [|e e1 IH]; intros σ; [reflexivity|].
    simpl app. rewrite !runev_cons. destruct (hg_assign T σ _ _); simpl; auto.
  Qed.

  Lemma preg_eqb_true a b : preg_eqb T a b = true <-> a = b.
  Proof. unfold preg_eqb. destruct (preg_eq T a b); split; congruence. Qed.

  Lemma taken_In (σ : coloring) (A : vset) r : forall acc,
    In r (fold_left (fun acc u => match PositiveMap.find u σ with Some r => r :: acc | None => acc end)
            (PositiveSet.elements A) acc) <->
    In r acc \/ exists u, PositiveSet.In u A /\ PositiveMap.find u σ = Some r.
  Proof.
    intros acc. assert (HE : forall u, In u (PositiveSet.elements A) <-> PositiveSet.In u A).
    { intros u. rewrite <- PositiveSet.elements_spec1, InA_alt. split; [intros H; exists u; auto|].
      intros (y & -> & H); auto. }
    setoid_rewrite <- HE. clear HE. revert acc.
    induction (PositiveSet.elements A) as [|u l IH]; intros acc; simpl.
    - split; [auto|]. intros [H|(? & [] & _)]; auto.
    - rewrite IH. destruct (PositiveMap.find u σ) as [r'|] eqn:F; simpl; split.
      + intros [[<-|H]|(w & Hw & Fw)]; eauto.
      + intros [H|(w & [<-|Hw] & Fw)]; eauto. left; left; congruence.
      + intros [H|(w & Hw & Fw)]; eauto.
      + intros [H|(w & [<-|Hw] & Fw)]; eauto. congruence.
  Qed.

  Lemma taken_length (σ : coloring) (A : vset) : forall acc,
    List.length (fold_left (fun acc u => match PositiveMap.find u σ with Some r => r :: acc | None => acc end)
            (PositiveSet.elements A) acc) <= List.length acc + PositiveSet.cardinal A.
  Proof.
    rewrite PositiveSet.cardinal_spec. induction (PositiveSet.elements A) as [|u l IH]; intros acc; simpl; [lia|].
    destruct (PositiveMap.find u σ); rewrite IH; simpl; lia.
  Qed.

  Lemma hg_assign_spec σ v A σ' : hg_assign T σ v A = OK σ' ->
    exists r, σ' = PositiveMap.add v r σ /\ In r (alloc_regs T) /\
      forall u, PositiveSet.In u A -> u <> v -> PositiveMap.find u σ <> Some r.
  Proof.
    unfold hg_assign. rewrite PositiveSet.fold_spec.
    destruct (find _ (alloc_regs T)) as [r|] eqn:F; [|discriminate]. intros [= <-].
    apply find_some in F as [Hr Hn]. exists r. do 2 (split; [auto|]). intros u Hu Huv Fu.
    apply negb_true_iff, not_true_iff_false in Hn. apply Hn. apply existsb_exists. exists r. rewrite preg_eqb_true. split; [|auto].
    apply taken_In. right. exists u. split; [|auto]. apply PositiveSet.remove_spec; auto.
  Qed.

  Lemma hg_assign_ok σ v A : PositiveSet.cardinal (PositiveSet.remove v A) < List.length (alloc_regs T) ->
    NoDup (alloc_regs T) -> exists σ', hg_assign T σ v A = OK σ'.
  Proof.
    intros Hc ND. unfold hg_assign. rewrite PositiveSet.fold_spec.
    destruct (find _ (alloc_regs T)) as [r|] eqn:F; [eauto|exfalso].
    match type of F with context [existsb _ ?tk] => set (t := tk) in * end.
    assert (Hl : List.length t <= 0 + PositiveSet.cardinal (PositiveSet.remove v A)) by apply taken_length.
    assert (incl (alloc_regs T) t).
    { intros r' Hr'. destruct (existsb (preg_eqb T r') t) eqn:E.
      - apply existsb_exists in E as (x & Hx & Ex). apply preg_eqb_true in Ex. subst; auto.
      - exfalso. eapply find_none in F; [|exact Hr']. rewrite E in F. discriminate. }
    apply NoDup_incl_length in H; auto. lia.
  Qed.

  Lemma runev_other evs σ σ' : runev evs σ = OK σ' ->
    forall v, ~ In v (map fst evs) -> PositiveMap.find v σ' = PositiveMap.find v σ.
  Proof.
    revert σ; induction evs as [|e evs IH]; intros σ H v Hv; [injection H as <-; auto|].
    rewrite runev_cons in H. destruct (hg_assign T σ _ _) as [|σ1] eqn:A; [discriminate|]. simpl in H.
    rewrite (IH _ H) by (intros Hi; apply Hv; right; auto).
    apply hg_assign_spec in A as (r & -> & _). apply PositiveMap.gso. intros ->. apply Hv. left; auto.
  Qed.

  Lemma runev_assigned evs σ σ' : runev evs σ = OK σ' ->
    forall v, In v (map fst evs) -> exists r, PositiveMap.find v σ' = Some r /\ In r (alloc_regs T).
  Proof.
    revert σ; induction evs as [|e evs IH]; intros σ H v Hv; [destruct Hv|].
    rewrite runev_cons in H. destruct (hg_assign T σ _ _) as [|σ1] eqn:A; [discriminate|]. simpl in H.
    destruct (in_dec Pos.eq_dec v (map fst evs)) as [Hi|Hn]; [eauto|].
    destruct Hv as [<-|Hv]; [|contradiction]. rewrite (runev_other _ _ _ H _ Hn).
    apply hg_assign_spec in A as (r & -> & Hr & _). exists r. rewrite PositiveMap.gss. auto.
  Qed.

  Lemma runev_ok evs σ : NoDup (alloc_regs T) ->
    (forall v A, In (v, A) evs -> PositiveSet.cardinal (PositiveSet.remove v A) < List.length (alloc_regs T)) ->
    exists σ', runev evs σ = OK σ'.
  Proof.
    intros ND. revert σ; induction evs as [|[v A] evs IH]; intros σ H; [eexists; reflexivity|].
    rewrite runev_cons. destruct (hg_assign_ok σ v A) as [σ1 E]; [apply H; left; auto|auto|].
    simpl. rewrite E. simpl. apply IH. intros; apply H; right; auto.
  Qed.

  (** An event sees every earlier-assigned vreg of its avoid set. *)
  Lemma runev_sep P Q σ0 σ x A y : NoDup (map fst (P ++ Q)) -> runev (P ++ Q) σ0 = OK σ ->
    In y (map fst P) -> In (x, A) Q -> PositiveSet.In y A -> y <> x ->
    PositiveMap.find x σ <> PositiveMap.find y σ.
  Proof.
    intros ND H Hy Hx HyA Hne. rewrite runev_app in H.
    destruct (runev P σ0) as [|σ1] eqn:R1; [discriminate|]. simpl in H.
    apply in_split in Hx as (Q1 & Q2 & ->).
    rewrite runev_app in H. destruct (runev Q1 σ1) as [|σ2] eqn:R2; [discriminate|]. simpl in H.
    rewrite runev_cons in H. destruct (hg_assign T σ2 _ _) as [|σ3] eqn:R3; [discriminate|]. simpl in H.
    rewrite map_app in ND. apply NoDup_app_remove_l in ND as ND'.
    rewrite map_app in ND'. simpl in ND'. apply NoDup_remove_2 in ND'.
    assert (HyQ : ~ In y (map fst (Q1 ++ (x, A) :: Q2))).
    { intros Hi. eapply NoDup_app_not_in; eauto. }
    rewrite map_app in HyQ. simpl in HyQ.
    destruct (runev_assigned _ _ _ R1 y Hy) as (r & Fy & _).
    rewrite (runev_other _ _ _ H y) by (intros Hi; apply HyQ; apply in_or_app; right; right; auto).
    rewrite (runev_other _ _ _ H x) by (intros Hi; apply ND'; apply in_or_app; auto).
    apply hg_assign_spec in R3 as (r' & -> & _ & Hr'). simpl in *.
    rewrite PositiveMap.gss, PositiveMap.gso by auto.
    rewrite (runev_other _ _ _ R2 y) by (intros Hi; apply HyQ; apply in_or_app; auto). rewrite Fy.
    intros [= <-]. apply (Hr' y HyA Hne).
    rewrite (runev_other _ _ _ R2 y) by (intros Hi; apply HyQ; apply in_or_app; auto). auto.
  Qed.

  Lemma runev_sep2 evs σ0 σ x A y B : NoDup (map fst evs) -> runev evs σ0 = OK σ ->
    In (x, A) evs -> In (y, B) evs -> PositiveSet.In y A -> PositiveSet.In x B -> y <> x ->
    PositiveMap.find x σ <> PositiveMap.find y σ.
  Proof.
    intros ND H Hx Hy HyA HxB Hne. apply in_split in Hx as (P & Q & ->).
    apply in_app_or in Hy as [Hy|[[= -> ->]|Hy]]; [|congruence|].
    - eapply runev_sep with (P := P) (Q := (x, A) :: Q); eauto; [|left; auto].
      apply in_map_iff. exists (y, B); auto.
    - intros E. symmetry in E. revert E. replace (P ++ (x, A) :: Q) with ((P ++ [(x, A)]) ++ Q) in ND, H
        by (rewrite <- app_assoc; reflexivity).
      eapply runev_sep; eauto. rewrite map_app. apply in_or_app. right. left. auto.
  Qed.
End Run.

Lemma map_fst_flat_map {A B C} (g : A -> list (B * C)) l :
  map fst (flat_map g l) = flat_map (fun x => map fst (g x)) l.
Proof. induction l; simpl; [auto|]. rewrite map_app. f_equal; auto. Qed.

Lemma map_snd_combine {A B} (l1 : list A) (l2 : list B) :
  List.length l1 = List.length l2 -> map snd (combine l1 l2) = l2.
Proof. revert l2; induction l1; intros [|]; simpl; intros; try discriminate; f_equal; auto. Qed.

Lemma combine_seq_nth {A} (l : list A) k i x :
  In (i, x) (combine (seq k (List.length l)) l) -> k <= i /\ nth_error l (i - k) = Some x.
Proof.
  revert k; induction l as [|y l IH]; intros k H; simpl in H; [destruct H|].
  destruct H as [[= <- <-]|H].
  - rewrite Nat.sub_diag. auto.
  - apply IH in H as [H1 H2]. split; [lia|]. replace (i - k) with (S (i - S k)) by lia. auto.
Qed.

(** ** The order of blocks. *)

Section Insert.
  Context {A : Type} (key : A -> nat * positive).

  Lemma insert_perm x l : Permutation (insert_by key x l) (x :: l).
  Proof.
    induction l as [|y l IH]; simpl; [auto|].
    destruct (key x) as [a b], (key y) as [c d]. destruct (_ || _).
    - auto.
    - rewrite IH. apply perm_swap.
  Qed.

  Lemma insert_sorted x l : StronglySorted (fun a b => fst (key a) <= fst (key b)) l ->
    StronglySorted (fun a b => fst (key a) <= fst (key b)) (insert_by key x l).
  Proof.
    induction l as [|y l IH]; simpl; intros S; [repeat constructor|].
    inversion S as [|? ? S' F]; subst.
    destruct (key x) as [a b] eqn:Kx, (key y) as [c d] eqn:Ky. destruct (_ || _) eqn:C.
    - assert (a <= c).
      { apply orb_prop in C as [C|C]; [apply Nat.ltb_lt in C; lia|].
        apply andb_prop in C as [C _]. apply Nat.eqb_eq in C; lia. }
      constructor; [auto|]. constructor; [rewrite Kx, Ky; simpl; lia|].
      eapply Forall_impl; [|exact F]. simpl. intros z Hz. rewrite Kx. simpl in *. lia.
    - assert (c <= a).
      { apply orb_false_elim in C as [C _]. apply Nat.ltb_ge in C. auto. }
      constructor; [auto|]. apply (Permutation_Forall (Permutation_sym (insert_perm x l))).
      constructor; [rewrite Kx, Ky; simpl; lia|rewrite Ky; exact F].
  Qed.
End Insert.

Lemma sorted_before {A} (k : A -> nat) l a b : StronglySorted (fun x y => k x <= k y) l ->
  In a l -> In b l -> k a < k b -> exists l1 l2, l = l1 ++ a :: l2 /\ In b l2 /\ ~ In b l1.
Proof.
  induction l as [|h l IH]; intros S Ha Hb Hk; [destruct Ha|]. inversion S as [|? ? S' F]; subst.
  rewrite Forall_forall in F.
  destruct Ha as [<-|Ha].
  - exists [], l. destruct Hb as [<-|Hb]; [lia|]. simpl; auto.
  - destruct Hb as [<-|Hb]; [specialize (F _ Ha); lia|].
    destruct (IH S' Ha Hb Hk) as (l1 & l2 & -> & H1 & H2). exists (h :: l1), l2. split; [auto|]. split; [auto|].
    intros [<-|H]; [|auto]. specialize (F a). rewrite in_app_iff in F. simpl in F. specialize (F (or_intror (or_introl eq_refl))). lia.
Qed.

Section HGProof.
  Context (T : TargetData) (f : mfun (opc T) vreg).
  Abbreviation coloring := (PositiveMap.tree (preg T)).

  Lemma dom_order_perm D : Permutation (dom_order T f D) (block_ids f).
  Proof.
    unfold dom_order. induction (block_ids f) as [|b l IH]; simpl; [auto|].
    rewrite insert_perm. auto.
  Qed.

  Lemma dom_order_sorted D :
    StronglySorted (fun a b => PositiveSet.cardinal (dget D a) <= PositiveSet.cardinal (dget D b)) (dom_order T f D).
  Proof.
    unfold dom_order. induction (block_ids f) as [|b l IH]; simpl; [constructor|].
    exact (insert_sorted (fun b => (PositiveSet.cardinal (dget D b), b)) b _ IH).
  Qed.

  (** ** The assignment events of [hg_color_map]. *)
  Section Events.
    Context (L : live_info) (D : domset).

    Definition pin : vset := PositiveSet.union (set_of (mf_params f)) (sget (l_in L) (mf_entry f)).
    Definition bentry (b : bid) : vset := PositiveSet.union (sget (l_in L) b) (phidefs f b).
    Definition insev (b : bid) (blk : mblock (opc T) vreg) : list (vreg * vset) :=
      flat_map (fun p => map (fun v => (v, snd p)) (instr_defs (fst p))) (combine (mb_body blk) (live_afters L b blk)).
    Definition bev (b : bid) : list (vreg * vset) :=
      match block_of f b with
      | Some blk => map (fun p => (fst p, bentry b)) (mb_phis blk) ++ insev b blk
      | None => []
      end.
    Definition events : list (vreg * vset) :=
      map (fun v => (v, pin)) (mf_params f) ++ flat_map bev (dom_order T f D).

    Lemma fold_flat {X} (g : X -> list (vreg * vset)) (F : res coloring -> X -> res coloring) :
      (forall acc x, F acc x = do σ <- acc; runev T (g x) σ) ->
      forall l σ, fold_left F l (OK σ) = runev T (flat_map g l) σ.
    Proof.
      intros HF. assert (He : forall l m, fold_left F l (inl m) = inl m).
      { induction l; intros m; simpl; [auto|]. rewrite HF. simpl. auto. }
      induction l as [|x l IH]; intros σ; [reflexivity|]. simpl. rewrite HF, runev_app. simpl.
      destruct (runev T (g x) σ); simpl; auto.
    Qed.

    Lemma runev_one σ v A : runev T [(v, A)] σ = hg_assign T σ v A.
    Proof. rewrite runev_cons. simpl. destruct (hg_assign T σ v A); reflexivity. Qed.

    Lemma hg_block_ev σ b : hg_block T f L σ b = runev T (bev b) σ.
    Proof.
      unfold hg_block, bev. destruct (block_of f b) as [blk|]; [|reflexivity].
      rewrite runev_app. unfold insev.
      rewrite (fold_flat (fun p => [(fst p, bentry b)])).
      2:{ intros [|σ'] [v ?]; simpl; [reflexivity|]. now rewrite runev_one. }
      replace (flat_map _ (mb_phis blk)) with (map (fun p : vreg * list (bid * vreg) => (fst p, bentry b)) (mb_phis blk))
        by (induction (mb_phis blk); simpl; f_equal; auto).
      destruct (runev T _ σ) as [|σ1]; [reflexivity|]. simpl.
      apply fold_flat. intros [|σ'] [i live]; simpl; [reflexivity|].
      rewrite (fold_flat (fun v => [(v, live)])).
      - f_equal; induction (instr_defs i); simpl; f_equal; auto.
      - intros [|σ''] v; simpl; [reflexivity|]. now rewrite runev_one.
    Qed.

    Lemma hg_color_map_ev : liveness f = OK L -> dominators f = OK D ->
      hg_color_map T f = runev T events (PositiveMap.empty _).
    Proof.
      intros HL HD. unfold hg_color_map. rewrite HL, HD. simpl. unfold events. rewrite runev_app.
      rewrite (fold_flat (fun v => [(v, pin)])).
      2:{ intros [|σ'] v; simpl; [reflexivity|]. now rewrite runev_one. }
      replace (flat_map _ (mf_params f)) with (map (fun v => (v, pin)) (mf_params f))
        by (induction (mf_params f); simpl; f_equal; auto).
      destruct (runev T _ _) as [|σ1]; [reflexivity|]. simpl.
      apply fold_flat. intros [|σ'] b; simpl; [reflexivity|]. apply hg_block_ev.
    Qed.
  End Events.
End HGProof.

Section Sites.
  Context {opc : Type} (f : mfun opc vreg) (ND : NoDup (map fst (def_sites f))).

  Lemma site_param y : In y (mf_params f) -> site_of f y = Some DParam.
  Proof.
    intros H. apply site_of_spec; auto. unfold def_sites. apply in_or_app. left.
    apply in_map_iff. eauto.
  Qed.

  Lemma site_phi b blk y : block_of f b = Some blk -> In y (map fst (mb_phis blk)) -> site_of f y = Some (DPhi b).
  Proof.
    intros B H. apply site_of_spec; auto. unfold def_sites. apply in_or_app. right.
    apply in_flat_map. exists (b, blk). split; [now apply PositiveMap.elements_correct|].
    apply in_or_app. left. apply in_map_iff in H as ([d args] & <- & H). apply in_map_iff.
    exists (d, args). auto.
  Qed.

  Lemma site_instr b blk k ins y : block_of f b = Some blk -> nth_error (mb_body blk) k = Some ins ->
    In y (instr_defs ins) -> site_of f y = Some (DInstr b k).
  Proof.
    intros B Hk H. apply site_of_spec; auto. unfold def_sites. apply in_or_app. right.
    apply in_flat_map. exists (b, blk). split; [now apply PositiveMap.elements_correct|].
    apply in_or_app. right. apply in_flat_map. exists (k, ins). split.
    - exact (In_combine_seq _ 0 k ins Hk).
    - apply in_map_iff. eauto.
  Qed.

  Definition site_ok (y : vreg) (s : defsite) : Prop :=
    match s with
    | DParam => In y (mf_params f)
    | DPhi b => exists blk, block_of f b = Some blk /\ In y (map fst (mb_phis blk))
    | DInstr b k => exists blk ins, block_of f b = Some blk /\ nth_error (mb_body blk) k = Some ins /\
                      In y (instr_defs ins)
    end.

  Lemma site_inv y s : site_of f y = Some s -> site_ok y s.
  Proof.
    intros H. apply site_of_spec in H; auto. unfold def_sites in H. apply in_app_or in H as [H|H].
    - apply in_map_iff in H as (p & [= -> <-] & H). auto.
    - apply in_flat_map in H as ([b blk] & Hb & H). apply PositiveMap.elements_complete in Hb.
      apply in_app_or in H as [H|H].
      + apply in_map_iff in H as ([d args] & [= -> <-] & H). exists blk. split; [auto|].
        apply in_map_iff. exists (y, args). auto.
      + apply in_flat_map in H as ([k ins] & Hk & H). apply in_map_iff in H as (d & [= -> <-] & H).
        apply combine_seq_nth in Hk as [_ Hk]. rewrite Nat.sub_0_r in Hk. exists blk, ins. auto.
  Qed.

  Lemma instr_defs_le1 (ins : minstr opc vreg) x y : In x (instr_defs ins) -> In y (instr_defs ins) -> x = y.
  Proof. destruct ins; simpl; intuition congruence. Qed.

  (** Two vregs with the same instruction site are equal. *)
  Lemma site_instr_eq x y b k : site_of f x = Some (DInstr b k) -> site_of f y = Some (DInstr b k) -> x = y.
  Proof.
    intros Hx Hy. apply site_inv in Hx as (blk & ins & B & K & Hx), Hy as (blk' & ins' & B' & K' & Hy).
    rewrite B in B'. injection B' as <-. rewrite K in K'. injection K' as <-. eapply instr_defs_le1; eauto.
  Qed.

  Lemma site_instr_lt y b k : site_of f y = Some (DInstr b k) ->
    exists blk, block_of f b = Some blk /\ k < List.length (mb_body blk).
  Proof.
    intros H. apply site_inv in H as (blk & ins & B & K & _). exists blk. split; [auto|].
    apply nth_error_Some. congruence.
  Qed.
End Sites.

(** ** Paths and dominance. *)
Section Paths.
  Context {opc : Type} (f : mfun opc vreg).

  Lemma path_app x l1 y l2 z : cfg_path f x l1 y -> cfg_path f y (y :: l2) z -> cfg_path f x (l1 ++ l2) z.
  Proof. induction 1; intros HP; simpl; [auto|]. econstructor; eauto. Qed.

  Lemma path_split x l1 y l2 z : cfg_path f x (l1 ++ y :: l2) z ->
    cfg_path f x (l1 ++ [y]) y /\ cfg_path f y (y :: l2) z.
  Proof.
    revert x; induction l1 as [|a l1 IH]; intros x H; simpl in *.
    - inversion H; subst; split; constructor || auto.
    - inversion H as [? E|? y0 ? ? E P]; subst.
      + destruct l1; discriminate.
      + destruct (IH _ P) as [P1 P2]. split; [econstructor; eauto|auto].
  Qed.

  Lemma dom_trans a b c : dom_path f a b -> dom_path f b c -> dom_path f a c.
  Proof.
    intros Hab Hbc l P. specialize (Hbc l P). apply in_split in Hbc as (l1 & l2 & ->).
    apply path_split in P as [P _]. specialize (Hab _ P). apply in_app_or in Hab as [H|[<-|[]]];
    apply in_or_app; simpl; auto.
  Qed.

  Lemma reach_prefix l1 y l2 z : cfg_path f (mf_entry f) (l1 ++ y :: l2) z -> reachable f y.
  Proof. intros P. apply path_split in P as [P _]. eexists; eauto. Qed.

  (** A strict dominator of [c] is reached by a path avoiding [c]. *)
  Lemma path_avoid a c : dom_path f a c -> a <> c -> reachable f a ->
    exists Q, cfg_path f (mf_entry f) Q a /\ ~ In c Q.
  Proof.
    intros Hd Hne [R P]. destruct (in_dec Pos.eq_dec c R) as [Hc|Hn]; [|eauto].
    apply split_first in Hc as (R1 & R2 & -> & Hn1).
    pose proof (proj1 (path_split _ _ _ _ _ P)) as P1. specialize (Hd _ P1).
    apply in_app_or in Hd as [Ha|[E|[]]]; [|congruence].
    apply in_split in Ha as (R3 & R4 & ->). rewrite <- app_assoc in P. simpl in P.
    apply path_split in P as [P _]. exists (R3 ++ [a]). split; [auto|].
    intros H. apply in_app_or in H as [H|[H|[]]]; [|congruence]. apply Hn1, in_or_app; auto.
  Qed.

  Lemma dom_antisym a b : dom_path f a b -> dom_path f b a -> a <> b -> reachable f b -> False.
  Proof.
    intros Hab Hba Hne Hr. destruct (path_avoid b a Hba (not_eq_sym Hne) Hr) as (Q & P & Hn). apply Hn, Hab, P.
  Qed.

  (** The dominators of a reachable block form a chain. *)
  Lemma dom_chain a c b : dom_path f a b -> dom_path f c b -> reachable f b ->
    dom_path f a c \/ dom_path f c a.
  Proof.
    intros Ha Hc [P HP]. pose proof (Hc _ HP) as Hc'. apply split_last in Hc' as (P1 & P2 & -> & Hn2).
    destruct (in_dec Pos.eq_dec a P2) as [Hi|Hn].
    - right. apply in_split in Hi as (P3 & P4 & ->). rewrite app_comm_cons, app_assoc in HP.
      apply path_split in HP as [_ HP]. intros Q PQ. destruct (in_dec Pos.eq_dec c Q) as [|HcQ]; [auto|exfalso].
      pose proof (Hc _ (path_app _ _ _ _ _ PQ HP)) as H. apply in_app_or in H as [H|H]; [contradiction|].
      apply Hn2, in_or_app. simpl; auto.
    - left. apply path_split in HP as [_ HP]. intros Q PQ. destruct (in_dec Pos.eq_dec a Q) as [|HaQ]; [auto|exfalso].
      pose proof (Ha _ (path_app _ _ _ _ _ PQ HP)) as H. apply in_app_or in H as [H|H]; contradiction.
  Qed.

  Lemma dom_card D a b : (forall b, In b (block_ids f) -> reachable f b) -> dominators f = OK D -> In a (block_ids f) -> In b (block_ids f) ->
    reachable f b -> a <> b -> dom_path f a b ->
    PositiveSet.cardinal (dget D a) < PositiveSet.cardinal (dget D b).
  Proof.
    intros Hall HD Ha Hb Hr Hne Hab. apply (PSP.subset_cardinal_lt (x := b)).
    - intros x Hx. apply (dominators_exact f Hall D HD x b Hb). apply (dominators_exact f Hall D HD x a Ha) in Hx.
      eapply dom_trans; eauto.
    - apply (dominators_exact f Hall D HD b b Hb). apply dom_path_refl.
    - intros H. apply (dominators_exact f Hall D HD b a Ha) in H. eapply dom_antisym; eauto.
  Qed.
End Paths.

(** ** Liveness and dominance (Hack–Goos Lemmas 5, 11, 12). *)
Section LiveDom.
  Context {opc : Type} (f : mfun opc vreg) (W : wf_mssa_props f).
  Let ND := ssa_unique f W.

  Lemma phidefs_In b y : PositiveSet.In y (phidefs f b) ->
    exists blk, block_of f b = Some blk /\ In y (map fst (mb_phis blk)).
  Proof.
    unfold phidefs. destruct (block_of f b) as [blk|]; [|intros H; apply PositiveSet.empty_spec in H; easy].
    rewrite set_of_In. eauto.
  Qed.

  Lemma phidefs_site b y : PositiveSet.In y (phidefs f b) -> site_of f y = Some (DPhi b).
  Proof. intros H. apply phidefs_In in H as (blk & B & H). eapply site_phi; eauto. Qed.

  Lemma site_phidefs b y : site_of f y = Some (DPhi b) -> PositiveSet.In y (phidefs f b).
  Proof.
    intros H. apply (site_inv f ND) in H as (blk & B & H). unfold phidefs. rewrite B. now apply set_of_In.
  Qed.

  Lemma reach_block b blk : block_of f b = Some blk -> reachable f b.
  Proof. intros B. apply (ssa_reach f W). apply block_ids_spec. eauto. Qed.

  (** Lemma 5: a live vreg has a definition dominating the point. *)
  Lemma live_dom v b i : live_at f v b i -> exists s, site_of f v = Some s /\ def_dom f s b i.
  Proof.
    induction 1 as [b blk i ins B K U|b blk i ins B K Hd Hl IH|b blk B U|b blk s B Hs Hv|b blk s B Hs Hnp Hl IH].
    - exact (ssa_instr_dom f W b blk i ins v B K U).
    - destruct IH as (s & Hs & Hdd). exists s. split; [auto|].
      destruct s as [|b'|b' j]; simpl in *; auto.
      destruct Hdd as [[<- Hj]|Hdd]; [|auto]. left. split; [auto|].
      destruct (Nat.eq_dec j i) as [->|]; [|lia]. exfalso.
      apply (site_inv f ND) in Hs as (blk' & ins' & B' & K' & H'). rewrite B in B'. injection B' as <-.
      rewrite K in K'. injection K' as <-. contradiction.
    - exact (ssa_term_dom f W b blk v B U).
    - unfold phiargs in Hv. destruct (block_of f s) as [sblk|] eqn:SB; [|apply PositiveSet.empty_spec in Hv; easy].
      apply set_of_In, in_flat_map in Hv as ([d args] & Hd & Hv). apply in_map_iff in Hv as ([q r] & <- & Hq).
      apply filter_In in Hq as [Hq E]. apply Pos.eqb_eq in E. subst q.
      destruct (ssa_phi_dom f W s sblk d args b r SB Hd Hq) as (st & pblk & Hst & PB & Hdd).
      change (block_of f b = Some pblk) in PB. rewrite B in PB. injection PB as <-.
      exists st. split; [auto|]. destruct st as [|b'|b' j]; simpl in *; auto.
      destruct Hdd as [[<- Hj]|Hdd]; [|auto]. left. split; [auto|].
      destruct (site_instr_lt f ND _ _ _ Hst) as (blk' & B' & Hlt). rewrite B in B'. injection B' as <-. auto.
    - destruct IH as (st & Hst & Hdd). exists st. split; [auto|].
      assert (E : edge f b s) by (exists blk; auto).
      destruct st as [|b'|b' j]; simpl in *; auto.
      + destruct (Pos.eq_dec b' s) as [->|Hne]; [exfalso; apply Hnp; now apply site_phidefs|].
        eapply dom_path_pred; eauto.
      + destruct Hdd as [[_ Hj]|[Hne Hdd]]; [lia|].
        pose proof (dom_path_pred f _ _ _ (not_eq_sym Hne) E Hdd) as Hb.
        destruct (Pos.eq_dec b b') as [<-|]; [|right; auto]. left. split; [auto|].
        destruct (site_instr_lt f ND _ _ _ Hst) as (blk' & B' & Hlt). rewrite B in B'. injection B' as <-. auto.
  Qed.

  (** Strict order of definition sites along dominance. *)
  Definition sbefore (s1 s2 : defsite) : Prop :=
    match s1, s2 with
    | DParam, DParam => False
    | DParam, _ => True
    | _, DParam => False
    | DPhi a, DPhi b => a <> b /\ dom_path f a b
    | DPhi a, DInstr b _ => dom_path f a b
    | DInstr a _, DPhi b => a <> b /\ dom_path f a b
    | DInstr a i, DInstr b j => (a = b /\ i < j) \/ (a <> b /\ dom_path f a b)
    end.

  Definition sblock (s : defsite) : bid := match s with DParam => mf_entry f | DPhi b | DInstr b _ => b end.
  Definition spos (s : defsite) : nat := match s with DInstr _ j => S j | _ => 0 end.

  Lemma def_dom_block s b i : def_dom f s b i -> dom_path f (sblock s) b /\ (sblock s = b -> spos s <= i).
  Proof.
    destruct s as [|b'|b' j]; simpl.
    - intros _. split; [|lia]. intros l P. eapply path_head; eauto.
    - intros H; split; [auto|lia].
    - intros [[-> H]|[Hne H]]; (split; [auto using dom_path_refl|]); intros; [lia|congruence].
  Qed.

  (** Lemma 11: definitions of vregs live at a common point are ordered by dominance. *)
  Lemma site_chain s1 s2 b i : reachable f b -> def_dom f s1 b i -> def_dom f s2 b i ->
    sbefore s1 s2 \/ sbefore s2 s1 \/ s1 = s2.
  Proof.
    intros Hr H1 H2. pose proof (proj1 (def_dom_block _ _ _ H1)) as D1. pose proof (proj1 (def_dom_block _ _ _ H2)) as D2.
    destruct s1 as [|a|a k], s2 as [|c|c j]; simpl in *; auto.
    - destruct (Pos.eq_dec a c) as [->|Hne]; [auto|].
      destruct (dom_chain f a c b D1 D2 Hr); [left|right; left]; auto.
    - destruct (Pos.eq_dec a c) as [->|Hne]; [left; apply dom_path_refl|].
      destruct (dom_chain f a c b D1 D2 Hr); [left|right; left]; auto.
    - destruct (Pos.eq_dec a c) as [->|Hne]; [right; left; apply dom_path_refl|].
      destruct (dom_chain f a c b D1 D2 Hr); [left|right; left]; auto.
    - destruct (Pos.eq_dec a c) as [->|Hne].
      + destruct (lt_eq_lt_dec k j) as [[Hk| ->]|Hk]; auto.
      + destruct (dom_chain f a c b D1 D2 Hr); [left|right; left]; auto.
  Qed.

  Lemma live_at_le v b i blk : live_at f v b i -> block_of f b = Some blk -> i <= List.length (mb_body blk).
  Proof.
    intros H. revert blk. induction H as [b blk' i ins B K|b blk' i ins B K _ _ IH|b blk' B|b blk' s B|b blk' s B];
      intros blk B'; rewrite B in B'; injection B' as <-; auto.
    - apply Nat.lt_le_incl, nth_error_Some. congruence.
    - specialize (IH _ B). lia.
  Qed.

  Lemma back_in_block y b blk m : block_of f b = Some blk ->
    (forall k ins, m <= k -> nth_error (mb_body blk) k = Some ins -> ~ In y (instr_defs ins)) ->
    forall i, m <= i -> live_at f y b i -> live_at f y b m.
  Proof.
    intros B Hn i Hi. induction i as [|i IH]; intros H.
    - replace m with 0 by lia. auto.
    - destruct (Nat.eq_dec m (S i)) as [->|]; [auto|]. apply IH; [lia|].
      pose proof (live_at_le _ _ _ _ H B) as Hle.
      destruct (nth_error (mb_body blk) i) as [ins|] eqn:K; [|apply nth_error_None in K; lia].
      apply (la_pass f y b blk i ins B K); [|exact H]. apply (Hn i ins); [lia|exact K].
  Qed.

  Definition nodef (y : vreg) (z : bid) : Prop :=
    ~ PositiveSet.In y (phidefs f z) /\
    forall blk k ins, block_of f z = Some blk -> nth_error (mb_body blk) k = Some ins -> ~ In y (instr_defs ins).

  Lemma path_live y x l z : cfg_path f x l z -> (forall w, In w l -> nodef y w) ->
    live_at f y z 0 -> live_at f y x 0.
  Proof.
    induction 1 as [|x x' z l [blk [B Hs]] P IH]; intros Hn H; [auto|].
    assert (H' : live_at f y x (List.length (mb_body blk))).
    { apply (la_succ f y x blk x' B Hs).
      - apply (Hn x'). right. eapply path_head; eauto.
      - apply IH; auto. intros w Hw; apply Hn; right; auto. }
    apply (back_in_block y x blk 0 B) with (i := List.length (mb_body blk)); [|lia|exact H'].
    intros k ins _ K. apply (proj2 (Hn x (or_introl eq_refl)) blk k ins B K).
  Qed.

  Lemma nodef_of_site y s z : site_of f y = Some s -> (s = DParam \/ sblock s <> z) -> nodef y z.
  Proof.
    intros Hs Hz. split.
    - intros H. apply phidefs_site in H. rewrite Hs in H. injection H as ->. simpl in Hz. destruct Hz; congruence.
    - intros blk k ins B K Hi. rewrite (site_instr f ND _ _ _ _ _ B K Hi) in Hs. injection Hs as <-.
      simpl in Hz. destruct Hz; congruence.
  Qed.

  Lemma sbefore_dom sy sx : sbefore sy sx \/ (sy = sx /\ spos sx = 0) -> sy <> DParam ->
    sblock sy <> sblock sx -> dom_path f (sblock sy) (sblock sx).
  Proof.
    intros [H|[-> _]] H1 H2; [|congruence].
    destruct sy as [|a|a k], sx as [|c|c j]; simpl in *; tauto.
  Qed.

  (** Lemma 12: a vreg live at a point dominated by a later definition is live right after it. *)
  Lemma live_at_def x y sy sx b i : site_of f x = Some sx ->
    live_at f y b i -> def_dom f sx b i -> site_of f y = Some sy ->
    sbefore sy sx \/ (sy = sx /\ spos sx = 0) -> live_at f y (sblock sx) (spos sx).
  Proof.
    intros Hsx Hl Hd Hsy Hord. destruct (def_dom_block _ _ _ Hd) as [Hdom Hpos].
    destruct (live_at_block f _ _ _ Hl) as [blk B].
    assert (Hr : reachable f b) by (eapply reach_block; eauto).
    (* no definition of [y] at or after the point of [sx] in its block *)
    assert (Hafter : forall bblk k ins, block_of f (sblock sx) = Some bblk -> spos sx <= k ->
              nth_error (mb_body bblk) k = Some ins -> ~ In y (instr_defs ins)).
    { intros bblk k ins BB Hk K Hi. rewrite (site_instr f ND _ _ _ _ _ BB K Hi) in Hsy. injection Hsy as <-.
      destruct sx as [|c|c j]; simpl in *; destruct Hord as [H|[H _]]; try discriminate; try tauto; try (destruct H; congruence); try (destruct H as [[_ ?]|[? _]]; [lia|congruence]); try (injection H as ->; lia); lia. }
    destruct (Pos.eq_dec (sblock sx) b) as [Eb|Nb].
    - rewrite Eb in *. apply (back_in_block y b blk (spos sx) B) with (i := i); [intros k ins Hk K; eapply Hafter; eauto|apply Hpos; reflexivity|exact Hl].
    - set (bw := sblock sx) in *. destruct Hr as [P HP].
      pose proof (Hdom _ HP) as Hbw. apply split_last in Hbw as (P1 & P2 & -> & Hn2).
      pose proof (proj2 (path_split f _ _ _ _ _ HP)) as HS.
      inversion HS as [|? y1 ? ? E P' Heq]; subst; [congruence|].
      assert (Hnd : forall w, In w P2 -> nodef y w).
      { intros w Hw. apply (nodef_of_site _ sy); auto.
        destruct sy as [|bu|bu k]; [auto|right..]; simpl; intros <-.
        all: destruct (Pos.eq_dec bu bw) as [->|Hne]; [contradiction|].
        all: assert (Hbu : dom_path f bu bw) by
               (refine (sbefore_dom _ sx Hord _ _); [discriminate|exact Hne]).
        all: apply in_split in Hw as (P3 & P4 & ->).
        all: assert (Hru : reachable f bu)
             by (apply (reach_prefix f (P1 ++ bw :: P3) bu P4 b); rewrite <- app_assoc; exact HP).
        all: destruct (path_avoid f _ _ Hbu Hne Hru) as (Q & PQ & HQ).
        all: apply (path_split f) in P' as [_ P4P].
        all: pose proof (Hdom _ (path_app f _ _ _ _ _ PQ P4P)) as Hin.
        all: apply in_app_or in Hin as [Hin|Hin]; [contradiction|apply Hn2, in_or_app; simpl; auto]. }
      destruct E as [bblk [BB Hs]].
      assert (Hy1 : live_at f y y1 0).
      { apply (path_live y y1 P2 b P' Hnd). apply (back_in_block y b blk 0 B) with (i := i); [|lia|exact Hl].
        intros k ins _ K. apply (proj2 (Hnd b (path_tail f _ _ _ P')) blk k ins B K). }
      assert (Hend : live_at f y bw (List.length (mb_body bblk))).
      { apply (la_succ f y bw bblk y1 BB Hs); [apply (Hnd y1); eapply path_head; eauto|exact Hy1]. }
      apply (back_in_block y bw bblk (spos sx) BB) with (i := List.length (mb_body bblk));
        [intros k ins Hk K; eapply Hafter; eauto| |exact Hend].
      destruct sx as [|c|c j]; simpl; try lia.
      destruct (site_instr_lt f ND _ _ _ Hsx) as (blk' & B' & Hlt).
      assert (BB' : block_of f c = Some bblk) by exact BB. rewrite BB' in B'. injection B' as <-. lia.
  Qed.
End LiveDom.

Lemma NoDup_block_ids {opc R} (f : mfun opc R) : NoDup (block_ids f).
Proof.
  unfold block_ids. pose proof (PositiveMap.elements_3w (mf_blocks f)) as ND.
  induction ND as [|[k blk] l Hk ND IH]; simpl; constructor; [|auto].
  intros Hin. apply in_map_iff in Hin as ([k' blk'] & Heq & Hin). simpl in Heq.
  apply Hk. apply InA_alt. exists (k', blk'). split; [exact (eq_sym Heq)|auto].
Qed.

Lemma flat_map_map' {A B C} (g : B -> list C) (h : A -> B) l : flat_map g (map h l) = flat_map (fun x => g (h x)) l.
Proof. induction l; simpl; f_equal; auto. Qed.

Lemma In_firstn_S {A} (l : list A) k x : nth_error l k = Some x -> In x (firstn (S k) l).
Proof.
  revert k; induction l as [|y l IH]; intros [|k] H; simpl in *; try discriminate.
  - injection H as ->; auto.
  - right. apply IH; auto.
Qed.

Lemma In_firstn_nth {A} (l : list A) n x : In x (firstn n l) -> exists k, k < n /\ nth_error l k = Some x.
Proof.
  revert n; induction l as [|y l IH]; intros [|n] H; simpl in *; try contradiction.
  destruct H as [<-|H]; [exists 0; split; [lia|auto]|].
  destruct (IH _ H) as (k & Hk & K). exists (S k). split; [lia|auto].
Qed.

Lemma live_afters_len {op : Type} L b (blk : mblock op vreg) :
  List.length (live_afters L b blk) = List.length (mb_body blk).
Proof.
  unfold live_afters. generalize (PositiveSet.union (sget (l_out L) b) (set_of (term_uses (mb_term blk)))).
  intros X. induction (mb_body blk) as [|i l IH]; [reflexivity|]. simpl.
  destruct (fold_right _ ([], X) l) as [acc live] eqn:E. simpl in *. lia.
Qed.

Section Main.
  Context (T : TargetData) (f : mfun (opc T) vreg) (W : wf_mssa_props f).
  Context (L : live_info) (D : domset) (HL : liveness f = OK L) (HD : dominators f = OK D).
  Let ND := ssa_unique f W.
  Abbreviation coloring := (PositiveMap.tree (preg T)).

  Definition avoid_of (s : defsite) : vset :=
    match s with
    | DParam => pin T f L
    | DPhi b => bentry T f L b
    | DInstr b j => live_after L f b j
    end.

  Lemma bev_inv b v A : In (v, A) (bev T f L b) ->
    exists s, site_of f v = Some s /\ s <> DParam /\ sblock f s = b /\ A = avoid_of s.
  Proof.
    unfold bev. destruct (block_of f b) as [blk|] eqn:B; [|intros []].
    intros H. apply in_app_or in H as [H|H].
    - apply in_map_iff in H as ([d args] & [= <- <-] & H). exists (DPhi b).
      split; [|repeat split; discriminate]. eapply site_phi; eauto. apply in_map_iff. exists (d, args); auto.
    - unfold insev in H. apply in_flat_map in H as ([ins live] & Hp & H). apply in_map_iff in H as (d & [= <- <-] & Hd).
      apply In_nth_error in Hp as [k K]. apply nth_error_combine in K as [K1 K2].
      exists (DInstr b k). split; [eapply site_instr; eauto|]. split; [discriminate|]. split; [auto|].
      simpl. unfold live_after. rewrite B. symmetry. now apply nth_error_nth.
  Qed.

  Lemma in_dom_order b blk : block_of f b = Some blk -> In b (dom_order T f D).
  Proof. intros B. apply (Permutation_in _ (Permutation_sym (dom_order_perm T f D))). apply block_ids_spec. eauto. Qed.

  Lemma bev_of_site x s : site_of f x = Some s -> s <> DParam -> In (x, avoid_of s) (bev T f L (sblock f s)).
  Proof.
    intros Hs Hn. apply (site_inv f ND) in Hs. unfold bev.
    destruct s as [|b|b k]; [congruence| |]; simpl in *.
    - destruct Hs as (blk & B & H). rewrite B. apply in_or_app. left.
      apply in_map_iff in H as (p & <- & H). apply in_map_iff. exists p. auto.
    - destruct Hs as (blk & ins & B & K & H). rewrite B. apply in_or_app. right.
      unfold insev. apply in_flat_map. exists (ins, live_after L f b k). split.
      + apply nth_error_In with k. apply combine_nth_error; auto. unfold live_after. rewrite B.
        apply nth_error_nth'. rewrite live_afters_len. apply nth_error_Some. congruence.
      + apply in_map_iff. eauto.
  Qed.

  Lemma ev_inv v A : In (v, A) (events T f L D) -> exists s, site_of f v = Some s /\ A = avoid_of s.
  Proof.
    unfold events. intros H. apply in_app_or in H as [H|H].
    - apply in_map_iff in H as (p & [= <- <-] & H). exists DParam. split; [now apply site_param|auto].
    - apply in_flat_map in H as (b & _ & H). apply bev_inv in H as (s & ? & _ & _ & ?). eauto.
  Qed.

  Lemma ev_of_site x s : site_of f x = Some s -> In (x, avoid_of s) (events T f L D).
  Proof.
    intros Hs. unfold events. apply in_or_app. destruct s as [|b|b k].
    - left. apply in_map_iff. exists x. split; [auto|]. exact (site_inv f ND _ _ Hs).
    - right. apply in_flat_map. exists b. split; [|now apply (bev_of_site _ _ Hs)].
      destruct (site_inv f ND _ _ Hs) as (blk & B & _). eapply in_dom_order; eauto.
    - right. apply in_flat_map. exists b. split; [|now apply (bev_of_site _ _ Hs)].
      destruct (site_inv f ND _ _ Hs) as (blk & ins & B & _). eapply in_dom_order; eauto.
  Qed.

  Definition bfst (b : bid) : list vreg :=
    match block_of f b with
    | Some blk => map fst (mb_phis blk) ++ flat_map instr_defs (mb_body blk)
    | None => []
    end.

  Lemma events_nodup : NoDup (map fst (events T f L D)).
  Proof.
    apply (Permutation_NoDup (l := map fst (def_sites f))); [|exact ND].
    unfold events, def_sites. rewrite !List.map_app, !List.map_map, !map_fst_flat_map. simpl.
    rewrite List.map_id. apply Permutation_app_head.
    transitivity (flat_map bfst (dom_order T f D)).
    - assert (H : forall l, incl l (PositiveMap.elements (mf_blocks f)) ->
        flat_map (fun x => map fst (let '(b, blk) := x in
                    map (fun '(d, _) => (d, DPhi b)) (mb_phis blk) ++
                    flat_map (fun '(i, ins) => map (fun d => (d, DInstr b i)) (instr_defs ins))
                      (combine (seq 0 (List.length (mb_body blk))) (mb_body blk)))) l =
        flat_map bfst (map fst l)).
      { induction l as [|[b blk] l IH]; intros Hi; [reflexivity|]. simpl. rewrite IH by (intros z Hz; apply Hi; right; auto).
        f_equal. unfold bfst, block_of. rewrite (PositiveMap.elements_complete _ _ _ (Hi _ (or_introl eq_refl))).
        rewrite List.map_app, List.map_map, map_fst_flat_map. f_equal.
        - apply map_ext. intros [? ?]; reflexivity.
        - replace (flat_map instr_defs (mb_body blk)) with
            (flat_map instr_defs (map snd (combine (seq 0 (List.length (mb_body blk))) (mb_body blk))))
            by (rewrite map_snd_combine; [auto|apply length_seq]).
          rewrite flat_map_map'. apply flat_map_ext. intros [i ins]. simpl. rewrite List.map_map. apply List.map_id. }
      rewrite H by (intros z; auto). apply Permutation_flat_map. apply Permutation_sym, dom_order_perm.
    - apply Permutation_refl' . apply flat_map_ext. intros b. unfold bev, bfst.
      destruct (block_of f b) as [blk|]; [|reflexivity]. rewrite List.map_app, List.map_map. simpl. f_equal.
      unfold insev. rewrite map_fst_flat_map.
      replace (flat_map instr_defs (mb_body blk)) with
        (flat_map instr_defs (map fst (combine (mb_body blk) (live_afters L b blk))))
        by (rewrite map_fst_combine; [auto|symmetry; apply live_afters_len]).
      rewrite flat_map_map'. apply flat_map_ext. intros [i live]. simpl. rewrite List.map_map. symmetry. apply List.map_id.
  Qed.
End Main.

Lemma check_mssa_dom {opc} (f : mfun opc vreg) : check_mssa f = OK tt -> exists D, dominators f = OK D.
Proof.
  destruct (dominators f) as [m|D] eqn:E; [|eauto]. unfold check_mssa. rewrite E. cbv zeta.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; simpl; discriminate.
Qed.

Lemma NoDup_map_inj {A B} (h : A -> B) l : NoDup l -> (forall a b, In a l -> In b l -> h a = h b -> a = b) ->
  NoDup (map h l).
Proof.
  induction 1 as [|x l Hx ND IH]; intros Hi; simpl; constructor.
  - intros Hm. apply in_map_iff in Hm as (y & E & Hy). apply Hx. replace x with y by (apply Hi; [right; auto|left; auto|auto]). auto.
  - apply IH. intros; apply Hi; auto; right; auto.
Qed.

Lemma elements_NoDup (s : PositiveSet.t) : NoDup (PositiveSet.elements s).
Proof.
  pose proof (PositiveSet.elements_spec2w s) as H. induction H; constructor; auto.
  intros Hi. apply H. apply InA_alt. eauto.
Qed.

Lemma elements_In (s : PositiveSet.t) x : In x (PositiveSet.elements s) <-> PositiveSet.In x s.
Proof.
  rewrite <- PositiveSet.elements_spec1, InA_alt. split; [intros H; exists x; auto|]. intros (y & -> & H); auto.
Qed.

Lemma fold_ge {X} (F : nat -> X -> nat) l m : (forall m x, m <= F m x) -> m <= fold_left F l m.
Proof. intros H. revert m; induction l; intros m; simpl; [lia|]. etransitivity; [apply H|apply IHl]. Qed.

Lemma fold_ge_elt {X} (F : nat -> X -> nat) l m x v : (forall m x, m <= F m x) -> In x l ->
  (forall m, v <= F m x) -> v <= fold_left F l m.
Proof.
  intros H Hx Hv. apply in_split in Hx as (l1 & l2 & ->). rewrite fold_left_app. simpl.
  etransitivity; [apply Hv|apply fold_ge, H].
Qed.

Lemma fold_le {X} (F : nat -> X -> nat) l m N : (forall m x, In x l -> m <= N -> F m x <= N) -> m <= N ->
  fold_left F l m <= N.
Proof. revert m; induction l; intros m H Hm; simpl; [auto|]. apply IHl; [intros; apply H; auto; right; auto|]. apply H; auto. left; auto. Qed.

Section Main2.
  Context (T : TargetData) (f : mfun (opc T) vreg) (W : wf_mssa_props f).
  Context (L : live_info) (D : domset) (HL : liveness f = OK L) (HD : dominators f = OK D).
  Let ND := ssa_unique f W.
  Abbreviation coloring := (PositiveMap.tree (preg T)).

  Lemma lin_iff b v : PositiveSet.In v (sget (l_in L) b) <-> live_at f v b 0.
  Proof. exact (proj1 (proj2 (liveness_exact f L HL)) b v). Qed.

  Lemma lin_entry_params y : PositiveSet.In y (sget (l_in L) (mf_entry f)) -> In y (mf_params f).
  Proof.
    intros H. apply lin_iff, (live_dom f W) in H as (s & Hs & Hd).
    destruct s as [|a|a k]; simpl in Hd.
    - exact (site_inv f ND _ _ Hs).
    - apply dom_path_entry in Hd as ->. apply (site_inv f ND) in Hs as (blk & B & Hy).
      rewrite (ssa_entry_nophi f W blk B) in Hy. destruct Hy.
    - destruct Hd as [[_ Hk]|[Hne Hd]]; [lia|]. apply dom_path_entry in Hd. congruence.
  Qed.

  Lemma avoid_before x y sx : x <> y -> site_of f x = Some sx -> PositiveSet.In y (avoid_of T f L sx) ->
    exists sy, site_of f y = Some sy /\ (sbefore f sy sx \/ (sy = sx /\ spos sx = 0)).
  Proof.
    intros Hne Hsx Hy. destruct sx as [|b|b j]; simpl in Hy.
    - exists DParam. split; [|right; auto]. apply site_param; auto.
      apply PositiveSet.union_spec in Hy as [Hy|Hy]; [now apply set_of_In|now apply lin_entry_params].
    - apply PositiveSet.union_spec in Hy as [Hy|Hy]; [|exists (DPhi b); split; [now apply phidefs_site|right; auto]].
      apply lin_iff, (live_dom f W) in Hy as (sy & Hsy & Hd). exists sy. split; [auto|].
      destruct sy as [|a|a k]; simpl in *; auto.
      + destruct (Pos.eq_dec a b) as [->|]; auto.
      + destruct Hd as [[_ ?]|[? ?]]; [lia|auto].
    - destruct (site_instr_lt f ND _ _ _ Hsx) as (blk & B & Hlt).
      apply (live_after_exact f L HL b blk j y B Hlt), (live_dom f W) in Hy as (sy & Hsy & Hd).
      exists sy. split; [auto|]. left. destruct sy as [|a|a k]; simpl in *; auto.
      + destruct Hd as [[-> Hk]|[? ?]]; [|auto]. left. split; [auto|].
        destruct (Nat.eq_dec k j) as [->|]; [|lia]. exfalso. apply Hne. eapply site_instr_eq; eauto.
  Qed.

  Lemma gsplit l1 a l2 B1 B2 u w sw : dom_order T f D = l1 ++ a :: l2 -> bev T f L a = B1 ++ B2 ->
    In u (map fst B1) -> ~ In w (map fst B1) -> site_of f w = Some sw -> sw <> DParam -> ~ In (sblock f sw) l1 ->
    exists P Q, events T f L D = P ++ Q /\ In u (map fst P) /\ ~ In w (map fst P).
  Proof.
    intros Ho Hb Hu Hw Hsw Hnp Hl1.
    exists (map (fun v => (v, pin T f L)) (mf_params f) ++ flat_map (bev T f L) l1 ++ B1),
      (B2 ++ flat_map (bev T f L) l2). split; [|split].
    - unfold events. rewrite Ho, flat_map_app. simpl. rewrite Hb. rewrite <- !app_assoc. reflexivity.
    - rewrite !List.map_app. apply in_or_app. right. apply in_or_app. auto.
    - rewrite !List.map_app. intros H. apply in_app_or in H as [H|H].
      + rewrite List.map_map in H. simpl in H. rewrite List.map_id in H. apply (site_param f ND) in H. congruence.
      + apply in_app_or in H as [H|H]; [|contradiction].
        rewrite map_fst_flat_map in H. apply in_flat_map in H as (c & Hc & H).
        apply in_map_iff in H as ([w' A] & Ew & H). simpl in Ew. subst w'. apply bev_inv in H as (s & Hs & _ & <- & _); auto.
        rewrite Hs in Hsw. injection Hsw as ->. contradiction.
  Qed.

  Lemma order_split u w su sw : site_of f u = Some su -> site_of f w = Some sw -> sbefore f su sw ->
    exists P Q, events T f L D = P ++ Q /\ In u (map fst P) /\ ~ In w (map fst P).
  Proof.
    intros Hsu Hsw Hb.
    assert (Hnp : sw <> DParam) by (intros ->; destruct su; simpl in Hb; tauto).
    assert (Hblk : forall x s, site_of f x = Some s -> s <> DParam -> exists blk, block_of f (sblock f s) = Some blk).
    { intros x s Hs Hn. apply (site_inv f ND) in Hs. destruct s as [|b|b k]; [congruence| |]; simpl in *;
        [destruct Hs as (blk & B & _)|destruct Hs as (blk & ins & B & _)]; eauto. }
    destruct (Hblk _ _ Hsw Hnp) as [bwk BW].
    destruct su as [|a|a k] eqn:Esu.
    - exists (map (fun v => (v, pin T f L)) (mf_params f)), (flat_map (bev T f L) (dom_order T f D)).
      split; [reflexivity|]. rewrite List.map_map. simpl. rewrite List.map_id. split; [exact (site_inv f ND _ _ Hsu)|].
      intros H. apply (site_param f ND) in H. congruence.
    - rewrite <- Esu in *. assert (Hnu : su <> DParam) by (subst; discriminate).
      destruct (Hblk _ _ Hsu Hnu) as [bu BU].
      destruct (Pos.eq_dec (sblock f su) (sblock f sw)) as [Eq|Ne].
      + (* same block: phi before instruction *)
        subst su. destruct sw as [|c|c j]; [congruence| |]; simpl in Eq, Hb; subst c; [tauto|].
        destruct (in_split _ _ (in_dom_order T f D _ _ BU)) as (l1 & l2 & Ho).
        pose proof (NoDup_block_ids f) as NB. apply (Permutation_NoDup (Permutation_sym (dom_order_perm T f D))) in NB.
        rewrite Ho in NB. apply NoDup_remove_2 in NB.
        eapply (gsplit l1 a l2 (map (fun p => (fst p, bentry T f L a)) (mb_phis bu)) (insev T L a bu)); eauto.
        * unfold bev. simpl in BU. rewrite BU. reflexivity.
        * rewrite List.map_map. simpl. destruct (site_inv f ND _ _ Hsu) as (blk & B & H). simpl in BU.
          rewrite B in BU. injection BU as <-. exact H.
        * rewrite List.map_map. simpl. intros H. apply (site_phi f ND a bu) in H; [congruence|exact BU].
        * intros H. apply NB, in_or_app. auto.
      + destruct (Hblk _ _ Hsw Hnp) as [bw' BW'].
        assert (Hdom : dom_path f (sblock f su) (sblock f sw)) by (apply sbefore_dom; auto).
        assert (Hc : PositiveSet.cardinal (dget D (sblock f su)) < PositiveSet.cardinal (dget D (sblock f sw))).
        { apply (dom_card f D); [exact (ssa_reach f W)|exact HD|apply block_ids_spec; eauto
            |apply block_ids_spec; eauto|eapply reach_block; eauto|exact Ne|exact Hdom]. }
        destruct (sorted_before _ _ _ _ (dom_order_sorted T f D) (in_dom_order T f D _ _ BU) (in_dom_order T f D _ _ BW') Hc)
          as (l1 & l2 & Ho & H2 & H1).
        apply (gsplit l1 _ l2 (bev T f L (sblock f su)) [] u w sw Ho (eq_sym (app_nil_r _))); auto.
        * apply in_map_iff. exists (u, avoid_of T f L su). split; [auto|]. apply bev_of_site; auto.
        * intros H. apply in_map_iff in H as ([w' A] & Ew & H). simpl in Ew. subst w'. apply bev_inv in H as (s & Hs & _ & Eb & _); auto.
          rewrite Hs in Hsw. injection Hsw as ->. congruence.
    - rewrite <- Esu in *. assert (Hnu : su <> DParam) by (subst; discriminate).
      destruct (Hblk _ _ Hsu Hnu) as [bu BU].
      destruct (Pos.eq_dec (sblock f su) (sblock f sw)) as [Eq|Ne].
      + subst su. destruct sw as [|c|c j]; [congruence| |]; simpl in Eq, Hb; subst c; [tauto|].
        destruct Hb as [[_ Hkj]|[]]; [|congruence].
        destruct (in_split _ _ (in_dom_order T f D _ _ BU)) as (l1 & l2 & Ho).
        pose proof (NoDup_block_ids f) as NB. apply (Permutation_NoDup (Permutation_sym (dom_order_perm T f D))) in NB.
        rewrite Ho in NB. apply NoDup_remove_2 in NB.
        set (g := fun p : minstr (opc T) vreg * vset => map (fun v => (v, snd p)) (instr_defs (fst p))).
        set (cb := combine (mb_body bu) (live_afters L a bu)).
        destruct (site_inv f ND _ _ Hsu) as (blk & ins & B & K & Hu). simpl in BU. rewrite B in BU. injection BU as <-.
        eapply (gsplit l1 a l2 (map (fun p => (fst p, bentry T f L a)) (mb_phis blk) ++ flat_map g (firstn (S k) cb))
                 (flat_map g (skipn (S k) cb))); eauto.
        * unfold bev. rewrite B, <- app_assoc, <- flat_map_app, firstn_skipn. reflexivity.
        * rewrite List.map_app. apply in_or_app. right. rewrite map_fst_flat_map. apply in_flat_map.
          exists (ins, live_after L f a k). split.
          -- apply In_firstn_S. apply combine_nth_error; auto. unfold live_after. rewrite B.
             apply nth_error_nth'. rewrite live_afters_len. apply nth_error_Some. congruence.
          -- unfold g. simpl. rewrite List.map_map. simpl. rewrite List.map_id. auto.
        * rewrite List.map_app. intros H. apply in_app_or in H as [H|H].
          -- rewrite List.map_map in H. simpl in H. apply (site_phi f ND a blk) in H; [congruence|exact B].
          -- rewrite map_fst_flat_map in H. apply in_flat_map in H as ([ins' live] & Hp & H).
             unfold g in H. simpl in H. rewrite List.map_map, List.map_id in H.
             apply In_firstn_nth in Hp as (k' & Hk' & K'). apply nth_error_combine in K' as [K' _].
             rewrite (site_instr f ND a blk k' ins' w B K' H) in Hsw. injection Hsw as ->. lia.
        * intros H. apply NB, in_or_app. auto.
      + destruct (Hblk _ _ Hsw Hnp) as [bw' BW'].
        assert (Hdom : dom_path f (sblock f su) (sblock f sw)) by (apply sbefore_dom; auto).
        assert (Hc : PositiveSet.cardinal (dget D (sblock f su)) < PositiveSet.cardinal (dget D (sblock f sw))).
        { apply (dom_card f D); [exact (ssa_reach f W)|exact HD|apply block_ids_spec; eauto
            |apply block_ids_spec; eauto|eapply reach_block; eauto|exact Ne|exact Hdom]. }
        destruct (sorted_before _ _ _ _ (dom_order_sorted T f D) (in_dom_order T f D _ _ BU) (in_dom_order T f D _ _ BW') Hc)
          as (l1 & l2 & Ho & H2 & H1).
        apply (gsplit l1 _ l2 (bev T f L (sblock f su)) [] u w sw Ho (eq_sym (app_nil_r _))); auto.
        * apply in_map_iff. exists (u, avoid_of T f L su). split; [auto|]. apply bev_of_site; auto.
        * intros H. apply in_map_iff in H as ([w' A] & Ew & H). simpl in Ew. subst w'. apply bev_inv in H as (s & Hs & _ & Eb & _); auto.
          rewrite Hs in Hsw. injection Hsw as ->. congruence.
  Qed.
End Main2.

Section Main3.
  Context (T : TargetData) (f : mfun (opc T) vreg) (W : wf_mssa_props f).
  Context (L : live_info) (HL : liveness f = OK L).
  Let ND := ssa_unique f W.

  Lemma live_pt_avoid x y sx : site_of f x = Some sx -> live_at f y (sblock f sx) (spos sx) ->
    PositiveSet.In y (avoid_of T f L sx).
  Proof.
    intros Hsx H. destruct sx as [|b|b j]; simpl in *.
    - apply PositiveSet.union_spec. right. now apply (lin_iff T f L HL).
    - apply PositiveSet.union_spec. left. now apply (lin_iff T f L HL).
    - destruct (site_instr_lt f ND _ _ _ Hsx) as (blk & B & Hlt). now apply (live_after_exact f L HL b blk j y B Hlt).
  Qed.

  Lemma self_avoid x sx : site_of f x = Some sx -> spos sx = 0 -> PositiveSet.In x (avoid_of T f L sx).
  Proof.
    intros Hsx Hp. destruct sx as [|b|b j]; simpl in *; [|apply PositiveSet.union_spec; right; exact (site_phidefs f W b x Hsx)|discriminate].
    apply PositiveSet.union_spec. left. apply set_of_In. exact (site_inv f ND _ _ Hsx).
  Qed.

  (** Two vregs live at a common point: one is in the avoid set of the other's definition. *)
  Lemma interfere u w b i : u <> w -> live_at f u b i -> live_at f w b i ->
    (exists sw, site_of f w = Some sw /\ PositiveSet.In u (avoid_of T f L sw)) \/
    (exists su, site_of f u = Some su /\ PositiveSet.In w (avoid_of T f L su)).
  Proof.
    intros Hne Hu Hw. destruct (live_dom f W _ _ _ Hu) as (su & Hsu & Du), (live_dom f W _ _ _ Hw) as (sw & Hsw & Dw).
    destruct (live_at_block f _ _ _ Hu) as [blk B]. pose proof (reach_block f W _ _ B) as Hr.
    destruct (site_chain f su sw b i Hr Du Dw) as [H|[H|<-]].
    - left. exists sw. split; [auto|]. apply (live_pt_avoid w); auto. eapply live_at_def; eauto.
    - right. exists su. split; [auto|]. apply (live_pt_avoid u); auto. eapply live_at_def; eauto.
    - left. exists su. split; [auto|]. destruct su as [|a|a k].
      + now apply self_avoid.
      + now apply self_avoid.
      + exfalso. apply Hne. eapply site_instr_eq; eauto.
  Qed.

  Lemma defined_site v : defined T f v -> exists s, site_of f v = Some s.
  Proof.
    intros [H|[(b & i & blk & ins & B & K & H)|(b & H)]].
    - exists DParam. now apply site_param.
    - exists (DInstr b i). eapply site_instr; eauto.
    - exists (DPhi b). now apply phidefs_site.
  Qed.

  Lemma site_defined v s : site_of f v = Some s -> defined T f v.
  Proof.
    intros Hs. pose proof (site_inv f ND _ _ Hs) as H. destruct s as [|b|b k]; simpl in H.
    - left; auto.
    - right; right. exists b. now apply site_phidefs.
    - right; left. destruct H as (blk & ins & B & K & H). exists b, k, blk, ins. auto.
  Qed.

  Section Run.
    Context (D : domset) (HD : dominators f = OK D) (σ : PositiveMap.tree (preg T))
            (Hrun : runev T (events T f L D) (PositiveMap.empty _) = OK σ).
    Definition col (v : vreg) : preg T := match PositiveMap.find v σ with Some r => r | None => zero T end.

    Lemma col_sep x y sx : x <> y -> site_of f x = Some sx -> PositiveSet.In y (avoid_of T f L sx) -> col x <> col y.
    Proof.
      intros Hne Hsx Hy. destruct (avoid_before T f W L HL x y sx Hne Hsx Hy) as (sy & Hsy & Hord).
      assert (Hfind : PositiveMap.find x σ <> PositiveMap.find y σ).
      { pose proof (events_nodup T f W L D) as NDe. destruct Hord as [Hb|[-> Hp]].
        - destruct (order_split T f W L D HD y x sy sx Hsy Hsx Hb) as (P & Q & E & HyP & HxP).
          pose proof (ev_of_site T f W L D x sx Hsx) as Hx. rewrite E in Hx, Hrun, NDe.
          apply in_app_or in Hx as [Hx|Hx]; [exfalso; apply HxP, in_map_iff; eexists; split; [|exact Hx]; reflexivity|].
          eapply runev_sep; eauto.
        - eapply runev_sep2; eauto using ev_of_site, self_avoid. }
      assert (Hin : forall v s, site_of f v = Some s -> exists r, PositiveMap.find v σ = Some r).
      { intros v s Hs. destruct (runev_assigned T _ _ _ Hrun v) as (r & Hr & _); [|eauto].
        apply in_map_iff. eexists; split; [|exact (ev_of_site T f W L D v s Hs)]. reflexivity. }
      destruct (Hin _ _ Hsx) as [rx Fx], (Hin _ _ Hsy) as [ry Fy]. unfold col. rewrite Fx, Fy in *. congruence.
    Qed.

    Lemma col_valid : valid_coloring T f col.
    Proof.
      exists L. split; [auto|]. split; [|split; [|split]].
      - intros v Hv. destruct (defined_site v Hv) as [s Hs].
        destruct (runev_assigned T _ _ _ Hrun v) as (r & Hr & Hreg).
        + apply in_map_iff. eexists; split; [|exact (ev_of_site T f W L D v s Hs)]. reflexivity.
        + unfold col. rewrite Hr. auto.
      - intros b i v u (blk & ins & B & K & Hv) Hu Hne. apply not_eq_sym.
        apply (col_sep v u (DInstr b i)); auto. eapply site_instr; eauto.
      - intros b u w Hu Hw E. destruct (Pos.eq_dec u w) as [|Hne]; [auto|exfalso].
        apply PositiveSet.union_spec in Hu as [Hu|Hu], Hw as [Hw|Hw].
        + apply (lin_iff T f L HL) in Hu, Hw. destruct (interfere u w b 0 Hne Hu Hw) as [(sw & Hs & H)|(su & Hs & H)].
          * apply (col_sep w u sw); auto.
          * apply (col_sep u w su); auto.
        + apply (col_sep w u (DPhi b)); auto. now apply phidefs_site. apply PositiveSet.union_spec; left; auto.
        + apply (col_sep u w (DPhi b)); auto. now apply phidefs_site. apply PositiveSet.union_spec; left; auto.
        + apply (col_sep u w (DPhi b)); auto. now apply phidefs_site. apply PositiveSet.union_spec; right; auto.
      - intros u w Hu Hw E. destruct (Pos.eq_dec u w) as [|Hne]; [auto|exfalso].
        apply (col_sep u w DParam); auto.
        apply site_param; auto. apply PositiveSet.union_spec in Hu as [Hu|Hu]; [now apply set_of_In|exact (lin_entry_params T f W L HL u Hu)].
    Qed.
  End Run.
End Main3.

(** ** Register pressure. *)
Section Pressure.
  Context {op : Type} (f : mfun op vreg) (L : live_info).

  Lemma mp_ge :
    PositiveSet.cardinal (PositiveSet.union (set_of (mf_params f)) (sget (l_in L) (mf_entry f))) <= maxpressure f L /\
    forall b blk, block_of f b = Some blk ->
      PositiveSet.cardinal (PositiveSet.union (sget (l_in L) b) (phidefs f b)) <= maxpressure f L /\
      forall k ins, nth_error (mb_body blk) k = Some ins ->
        PositiveSet.cardinal (PositiveSet.union (live_after L f b k) (set_of (instr_defs ins))) <= maxpressure f L.
  Proof.
    unfold maxpressure. split; [apply Nat.le_max_r|]. intros b blk B.
    assert (Hel : In (b, blk) (PositiveMap.elements (mf_blocks f))) by now apply PositiveMap.elements_correct.
    rewrite PositiveMap.fold_1.
    assert (Hstep : forall m (p : bid * mblock op vreg), m <=
      (fun a p => (fun b blk m =>
        fold_left (fun m '(i, live) => Nat.max m (PositiveSet.cardinal (PositiveSet.union live (set_of (instr_defs i)))))
          (combine (mb_body blk) (live_afters L b blk))
          (Nat.max m (PositiveSet.cardinal (PositiveSet.union (sget (l_in L) b) (phidefs f b))))) (fst p) (snd p) a) m p).
    { intros m [b' blk']. simpl. etransitivity; [|apply fold_ge]; [apply Nat.le_max_l|intros ? [? ?]; apply Nat.le_max_l]. }
    split.
    - etransitivity; [|apply Nat.le_max_l]. eapply fold_ge_elt; [exact Hstep|exact Hel|]. intros m. simpl.
      etransitivity; [|apply fold_ge]; [apply Nat.le_max_r|intros ? [? ?]; apply Nat.le_max_l].
    - intros k ins K. etransitivity; [|apply Nat.le_max_l]. eapply fold_ge_elt; [exact Hstep|exact Hel|]. intros m. simpl.
      assert (Hk : k < List.length (live_afters L b blk)) by (rewrite live_afters_len; apply nth_error_Some; congruence).
      eapply fold_ge_elt with (x := (ins, live_after L f b k)).
      + intros ? [? ?]; apply Nat.le_max_l.
      + apply nth_error_In with k. apply combine_nth_error; auto. unfold live_after. rewrite B. now apply nth_error_nth'.
      + intros m'. apply Nat.le_max_r.
  Qed.

  Lemma mp_le N :
    PositiveSet.cardinal (PositiveSet.union (set_of (mf_params f)) (sget (l_in L) (mf_entry f))) <= N ->
    (forall b blk, block_of f b = Some blk ->
      PositiveSet.cardinal (PositiveSet.union (sget (l_in L) b) (phidefs f b)) <= N /\
      forall k ins, nth_error (mb_body blk) k = Some ins ->
        PositiveSet.cardinal (PositiveSet.union (live_after L f b k) (set_of (instr_defs ins))) <= N) ->
    maxpressure f L <= N.
  Proof.
    intros Hp Hb. unfold maxpressure. apply Nat.max_lub; [|auto]. rewrite PositiveMap.fold_1.
    apply fold_le; [|lia]. intros m [b blk] Hel Hm. simpl.
    apply PositiveMap.elements_complete in Hel. destruct (Hb b blk Hel) as [H1 H2].
    apply fold_le; [|lia]. intros m' [ins live] Hil Hm'. apply Nat.max_lub; [auto|].
    apply In_nth_error in Hil as [k K]. apply nth_error_combine in K as [K1 K2].
    replace live with (live_after L f b k); [now apply H2|]. unfold live_after. change (block_of f b = Some blk) in Hel.
    rewrite Hel. now apply nth_error_nth.
  Qed.
End Pressure.

(** ** The three theorems. *)

Theorem hg_color_sound (T : TargetData) (f : mfun (opc T) vreg) s :
  wf_mssa T f -> hg_color T f = OK s -> valid_coloring T f s.
Proof.
  intros Hwf H. pose proof (check_mssa_sound f Hwf) as W.
  unfold hg_color in H. destruct (hg_color_map T f) as [|σ] eqn:E; [discriminate|]. injection H as <-.
  destruct (liveness f) as [|L] eqn:HL; [unfold hg_color_map in E; rewrite HL in E; discriminate|].
  destruct (dominators f) as [|D] eqn:HD; [unfold hg_color_map in E; rewrite HL, HD in E; discriminate|].
  rewrite (hg_color_map_ev T f L D HL HD) in E. exact (col_valid T f W L HL D HD σ E).
Qed.

Theorem hg_color_complete (T : TargetData) (f : mfun (opc T) vreg) L :
  wf_mssa T f -> liveness f = OK L -> NoDup (alloc_regs T) -> maxpressure f L <= List.length (alloc_regs T) ->
  exists s, hg_color T f = OK s.
Proof.
  intros Hwf HL NDr Hmp. pose proof (check_mssa_sound f Hwf) as W. destruct (check_mssa_dom f Hwf) as [D HD].
  pose proof (ssa_unique f W) as ND. destruct (mp_ge f L) as [Hpin Hblk].
  unfold hg_color. rewrite (hg_color_map_ev T f L D HL HD).
  destruct (runev_ok T (events T f L D) (PositiveMap.empty _) NDr) as [σ E]; [|rewrite E; simpl; eauto].
  intros v A Hev. apply (ev_inv T f W L D) in Hev as (s & Hs & ->).
  pose proof (site_inv f ND _ _ Hs) as Hsi. destruct s as [|b|b k]; simpl in *.
  - assert (Hv : PositiveSet.In v (pin T f L)) by (apply PositiveSet.union_spec; left; now apply set_of_In).
    pose proof (PSP.remove_cardinal_1 Hv). unfold pin in *. lia.
  - destruct Hsi as (blk & B & Hv). destruct (Hblk b blk B) as [H _].
    assert (Hv' : PositiveSet.In v (bentry T f L b)) by (apply PositiveSet.union_spec; right; now apply site_phidefs).
    pose proof (PSP.remove_cardinal_1 Hv'). unfold bentry in *. lia.
  - destruct Hsi as (blk & ins & B & K & Hv). destruct (Hblk b blk B) as [_ H]. specialize (H k ins K).
    assert (PositiveSet.cardinal (PositiveSet.remove v (live_after L f b k)) <
            PositiveSet.cardinal (PositiveSet.union (live_after L f b k) (set_of (instr_defs ins)))); [|lia].
    apply (PSP.subset_cardinal_lt (x := v)).
    + intros y Hy. apply PositiveSet.remove_spec in Hy as [Hy _]. apply PositiveSet.union_spec; auto.
    + apply PositiveSet.union_spec. right. now apply set_of_In.
    + intros Hy. apply PositiveSet.remove_spec in Hy as [_ Hy]. auto.
Qed.

Theorem hg_color_optimal (T : TargetData) (f : mfun (opc T) vreg) L s :
  wf_mssa T f -> liveness f = OK L -> valid_coloring T f s ->
  exists rs : list (preg T), NoDup rs /\ maxpressure f L <= List.length rs /\
    forall r, In r rs -> exists v, defined T f v /\ s v = r.
Proof.
  intros Hwf HL (L' & HL' & C1 & C2 & C3 & C4). rewrite HL in HL'. injection HL' as <-.
  pose proof (check_mssa_sound f Hwf) as W. destruct (check_mssa_dom f Hwf) as [D HD].
  pose proof (ssa_unique f W) as ND.
  set (V := map fst (events T f L D)). exists (nodup (preg_eq T) (map s V)).
  assert (HV : forall v, In v V -> exists sv, site_of f v = Some sv).
  { intros v Hv. apply in_map_iff in Hv as ([v' A] & Ev & Hv). simpl in Ev. subst v'.
    apply (ev_inv T f W L D) in Hv as (sv & ? & _). eauto. }
  split; [apply NoDup_nodup|]. split.
  - (* separation by a valid colouring *)
    assert (Vsep : forall x y sx, x <> y -> site_of f x = Some sx -> PositiveSet.In y (avoid_of T f L sx) -> s x <> s y).
    { intros x y sx Hne Hsx Hy E. destruct sx as [|b|b j]; simpl in Hy.
      - apply Hne, C4; auto. apply PositiveSet.union_spec. left. apply set_of_In. exact (site_inv f ND _ _ Hsx).
      - apply Hne, (C3 b); auto. apply PositiveSet.union_spec. right. now apply site_phidefs.
      - destruct (site_inv f ND _ _ Hsx) as (blk & ins & B & K & Hx). apply (C2 b j x y); auto.
        exists blk, ins. auto. }
    assert (Hfam : forall S, (forall y, PositiveSet.In y S -> exists sy, site_of f y = Some sy) -> inj_on T s S ->
              PositiveSet.cardinal S <= List.length (nodup (preg_eq T) (map s V))).
    { intros S Hs Hi. rewrite PositiveSet.cardinal_spec, <- (length_map s). apply NoDup_incl_length.
      - apply NoDup_map_inj; [apply elements_NoDup|]. intros a b Ha Hb. apply elements_In in Ha, Hb. apply Hi; auto.
      - intros r Hr. apply in_map_iff in Hr as (y & <- & Hy). apply nodup_In. apply in_map.
        apply elements_In, Hs in Hy as [sy Hsy]. apply in_map_iff. eexists; split; [|exact (ev_of_site T f W L D y sy Hsy)].
        reflexivity. }
    assert (Hlive : forall y b i, live_at f y b i -> exists sy, site_of f y = Some sy).
    { intros y b i H. destruct (live_dom f W _ _ _ H) as (sy & ? & _). eauto. }
    apply mp_le.
    + apply Hfam; [|exact C4]. intros y Hy. exists DParam. apply site_param; auto.
      apply PositiveSet.union_spec in Hy as [Hy|Hy]; [now apply set_of_In|now apply (lin_entry_params T f W L HL)].
    + intros b blk B. split.
      * apply Hfam; [|exact (C3 b)]. intros y Hy. apply PositiveSet.union_spec in Hy as [Hy|Hy].
        -- apply (lin_iff T f L HL) in Hy. eauto.
        -- exists (DPhi b). now apply phidefs_site.
      * intros k ins K. assert (Hk : k < List.length (mb_body blk)) by (apply nth_error_Some; congruence).
        apply Hfam.
        -- intros y Hy. apply PositiveSet.union_spec in Hy as [Hy|Hy].
           ++ apply (live_after_exact f L HL b blk k y B Hk) in Hy. eauto.
           ++ exists (DInstr b k). apply set_of_In in Hy. eapply site_instr; eauto.
        -- intros u w Hu Hw E. destruct (Pos.eq_dec u w) as [|Hne]; [auto|exfalso].
           assert (Hd : forall x, In x (instr_defs ins) -> defines T f b k x) by (intros x Hx; exists blk, ins; auto).
           apply PositiveSet.union_spec in Hu as [Hu|Hu], Hw as [Hw|Hw].
           ++ apply (live_after_exact f L HL b blk k _ B Hk) in Hu, Hw.
              destruct (interfere T f W L HL u w b (S k) Hne Hu Hw) as [(sw & Hs & H)|(su & Hs & H)].
              ** apply (Vsep w u sw); auto.
              ** apply (Vsep u w su); auto.
           ++ apply set_of_In in Hw. apply (C2 b k w u (Hd w Hw) Hu Hne). auto.
           ++ apply set_of_In in Hu. apply (C2 b k u w (Hd u Hu) Hw (not_eq_sym Hne)). auto.
           ++ apply set_of_In in Hu, Hw. apply Hne. eapply instr_defs_le1; eauto.
  - intros r Hr. apply nodup_In, in_map_iff in Hr as (v & <- & Hv). destruct (HV v Hv) as [sv Hsv].
    exists v. split; [eapply site_defined; eauto|auto].
Qed.

(** ** The instance. *)

#[export] Instance HG (T : TargetData) : RegAllocator T := {
  ra_spill := hg_spill T;
  ra_color := hg_color T;
  ra_spill_wf := hg_spill_wf T;
  ra_spill_sound := fun e name f f' args m sp => hg_spill_sound T e name f f' args m sp;
  ra_color_sound := fun f s Hwf H => hg_color_sound T f s Hwf H }.
