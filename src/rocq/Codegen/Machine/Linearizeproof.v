(** * P16: correctness of linearisation ([MFrame] → [Asm]). *)

From Stdlib Require Import ZArith List String Bool PArith Program Lia.
From Stdlib Require Import FSets.FMapPositive.
From ITree Require Import ITree Eq HeterogeneousRelations.
From Vellvm Require Import Utils.rutt_cutoff Numeric.Integers.
From Vellvm.Codegen Require Import Sem.Events Sem.Word Sem.FunSem Sem.CMem IR.MIR IR.MAbi IR.Asm
  Target.Desc Lib.Refine Lib.Res Lib.RuttcFacts Machine.Linearize ISel.LegalizeTypesproof.
Import ListNotations ITreeNotations.
Local Open Scope itree_scope.
Local Open Scope nat_scope.

Lemma frefines_oom_r {D1 D2 R1 R2 S} RC RC' (RR : R1 -> R2 -> Prop) msg
  (t : itree (D1 +' CgE) R1) (k : S -> itree (D2 +' CgE) R2) :
  @frefines D1 D2 _ _ RC RC' RR t (ITree.bind (oom msg) k).
Proof.
  unfold oom, cg_abort, frefines. rewrite bind_bind. apply ruttc_trigger_cutr. now do 2 constructor.
Qed.

Lemma skipn_app_len {A} (l r : list A) k : skipn (List.length l + k) (l ++ r) = skipn k r.
Proof. induction l; cbn; auto. Qed.

Lemma nth_error_skipn' {A} k (l : list A) i : nth_error (skipn k l) i = nth_error l (k + i).
Proof. revert l; induction k; intros [|x l]; cbn; auto; now destruct i. Qed.

Lemma skipn_S_cons {A} k (l r : list A) x : skipn k l = x :: r -> skipn (S k) l = r.
Proof.
  intros H. replace (S k) with (1 + k)%nat by lia. now rewrite <- skipn_skipn, H.
Qed.

Section Lin.
  Context (T : TargetData) (e : env) (fn : fname) (f : mfun (opc T) (preg T)).
  Abbreviation ai := (ainstr (opc T) (preg T)).

  Definition succs_ok (blk : mblock (opc T) (preg T)) : Prop :=
    forall s, In s (mterm_succs (mb_term blk)) -> PositiveMap.find s (mf_blocks f) <> None.

  Definition nl (a : ai) : Prop := match a with ALabel _ => False | _ => True end.

  Lemma find_label_nl b l r n : Forall nl l ->
    find_label T b n (l ++ r) = find_label T b (n + List.length l) r.
  Proof.
    revert n; induction l as [|a l IH]; intros n H; cbn.
    - now rewrite Nat.add_0_r.
    - inversion H; subst. destruct a; cbn in *; try contradiction;
      rewrite IH by auto; f_equal; lia.
  Qed.

  Lemma lin_instr_nl i a : lin_instr i = OK a -> nl a.
  Proof. destruct i; cbn; intros H; inversion H; cbn; auto. Qed.

  Lemma body_nl body ab : res_map lin_instr body = OK ab -> Forall nl ab.
  Proof.
    intros H; apply res_map_ok in H. induction H; constructor; eauto using lin_instr_nl.
  Qed.

  Lemma lin_term_nl t nx l : lin_term t nx = OK l -> Forall nl l.
  Proof.
    destruct t; cbn; intros H; inversion H; subst; repeat constructor;
      destruct nx as [n|]; try destruct (Pos.eqb n _); repeat constructor.
  Qed.

  Lemma lin_blocks_cons c ord tl : lin_blocks f (c :: ord) = OK tl ->
    exists blk body t tl', PositiveMap.find c (mf_blocks f) = Some blk /\
      succs_ok blk /\ res_map lin_instr (mb_body blk) = OK body /\ lin_term (mb_term blk) (hd_error ord) = OK t /\
      lin_blocks f ord = OK tl' /\ tl = ALabel c :: body ++ t ++ tl'.
  Proof.
    cbn. destruct (PositiveMap.find c (mf_blocks f)) as [blk|] eqn:E1; [|discriminate]; cbn.
    match goal with |- context [forallb ?g (mterm_succs (mb_term blk))] => destruct (forallb g (mterm_succs (mb_term blk))) eqn:E0 end; [|discriminate]; cbn.
    destruct (res_map lin_instr (mb_body blk)) as [|body] eqn:E2; [discriminate|]; cbn.
    destruct (lin_term (mb_term blk) (hd_error ord)) as [|t] eqn:E3; [discriminate|]; cbn.
    destruct (lin_blocks f ord) as [|tl'] eqn:E4; [discriminate|]; cbn.
    intros H; inversion H; subst; exists blk, body, t, tl'; repeat split; auto.
    intros s Hs. rewrite forallb_forall in E0. specialize (E0 s Hs). destruct (PositiveMap.find s _); congruence.
  Qed.

  Lemma find_label_lin ord : forall tl, lin_blocks f ord = OK tl -> forall b n, In b ord ->
    exists j, find_label T b n tl = Some (n + j)%nat /\
      exists ord', lin_blocks f (b :: ord') = OK (skipn j tl).
  Proof.
    induction ord as [|c ord IH]; intros tl H b n Hin; [contradiction|].
    pose proof H as H0. apply lin_blocks_cons in H as (blk & body & t & tl' & _ & _ & Hb & Ht & Htl & ->).
    cbn. destruct (Pos.eqb b c) eqn:E.
    - apply Pos.eqb_eq in E; subst. exists 0%nat. split; [f_equal; lia | eauto].
    - destruct Hin as [->|Hin]; [now rewrite Pos.eqb_refl in E|].
      rewrite find_label_nl by eauto using body_nl.
      rewrite find_label_nl by eauto using lin_term_nl.
      destruct (IH _ Htl b (S n + List.length body + List.length t)%nat Hin) as (j & Hj & Hs).
      exists (S (List.length body + (List.length t + j))). rewrite Hj. split; [f_equal; lia|].
      cbn [skipn]. rewrite skipn_app_len, skipn_app_len. exact Hs.
  Qed.

  Lemma block_order_in b blk : PositiveMap.find b (mf_blocks f) = Some blk -> In b (block_order f).
  Proof.
    intros H. unfold block_order. destruct (Pos.eqb b (mf_entry f)) eqn:E.
    - left. symmetry. now apply Pos.eqb_eq.
    - right. apply filter_In. rewrite E. split; auto.
      apply in_map_iff. exists (b, blk). split; auto.
      unfold fun_blocks. now apply PositiveMap.elements_correct.
  Qed.

  (** Every [AOp] of the linear code is an [MOp] of some block. *)
  Lemma lin_blocks_ops ord : forall tl, lin_blocks f ord = OK tl ->
    forall o d ss, In (AOp o d ss) tl ->
    exists b blk, PositiveMap.find b (mf_blocks f) = Some blk /\ In (MOp o d ss) (mb_body blk).
  Proof.
    induction ord as [|c ord IH]; intros tl H o d ss Hin.
    - inversion H; subst. contradiction.
    - apply lin_blocks_cons in H as (blk & body & t & tl' & Hb & _ & Hbody & Ht & Htl & ->).
      destruct Hin as [Hin|Hin]; [discriminate|].
      apply in_app_or in Hin as [Hin|Hin]; [|apply in_app_or in Hin as [Hin|Hin]].
      + exists c, blk. split; [exact Hb|]. apply res_map_ok in Hbody. clear -Hbody Hin.
        induction Hbody as [|i a l l' Hi _ IH]; [contradiction|].
        destruct Hin as [->|Hin]; [left | right; auto].
        destruct i; cbn in Hi; inversion Hi; subst; reflexivity.
      + exfalso.
        assert (Hna : Forall (fun a : ainstr (opc T) (preg T) => match a with AOp _ _ _ => False | _ => True end) t).
        { clear -Ht. destruct (mb_term blk); cbn in Ht; inversion Ht; subst; repeat constructor;
            destruct (hd_error ord) as [n|]; try destruct (Pos.eqb n _); repeat constructor. }
        rewrite Forall_forall in Hna. exact (Hna _ Hin).
      + eauto.
  Qed.

  Context (code : list ai) (Hcode : lin_blocks f (block_order f) = OK code)
    (ra0 sp0 : i64).

  Definition at_block (c : bid) (k : nat) : Prop :=
    exists ord, lin_blocks f (c :: ord) = OK (skipn k code).

  Lemma goto_ok b : PositiveMap.find b (mf_blocks f) <> None ->
    exists k, find_label T b 0 code = Some k /\ at_block b k.
  Proof.
    intros H. destruct (PositiveMap.find b (mf_blocks f)) eqn:E; [|congruence].
    destruct (find_label_lin _ _ Hcode b 0 (block_order_in _ _ E)) as (j & Hj & Hs).
    exists j. split; [exact Hj | exact Hs].
  Qed.

  Definition is_label (o : option ai) : bool := match o with Some (ALabel _) => true | _ => false end.
  Definition Plab (x : nat * fstate T) : bool := is_label (nth_error code (fst x)).

  Abbreviation step := (asm_step T e fn code ra0 sp0).
  Abbreviation RES := ((nat * fstate T) + ((preg T -> i64) * cmem))%type.

  Definition cont (x : nat * fstate T) : itree (CallA T +' CgE) RES :=
    if Plab x then Ret (inl x) else iter_until Plab step x.

  Lemma iter_until_unfold x : iter_until Plab step x ≈
    ITree.bind (step x) (fun r => match r with inl i => cont i | inr r => Ret (inr r) end).
  Proof.
    unfold iter_until at 1. rewrite unfold_iter, bind_bind.
    apply eutt_eq_bind. intros [i|r]; cbn; [unfold cont; destruct (Plab i)|];
      rewrite ?bind_ret_l; try reflexivity. now rewrite tau_eutt.
  Qed.

  Lemma cont_nl j st a : nth_error code j = Some a -> nl a ->
    cont (j, st) ≈ ITree.bind (step (j, st)) (fun r => match r with inl i => cont i | inr r => Ret (inr r) end).
  Proof.
    intros H Hn. unfold cont at 1. unfold Plab at 1; cbn [fst]. rewrite H.
    destruct a; try contradiction; cbn [is_label]; apply iter_until_unfold.
  Qed.

  Context {X : Type} (RR : X -> RES -> Prop).
  Abbreviation FR := (@frefines (CallA T) (CallA T) X RES call_eq ans_eq RR).

  Lemma body_ok body : forall ab j rest st (K : fstate T -> itree (CallA T +' CgE) X),
    res_map lin_instr body = OK ab -> skipn j code = ab ++ rest ->
    (forall st', FR (K st') (cont (j + List.length ab, st'))) ->
    FR (ITree.bind (frm_body T e fn st body) K) (cont (j, st)).
  Proof.
    unfold frefines. induction body as [|i body IH]; intros ab j rest st K Hab Hs HK; cbn in Hab.
    - inversion Hab; subst. cbn. rewrite bind_ret_l. rewrite <- (Nat.add_0_r j). apply HK.
    - destruct (lin_instr i) as [|a] eqn:Ei; [discriminate|]; cbn in Hab.
      destruct (res_map lin_instr body) as [|ab'] eqn:Eb; [discriminate|]; cbn in Hab.
      inversion Hab; subst; clear Hab.
      assert (Hn : nth_error code j = Some a)
        by (rewrite <- (Nat.add_0_r j), <- nth_error_skipn', Hs; reflexivity).
      unfold frefines. rewrite cont_nl by eauto using lin_instr_nl.
      cbn [frm_body]. rewrite bind_bind.
      unfold asm_step. cbv beta iota. rewrite Hn. cbn [of_opt]. rewrite bind_ret_l.
      destruct i; cbn in Ei; inversion Ei; subst; clear Ei; cbv beta iota; rewrite bind_bind;
      (eapply ruttc_bind; [apply frefines_id_refl|]); intros ? ? <-; rewrite bind_ret_l;
      (eapply IH; [reflexivity | eapply skipn_S_cons; exact Hs |]);
      intros st'; specialize (HK st'); cbn [List.length] in HK; rewrite <- Nat.add_succ_comm in HK; exact HK.
  Qed.
End Lin.

Section Main.
  Context (T : TargetData) (e : env) (fn : fname) (f : mfun (opc T) (preg T)).

  Abbreviation SRC := ((bid * bid * fstate T) + ((preg T -> i64) * cmem))%type.
  Abbreviation RES := ((nat * fstate T) + ((preg T -> i64) * cmem))%type.

  Theorem linearize_correct F a rs m :
    linearize f F = OK a ->
    frefines_id (frm_fun T e fn f rs m) (asm_fun T e fn a rs m).
  Proof.
    unfold linearize. destruct (lin_blocks f (block_order f)) as [|code] eqn:Hcode; [discriminate|].
    cbn. intros H; inversion H; subst; clear H. cbn.
    set (ra0 := rs (ra T)); set (sp0 := rs (sp T)).
    set (II := fun (x : bid * bid * fstate T) (y : nat * fstate T) =>
                 let '(_, c, st) := x in at_block T f code c (fst y) /\ snd y = st).
    unfold frm_fun, run_cfg, asm_fun. fold ra0 sp0.
    eapply (frefines_iter_n1 _ _ II Logic.eq (Plab T code)); [| split; [exists (List.tl (block_order f)); exact Hcode | reflexivity]].
    intros [[p c] st] [k st'] [[ord Hat] Hst]; cbn in Hat, Hst; subst st'.
    pose proof Hat as Hat0.
    apply lin_blocks_cons in Hat as (blk & body & t & tl' & Hfind & Hsucc & Hbody & Ht & Htl & Hs).
    assert (Hk : nth_error code k = Some (ALabel c))
      by (rewrite <- (Nat.add_0_r k), <- nth_error_skipn', Hs; reflexivity).
    unfold frefines. rewrite iter_until_unfold. unfold asm_step at 1; cbn [fst snd]. rewrite Hk; cbn.
    rewrite !bind_ret_l.
    unfold frm_block. rewrite bind_bind. rewrite Hfind; cbn. rewrite bind_ret_l.
    destruct (mb_phis blk); [|rewrite !bind_bind; fail_l].
    rewrite !bind_ret_l, bind_bind.
    eapply body_ok with (j := S k) (rest := t ++ tl').
    { exact Hbody. }
    { eapply skipn_S_cons. rewrite Hs. reflexivity. }
    intros st'. unfold frefines.
    remember (S k + List.length body)%nat as j eqn:Ej.
    assert (Hsj : skipn j code = t ++ tl').
    { rewrite Ej. replace (S k + List.length body)%nat with (List.length body + S k)%nat by lia.
      rewrite <- skipn_skipn. erewrite skipn_S_cons by (rewrite Hs; reflexivity).
      now rewrite <- (Nat.add_0_r (List.length body)), skipn_app_len. }
    assert (Hnth : forall i, nth_error code (j + i) = nth_error (t ++ tl') i)
      by (intros i; rewrite <- nth_error_skipn', Hsj; reflexivity).
    (* jump to block [b] *)
    assert (Hjump : forall b, In b (mterm_succs (mb_term blk)) -> forall st0,
      frefines call_eq ans_eq (sum_rel II Logic.eq)
        (Ret (inl (c, b, st0)) : itree _ SRC)
        (ITree.bind (goto T code b) (fun k' => cont T e fn code ra0 sp0 (k', st0)))).
    { intros b Hb st0. unfold frefines. destruct (goto_ok T f code Hcode b (Hsucc _ Hb)) as (k' & Hl & Hab).
      unfold goto. rewrite Hl; unfold of_opt. rewrite bind_ret_l. unfold cont, Plab; cbn [fst].
      destruct Hab as [o Ho].
      assert (Hk' : nth_error code k' = Some (ALabel b)).
      { apply lin_blocks_cons in Ho as (? & ? & ? & ? & _ & _ & _ & _ & _ & Ho').
        rewrite <- (Nat.add_0_r k'), <- nth_error_skipn', Ho'; reflexivity. }
      rewrite Hk'. apply ruttc_ret. constructor. split; [exists o; exact Ho | reflexivity]. }
    assert (Hgo : forall b st0, In b (mterm_succs (mb_term blk)) ->
      frefines call_eq ans_eq (sum_rel II Logic.eq)
        (Ret (inl (c, b, st0)) : itree _ SRC)
        (ITree.bind (ITree.bind (goto T code b) (fun k' => Ret (inl (k', st0)) : itree _ RES))
           (fun r => match r with inl i => cont T e fn code ra0 sp0 i | inr r => Ret (inr r) end))).
    { intros b st0 Hb. unfold frefines. rewrite bind_bind. setoid_rewrite bind_ret_l. now apply Hjump. }
    (* fall through to the next block, or jump *)
    assert (Hfall : forall b i, In b (mterm_succs (mb_term blk)) ->
      (if match hd_error ord with Some n => Pos.eqb n b | None => false end
       then skipn (j + i) code = tl' else nth_error code (j + i) = Some (AJmp b)) ->
      forall st0, frefines call_eq ans_eq (sum_rel II Logic.eq)
        (Ret (inl (c, b, st0)) : itree _ SRC) (cont T e fn code ra0 sp0 (j + i, st0))).
    { intros b i Hb Hc st0. revert Hc. destruct (hd_error ord) as [n|] eqn:Ehd; [destruct (Pos.eqb n b) eqn:En|]; intros Hc.
      - apply Pos.eqb_eq in En; subst n. destruct ord as [|n ord']; [discriminate|]. cbn in Ehd.
        injection Ehd as <-.
        pose proof Htl as Htl0. apply lin_blocks_cons in Htl. destruct Htl as (? & ? & ? & ? & _ & _ & _ & _ & _ & Htl').
        unfold cont, Plab; cbn [fst]. rewrite <- (Nat.add_0_r (j + i)), <- nth_error_skipn', Hc, Htl'; cbn [nth_error is_label].
        apply ruttc_ret. constructor. split; [exists ord'; cbn [fst]; rewrite Nat.add_0_r, Hc; exact Htl0 | reflexivity].
      - unfold frefines. rewrite cont_nl by (exact Hc || exact I).
        unfold asm_step at 1. cbv beta iota zeta. rewrite Hc. cbn [of_opt]. rewrite bind_ret_l. cbv beta iota.
        now apply (Hgo b st0).
      - unfold frefines. rewrite cont_nl by (exact Hc || exact I).
        unfold asm_step at 1. cbv beta iota zeta. rewrite Hc. cbn [of_opt]. rewrite bind_ret_l. cbv beta iota.
        now apply (Hgo b st0). }
    destruct (mb_term blk) as [r|b|o ss bt bf| |] eqn:Eterm; cbn in Ht; inversion Ht; subst t; clear Ht.
    - (* MJmp *)
      cbn. rewrite !bind_ret_l. rewrite <- (Nat.add_0_r j).
      apply (Hfall b 0); [now left|].
      destruct (hd_error ord) as [n|]; [destruct (Pos.eqb n b)|];
        [rewrite Nat.add_0_r, Hsj; reflexivity | rewrite Hnth; reflexivity | rewrite Hnth; reflexivity].
    - (* MBr *)
      assert (Hj0 : nth_error code j = Some (ABr o ss bt)) by (rewrite <- (Nat.add_0_r j), Hnth; reflexivity).
      rewrite cont_nl with (a := ABr o ss bt) by (exact Hj0 || exact I).
      unfold asm_step at 1. cbv beta iota zeta. rewrite Hj0. cbn [of_opt]. rewrite bind_ret_l. cbv beta iota.
      unfold branch. rewrite !bind_bind.
      eapply ruttc_bind; [apply frefines_id_refl|]. intros cnd ? <-.
      destruct cnd; rewrite ?bind_ret_l; cbv beta iota.
      + now apply (Hgo bt st'); cbn; auto.
      + rewrite <- Nat.add_1_r. apply (Hfall bf 1); [cbn; auto|].
        destruct (hd_error ord) as [n|]; [destruct (Pos.eqb n bf)|];
          [| rewrite Hnth; reflexivity | rewrite Hnth; reflexivity].
        rewrite <- (Nat.add_comm 1), <- skipn_skipn, Hsj. reflexivity.
    - (* MRetP *)
      assert (Hj0 : nth_error code j = Some ARet) by (rewrite <- (Nat.add_0_r j), Hnth; reflexivity).
      rewrite cont_nl with (a := ARet) by (exact Hj0 || exact I).
      unfold asm_step at 1. cbv beta iota zeta. rewrite Hj0. cbn [of_opt]. rewrite bind_ret_l. cbv beta iota.
      destruct (_ && _); [rewrite !bind_ret_l; apply ruttc_ret; now constructor | fail_l].
    - (* MOom *)
      assert (Hj0 : nth_error code j = Some AOom) by (rewrite <- (Nat.add_0_r j), Hnth; reflexivity).
      rewrite cont_nl with (a := AOom) by (exact Hj0 || exact I).
      unfold asm_step at 1. cbv beta iota zeta. rewrite Hj0. cbn [of_opt]. rewrite bind_ret_l. cbv beta iota.
      apply frefines_oom_r.
  Qed.
End Main.
