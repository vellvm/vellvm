(** * P12: correctness of SSA destruction ([phi_elim]). *)

From Stdlib Require Import ZArith List String Bool PArith Program Lia.
From Stdlib Require Import FSets.FMapPositive SetoidList.
From ITree Require Import ITree Eq HeterogeneousRelations.
From ITree Require Basics.CategoryTheory Basics.CategoryOps Basics.CategoryKleisli Basics.CategoryKleisliFacts KTreeFacts.
From Vellvm Require Import Utils.rutt_cutoff.
From Vellvm.Codegen Require Import Sem.Events Sem.Word Sem.CMem Sem.FunSem IR.MIR Target.Desc
  Lib.Refine Lib.Res Lib.RuttcFacts Machine.Parmove Machine.Parmoveproof Machine.PhiElim ISel.LegalizeTypesproof.
Import ListNotations ITreeNotations.
Local Open Scope itree_scope.

(** Loop rotation (dinaturality of [iter]). *)
Lemma iter_rot {E A B R} (f : A -> itree E (B + R)) (g : B -> itree E (A + R)) a :
  ITree.iter (fun a => ITree.bind (f a) (fun x => match x with inl b => g b | inr r => Ret (inr r) end)) a ≈
  ITree.bind (f a) (fun x => match x with
    | inl b => ITree.iter (fun b => ITree.bind (g b) (fun y => match y with inl a => f a | inr r => Ret (inr r) end)) b
    | inr r => Ret r end).
Proof.
  pose proof (CategoryTheory.iter_dinatural (C:=CategoryKleisli.Kleisli (itree E)) (bif:=sum) f g a) as H.
  unfold CategoryOps.cat, CategoryKleisli.Cat_Kleisli, CategoryOps.case_, CategoryKleisli.Case_Kleisli,
    CategoryOps.inr_, CategoryKleisli.Inr_Kleisli, CategoryKleisli.pure,
    CategoryOps.iter, CategoryKleisli.Iter_Kleisli, Basics.iter, MonadIter_itree, CategoryOps.id_,
    CategoryKleisli.Id_Kleisli in H.
  cbn in H. etransitivity; [|etransitivity; [exact H|]].
  - apply KTreeFacts.eutt_iter; intros x. apply eutt_eq_bind; intros [y|y]; reflexivity.
  - apply eutt_eq_bind; intros [y|y]; [|reflexivity]. apply KTreeFacts.eutt_iter; intros z.
    apply eutt_eq_bind; intros [w|w]; reflexivity.
Qed.

Lemma iter_until_unfold {E I R} (P : I -> bool) (f : I -> itree E (I + R)) i :
  iter_until P f i ≈ ITree.bind (f i) (fun x => match x with
    | inl i' => if P i' then Ret (inl i') else iter_until P f i'
    | inr r => Ret (inr r) end).
Proof.
  unfold iter_until at 1. rewrite unfold_iter. rewrite bind_bind. apply eutt_eq_bind.
  intros [i'|r]; [destruct (P i')|]; rewrite bind_ret_l; try reflexivity. now rewrite tau_eutt.
Qed.

Section FR.
  Context {D1 D2 : Type -> Type} {R1 R2 : Type} (RC : prerel D1 D2) (RC' : postrel D1 D2) (RR : R1 -> R2 -> Prop).
  Lemma fr_l t t' u : t ≈ t' -> frefines RC RC' RR t' u -> frefines RC RC' RR t u.
  Proof. intros; eapply ruttc_eutt_l; eauto. Qed.
  Lemma fr_r t u u' : u ≈ u' -> frefines RC RC' RR t u' -> frefines RC RC' RR t u.
  Proof. intros; eapply ruttc_eutt_r; [symmetry|]; eauto. Qed.
End FR.

Lemma fail_bind {E A B} `{CgE -< E} msg (k : A -> itree E B) : ITree.bind (fail msg) k ≈ fail msg.
Proof.
  unfold fail, cg_abort. rewrite bind_bind. apply eutt_eq_bind. intros [].
Qed.

(** Same prefix on both sides. *)
Lemma fr_same {D R1 R2 X} (RR : R1 -> R2 -> Prop) (t : itree (D +' CgE) X) k1 k2 :
  (forall x, frefines (@call_eq D) (@ans_eq D) RR (k1 x) (k2 x)) ->
  frefines (@call_eq D) (@ans_eq D) RR (ITree.bind t k1) (ITree.bind t k2).
Proof. intros H. eapply frefines_bind; [apply frefines_id_refl|]. intros ? ? <-; auto. Qed.

Lemma preg_eqb_spec T (a b : preg T) : preg_eqb T a b = true <-> a = b.
Proof. unfold preg_eqb; destruct (preg_eq T a b); split; congruence. Qed.

Section PhiMove.
  Context (T : TargetData) (e : env).
  Local Abbreviation R := (preg T).
  Local Abbreviation eqb := (preg_eqb T).
  Local Abbreviation set_reg := (set_reg eqb).

  Definition sel (p : bid) (args : list (bid * R)) := find (fun '(q, _) => Pos.eqb q p) args.

  Definition phi_pairs (p : bid) (phis : list (R * list (bid * R))) : list (R * R) :=
    flat_map (fun '(d, args) => match sel p args with Some (_, s) => [(d, s)] | None => [] end) phis.

  Lemma edge_moves_eq sb p : edge_moves T sb p = copies T (parmove eqb (tmp0 T) (phi_pairs p (mb_phis sb))).
  Proof. reflexivity. Qed.

  Fixpoint phis_tree (st : mstate) (p : bid) (phis : list (R * list (bid * R)))
    : itree (CallC +' CgE) (list (R * i64)) :=
    match phis with
    | [] => Ret []
    | (d, args) :: t =>
        match sel p args with
        | Some (_, r) => v <- rd st r;; l <- phis_tree st p t;; Ret ((d, v) :: l)
        | None => fail "phi: no argument for predecessor"
        end
    end.

  Lemma fold_phis st p phis : forall acc,
    fold_left (fun acc '(d, args) =>
            l <- acc;;
            match find (fun '(p0, _) => Pos.eqb p0 p) args with
            | Some (_, r) => v <- rd st r;; Ret ((d, v) :: l)
            | None => fail "phi: no argument for predecessor"
            end) phis acc ≈ (l0 <- acc;; l <- phis_tree st p phis;; Ret (rev l ++ l0)).
  Proof.
    induction phis as [|[d args] t IH]; intros acc; cbn.
    - rewrite <- (bind_ret_r acc) at 1. apply eutt_eq_bind; intros l0. now rewrite bind_ret_l.
    - rewrite IH, bind_bind. apply eutt_eq_bind; intros l0. fold (sel p args).
      destruct (sel p args) as [[q r]|].
      + rewrite !bind_bind. apply eutt_eq_bind; intros v. rewrite !bind_ret_l, bind_bind.
        apply eutt_eq_bind; intros l. rewrite bind_ret_l. cbn. now rewrite <- app_assoc.
      + now rewrite !fail_bind.
  Qed.

  Lemma phi_move_tree p phis st :
    phi_move eqb p phis st ≈ (vs <- phis_tree st p phis;; Ret (fold_left (fun st '(d, v) => set_reg st d v) vs st)).
  Proof.
    unfold phi_move, ITree.map. rewrite fold_phis, !bind_bind, bind_ret_l, bind_bind.
    apply eutt_eq_bind; intros l. rewrite !bind_ret_l, app_nil_r, rev_involutive. reflexivity.
  Qed.

  Lemma phi_move_nil p st : phi_move eqb p [] st ≅ Ret st.
  Proof. unfold phi_move, ITree.map; cbn. now rewrite !bind_ret_l. Qed.

  (** Either [phis_tree] aborts, or every phi has an argument that is set. *)
  Definition aborts {A} (t : itree (CallC +' CgE) A) : Prop :=
    forall X Y (RR : X -> Y -> Prop) (k : A -> itree (CallC +' CgE) X) u,
      frefines (@call_eq CallC) (@ans_eq CallC) RR (ITree.bind t k) u.

  Lemma aborts_fail {A} msg : aborts (A := A) (fail msg).
  Proof. intros ?????. apply frefines_fail_bind_l. Qed.

  Lemma phis_tree_cases st p phis :
    aborts (phis_tree st p phis) \/
    exists vs, phis_tree st p phis ≈ Ret vs /\
      Forall2 (fun '(d, v) '(d', s) => d = d' /\ ms_regs st s = Some v) vs (phi_pairs p phis) /\
      map fst (phi_pairs p phis) = map fst phis.
  Proof.
    induction phis as [|[d args] t IH]; cbn.
    - right; exists []; repeat split; auto; reflexivity.
    - destruct (sel p args) as [[q r]|]; [|left; apply aborts_fail].
      unfold rd, of_opt. destruct (ms_regs st r) as [v|] eqn:Ev.
      2:{ left. intros ?????. unfold frefines, fail. rewrite bind_bind. apply frefines_fail_bind_l. }
      destruct IH as [IH|(vs & H1 & H2 & H3)].
      + left. intros ?????. unfold frefines. rewrite bind_ret_l, !bind_bind. apply IH.
      + right. exists ((d, v) :: vs). split; [rewrite bind_ret_l, H1, bind_ret_l; reflexivity|].
        split; [constructor; auto|]. cbn; now f_equal.
  Qed.
End PhiMove.

Section Regs.
  Context (T : TargetData).
  Local Abbreviation R := (preg T).
  Local Abbreviation eqb := (preg_eqb T).

  Lemma par_find {V} ms (rs : R -> V) x :
    par eqb ms rs x = match find (fun '(d, _) => eqb x d) ms with Some (_, s) => rs s | None => rs x end.
  Proof. induction ms as [|[d s] ms IH]; cbn; auto. destruct (eqb x d); auto. Qed.

  Lemma find_notin {V} (vs : list (R * V)) x :
    ~ In x (map fst vs) -> find (fun '(d, _) => eqb x d) vs = None.
  Proof.
    induction vs as [|[d v] vs IH]; cbn; auto. intros H.
    destruct (eqb x d) eqn:E; [apply preg_eqb_spec in E; subst; tauto|]. auto.
  Qed.

  Lemma fold_set_find vs : forall st x, NoDup (map fst vs) ->
    ms_regs (fold_left (fun st '(d, v) => set_reg eqb st d v) vs st) x =
    match find (fun '(d, _) => eqb x d) vs with Some (_, v) => Some v | None => ms_regs st x end.
  Proof.
    induction vs as [|[d v] vs IH]; intros st x Hnd; cbn; auto. inversion Hnd; subst.
    rewrite IH by auto. cbn. unfold upd.
    destruct (eqb x d) eqn:E; [apply preg_eqb_spec in E; subst; now rewrite find_notin|].
    destruct (find _ vs) as [[]|]; auto.
  Qed.

  Lemma phi_result (st : mstate) ms vs :
    Forall2 (fun '(d, v) '(d', s) => d = d' /\ ms_regs st s = Some v) vs ms -> NoDup (map fst ms) ->
    forall x, ms_regs (fold_left (fun st '(d, v) => set_reg eqb st d v) vs st) x = par eqb ms (ms_regs st) x.
  Proof.
    intros HF Hnd x. rewrite par_find, fold_set_find.
    - induction HF as [|[d v] [d' s] vs ms [-> Hs] HF IH]; cbn; auto.
      destruct (eqb x d'); auto. inversion Hnd; auto.
    - replace (map fst vs) with (map fst ms); auto.
      induction HF as [|[d v] [d' s] vs ms [-> Hs] HF IH]; cbn; f_equal; auto. inversion Hnd; auto.
  Qed.

  (** Register files agree except on [tmp0]. *)
  Definition agree (s t : mstate (R := R)) : Prop :=
    (forall r, r <> tmp0 T -> ms_regs s r = ms_regs t r) /\ ms_slots s = ms_slots t /\ ms_mem s = ms_mem t.

  Lemma agree_set s t d v : agree s t -> agree (set_reg eqb s d v) (set_reg eqb t d v).
  Proof.
    intros (H1 & H2 & H3); repeat split; cbn; auto. intros r Hr; unfold upd; destruct (eqb r d); auto.
  Qed.

  Lemma rd_agree s t r : agree s t -> r <> tmp0 T -> rd s r = rd t r.
  Proof. intros [H _] Hr; unfold rd; now rewrite H. Qed.

  Lemma rds_agree s t l : agree s t -> ~ In (tmp0 T) l -> rds s l = rds t l.
  Proof.
    intros Ha; induction l as [|r l IH]; cbn; intros Hn; auto.
    rewrite (rd_agree s t r), IH; auto.
  Qed.
End Regs.

Section Body.
  Context (T : TargetData) (e : env) (fn : fname) (f f' : mfun (opc T) (preg T)) (sp : Z)
    (Hobjs : mf_objs f = mf_objs f').
  Local Abbreviation eqb := (preg_eqb T).
  Local Abbreviation FR := (frefines (@call_eq CallC) (@ans_eq CallC)).

  Lemma instr_ok s t i : agree T s t -> ~ In (tmp0 T) (instr_uses i) ->
    FR (agree T) (exec_instr T e eqb fn f sp s i) (exec_instr T e eqb fn f' sp t i).
  Proof.
    intros Ha Hu. pose proof Ha as (H1 & H2 & H3).
    destruct i; cbn in Hu |- *.
    - rewrite (rds_agree T s t) by auto. apply fr_same; intros vs. apply fr_same; intros v.
      apply frefines_ret, agree_set; auto.
    - rewrite (rd_agree T s t) by tauto. apply fr_same; intros v. apply frefines_ret, agree_set; auto.
    - rewrite Hobjs. apply frefines_ret, agree_set; auto.
    - rewrite (rd_agree T s t) by tauto. apply fr_same; intros a. rewrite H3.
      destruct (ld_spec T o) as [[[n sx] off]|]; [|apply frefines_fail_l].
      apply fr_same; intros x. apply frefines_ret, agree_set; auto.
    - rewrite (rd_agree T s t s0), (rd_agree T s t base) by tauto. apply fr_same; intros x.
      apply fr_same; intros a. rewrite H3. destruct (st_spec T o) as [[n off]|]; [|apply frefines_fail_l].
      apply fr_same; intros m'. apply frefines_ret. repeat split; cbn; auto.
    - rewrite H2. apply fr_same; intros v. apply frefines_ret, agree_set; auto.
    - rewrite (rd_agree T s t) by tauto. apply fr_same; intros v. apply frefines_ret.
      repeat split; cbn; auto. now rewrite H2.
    - rewrite (rds_agree T s t) by auto. apply fr_same; intros vs. rewrite H3.
      apply fr_same; intros [r m']. apply frefines_ret, agree_set. repeat split; cbn; auto.
    - apply frefines_fail_l.
  Qed.

  Lemma body_ok l : forall s t, agree T s t -> (forall i, In i l -> ~ In (tmp0 T) (instr_uses i)) ->
    FR (agree T) (exec_body T e eqb fn f sp s l) (exec_body T e eqb fn f' sp t l).
  Proof.
    induction l as [|i l IH]; intros s t Ha Hu; cbn; [now apply frefines_ret|].
    eapply frefines_bind; [apply instr_ok; [auto|apply Hu; now left]|].
    intros; apply IH; auto. intros; apply Hu; now right.
  Qed.
End Body.

(** ** Shape of the blocks produced by [phi_elim]. *)
Section Struct.
  Context (T : TargetData) (f : mfun (opc T) (preg T)).
  Local Abbreviation mb := (mblock (opc T) (preg T)).
  Local Abbreviation fb := (mf_blocks f).
  Local Abbreviation mx := (max_bid T f).
  Local Open Scope positive_scope.

  Lemma fold_max_ge l : forall a, a <= fold_left Pos.max l a.
  Proof. induction l as [|x l IH]; cbn; intros a; [lia|]. specialize (IH (Pos.max a x)); lia. Qed.

  Lemma fold_max_in l : forall a k, In k l -> k <= fold_left Pos.max l a.
  Proof.
    induction l as [|x l IH]; cbn; intros a k H; [tauto|]. destruct H as [->|H]; auto.
    pose proof (fold_max_ge l (Pos.max a k)); lia.
  Qed.

  Lemma key_le_max c b : PositiveMap.find c fb = Some b -> c <= mx.
  Proof.
    intros H. apply PositiveMap.elements_correct in H. unfold max_bid, fun_blocks.
    apply fold_max_in. apply (in_map fst) in H; exact H.
  Qed.

  Definition no_phis_at (s : bid) : Prop :=
    forall sb, PositiveMap.find s fb = Some sb -> mb_phis sb = [].

  Definition edge_tgt (nx : bid) (bl : PositiveMap.tree mb) (p s s' : bid) : Prop :=
    (s' = s /\ no_phis_at s) \/
    (mx < s' /\ s' < nx /\ exists sb, PositiveMap.find s fb = Some sb /\ mb_phis sb <> [] /\
       PositiveMap.find s' bl = Some (mkMBlock [] (edge_moves T sb p) (MJmp s))).

  Definition jmp_moves (p s : bid) : list (minstr (opc T) (preg T)) :=
    match PositiveMap.find s fb with
    | Some sb => match mb_phis sb with [] => [] | _ => edge_moves T sb p end
    | None => []
    end.

  Definition blk_spec (nx : bid) (bl : PositiveMap.tree mb) (c : bid) (b : mb) : Prop :=
    match mb_term b with
    | MJmp s => PositiveMap.find c bl = Some (mkMBlock [] (mb_body b ++ jmp_moves c s) (MJmp s))
    | MBr o ss bt bf => exists bt' bf',
        PositiveMap.find c bl = Some (mkMBlock [] (mb_body b) (MBr o ss bt' bf')) /\
        edge_tgt nx bl c bt bt' /\ edge_tgt nx bl c bf bf'
    | t => PositiveMap.find c bl = Some (mkMBlock [] (mb_body b) t)
    end.

  Definition frame (nx : bid) (bl bl' : PositiveMap.tree mb) : Prop :=
    forall k, mx < k -> k < nx -> PositiveMap.find k bl' = PositiveMap.find k bl.

  Lemma edge_tgt_mono nx nx' bl bl' p s s' :
    edge_tgt nx bl p s s' -> frame nx bl bl' -> nx <= nx' -> edge_tgt nx' bl' p s s'.
  Proof.
    intros [H|(H1 & H2 & sb & H3 & H4 & H5)] Hf Hn; [now left|right].
    split; [auto|split; [lia|]]. exists sb; repeat split; auto. rewrite Hf; auto.
  Qed.

  Lemma blk_spec_mono nx nx' bl bl' c b :
    blk_spec nx bl c b -> PositiveMap.find c bl' = PositiveMap.find c bl -> frame nx bl bl' -> nx <= nx' ->
    blk_spec nx' bl' c b.
  Proof.
    unfold blk_spec; intros H Hc Hf Hn; destruct (mb_term b); rewrite ?Hc; auto.
    destruct H as (bt' & bf' & H1 & H2 & H3). exists bt', bf'.
    repeat split; auto; eapply edge_tgt_mono; eauto.
  Qed.

  Lemma lower_edge_false bl nx p s bl' nx' s' :
    mx < nx -> lower_edge T f bl nx p s false = (bl', nx', s') ->
    nx <= nx' /\ (forall k, k <= mx -> PositiveMap.find k bl' = PositiveMap.find k bl) /\
    frame nx bl bl' /\ edge_tgt nx' bl' p s s'.
  Proof.
    intros Hmx E. unfold lower_edge in E.
    destruct (PositiveMap.find s fb) as [sb|] eqn:Es.
    2:{ inversion E; subst. repeat split; try lia; try (red; auto). left; split; auto. red; congruence. }
    destruct (mb_phis sb) eqn:Ep.
    { inversion E; subst. repeat split; try lia; try (red; auto). left; split; auto. red; congruence. }
    inversion E; subst. split; [lia|]. split; [intros k Hk; apply PositiveMap.gso; lia|].
    split; [intros k Hk1 Hk2; apply PositiveMap.gso; lia|].
    right. split; [lia|split; [lia|]]. exists sb. rewrite Ep. split; auto. split; [congruence|].
    apply PositiveMap.gss.
  Qed.

  Definition stp : PositiveMap.tree mb * bid -> bid * mb -> PositiveMap.tree mb * bid :=
    fun '(blocks, next) '(p, pb) =>
      match mb_term pb with
      | MJmp s => let '(blocks, next, _) := lower_edge T f blocks next p s true in (blocks, next)
      | MBr o ss bt bf =>
          let '(blocks, next, bt') := lower_edge T f blocks next p bt false in
          let '(blocks, next, bf') := lower_edge T f blocks next p bf false in
          match PositiveMap.find p blocks with
          | Some b => (PositiveMap.add p (mkMBlock [] (mb_body b) (MBr o ss bt' bf')) blocks, next)
          | None => (blocks, next)
          end
      | _ => (blocks, next)
      end.

  Definition clear (b : mb) : mb := mkMBlock [] (mb_body b) (mb_term b).

  Lemma stp_spec bl nx p pb bl' nx' :
    mx < nx -> PositiveMap.find p fb = Some pb -> PositiveMap.find p bl = Some (clear pb) ->
    stp (bl, nx) (p, pb) = (bl', nx') ->
    mx < nx' /\ nx <= nx' /\
    (forall k, k <= mx -> k <> p -> PositiveMap.find k bl' = PositiveMap.find k bl) /\
    frame nx bl bl' /\ blk_spec nx' bl' p pb.
  Proof.
    intros Hmx Hp Hbl E. pose proof (key_le_max _ _ Hp) as Hple.
    unfold stp, blk_spec in *. destruct (mb_term pb) as [r|s|o ss bt bf| |] eqn:Ht.
    - inversion E; subst. repeat split; try lia; try (red; auto). rewrite Hbl. unfold clear; now rewrite Ht.
    - destruct (lower_edge T f bl nx p s true) as [[bl1 nx1] s1] eqn:El. inversion E; subst.
      unfold lower_edge in El. unfold jmp_moves.
      destruct (PositiveMap.find s fb) as [sb|] eqn:Es.
      2:{ inversion El; subst. repeat split; try lia; try (red; auto). rewrite Hbl, app_nil_r.
          unfold clear; now rewrite Ht. }
      destruct (mb_phis sb) eqn:Ep.
      { inversion El; subst. repeat split; try lia; try (red; auto). rewrite Hbl, app_nil_r.
        unfold clear; now rewrite Ht. }
      rewrite Hbl in El. inversion El; subst.
      repeat split; try lia.
      + intros k _ Hk. now apply PositiveMap.gso.
      + intros k Hk _. apply PositiveMap.gso; lia.
      + rewrite PositiveMap.gss. unfold clear; cbn. rewrite Ht. reflexivity.
    - destruct (lower_edge T f bl nx p bt false) as [[bl1 nx1] bt'] eqn:E1.
      destruct (lower_edge T f bl1 nx1 p bf false) as [[bl2 nx2] bf'] eqn:E2.
      apply lower_edge_false in E1 as (N1 & K1 & F1 & G1); [|lia].
      apply lower_edge_false in E2 as (N2 & K2 & F2 & G2); [|lia].
      rewrite K2, K1, Hbl in E by lia. inversion E; subst.
      repeat split; try lia.
      + intros k Hk Hkp. rewrite PositiveMap.gso by auto. rewrite K2, K1; auto; lia.
      + intros k Hk1 Hk2. rewrite PositiveMap.gso by lia. rewrite F2, F1; auto; lia.
      + exists bt', bf'. split; [apply PositiveMap.gss|].
        split; (eapply edge_tgt_mono; [eassumption| |lia]).
        * intros k Hk1 Hk2. rewrite PositiveMap.gso by lia. rewrite F2; auto; lia.
        * intros k Hk1 Hk2. rewrite PositiveMap.gso by lia. reflexivity.
    - inversion E; subst. repeat split; try lia; try (red; auto). rewrite Hbl. unfold clear; now rewrite Ht.
    - inversion E; subst. repeat split; try lia; try (red; auto). rewrite Hbl. unfold clear; now rewrite Ht.
  Qed.
End Struct.

Section Fold.
  Context (T : TargetData) (f : mfun (opc T) (preg T)).
  Local Abbreviation fb := (mf_blocks f).
  Local Abbreviation mx := (max_bid T f).
  Local Open Scope positive_scope.

  Lemma phi_elim_blocks_eq :
    mf_blocks (phi_elim_core T f) = fst (fold_left (stp T f) (fun_blocks f) (PositiveMap.map (clear T) fb, Pos.succ mx)).
  Proof.
    unfold phi_elim_core.
    change (fold_left _ (fun_blocks f) _) with (fold_left (stp T f) (fun_blocks f) (PositiveMap.map (clear T) fb, Pos.succ mx)).
    destruct (fold_left (stp T f) _ _); reflexivity.
  Qed.

  Lemma nodupA_fst {A} (l : list (positive * A)) : NoDupA (@PositiveMap.eq_key A) l -> NoDup (map fst l).
  Proof.
    induction 1 as [|[k v] l Hn _ IH]; constructor; auto. intros Hin.
    apply in_map_iff in Hin as ([k' v'] & Heq & Hin). cbn in Heq; subst k'. apply Hn.
    apply InA_alt. exists (k, v'). split; auto.
  Qed.

  Lemma fold_inv : forall todo bl nx,
    NoDup (map fst todo) -> (forall c b, In (c, b) todo -> PositiveMap.find c fb = Some b) ->
    mx < nx ->
    (forall c b, In (c, b) todo -> PositiveMap.find c bl = Some (clear T b)) ->
    (forall c b, PositiveMap.find c fb = Some b -> ~ In c (map fst todo) -> blk_spec T f nx bl c b) ->
    forall bl' nx', fold_left (stp T f) todo (bl, nx) = (bl', nx') ->
    forall c b, PositiveMap.find c fb = Some b -> blk_spec T f nx' bl' c b.
  Proof.
    induction todo as [|[p pb] todo IH]; intros bl nx Hnd Hin Hmx Htodo Hdone bl' nx' E;
      cbn [fold_left map List.In] in *.
    - inversion E; subst; auto.
    - inversion Hnd as [|? ? Hp Hnd']; subst.
      destruct (stp T f (bl, nx) (p, pb)) as [bl1 nx1] eqn:Es. pose proof Es as Es'.
      pose proof (Hin p pb (or_introl eq_refl)) as Hpf.
      apply stp_spec in Es as (M1 & N1 & K1 & F1 & B1); auto.
      apply (IH bl1 nx1 Hnd'); auto.
      + intros c b H. rewrite K1; [apply Htodo; now right| |].
        * eapply key_le_max; apply Hin; right; exact H.
        * intros ->. apply Hp. apply (in_map fst) in H; exact H.
      + intros c b Hc Hnin. destruct (Pos.eq_dec c p) as [->|Hne].
        * rewrite Hpf in Hc; inversion Hc; subst; auto.
        * eapply blk_spec_mono; [apply Hdone; auto| |eauto|auto].
          -- intros [?|?]; auto.
          -- apply K1; auto. eapply key_le_max; eauto.
  Qed.

  Lemma phi_elim_blocks c b : PositiveMap.find c fb = Some b ->
    exists nx, blk_spec T f nx (mf_blocks (phi_elim_core T f)) c b.
  Proof.
    rewrite phi_elim_blocks_eq. destruct (fold_left _ _ _) as [bl' nx'] eqn:E. intros Hc. exists nx'.
    eapply fold_inv; eauto.
    - apply nodupA_fst, PositiveMap.elements_3w.
    - intros; now apply PositiveMap.elements_complete.
    - lia.
    - intros c' b' H. unfold PositiveMap.map. rewrite PositiveMap.gmapi.
      now rewrite (PositiveMap.elements_complete _ _ _ H).
    - intros c' b' H Hn. exfalso. apply Hn. apply PositiveMap.elements_correct in H.
      apply (in_map fst) in H; exact H.
  Qed.
End Fold.

(** ** Main proof. *)
Definition phi_elim_pre (T : TargetData) (f : mfun (opc T) (preg T)) : Prop :=
  (forall b, PositiveMap.find (mf_entry f) (mf_blocks f) = Some b -> mb_phis b = []) /\
  (forall c b, PositiveMap.find c (mf_blocks f) = Some b ->
     NoDup (map fst (mb_phis b)) /\ ~ In (tmp0 T) (map fst (mb_phis b)) /\
     (forall d args q s, In (d, args) (mb_phis b) -> In (q, s) args -> s <> tmp0 T) /\
     (forall i, In i (mb_body b) -> ~ In (tmp0 T) (instr_uses i)) /\
     ~ In (tmp0 T) (term_uses (mb_term b))).

Lemma Forall2_in_r {A B} (P : A -> B -> Prop) l1 l2 y :
  Forall2 P l1 l2 -> In y l2 -> exists x, In x l1 /\ P x y.
Proof. induction 1; cbn; [tauto|]. intros [->|H']; [eauto|]. destruct (IHForall2 H') as (? & ? & ?); eauto. Qed.

Lemma sel_in T p (args : list (bid * preg T)) q s : sel T p args = Some (q, s) -> In (q, s) args.
Proof. unfold sel; intros H; now apply find_some in H as []. Qed.

Lemma phi_pairs_in T p (phis : list (preg T * list (bid * preg T))) d s :
  In (d, s) (phi_pairs T p phis) -> exists args q, In (d, args) phis /\ In (q, s) args.
Proof.
  unfold phi_pairs; intros H. apply in_flat_map in H as ([d' args] & Hin & H).
  destruct (sel T p args) as [[q s']|] eqn:E; [|destruct H]. destruct H as [H|[]]; inversion H; subst.
  exists args, q; split; auto. now apply sel_in in E.
Qed.

Lemma exec_body_app T e {R} (eqb : R -> R -> bool) fn (f : mfun (opc T) R) sp (l1 l2 : list (minstr (opc T) R)) :
  forall st,
  exec_body T e eqb fn f sp st (l1 ++ l2) ≅ (st' <- exec_body T e eqb fn f sp st l1;; exec_body T e eqb fn f sp st' l2).
Proof.
  induction l1 as [|i l1 IH]; intros st; cbn; [now rewrite bind_ret_l|].
  rewrite bind_bind. eapply eqit_bind'; [reflexivity|]. intros ? ? <-; apply IH.
Qed.

Section Main.
  Context (T : TargetData) (e : env) (fn : fname) (f : mfun (opc T) (preg T)) (sp : Z)
    (Hpre : phi_elim_pre T f).
  Local Abbreviation eqb := (preg_eqb T).
  Local Abbreviation f' := (phi_elim_core T f).
  Local Abbreviation fb := (mf_blocks f).
  Local Abbreviation mx := (max_bid T f).
  Local Abbreviation FR := (frefines (@call_eq CallC) (@ans_eq CallC)).
  Local Abbreviation mst := (mstate (R := preg T)).

  Lemma pe_objs : mf_objs f' = mf_objs f.
  Proof. unfold phi_elim_core; destruct (fold_left _ _ _); reflexivity. Qed.
  Lemma pe_entry : mf_entry f' = mf_entry f.
  Proof. unfold phi_elim_core; destruct (fold_left _ _ _); reflexivity. Qed.
  Lemma pe_params : mf_params f' = mf_params f.
  Proof. unfold phi_elim_core; destruct (fold_left _ _ _); reflexivity. Qed.

  (** The edge moves of the target perform the source phi assignment. *)

  Lemma fold_set_other vs : forall (s : mst),
    ms_slots (fold_left (fun st '(d, v) => set_reg eqb st d v) vs s) = ms_slots s /\
    ms_mem (fold_left (fun st '(d, v) => set_reg eqb st d v) vs s) = ms_mem s.
  Proof. induction vs as [|[d v] vs IH]; intros s; cbn; auto. apply (IH (set_reg eqb s d v)). Qed.

  Lemma moves_ok c sb p (s t : mst) vs :
    PositiveMap.find c fb = Some sb -> agree T s t ->
    Forall2 (fun '(d, v) '(d', r) => d = d' /\ ms_regs s r = Some v) vs (phi_pairs T p (mb_phis sb)) ->
    map fst (phi_pairs T p (mb_phis sb)) = map fst (mb_phis sb) ->
    exists t', exec_body T e eqb fn f' sp t (edge_moves T sb p) ≈ Ret t' /\
      agree T (fold_left (fun st '(d, v) => set_reg eqb st d v) vs s) t'.
  Proof.
    intros Hc Ha HF Hfst. destruct (proj2 Hpre c sb Hc) as (Hnd & Htd & Harg & _).
    rewrite edge_moves_eq. set (ms := phi_pairs T p (mb_phis sb)) in *.
    assert (Hsrc : forall d r, In (d, r) ms -> ms_regs s r <> None /\ r <> tmp0 T).
    { intros d r Hin. split.
      - destruct (Forall2_in_r _ _ _ _ HF Hin) as ([d' v] & _ & _ & Hv). congruence.
      - destruct (phi_pairs_in T p _ d r Hin) as (args & q & H1 & H2). eapply Harg; eauto. }
    destruct (parmove_mir T e eqb (preg_eqb_spec T) fn f' sp (tmp0 T) ms t) as (rs' & Hrs & Hex).
    - now rewrite Hfst.
    - now rewrite Hfst.
    - intros r Hr. apply in_map_iff in Hr as ([d r'] & Heq & Hin). cbn in Heq; subst r'.
      destruct (Hsrc d r Hin). destruct Ha as (Ha & _). rewrite <- Ha; auto.
    - exists (mkMS rs' (ms_slots t) (ms_mem t)). split; [exact Hex|].
      destruct Ha as (Har & Has & Ham). destruct (fold_set_other vs s) as [Hs1 Hs2].
      repeat split; cbn; [|congruence|congruence].
      intros r Hr. rewrite (phi_result T s ms vs HF) by now rewrite Hfst. rewrite Hrs by auto.
      rewrite !par_find. destruct (find _ ms) as [[d r']|] eqn:E; auto.
      apply find_some in E as [Hin _]. apply Har, (Hsrc d r' Hin).
  Qed.

  (** Source loop, rotated so that the phi assignment ends an iteration. *)
  Definition src_tail (b : mblock (opc T) (preg T)) (st : mst) :=
    st <- exec_body T e eqb fn f sp st (mb_body b);;
    match mb_term b with
    | MRet r => v <- rd st r;; Ret (inr (v, unmark_objs (mf_objs f) sp (ms_mem st)))
    | MJmp b => Ret (inl (b, st))
    | MBr o ss bt bf =>
        vs <- rds st ss;; c <- of_opt "br_sem" (br_sem T o vs);; Ret (inl (if c then bt else bf, st))
    | MRetP | MOom => fail "unexpected terminator"
    end.

  Definition srcPhi (x : bid * bid * mst) : itree (CallC +' CgE) ((bid * mblock (opc T) (preg T) * mst) + (i64 * cmem)) :=
    let '(p, c, st) := x in
    b <- of_opt "missing block" (PositiveMap.find c fb);;
    st' <- phi_move eqb p (mb_phis b) st;; Ret (inl (c, b, st')).

  Definition srcG (x : bid * mblock (opc T) (preg T) * mst) : itree (CallC +' CgE) ((bid * bid * mst) + (i64 * cmem)) :=
    let '(c, b, st) := x in
    r <- src_tail b st;;
    match r with inl (n, st') => Ret (inl (c, n, st')) | inr x => Ret (inr x) end.

  Definition rot x := ITree.bind (srcG x) (fun y => match y with inl a => srcPhi a | inr r => Ret (inr r) end).

  Lemma src_iter st0 :
    run_cfg (mir_block T e eqb fn f sp) (mf_entry f) st0 ≈
    ITree.bind (srcPhi (mf_entry f, mf_entry f, st0))
      (fun x => match x with inl b => ITree.iter rot b | inr r => Ret r end).
  Proof.
    unfold run_cfg, rot. rewrite <- (iter_rot srcPhi srcG). apply KTreeFacts.eutt_iter. intros [[p c] st].
    unfold srcPhi, mir_block. cbn. rewrite !bind_bind. apply eutt_eq_bind; intros b.
    rewrite !bind_bind. apply eutt_eq_bind; intros st'. rewrite bind_ret_l. cbn.
    unfold src_tail. rewrite !bind_bind. reflexivity.
  Qed.

  Definition tgtF (x : bid * bid * mst) : itree (CallC +' CgE) ((bid * bid * mst) + (i64 * cmem)) :=
    let '(p, c, st) := x in
    r <- mir_block T e eqb fn f' sp p c st;;
    match r with inl (nxt, st') => Ret (inl (c, nxt, st')) | inr x => Ret (inr x) end.

  Definition P (x : bid * bid * mst) : bool := let '(_, c, _) := x in Pos.leb c mx.

  Definition II (x : bid * mblock (opc T) (preg T) * mst) (y : bid * bid * mst) : Prop :=
    let '(c, b, s) := x in let '(_, c', t) := y in
    c' = c /\ PositiveMap.find c fb = Some b /\ agree T s t.

  Lemma tgt_unfold p c t :
    iter_until P tgtF (p, c, t) ≈
    (r <- mir_block T e eqb fn f' sp p c t;;
     match r with
     | inl (nxt, st') => if Pos.leb nxt mx then Ret (inl (c, nxt, st')) else iter_until P tgtF (c, nxt, st')
     | inr x => Ret (inr x)
     end).
  Proof.
    rewrite iter_until_unfold. cbn. rewrite bind_bind. apply eutt_eq_bind.
    intros [[n st']|x]; rewrite bind_ret_l; reflexivity.
  Qed.

  Lemma src_unfold c b s :
    rot (c, b, s) ≅
    (st <- exec_body T e eqb fn f sp s (mb_body b);;
     r <- match mb_term b with
          | MRet r => v <- rd st r;; Ret (inr (v, unmark_objs (mf_objs f) sp (ms_mem st)))
          | MJmp b => Ret (inl (b, st))
          | MBr o ss bt bf =>
              vs <- rds st ss;; c <- of_opt "br_sem" (br_sem T o vs);; Ret (inl (if c then bt else bf, st))
          | MRetP | MOom => fail "unexpected terminator"
          end;;
     match r with
     | inl (n, st') => srcPhi (c, n, st')
     | inr x => Ret (inr x)
     end).
  Proof.
    unfold rot, srcG, src_tail. cbv beta iota zeta. rewrite !bind_bind. eapply eqit_bind'; [reflexivity|]. intros ? st <-.
    eapply eqit_bind'; [reflexivity|]. intros [[n st']|x] ? <-; rewrite bind_ret_l; reflexivity.
  Qed.

  Lemma tgt_block p c t body term :
    PositiveMap.find c (mf_blocks f') = Some (mkMBlock [] body term) ->
    mir_block T e eqb fn f' sp p c t ≅
    (st <- exec_body T e eqb fn f' sp t body;;
     match term with
     | MRet r => v <- rd st r;; Ret (inr (v, unmark_objs (mf_objs f) sp (ms_mem st)))
     | MJmp b => Ret (inl (b, st))
     | MBr o ss bt bf =>
         vs <- rds st ss;; c <- of_opt "br_sem" (br_sem T o vs);; Ret (inl (if c then bt else bf, st))
     | MRetP | MOom => fail "unexpected terminator"
     end).
  Proof.
    intros H. unfold mir_block. rewrite H. cbn. rewrite bind_ret_l, phi_move_nil, bind_ret_l.
    rewrite pe_objs. reflexivity.
  Qed.

  Lemma bind_ret_eutt {E A B} (t : itree E A) a (k : A -> itree E B) : t ≈ Ret a -> ITree.bind t k ≈ k a.
  Proof. intros H; now rewrite H, bind_ret_l. Qed.

  Lemma src_phi_tree {X} p phis (st : mst) (k : mst -> itree (CallC +' CgE) X) :
    (st' <- phi_move eqb p phis st;; k st') ≈
    (vs <- phis_tree T st p phis;; k (fold_left (fun st '(d, v) => set_reg eqb st d v) vs st)).
  Proof.
    rewrite phi_move_tree, bind_bind. apply eutt_eq_bind; intros vs. now rewrite bind_ret_l.
  Qed.

  (** Arriving in source block [n] from [p]: the phi assignment is the target's (possibly empty) move sequence. *)
  Lemma phi_step n sb p s1 t1 pr :
    PositiveMap.find n fb = Some sb -> agree T s1 t1 ->
    FR (sum_rel II eq) (srcPhi (p, n, s1))
      (st <- exec_body T e eqb fn f' sp t1 (jmp_moves T f p n);; Ret (inl (pr, n, st))).
  Proof.
    intros Hn Ha. unfold srcPhi. cbv beta iota zeta. rewrite Hn. cbn [of_opt].
    unfold FR, frefines. rewrite bind_ret_l. unfold jmp_moves. rewrite Hn.
    destruct (mb_phis sb) as [|ph phs] eqn:Ep.
    - cbn [exec_body]. rewrite phi_move_nil, !bind_ret_l. apply ruttc_ret. constructor. cbn. auto.
    - cbv beta iota. eapply fr_l; [apply src_phi_tree|].
      destruct (phis_tree_cases T s1 p (ph :: phs)) as [Hab | (vs & Hv & HF & Hfst)]; [apply Hab|].
      eapply fr_l; [apply bind_ret_eutt; exact Hv|].
      rewrite <- Ep in HF, Hfst.
      destruct (moves_ok n sb p s1 t1 vs Hn Ha HF Hfst) as (t2 & Hex & Ha2).
      eapply fr_r; [apply bind_ret_eutt; exact Hex|].
      apply ruttc_ret. constructor. cbn. auto.
  Qed.

  Lemma src_missing n p (s1 : mst) {Y} RR (u : itree (CallC +' CgE) Y) :
    PositiveMap.find n fb = None -> FR RR (srcPhi (p, n, s1)) u.
  Proof. intros En. unfold srcPhi. cbv beta iota zeta. rewrite En. cbn [of_opt]. apply frefines_fail_bind_l. Qed.

  Lemma edge_case nx c n n' s1 t1 : edge_tgt T f nx (mf_blocks f') c n n' -> agree T s1 t1 ->
    FR (sum_rel II eq) (srcPhi (c, n, s1))
      (if (n' <=? mx)%positive then Ret (inl (c, n', t1)) else iter_until P tgtF (c, n', t1)).
  Proof.
    intros [[-> Hnp]|(H1 & H2 & sb & Hn & Hp & Hb)] Ha.
    - destruct (PositiveMap.find n fb) as [sb|] eqn:En; [|now apply src_missing].
      rewrite (proj2 (Pos.leb_le _ _) (key_le_max T f _ _ En)).
      eapply fr_r; [|apply (phi_step n sb c s1 t1 c En Ha)].
      unfold jmp_moves. rewrite En, (Hnp sb En). cbn [exec_body]. now rewrite bind_ret_l.
    - rewrite (proj2 (Pos.leb_gt _ _) H1).
      assert (Hle : (n <=? mx)%positive = true) by apply Pos.leb_le, (key_le_max T f _ _ Hn).
      eapply fr_r; [apply tgt_unfold|]. unfold FR, frefines. rewrite (tgt_block c n' t1 _ _ Hb), bind_bind.
      eapply (fr_r _ _ _ _ _ (st <- exec_body T e eqb fn f' sp t1 (jmp_moves T f c n);; Ret (inl (n', n, st)))).
      + unfold jmp_moves. rewrite Hn. destruct (mb_phis sb); [congruence|].
        apply eutt_eq_bind; intros st. rewrite bind_ret_l. cbn. now rewrite Hle.
      + eapply phi_step; eauto.
  Qed.

  Lemma step_ok c b s p' t : II (c, b, s) (p', c, t) ->
    FR (sum_rel II eq) (rot (c, b, s)) (iter_until P tgtF (p', c, t)).
  Proof.
    intros (_ & Hb & Ha). destruct (phi_elim_blocks T f c b Hb) as [nx Hs].
    destruct (proj2 Hpre c b Hb) as (_ & _ & _ & Hbody & Hterm).
    eapply fr_r; [apply tgt_unfold|]. unfold FR, frefines. rewrite src_unfold.
    unfold blk_spec in Hs.
    destruct (mb_term b) as [r|n|o ss bt bf| |] eqn:Ht; cbn in Hterm.
    - rewrite (tgt_block p' c t _ _ Hs), bind_bind.
      eapply frefines_bind; [apply (body_ok T e fn f f' sp (eq_sym pe_objs)); auto|]. intros s1 t1 Ha1.
      rewrite (rd_agree T s1 t1 r Ha1) by tauto. unfold frefines. rewrite !bind_bind.
      apply fr_same. intros v. unfold frefines. rewrite !bind_ret_l. apply ruttc_ret. constructor.
      destruct Ha1 as (_ & _ & ->); reflexivity.
    - rewrite (tgt_block p' c t _ _ Hs), exec_body_app, !bind_bind.
      eapply frefines_bind; [apply (body_ok T e fn f f' sp (eq_sym pe_objs)); auto|]. intros s1 t1 Ha1.
      unfold frefines. rewrite bind_ret_l.
      destruct (PositiveMap.find n fb) as [sb|] eqn:En; [|now apply src_missing].
      assert (Hle : (n <=? mx)%positive = true) by apply Pos.leb_le, (key_le_max T f _ _ En).
      eapply (fr_r _ _ _ _ _ (st <- exec_body T e eqb fn f' sp t1 (jmp_moves T f c n);; Ret (inl (c, n, st)))).
      + apply eutt_eq_bind; intros st. rewrite bind_ret_l. cbn. now rewrite Hle.
      + eapply phi_step; eauto.
    - destruct Hs as (bt' & bf' & Hs & Et & Ef).
      rewrite (tgt_block p' c t _ _ Hs), bind_bind.
      eapply frefines_bind; [apply (body_ok T e fn f f' sp (eq_sym pe_objs)); auto|]. intros s1 t1 Ha1.
      rewrite (rds_agree T s1 t1 ss Ha1 Hterm). unfold frefines. rewrite !bind_bind.
      apply fr_same; intros vs. unfold frefines. rewrite !bind_bind.
      destruct (br_sem T o vs) as [cc|]; cbn [of_opt]; [|apply frefines_fail_bind_l].
      rewrite !bind_ret_l. destruct cc; cbv beta iota; eapply edge_case; eauto.
    - rewrite (tgt_block p' c t _ _ Hs), bind_bind.
      eapply frefines_bind; [apply (body_ok T e fn f f' sp (eq_sym pe_objs)); auto|]. intros.
      apply frefines_fail_bind_l.
    - rewrite (tgt_block p' c t _ _ Hs), bind_bind.
      eapply frefines_bind; [apply (body_ok T e fn f f' sp (eq_sym pe_objs)); auto|]. intros.
      apply frefines_fail_bind_l.
  Qed.

  Theorem phi_elim_correct_body args m :
    frefines_id (mir_fun T e eqb fn f args m sp) (mir_fun T e eqb fn f' args m sp).
  Proof.
    unfold mir_fun. rewrite pe_objs, pe_params, pe_entry.
    apply fr_same; intros m1. apply fr_same; intros rs.
    eapply fr_l; [apply src_iter|]. unfold srcPhi. cbv beta iota zeta.
    destruct (PositiveMap.find (mf_entry f) fb) as [b|] eqn:Eb; cbn [of_opt];
      [|unfold frefines; rewrite bind_bind; apply frefines_fail_bind_l].
    unfold frefines. rewrite bind_ret_l, (proj1 Hpre b Eb), phi_move_nil, !bind_ret_l. cbv beta iota.
    change (run_cfg (mir_block T e eqb fn f' sp) (mf_entry f) (mkMS rs (fun _ => None) m1))
      with (ITree.iter tgtF (mf_entry f, mf_entry f, mkMS (R := preg T) rs (fun _ => None) m1)).
    eapply (frefines_iter_n1 _ _ II eq P rot tgtF).
    - intros [[c b'] s'] [[p' c'] t'] H. pose proof H as (-> & _). now apply step_ok.
    - cbn. repeat split; auto.
  Qed.
End Main.

Definition no_phis {opc R} (g : mfun opc R) : Prop :=
  forall c b, PositiveMap.find c (mf_blocks g) = Some b -> mb_phis b = [].

Lemma not_tmp0_ok T r : not_tmp0 T r = true -> r <> tmp0 T.
Proof. unfold not_tmp0; intros H ->. rewrite (proj2 (preg_eqb_spec T _ _) eq_refl) in H. discriminate. Qed.

Lemma forallb_tmp0 T l : forallb (not_tmp0 T) l = true -> ~ In (tmp0 T) l.
Proof. intros H Hin. rewrite forallb_forall in H. exact (not_tmp0_ok T _ (H _ Hin) eq_refl). Qed.

Lemma nodupb_ok T (l : list (preg T)) : nodupb T l = true -> NoDup l.
Proof.
  induction l as [|x l IH]; cbn; intros H; constructor; apply andb_prop in H as [H1 H2]; auto.
  intros Hin. apply negb_true_iff in H1. assert (existsb (preg_eqb T x) l = true) as E
    by (apply existsb_exists; exists x; split; auto; apply preg_eqb_spec; auto). congruence.
Qed.

Lemma phi_elim_ok_sound T (f : mfun (opc T) (preg T)) : phi_elim_ok T f = true -> phi_elim_pre T f.
Proof.
  unfold phi_elim_ok. intros H. apply andb_prop in H as [H1 H2]. split.
  - intros b Hb. rewrite Hb in H1. destruct (mb_phis b); [auto|discriminate].
  - intros c b Hb. rewrite forallb_forall in H2.
    specialize (H2 _ (PositiveMap.elements_correct _ _ Hb)). cbv beta iota in H2.
    repeat match type of H2 with (_ && _)%bool = true => apply andb_prop in H2 as [H2 ?] end.
    repeat split; auto using forallb_tmp0, nodupb_ok.
    + intros d args q s0 Hin Hq. repeat match goal with Hf : forallb _ (mb_phis b) = true |- _ =>
        rewrite forallb_forall in Hf; specialize (Hf _ Hin); cbv beta iota in Hf end.
      rewrite forallb_forall in *. match goal with Hf : forall x, In x args -> _ |- _ =>
        specialize (Hf _ Hq); cbv beta iota in Hf; now apply not_tmp0_ok end.
    + intros i Hi. match goal with Hf : forallb _ (mb_body b) = true |- _ =>
        rewrite forallb_forall in Hf; apply forallb_tmp0, Hf, Hi end.
Qed.

Theorem phi_elim_correct T e name (f f' : mfun (opc T) (preg T)) args m sp :
  phi_elim T f = OK f' ->
  frefines_id (mir_fun T e (preg_eqb T) name f args m sp) (mir_fun T e (preg_eqb T) name f' args m sp).
Proof.
  unfold phi_elim. destruct (phi_elim_ok T f) eqn:Hok; intros H; inversion H; subst.
  apply phi_elim_correct_body, phi_elim_ok_sound, Hok.
Qed.

Section NoPhis.
  Context (T : TargetData) (f : mfun (opc T) (preg T)).
  Local Abbreviation inv := (fun bl : PositiveMap.tree (mblock (opc T) (preg T)) =>
    forall k b, PositiveMap.find k bl = Some b -> mb_phis b = []).

  Lemma inv_add bl k v : inv bl -> mb_phis v = [] -> inv (PositiveMap.add k v bl).
  Proof.
    intros H Hv k' b. destruct (Pos.eq_dec k' k) as [->|Hne].
    - rewrite PositiveMap.gss; congruence.
    - rewrite PositiveMap.gso by auto. apply H.
  Qed.

  Lemma inv_lower bl nx p s j bl' nx' s' : inv bl -> lower_edge T f bl nx p s j = (bl', nx', s') -> inv bl'.
  Proof.
    intros H E. unfold lower_edge in E.
    destruct (PositiveMap.find s (mf_blocks f)) as [sb|]; [|inversion E; subst; auto].
    destruct (mb_phis sb); [inversion E; subst; auto|]. destruct j.
    - destruct (PositiveMap.find p bl); inversion E; subst; [apply inv_add|]; auto.
    - inversion E; subst. apply inv_add; auto.
  Qed.

  Lemma inv_stp todo : forall bl nx, inv bl -> inv (fst (fold_left (stp T f) todo (bl, nx))).
  Proof.
    induction todo as [|[p pb] todo IH]; intros bl nx H; cbn [fold_left]; [exact H|].
    destruct (stp T f (bl, nx) (p, pb)) as [bl1 nx1] eqn:Es. apply IH.
    unfold stp in Es. destruct (mb_term pb).
    - inversion Es; subst; auto.
    - destruct (lower_edge T f bl nx p b true) as [[bl2 nx2] s2] eqn:E. inversion Es; subst.
      eapply inv_lower; eauto.
    - destruct (lower_edge T f bl nx p bt false) as [[bl2 nx2] s2] eqn:E1.
      destruct (lower_edge T f bl2 nx2 p bf false) as [[bl3 nx3] s3] eqn:E2.
      assert (inv bl3) by (eapply inv_lower; [eapply inv_lower|]; eauto).
      destruct (PositiveMap.find p bl3); inversion Es; subst; [apply inv_add|]; auto.
    - inversion Es; subst; auto.
    - inversion Es; subst; auto.
  Qed.

  Lemma phi_elim_core_no_phis : no_phis (phi_elim_core T f).
  Proof.
    unfold no_phis. rewrite phi_elim_blocks_eq. apply inv_stp.
    intros k b. unfold PositiveMap.map. rewrite PositiveMap.gmapi.
    destruct (PositiveMap.find k (mf_blocks f)); cbn; intros H; inversion H; reflexivity.
  Qed.

  Theorem phi_elim_no_phis f' : phi_elim T f = OK f' -> no_phis f'.
  Proof.
    unfold phi_elim. destruct (phi_elim_ok T f); intros H; inversion H; subst. apply phi_elim_core_no_phis.
  Qed.
End NoPhis.
