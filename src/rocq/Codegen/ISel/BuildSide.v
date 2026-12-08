(** * P2 side conditions: what [supported p = true] and [build] give the simulation
    ([ISel/Buildproof5.v] assumes these as hypotheses). *)

From Stdlib Require Import ZArith List String Bool PArith Lia Permutation.
From Stdlib Require Import FSets.FMapPositive.
From Vellvm Require Import Syntax.LLVMAst Syntax.AstLib Syntax.CFG Syntax.DynamicTypes
  Syntax.RawIdMaps Syntax.ScopeTheory.
From Vellvm.Codegen Require Import Lib.Res Sem.FunSem IR.SDag Source.Supported ISel.Build
  ISel.Buildproof ISel.Buildproof2.
Import ListNotations.

(** ** Generic facts *)

Ltac andb := repeat match goal with
  | H : (_ && _)%bool = true |- _ => apply andb_true_iff in H; destruct H
  end.

Lemma mem_raw_in a l : mem_raw a l = true <-> In a l.
Proof.
  unfold mem_raw. rewrite existsb_exists. split.
  - intros (y & Hy & E). apply raw_eqb_eq in E. now subst.
  - intros H. exists a. split; auto. now apply raw_eqb_eq.
Qed.

Lemma nodup_raw_NoDup l : nodup_raw l = true -> NoDup l.
Proof.
  induction l as [|a l IH]; cbn; intros H; constructor; andb; auto.
  intros Hin. apply mem_raw_in in Hin. rewrite Hin in H. discriminate.
Qed.

Lemma lookup_raw_in {A} x (l : list (raw_id * A)) r : lookup_raw x l = Some r -> In (x, r) l.
Proof.
  induction l as [|[y v] l IH]; [discriminate|]. rewrite lookup_raw_cons.
  destruct (raw_eqb x y) eqn:E; intros H.
  - apply raw_eqb_eq in E; subst. injection H as ->. now left.
  - right; auto.
Qed.

Lemma lookup_raw_nodup {A} x (l : list (raw_id * A)) r :
  NoDup (map fst l) -> In (x, r) l -> lookup_raw x l = Some r.
Proof.
  induction l as [|[y v] l IH]; [contradiction|]. cbn [map fst].
  intros Hn Hin. apply NoDup_cons_iff in Hn as [Hn1 Hn2]. rewrite lookup_raw_cons.
  destruct (raw_eqb x y) eqn:E.
  - apply raw_eqb_eq in E; subst. destruct Hin as [[= ->]|Hin]; auto.
    exfalso. apply Hn1. now apply (in_map fst) in Hin.
  - destruct Hin as [[= -> ->]|Hin]; auto. apply raw_eqb_neq in E. congruence.
Qed.

Lemma find_ty_lookup lty x : find_ty lty x = lookup_raw x lty.
Proof. reflexivity. Qed.

Lemma number_fold {A} (l : list A) : forall n acc,
  fold_left (fun '(n, acc) x => (Pos.succ n, acc ++ [(x, n)])) l (n, acc) =
  (fst (fold_left (fun '(n, acc) x => (Pos.succ n, acc ++ [(x, n)])) l (n, [])),
   acc ++ snd (fold_left (fun '(n, acc) x => (Pos.succ n, acc ++ [(x, n)])) l (n, []))).
Proof.
  induction l as [|x l IH]; intros n acc; cbn [fold_left]; [now rewrite app_nil_r|].
  rewrite IH, (IH _ [(x, n)]). cbn [fst snd]. now rewrite app_assoc.
Qed.

Lemma number_nil {A} s : number s (@nil A) = [].
Proof. reflexivity. Qed.

Lemma number_cons {A} s (x : A) l : number s (x :: l) = (x, s) :: number (Pos.succ s) l.
Proof. unfold number. cbn [fold_left]. rewrite number_fold. reflexivity. Qed.

Lemma number_fst {A} (l : list A) : forall s, map fst (number s l) = l.
Proof. induction l; intros s; [reflexivity|]. rewrite number_cons. cbn. now rewrite IHl. Qed.

Lemma number_range {A} (l : list A) : forall s x r, In (x, r) (number s l) ->
  (Pos.to_nat s <= Pos.to_nat r < Pos.to_nat s + List.length l)%nat.
Proof.
  induction l as [|y l IH]; intros s x r H; [contradiction|]. rewrite number_cons in H.
  destruct H as [[= -> ->]|H]; cbn; [lia|]. apply IH in H. rewrite Pos2Nat.inj_succ in H. lia.
Qed.

Lemma number_lookup_inj (l : list raw_id) : forall s x y r,
  lookup_raw x (number s l) = Some r -> lookup_raw y (number s l) = Some r -> x = y.
Proof.
  induction l as [|a l IH]; intros s x y r Hx Hy; [discriminate|].
  rewrite number_cons, lookup_raw_cons in Hx, Hy.
  destruct (raw_eqb x a) eqn:Ex, (raw_eqb y a) eqn:Ey.
  - apply raw_eqb_eq in Ex, Ey. congruence.
  - injection Hx as <-. apply lookup_raw_in, number_range in Hy. rewrite Pos2Nat.inj_succ in Hy. lia.
  - injection Hy as <-. apply lookup_raw_in, number_range in Hx. rewrite Pos2Nat.inj_succ in Hx. lia.
  - eauto.
Qed.

Lemma bid_of_inj (l : list raw_id) s a b x :
  bid_of (number s l) a = OK x -> bid_of (number s l) b = OK x -> a = b.
Proof.
  unfold bid_of. destruct (lookup_raw a _) eqn:Ha, (lookup_raw b _) eqn:Hb; try discriminate.
  intros H1 H2. apply ok_inj in H1, H2. subst. eapply number_lookup_inj; eauto.
Qed.

(** Folds in [res] that stop at the first error. *)
Lemma fold_res_err {A B} (f : res A -> B -> res A) :
  (forall s x, exists s', f (inl s) x = inl s') -> forall l s a, fold_left f l (inl s) <> OK a.
Proof.
  intros Hf l. induction l as [|x l IH]; intros s a; cbn; [discriminate|].
  destruct (Hf s x) as [s' ->]. apply IH.
Qed.

Lemma fold_res_ind {A B} (f : res A -> B -> res A) (P : list B -> A -> Prop) (l0 : list B) :
  (forall s x, exists s', f (inl s) x = inl s') ->
  (forall pre x suf a a', pre ++ x :: suf = l0 -> P pre a -> f (OK a) x = OK a' -> P (pre ++ [x]) a') ->
  forall l pre a0 a, pre ++ l = l0 -> P pre a0 -> fold_left f l (OK a0) = OK a -> P l0 a.
Proof.
  intros He Hs l. induction l as [|x l IH]; intros pre a0 a Hl HP H.
  - cbn in H. apply ok_inj in H. subst. now rewrite app_nil_r.
  - cbn in H. destruct (f (OK a0) x) as [s|a1] eqn:E.
    + exfalso. eapply fold_res_err; eauto.
    + apply (IH (pre ++ [x]) a1); auto.
      * now rewrite <- app_assoc.
      * eapply Hs; eauto.
Qed.

Lemma nth_error_combine {A B} (a : list A) (b : list B) : forall k,
  nth_error (combine a b) k =
  match nth_error a k, nth_error b k with Some x, Some y => Some (x, y) | _, _ => None end.
Proof.
  revert b. induction a as [|x a IH]; intros [|y b] [|k]; cbn; auto.
  destruct (nth_error a k); auto.
Qed.

Lemma fst_combine_prefix {A B} (a : list A) (b : list B) :
  map fst (combine a b) ++ skipn (List.length b) a = a.
Proof.
  revert b. induction a as [|x a IH]; intros [|y b]; cbn; auto. now rewrite IH.
Qed.

Lemma NoDup_mid {A} (p s q : list A) : NoDup (p ++ s ++ q) -> NoDup (p ++ q).
Proof.
  intros H. apply (Permutation_NoDup (l' := (p ++ q) ++ s)) in H.
  - now apply NoDup_app_remove_r in H.
  - rewrite <- app_assoc. apply Permutation_app_head, Permutation_app_comm.
Qed.

Lemma NoDup_map_mid {A B} (g : A -> B) pre x suf y :
  NoDup (map g (pre ++ x :: suf)) -> In y pre -> g y <> g x.
Proof.
  rewrite map_app. cbn. intros H Hy E. apply NoDup_remove_2 in H. apply H.
  apply in_or_app. left. rewrite <- E. now apply in_map.
Qed.

Lemma Forall2_in_combine {A B} (R : A -> B -> Prop) l1 l2 x :
  Forall2 R l1 l2 -> In x l1 -> exists y, In (x, y) (combine l1 l2) /\ R x y.
Proof.
  induction 1 as [|a b l1 l2 Hab _ IH]; [contradiction|]. intros [<-|H].
  - exists b. split; [now left|exact Hab].
  - destruct (IH H) as (y & Hy & Ry). exists y. split; [now right|exact Ry].
Qed.

(** ** Names used by the function and program layers *)

Definition funs_of (p : CFG.mcfg dtyp) := number 1 (map (fun d => dc_name (df_prototype d)) (m_definitions p)).
Definition defs_of (p : CFG.mcfg dtyp) := map (fun d => (dc_name (df_prototype d), List.length (df_args d))) (m_definitions p).
Definition vr_of (df : definition dtyp (cfg dtyp)) := number 1 (locals_of (df_args df) (df_instrs df)).
Definition blks_of (df : definition dtyp (cfg dtyp)) := number 1 (map blk_id (CFG.blks (df_instrs df))).
Definition lty_of p (df : definition dtyp (cfg dtyp)) :=
  local_tys (param_tys (call_sites p) (dc_name (df_prototype df))) (df_args df) (df_instrs df).

Lemma supported_inv p : supported p = true ->
  nodup_raw (map fst (defs_of p)) = true /\
  forallb (fun '(f, ts) => same_tys ts (param_tys (call_sites p) f)) (real_sites p) = true /\
  forall df, In df (m_definitions p) ->
    sup_cfg (defs_of p) (param_tys (call_sites p) (dc_name (df_prototype df))) (df_args df) (df_instrs df) = true.
Proof.
  unfold supported. cbv zeta. intros H. andb. split; [assumption|]. split; [assumption|].
  intros df Hdf.
  match goal with H : forallb (fun d => _) (m_definitions p) = true |- _ =>
    eapply forallb_forall in H; [|exact Hdf] end.
  cbv beta in *. andb. assumption.
Qed.

Lemma supported_args8 p df : supported p = true -> In df (m_definitions p) ->
  (List.length (df_args df) <= 8)%nat.
Proof.
  unfold supported. cbv zeta. intros H Hdf. andb.
  match goal with H : forallb (fun d => _) (m_definitions p) = true |- _ =>
    eapply forallb_forall in H; [|exact Hdf] end.
  cbv beta in *. andb. now apply Nat.leb_le.
Qed.

(** (D) *)
Lemma names_nodup p : supported p = true -> NoDup (map (fun d => dc_name (df_prototype d)) (m_definitions p)).
Proof.
  intros H. apply supported_inv in H as [H _]. apply nodup_raw_NoDup in H.
  unfold defs_of in H. now rewrite map_map in H.
Qed.

Section Prog.
  Context {opc : Type}.

  Lemma find_fold_notin (rest : list ((raw_id * fname) * (sfun opc * list (bid * string)))) :
    forall (m : PositiveMap.t (sfun opc)) k, (forall x r y, In ((x, r), y) rest -> r <> k) ->
    PositiveMap.find k (fold_left (fun m '((_, fn), (f, _)) => PositiveMap.add fn f m) rest m) =
    PositiveMap.find k m.
  Proof.
    induction rest as [|[[x r] [f n]] rest IH]; intros m k H; [reflexivity|].
    cbn [fold_left]. rewrite IH.
    - apply PositiveMap.gso. intros ->. eapply H; [now left|reflexivity].
    - intros. eapply H. right. eassumption.
  Qed.

  Lemma prog_find (R : definition dtyp (cfg dtyp) -> sfun opc * list (bid * string) -> Prop) defs fs :
    Forall2 R defs fs -> forall s m, NoDup (map (fun d => dc_name (df_prototype d)) defs) ->
    forall df, In df defs -> exists fn y,
      lookup_raw (dc_name (df_prototype df)) (number s (map (fun d => dc_name (df_prototype d)) defs)) = Some fn /\
      PositiveMap.find fn (fold_left (fun m '((_, fn), (f, _)) => PositiveMap.add fn f m)
        (combine (number s (map (fun d => dc_name (df_prototype d)) defs)) fs) m) = Some (fst y) /\
      R df y.
  Proof.
    induction 1 as [|d [f n] defs fs Hd _ IH]; intros s m Hn df Hin; [contradiction|].
    cbn [map] in Hn |- *. apply NoDup_cons_iff in Hn as [Hn1 Hn2].
    rewrite number_cons. cbn [combine fold_left].
    destruct Hin as [<-|Hin].
    - exists s, (f, n). rewrite lookup_raw_cons, (proj2 (raw_eqb_eq _ _) eq_refl).
      split; [reflexivity|]. split; [|exact Hd].
      rewrite find_fold_notin; [apply PositiveMap.gss|].
      intros x r y Hy E. apply in_combine_l, number_range in Hy. subst r.
      rewrite Pos2Nat.inj_succ in Hy. lia.
    - destruct (IH (Pos.succ s) (PositiveMap.add s f m) Hn2 df Hin) as (fn & y & H1 & H2 & H3).
      exists fn, y. split; [|split; assumption].
      rewrite lookup_raw_cons. destruct (raw_eqb _ _) eqn:E; [|exact H1].
      apply raw_eqb_eq in E. exfalso. apply Hn1. rewrite <- E. now apply (in_map (fun d => dc_name (df_prototype d))).
  Qed.

  (** (A) *)
  Lemma build_ok_funs p sdp nm : @build opc p = OK (sdp, nm) ->
    supported p = true /\ forall df, In df (m_definitions p) -> exists fn sf nms,
      lookup_raw (dc_name (df_prototype df)) (funs_of p) = Some fn /\
      PositiveMap.find fn sdp = Some sf /\ build_fun (funs_of p) df = OK (sf, nms).
  Proof.
    unfold build. destruct (supported p) eqn:Hs; [|discriminate]. cbn [negb]. cbv zeta. intros H.
    apply res_bind_ok in H as (fs & Hfs & H). apply ok_inj in H. injection H as <- <-.
    split; [reflexivity|]. intros df Hdf. apply res_map_ok in Hfs.
    destruct (prog_find _ _ _ Hfs 1 (PositiveMap.empty _) (names_nodup p Hs) df Hdf) as (fn & [sf nms] & H1 & H2 & H3).
    exists fn, sf, nms. split; [exact H1|]. split; [exact H2|exact H3].
  Qed.
End Prog.

(** (B) *)
Lemma fname_of_def p entry main : fname_of p entry = Some main ->
  exists df, In df (m_definitions p) /\ dc_name (df_prototype df) = entry.
Proof.
  unfold fname_of. intros H. apply lookup_raw_in, (in_map fst) in H. rewrite number_fst in H.
  apply in_map_iff in H as (df & E & H). eauto.
Qed.

(** (C) *)
Lemma arity_of_def p f n : arity_of (defs_of p) f = Some n ->
  exists df, In df (m_definitions p) /\ dc_name (df_prototype df) = f /\ List.length (df_args df) = n.
Proof.
  unfold arity_of. destruct (find _ _) as [[g k]|] eqn:Hf; [|discriminate]. cbn. intros [= <-].
  apply find_some in Hf as [Hin E]. apply raw_eqb_eq in E. subst g.
  unfold defs_of in Hin. apply in_map_iff in Hin as (df & [= <- <-] & Hdf). eauto.
Qed.

Lemma fold_res_ind0 {A B} (f : res A -> B -> res A) (P : list B -> A -> Prop) l a0 a :
  fold_left f l (OK a0) = OK a ->
  (forall s x, exists s', f (inl s) x = inl s') ->
  (forall pre x suf a a', pre ++ x :: suf = l -> P pre a -> f (OK a) x = OK a' -> P (pre ++ [x]) a') ->
  P [] a0 -> P l a.
Proof. intros H He Hs H0. eapply fold_res_ind; eauto. reflexivity. Qed.

Lemma NoDup_disj {A} (l l' : list A) x : NoDup (l ++ l') -> In x l -> In x l' -> False.
Proof.
  induction l as [|a l IH]; [contradiction|]. cbn. intros Hn [<-|Hx] Hx'.
  - apply NoDup_cons_iff in Hn as [Hn _]. apply Hn, in_or_app. now right.
  - apply NoDup_cons_iff in Hn as [_ Hn]. eauto.
Qed.

Lemma length_number {A} (l : list A) s : List.length (number s l) = List.length l.
Proof. rewrite <- (number_fst l s) at 2. now rewrite length_map. Qed.

Lemma vreg_of_lookup vr x r : vreg_of vr x = OK r -> lookup_raw x vr = Some r.
Proof. unfold vreg_of. destruct (lookup_raw x vr); [intros H; apply ok_inj in H; congruence|discriminate]. Qed.

(** ** One supported CFG *)
Section Cfg.
  Context (defs : list (function_id * nat)) (ptys : list dtyp) (args : list raw_id) (c : cfg dtyp).
  Local Abbreviation lty := (local_tys ptys args c).
  Hypothesis Hsup : sup_cfg defs ptys args c = true.

  Lemma cfg_top : NoDup (map blk_id (CFG.blks c)) /\ In (init c) (map blk_id (CFG.blks c)) /\
    NoDup (args ++ map fst (body_tys c)).
  Proof.
    pose proof Hsup as H. unfold sup_cfg in H. cbv zeta in H. andb.
    split; [now apply nodup_raw_NoDup|]. split; [now apply mem_raw_in|]. now apply nodup_raw_NoDup.
  Qed.

  Lemma cfg_blk b : In b (CFG.blks c) ->
    (raw_eqb (blk_id b) (init c) = true -> blk_phis b = []) /\
    forallb (sup_instr defs lty (raw_eqb (blk_id b) (init c))) (blk_code b) = true /\
    sup_term lty (map blk_id (CFG.blks c)) (snd (fst (blk_term b))) = true /\
    (forall x fl t pargs md, In (x, Phi fl t pargs, md) (blk_phis b) ->
       forallb (fun '(_, ex) => op_is lty t ex) pargs = true).
  Proof.
    intros Hb. pose proof Hsup as H. unfold sup_cfg in H. cbv zeta in H. andb.
    match goal with H : forallb (fun b => _) (CFG.blks c) = true |- _ =>
      eapply forallb_forall in H; [|exact Hb] end.
    cbv beta in *. andb. split; [|split; [assumption|split]].
    - intros E. rewrite E in *. cbn in *. destruct (blk_phis b); [reflexivity|discriminate].
    - destruct (blk_term b) as [[? t] ?]. assumption.
    - intros x fl t pargs md Hin.
      match goal with H : forallb _ (blk_phis b) = true |- _ =>
        eapply forallb_forall in H; [|exact Hin] end.
      cbv beta iota in *. andb. apply forallb_forall. intros [q e] He.
      match goal with H : forallb _ pargs = true |- _ =>
        eapply forallb_forall in H; [|exact He] end.
      cbv beta iota in *. andb. assumption.
  Qed.

  Lemma lty_nodup : NoDup (map fst lty).
  Proof.
    unfold local_tys. rewrite map_app. destruct cfg_top as (_ & _ & H).
    rewrite <- (fst_combine_prefix args ptys), <- app_assoc in H. now apply NoDup_mid in H.
  Qed.

  Lemma lty_body x t : In (x, t) (body_tys c) -> find_ty lty x = Some t.
  Proof.
    intros H. rewrite find_ty_lookup. apply lookup_raw_nodup; [apply lty_nodup|].
    unfold local_tys. apply in_or_app. now right.
  Qed.

  Lemma body_phi b x fl t pargs md : In b (CFG.blks c) -> In (x, Phi fl t pargs, md) (blk_phis b) ->
    In (x, t) (body_tys c).
  Proof.
    intros Hb Hp. unfold body_tys. apply in_flat_map. exists b. split; auto.
    apply in_or_app. left. apply in_map_iff. exists (x, Phi fl t pargs, md). auto.
  Qed.

  Lemma defs_typed_of b i : In b (CFG.blks c) -> In i (blk_code b) -> defs_typed lty i.
  Proof.
    intros Hb Hi x t H. apply lty_body. unfold body_tys. apply in_flat_map. exists b. split; auto.
    apply in_or_app. right. apply in_flat_map. eauto.
  Qed.

  Lemma param_ty k x t : nth_error args k = Some x -> find_ty lty x = Some t -> nth_error ptys k = Some t.
  Proof.
    intros Hk Hf. rewrite find_ty_lookup in Hf. apply lookup_raw_in in Hf. unfold local_tys in Hf.
    destruct cfg_top as (_ & _ & Hn).
    apply in_app_or in Hf as [Hf|Hf].
    - apply In_nth_error in Hf as [k' Hk']. rewrite nth_error_combine in Hk'.
      destruct (nth_error args k') eqn:E1, (nth_error ptys k') eqn:E2; try discriminate.
      injection Hk' as -> ->.
      assert (k = k') as ->; [|assumption].
      apply NoDup_app_remove_r in Hn. eapply (proj1 (NoDup_nth_error args)); [exact Hn| |congruence].
      apply nth_error_Some. congruence.
    - exfalso. apply (in_map fst) in Hf. apply nth_error_In in Hk. eapply NoDup_disj; eauto.
  Qed.
End Cfg.

Lemma sup_instr_noalloca defs lty i : is_alloca i = true -> sup_instr defs lty false i = false.
Proof. destruct i as [[[x|x] ins] md]; destruct ins; cbn; congruence. Qed.

Lemma count_al_zero defs lty code : forallb (sup_instr defs lty false) code = true -> count_al code = O.
Proof.
  induction code as [|i code IH]; cbn [forallb]; intros H; [reflexivity|]. andb.
  rewrite count_al_cons, IH by assumption.
  destruct (is_alloca i) eqn:E; [|reflexivity]. rewrite sup_instr_noalloca in H; congruence.
Qed.

Lemma build_code_nobj {opc} funs vr code : forall (s : @bst opc) nobj s' nobj',
  build_code funs vr s nobj code = OK (s', nobj') -> nobj' = (nobj + count_al code)%nat.
Proof.
  induction code as [|i code IH]; intros s nobj s' nobj' H; cbn [build_code] in H.
  - apply ok_inj in H. injection H as _ <-. unfold count_al. cbn. lia.
  - apply res_bind_ok in H as ([s1 n1] & H1 & H). apply build_instr_nobj in H1. apply IH in H.
    rewrite count_al_cons. destruct (is_alloca i); subst; lia.
Qed.

Lemma build_block_nobj {opc} funs vr blks consts phis nobj b (sb : sblock opc) nobj' :
  build_block funs vr blks consts phis nobj b = OK (sb, nobj') -> nobj' = (nobj + count_al (blk_code b))%nat.
Proof.
  unfold build_block. intros H. apply res_bind_ok in H as (me & _ & H).
  apply res_bind_ok in H as ([s1 n1] & Hc & H). destruct (blk_term b) as [[? t] ?].
  apply res_bind_ok in H as ([s2 t2] & _ & H). apply ok_inj in H. injection H as _ <-.
  eapply build_code_nobj; eauto.
Qed.

Lemma count_zero (L : list (block dtyp)) : (forall b, In b L -> count_al (blk_code b) = O) ->
  List.length (filter is_alloca (flat_map blk_code L)) = O.
Proof.
  induction L as [|b L IH]; intros H; [reflexivity|]. cbn [flat_map].
  rewrite filter_app, length_app, IH by (intros; apply H; now right).
  pose proof (H b (or_introl eq_refl)) as Hb. unfold count_al in Hb. lia.
Qed.

Lemma count_sum (L : list (block dtyp)) b0 : NoDup (map blk_id L) ->
  (forall b, In b L -> blk_id b <> blk_id b0 -> count_al (blk_code b) = O) -> In b0 L ->
  List.length (filter is_alloca (flat_map blk_code L)) = count_al (blk_code b0).
Proof.
  induction L as [|b L IH]; intros Hn H Hin; [contradiction|]. cbn [flat_map map] in *.
  apply NoDup_cons_iff in Hn as [Hn1 Hn2]. rewrite filter_app, length_app.
  destruct Hin as [<-|Hin].
  - rewrite count_zero; [unfold count_al; lia|]. intros b' Hb. apply H; [now right|].
    intros E. apply Hn1. rewrite <- E. now apply in_map.
  - rewrite IH by (auto; intros; apply H; auto; now right).
    assert (blk_id b <> blk_id b0) as E by (intros E; apply Hn1; rewrite E; now apply in_map).
    pose proof (H b (or_introl eq_refl) E) as Hb. unfold count_al in Hb. lia.
Qed.

Lemma count_allocas_al c : count_allocas c = List.length (filter is_alloca (flat_map blk_code (CFG.blks c))).
Proof. reflexivity. Qed.

(** ** φ operands *)

(** Constant vregs so far: distinct, in [[n0, n)]. *)
Definition cinv (n0 : positive) (K : list (bid * vreg * Z)) (n : positive) : Prop :=
  NoDup (map cvr K) /\ (forall q, In q K -> (n0 <= cvr q < n)%positive) /\ (n0 <= n)%positive.

Lemma cinv_add n0 K n pb z : cinv n0 K n -> cinv n0 (K ++ [(pb, n, z)]) (Pos.succ n).
Proof.
  intros (H1 & H2 & H3). split; [|split].
  - rewrite map_app. cbn. eapply Permutation_NoDup; [apply Permutation_app_comm|]. cbn.
    constructor; auto. intros Hin. apply in_map_iff in Hin as (q & E & Hq). apply H2 in Hq. lia.
  - intros q Hq. apply in_app_or in Hq as [Hq|[<-|[]]]; [apply H2 in Hq; lia|cbn; lia].
  - lia.
Qed.

Lemma arg_match_mono vr blks K K' a en : incl K K' -> arg_match vr blks K a en -> arg_match vr blks K' a en.
Proof.
  destruct a, en. unfold arg_match. intros Hi [H1 [H2|(n & H3 & H4)]]; split; auto. right; eauto.
Qed.

Lemma phi_match_mono lty vr blks K K' ph pe :
  incl K K' -> phi_match lty vr blks K ph pe -> phi_match lty vr blks K' ph pe.
Proof.
  destruct ph as [[x [fl t args]] md], pe as [r ents]. unfold phi_match.
  intros Hi (H1 & H2 & H3 & H4). repeat split; auto.
  eapply Forall2_impl; [|exact H2]. intros. eapply arg_match_mono; eauto.
Qed.

Lemma build_phis_ok lty vr blks n0 C b n ps cs n' :
  build_phis vr blks n b = OK (ps, cs, n') -> cinv n0 C n ->
  (forall x fl t pargs md, In (x, Phi fl t pargs, md) (blk_phis b) ->
     find_ty lty x = Some t /\ forallb (fun '(_, ex) => op_is lty t ex) pargs = true) ->
  Forall2 (phi_match lty vr blks (C ++ cs)) (blk_phis b) ps /\ cinv n0 (C ++ cs) n'.
Proof.
  unfold build_phis. intros H Hc Hst.
  refine (fold_res_ind0 _ (fun pre '(ps, cs, n') =>
    Forall2 (phi_match lty vr blks (C ++ cs)) pre ps /\ cinv n0 (C ++ cs) n') _ _ _ H _ _ _).
  - intros s [[x [fl t pargs]] md]. eexists. reflexivity.
  - intros pre [[x [fl t pargs]] md] suf [[phs k] m] a' Hpre [HF HC] Hs.
    assert (Hin : In (x, Phi fl t pargs, md) (blk_phis b)) by (rewrite <- Hpre; apply in_elt).
    destruct (Hst _ _ _ _ _ Hin) as [Ht Hop].
    cbv beta iota in Hs.
    apply res_bind_ok in Hs as (a1 & E & Hs). apply ok_inj in E. subst a1. cbv beta iota in Hs.
    apply res_bind_ok in Hs as (r & Hr & Hs). apply vreg_of_lookup in Hr.
    apply res_bind_ok in Hs as ([[ents k'] m'] & Hf & Hs). cbv beta iota in Hs.
    apply ok_inj in Hs. subst a'.
    assert (G : Forall2 (arg_match vr blks (C ++ k')) pargs ents /\ cinv n0 (C ++ k') m' /\ incl k k').
    { refine (fold_res_ind0 _ (fun pre '(es, k1, q) =>
        Forall2 (arg_match vr blks (C ++ k1)) pre es /\ cinv n0 (C ++ k1) q /\ incl k k1) _ _ _ Hf _ _ _).
      + intros s [q e]. eexists. reflexivity.
      + intros pre' [q e] suf' [[es k1] q1] a2 _ (HA & HC1 & Hk1) Hs.
        cbv beta iota in Hs.
        apply res_bind_ok in Hs as (a3 & E & Hs). apply ok_inj in E. subst a3. cbv beta iota in Hs.
        apply res_bind_ok in Hs as (pb & Hpb & Hs).
        destruct e; try discriminate.
        * destruct id as [g|y]; try discriminate.
          apply res_bind_ok in Hs as (ry & Hry & Hs). apply vreg_of_lookup in Hry.
          apply ok_inj in Hs. subst a2. split; [|split; auto].
          apply Forall2_app; [exact HA|]. constructor; [|constructor]. cbn. split; [exact Hpb|].
          left. eauto.
        * apply ok_inj in Hs. subst a2. split; [|split].
          -- apply Forall2_app.
             ++ eapply Forall2_impl; [|exact HA]. intros. eapply arg_match_mono; [|eassumption].
                apply incl_app_app; [apply incl_refl|]. apply incl_appl, incl_refl.
             ++ constructor; [|constructor]. cbn. split; [exact Hpb|]. right. eexists. split; [reflexivity|].
                apply in_or_app. right. apply in_or_app. right. now left.
          -- rewrite app_assoc. now apply cinv_add.
          -- intros z Hz. apply in_or_app. left. now apply Hk1.
      + split; [constructor|]. split; [exact HC|apply incl_refl]. }
    destruct G as (HA & HC' & Hk). split.
    + apply Forall2_app.
      * eapply Forall2_impl; [|exact HF]. intros. eapply phi_match_mono; [|eassumption].
        now apply incl_app_app; [apply incl_refl|].
      * constructor; [|constructor]. cbn. repeat split; auto.
    + exact HC'.
  - split; [constructor|]. now rewrite app_nil_r.
Qed.

Lemma Forall2_nth_l {A B} (R : A -> B -> Prop) l1 l2 : Forall2 R l1 l2 ->
  forall k x, nth_error l1 k = Some x -> exists y, nth_error l2 k = Some y /\ R x y.
Proof.
  induction 1 as [|a b l1 l2 Hab _ IH]; intros [|k] x H; cbn in H; try discriminate.
  - injection H as <-. eauto.
  - cbn. eauto.
Qed.

Lemma call_same_tys p df b iid t f args anns md :
  supported p = true -> In df (m_definitions p) -> In b (CFG.blks (df_instrs df)) ->
  In (iid, INSTR_Call (t, EXP_Ident (ID_Global f)) args anns [], md) (blk_code b) ->
  same_tys (map (fun '((t, _), _) => t) args) (param_tys (call_sites p) f) = true.
Proof.
  intros Hs Hdf Hb Hi. destruct (supported_inv p Hs) as (_ & Hsites & _).
  assert (Hin : In (f, map (fun '((t, _), _) => t) args) (real_sites p)).
  { unfold real_sites. apply in_flat_map. exists df. split; auto.
    apply in_flat_map. exists b. split; auto. apply in_flat_map. eexists. split; [exact Hi|]. now left. }
  eapply forallb_forall in Hsites; [|exact Hin]. exact Hsites.
Qed.

(** Decomposes [build_fun]: [sf] becomes the record it builds. *)
Ltac bf H :=
  unfold build_fun in H; cbv zeta in H;
  apply res_bind_ok in H as ([[?phis ?consts] ?next] & ?Hph & H); cbv beta iota in H;
  apply res_bind_ok in H as ([?bs ?nobjf] & ?Hbs & H); cbv beta iota in H;
  apply res_bind_ok in H as (?params & ?Hpar & H);
  apply res_bind_ok in H as (?ent & ?Hent & H);
  apply ok_inj in H; injection H as ?Esf _; subst.

(** ** Per function *)
Section Fun.
  Context {opc : Type}.

  (** (E1) *)
  Lemma build_vr_inj p df (sf : sfun opc) nms :
    supported p = true -> In df (m_definitions p) -> build_fun (funs_of p) df = OK (sf, nms) ->
    forall x y r, lookup_raw x (vr_of df) = Some r -> lookup_raw y (vr_of df) = Some r -> x = y.
  Proof. intros _ _ _. apply number_lookup_inj. Qed.

  (** (E2) *)
  Lemma build_bid_inj p df (sf : sfun opc) nms :
    supported p = true -> In df (m_definitions p) -> build_fun (funs_of p) df = OK (sf, nms) ->
    forall a b x, bid_of (blks_of df) a = OK x -> bid_of (blks_of df) b = OK x -> a = b.
  Proof. intros _ _ _. apply bid_of_inj. Qed.

  (** (E3) *)
  Lemma build_entry p df (sf : sfun opc) nms :
    supported p = true -> In df (m_definitions p) -> build_fun (funs_of p) df = OK (sf, nms) ->
    bid_of (blks_of df) (init (df_instrs df)) = OK (sf_entry sf).
  Proof. intros _ _ H. bf H. exact Hent. Qed.

  (** (E4) *)
  Lemma build_objs p df (sf : sfun opc) nms :
    supported p = true -> In df (m_definitions p) -> build_fun (funs_of p) df = OK (sf, nms) ->
    sf_objs sf = repeat {| fo_size := 8; fo_align := 8 |} (count_allocas (df_instrs df)).
  Proof. intros _ _ H. bf H. reflexivity. Qed.

  (** (E5) *)
  Lemma build_params p df (sf : sfun opc) nms :
    supported p = true -> In df (m_definitions p) -> build_fun (funs_of p) df = OK (sf, nms) ->
    NoDup (df_args df) /\ List.length (sf_params sf) = List.length (df_args df) /\
    forall k x, nth_error (df_args df) k = Some x ->
      exists r, nth_error (sf_params sf) k = Some r /\ lookup_raw x (vr_of df) = Some r.
  Proof.
    intros Hs Hdf H. pose proof (proj2 (proj2 (supported_inv p Hs)) df Hdf) as Hsup.
    destruct (cfg_top _ _ _ _ Hsup) as (_ & _ & Hloc). bf H. cbn [sf_params].
    apply res_map_ok in Hpar. split; [now apply NoDup_app_remove_r in Hloc|]. split.
    - symmetry. eapply Forall2_length; eauto.
    - intros k x Hk. destruct (Forall2_nth_l _ _ _ Hpar k x Hk) as (r & Hr & E).
      exists r. split; [exact Hr|]. now apply vreg_of_lookup.
  Qed.

  (** (E6) *)
  Lemma build_param_tys p df (sf : sfun opc) nms :
    supported p = true -> In df (m_definitions p) -> build_fun (funs_of p) df = OK (sf, nms) ->
    forall k x t, nth_error (df_args df) k = Some x -> find_ty (lty_of p df) x = Some t ->
      nth_error (param_tys (call_sites p) (dc_name (df_prototype df))) k = Some t.
  Proof.
    intros Hs Hdf _. pose proof (proj2 (proj2 (supported_inv p Hs)) df Hdf) as Hsup.
    intros k x t. now apply (param_ty _ _ _ _ Hsup).
  Qed.

  (** (E7) *)
  Lemma build_blocks p df (sf : sfun opc) nms :
    supported p = true -> In df (m_definitions p) -> build_fun (funs_of p) df = OK (sf, nms) ->
    exists consts, NoDup (map cvr consts) /\
      (forall q r z, In (q, r, z) consts -> forall x, lookup_raw x (vr_of df) <> Some r) /\
      forall b, In b (CFG.blks (df_instrs df)) -> exists cur sb phis nobj nobj',
        bid_of (blks_of df) (blk_id b) = OK cur /\ PositiveMap.find cur (sf_blocks sf) = Some sb /\
        build_block (funs_of p) (vr_of df) (blks_of df) consts phis nobj b = OK (sb, nobj') /\
        Forall2 (phi_match (lty_of p df) (vr_of df) (blks_of df) consts) (blk_phis b) phis /\
        (blk_id b = init (df_instrs df) -> nobj = O /\ blk_phis b = [] /\
           count_al (blk_code b) = count_allocas (df_instrs df)) /\
        (blk_id b <> init (df_instrs df) -> count_al (blk_code b) = O).
  Proof.
    intros Hs Hdf H. pose proof (proj2 (proj2 (supported_inv p Hs)) df Hdf) as Hsup.
    destruct (cfg_top _ _ _ _ Hsup) as (Hnd & Hinit & Hloc).
    unfold vr_of, blks_of, lty_of in *. bf H. cbn [sf_blocks].
    set (c := df_instrs df) in *.
    set (vr := number 1 (locals_of (df_args df) c)) in *.
    set (blks := number 1 (map blk_id (CFG.blks c))) in *.
    set (lty := local_tys (param_tys (call_sites p) (dc_name (df_prototype df))) (df_args df) c) in *.
    set (n0 := Pos.of_nat (S (List.length vr))) in *.
    assert (Hst : forall b, In b (CFG.blks c) -> forall x fl t pargs md, In (x, Phi fl t pargs, md) (blk_phis b) ->
      find_ty lty x = Some t /\ forallb (fun '(_, ex) => op_is lty t ex) pargs = true).
    { intros b Hb x fl t pargs md Hx. split.
      - eapply lty_body; [exact Hsup|]. eapply body_phi; eauto.
      - eapply (cfg_blk _ _ _ _ Hsup b Hb); eauto. }
    assert (G1 : Forall2 (fun b ps => Forall2 (phi_match lty vr blks consts) (blk_phis b) ps) (CFG.blks c) phis
                 /\ cinv n0 consts next).
    { refine (fold_res_ind0 _ (fun pre '(phis, consts, next) =>
        Forall2 (fun b ps => Forall2 (phi_match lty vr blks consts) (blk_phis b) ps) pre phis
        /\ cinv n0 consts next) _ _ _ Hph _ _ _).
      - intros s b. eexists. reflexivity.
      - intros pre b suf [[phs K] m] a' Hpre [HF HC] Hs'. cbv beta iota in Hs'.
        apply res_bind_ok in Hs' as (a1 & E & Hs'). apply ok_inj in E. subst a1. cbv beta iota in Hs'.
        apply res_bind_ok in Hs' as ([[ps cs] m'] & Hbp & Hs'). cbv beta iota in Hs'.
        apply ok_inj in Hs'. subst a'.
        assert (Hb : In b (CFG.blks c)) by (rewrite <- Hpre; apply in_elt).
        destruct (build_phis_ok lty vr blks n0 K b m ps cs m' Hbp HC (Hst b Hb)) as [HP HC'].
        split; [|exact HC']. apply Forall2_app.
        + eapply Forall2_impl; [|exact HF]. intros b0 ps0 Hb0.
          eapply Forall2_impl; [|exact Hb0]. intros. eapply phi_match_mono; [|eassumption].
          apply incl_appl, incl_refl.
        + constructor; [exact HP|constructor].
      - split; [constructor|]. split; [constructor|]. split; [intros _ []|]. lia. }
    destruct G1 as [G1 HC].
    assert (Hndc : NoDup (map (fun q => blk_id (fst q)) (combine (CFG.blks c) phis))).
    { replace (map (fun q => blk_id (fst q)) (combine (CFG.blks c) phis))
        with (map blk_id (map fst (combine (CFG.blks c) phis))) by now rewrite map_map.
      rewrite <- (fst_combine_prefix (CFG.blks c) phis), map_app in Hnd.
      eapply NoDup_app_remove_r. exact Hnd. }
    assert (G2 : (nobjf = O \/ In (init c) (map (fun q => blk_id (fst q)) (combine (CFG.blks c) phis))) /\
      forall b ps, In (b, ps) (combine (CFG.blks c) phis) -> exists cur sb nobj nobj',
        bid_of blks (blk_id b) = OK cur /\ PositiveMap.find cur bs = Some sb /\
        build_block (funs_of p) vr blks consts ps nobj b = OK (sb, nobj') /\ (blk_id b = init c -> nobj = O)).
    { refine (fold_res_ind0 _ (fun pre '(bs, n) =>
        (n = O \/ In (init c) (map (fun q => blk_id (fst q)) pre)) /\
        forall b ps, In (b, ps) pre -> exists cur sb nobj nobj',
          bid_of blks (blk_id b) = OK cur /\ PositiveMap.find cur bs = Some sb /\
          build_block (funs_of p) vr blks consts ps nobj b = OK (sb, nobj') /\ (blk_id b = init c -> nobj = O))
        _ _ _ Hbs _ _ _).
      - intros s [b ps]. eexists. reflexivity.
      - intros pre [b ps] suf [bs0 n] a' Hpre [HN HB] Hs'. cbv beta iota in Hs'.
        apply res_bind_ok in Hs' as (a1 & E & Hs'). apply ok_inj in E. subst a1. cbv beta iota in Hs'.
        apply res_bind_ok in Hs' as (me & Hme & Hs').
        apply res_bind_ok in Hs' as ([sb n'] & Hbb & Hs'). cbv beta iota in Hs'.
        apply ok_inj in Hs'. subst a'.
        assert (Hb : In b (CFG.blks c)) by (eapply in_combine_l; rewrite <- Hpre; apply in_elt).
        assert (Hdis : forall y, In y pre -> blk_id (fst y) <> blk_id b).
        { intros y Hy. apply (NoDup_map_mid (fun q => blk_id (fst q)) pre (b, ps) suf); [|exact Hy].
          rewrite Hpre. exact Hndc. }
        pose proof (build_block_nobj _ _ _ _ _ _ _ _ _ Hbb) as En.
        destruct (cfg_blk _ _ _ _ Hsup b Hb) as (_ & Hci & _ & _). fold c in Hci.
        split.
        + destruct (raw_eqb (blk_id b) (init c)) eqn:E.
          * right. apply raw_eqb_eq in E. rewrite map_app. apply in_or_app. right. now left.
          * rewrite (count_al_zero _ _ _ Hci), Nat.add_0_r in En. subst n'.
            destruct HN as [HN|HN]; [now left|]. right. rewrite map_app. apply in_or_app. now left.
        + intros b0 ps0 Hin. apply in_app_or in Hin as [Hin|[[= <- <-]|[]]].
          * destruct (HB b0 ps0 Hin) as (cur & sb0 & nb & nb' & H1 & H2 & H3 & H4).
            exists cur, sb0, nb, nb'. repeat split; auto.
            rewrite PositiveMap.gso; [exact H2|]. intros ->. apply (Hdis _ Hin). cbn.
            eapply bid_of_inj; eauto.
          * exists me, sb, n, n'. repeat split; auto.
            -- apply PositiveMap.gss.
            -- intros E. destruct HN as [HN|HN]; auto. exfalso.
               apply in_map_iff in HN as (y & Ey & Hy). apply (Hdis y Hy). congruence.
      - split; [now left|]. intros b ps []. }
    destruct G2 as [_ G2].
    exists consts. destruct HC as (HC1 & HC2 & _). split; [exact HC1|]. split.
    - intros q r z Hq x Hx. apply HC2 in Hq. change (cvr (q, r, z)) with r in Hq.
      apply lookup_raw_in, number_range in Hx.
      assert (Pos.to_nat n0 <= Pos.to_nat r)%nat by (apply Pos2Nat.inj_le; lia).
      unfold n0 in *. rewrite Nat2Pos.id in * by discriminate. unfold vr in *. rewrite length_number in *. lia.
    - intros b Hb. destruct (Forall2_in_combine _ _ _ _ G1 Hb) as (ps & Hc & HP).
      destruct (G2 b ps Hc) as (cur & sb & nb & nb' & H1 & H2 & H3 & H4).
      destruct (cfg_blk _ _ _ _ Hsup b Hb) as (Hph0 & Hci & _ & _). fold c in Hph0, Hci.
      exists cur, sb, ps, nb, nb'. repeat split; auto.
      + apply Hph0. now apply raw_eqb_eq.
      + rewrite count_allocas_al. symmetry. apply count_sum; auto.
        intros b' Hb' Ne. destruct (cfg_blk _ _ _ _ Hsup b' Hb') as (_ & Hci' & _ & _). fold c in Hci'.
        assert (Ef : raw_eqb (blk_id b') (init c) = false) by (apply raw_eqb_neq; congruence).
        rewrite Ef in Hci'. exact (count_al_zero _ _ _ Hci').
      + intros Ne. eapply count_al_zero. rewrite (proj2 (raw_eqb_neq _ _) Ne) in Hci. exact Hci.
  Qed.

  (** (E8) *)
  Lemma build_sup p df (sf : sfun opc) nms :
    supported p = true -> In df (m_definitions p) -> build_fun (funs_of p) df = OK (sf, nms) ->
    forall b, In b (CFG.blks (df_instrs df)) ->
      sup_term (lty_of p df) (map fst (blks_of df)) (snd (fst (blk_term b))) = true /\
      forall i, In i (blk_code b) ->
        sup_instr (defs_of p) (lty_of p df) (raw_eqb (blk_id b) (init (df_instrs df))) i = true /\
        defs_typed (lty_of p df) i /\
        (forall iid t f args anns md, i = (iid, INSTR_Call (t, EXP_Ident (ID_Global f)) args anns [], md) ->
           same_tys (map (fun '((t, _), _) => t) args) (param_tys (call_sites p) f) = true).
  Proof.
    intros Hs Hdf _ b Hb. pose proof (proj2 (proj2 (supported_inv p Hs)) df Hdf) as Hsup.
    destruct (cfg_blk _ _ _ _ Hsup b Hb) as (_ & Hci & Ht & _).
    unfold blks_of. rewrite number_fst. split; [exact Ht|].
    intros i Hi. split; [|split].
    - eapply forallb_forall in Hci; [exact Hci|exact Hi].
    - eapply defs_typed_of; eauto.
    - intros iid t f args anns md ->. eapply call_same_tys; eauto.
  Qed.

  (** (E9) *)
  Lemma ocfg_map_in p df (sf : sfun opc) nms :
    supported p = true -> In df (m_definitions p) -> build_fun (funs_of p) df = OK (sf, nms) ->
    forall src b, RM.find src (ocfg_map (CFG.blks (df_instrs df))) = Some b ->
      In b (CFG.blks (df_instrs df)) /\ blk_id b = src.
  Proof.
    intros _ _ _ src b H. rewrite ocfg_map_find_block in H.
    (* not [find_block_In']: it depends on [Eqdep.eq_rect_eq] *)
    apply find_some in H as [Hin Hid]. split; [exact Hin |].
    match type of Hid with context [if ?c then _ else _] => destruct c as [E | E] end;
      [exact E | discriminate].
  Qed.
End Fun.
