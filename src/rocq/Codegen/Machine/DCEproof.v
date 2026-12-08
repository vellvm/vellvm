(** * P7: correctness of dead code elimination on machine SSA. *)

From Stdlib Require Import ZArith List String Bool PArith Arith Lia Program.
From Stdlib Require Import FSets.FMapPositive MSets.MSetPositive.
From ITree Require Import ITree Eq HeterogeneousRelations.
From Vellvm Require Import Utils.rutt_cutoff.
From Vellvm.Codegen Require Import Lib.Res Lib.Refine Sem.Events Sem.Word Sem.FunSem IR.MIR Target.Desc
  Analysis.Dom Analysis.Domproof Analysis.SSA Analysis.SSAproof RegAlloc.Interface Machine.DCE.
Import ListNotations ITreeNotations.
Local Open Scope itree_scope.
Local Open Scope nat_scope.

(** ** Generic helpers *)

(** Source steps while the target stays at [Ret y]. *)
Lemma frefines_skip {D1 D2 R1 R2 S1 S2} RC RC' (RS : S1 -> S2 -> Prop) (RR : R1 -> R2 -> Prop)
  (s1 : itree (D1 +' CgE) S1) k1 (y : S2) (k2 : S2 -> itree (D2 +' CgE) R2) :
  frefines RC RC' RS s1 (Ret y) -> (forall a b, RS a b -> frefines RC RC' RR (k1 a) (k2 b)) ->
  frefines RC RC' RR (ITree.bind s1 k1) (k2 y).
Proof.
  intros H1 H2. unfold frefines in *. rewrite <- (bind_ret_l y k2). eapply ruttc_bind; eauto.
Qed.

Lemma map_map_ext {A B C} (h1 : A -> B) (h2 : B -> C) (h : A -> C) (m : PositiveMap.tree A) :
  (forall x, h2 (h1 x) = h x) -> PositiveMap.map h2 (PositiveMap.map h1 m) = PositiveMap.map h m.
Proof.
  intros E. unfold PositiveMap.map, PositiveMap.mapi. generalize xH.
  induction m as [|l IHl o r IHr]; intros i; cbn; [auto|].
  rewrite IHl, IHr. destruct o; cbn; now rewrite ?E.
Qed.

Lemma elements_map {A B} (h : A -> B) (m : PositiveMap.tree A) :
  PositiveMap.elements (PositiveMap.map h m) = map (fun '(k, v) => (k, h v)) (PositiveMap.elements m).
Proof.
  unfold PositiveMap.elements, PositiveMap.map, PositiveMap.mapi. generalize xH.
  induction m as [|l IHl o r IHr]; intros i; cbn; [auto|].
  destruct o; cbn; rewrite map_app, IHl, IHr; reflexivity.
Qed.

Lemma filter_filter {A} (p q : A -> bool) l : filter q (filter p l) = filter (fun x => p x && q x) l.
Proof.
  induction l as [|a l IH]; cbn; [auto|]. destruct (p a); cbn; [destruct (q a); cbn|]; now rewrite IH.
Qed.

Lemma nth_filter_fwd {A} (p : A -> bool) l j x :
  nth_error l j = Some x -> p x = true -> nth_error (filter p l) (List.length (filter p (firstn j l))) = Some x.
Proof.
  revert j; induction l as [|a l IH]; intros [|j]; cbn; intros H P; try discriminate.
  - injection H as ->. now rewrite P.
  - destruct (p a); cbn; auto.
Qed.

Lemma nth_filter_bwd {A} (p : A -> bool) l i x :
  nth_error (filter p l) i = Some x ->
  exists j, nth_error l j = Some x /\ p x = true /\ i = List.length (filter p (firstn j l)).
Proof.
  revert i; induction l as [|a l IH]; intros i; cbn; [destruct i; discriminate|].
  destruct (p a) eqn:Pa.
  - destruct i as [|i]; cbn; intros H.
    + injection H as <-. exists 0. auto.
    + destruct (IH _ H) as (j & ? & ? & ->). exists (S j). cbn. rewrite Pa. auto.
  - intros H. destruct (IH _ H) as (j & ? & ? & ->). exists (S j). cbn. rewrite Pa. auto.
Qed.

Lemma cnt_lt {A} (p : A -> bool) l j i x :
  nth_error l j = Some x -> p x = true -> j < i ->
  List.length (filter p (firstn j l)) < List.length (filter p (firstn i l)).
Proof.
  revert j i; induction l as [|a l IH]; intros [|j] [|i]; cbn; intros H P Hl; try discriminate; try lia.
  - injection H as ->. rewrite P. cbn. lia.
  - specialize (IH j i H P ltac:(lia)). destruct (p a); cbn; lia.
Qed.

Lemma cnt_all {A} (p : A -> bool) (l : list A) j x :
  nth_error l j = Some x -> p x = true ->
  List.length (filter p (firstn j l)) < List.length (filter p l).
Proof.
  intros H P. rewrite <- (firstn_all l) at 2. eapply cnt_lt; eauto.
  apply nth_error_Some. congruence.
Qed.

Lemma combine_seq_nth {A} (l : list A) k i x :
  In (i, x) (combine (seq k (List.length l)) l) -> exists j, i = k + j /\ nth_error l j = Some x.
Proof.
  revert k; induction l as [|a l IH]; intros k; cbn; [intros []|].
  intros [H|H].
  - injection H as <- <-. exists 0. split; [lia|auto].
  - destruct (IH _ H) as (j & -> & Hj). exists (S j). split; [lia|auto].
Qed.

Lemma nodup_pos_complete l : NoDup l -> nodup_pos l = true.
Proof.
  induction 1 as [|x l Hx _ IH]; cbn; auto. rewrite IH, andb_true_r.
  apply negb_true_iff. destruct (existsb (Pos.eqb x) l) eqn:E; auto.
  apply existsb_eqb_In in E. contradiction.
Qed.

Inductive subl {A} : list A -> list A -> Prop :=
| sl_nil : subl [] []
| sl_keep x l l' : subl l l' -> subl (x :: l) (x :: l')
| sl_drop x l l' : subl l l' -> subl l (x :: l').

Lemma subl_incl {A} (l l' : list A) : subl l l' -> incl l l'.
Proof. induction 1; intros y Hy; cbn in *; firstorder. Qed.

Lemma NoDup_subl {A} (l l' : list A) : subl l l' -> NoDup l' -> NoDup l.
Proof.
  induction 1 as [|x l l' S IH|x l l' S IH]; intros N; inversion N; subst; auto.
  constructor; auto. intros Hx. apply subl_incl in S. auto.
Qed.

Lemma subl_refl {A} (l : list A) : subl l l.
Proof. induction l; constructor; auto. Qed.

Lemma subl_app {A} (a a' b b' : list A) : subl a a' -> subl b b' -> subl (a ++ b) (a' ++ b').
Proof. induction 1; cbn; intros; try constructor; auto. Qed.

Lemma subl_app_l {A} (y l l' : list A) : subl l l' -> subl l (y ++ l').
Proof. induction y; cbn; intros; try constructor; auto. Qed.

Lemma subl_filter {A} (p : A -> bool) l : subl (filter p l) l.
Proof. induction l; cbn; [constructor|]. destruct (p a); constructor; auto. Qed.

Lemma subl_map {A B} (h : A -> B) l l' : subl l l' -> subl (map h l) (map h l').
Proof. induction 1; cbn; constructor; auto. Qed.

Lemma subl_flat_map_filter {A B} (F : A -> list B) p l : subl (flat_map F (filter p l)) (flat_map F l).
Proof.
  induction l as [|a l IH]; cbn; [constructor|].
  destruct (p a); cbn; [apply subl_app; auto using subl_refl|apply subl_app_l; auto].
Qed.

Lemma subl_flat_map_map {A A' B} (F : A' -> list B) (G : A -> list B) (h : A -> A') l :
  (forall x, subl (F (h x)) (G x)) -> subl (flat_map F (map h l)) (flat_map G l).
Proof. intros H. induction l; cbn; [constructor|]. apply subl_app; auto. Qed.

(** ** The relation between a function and its DCE'd version *)

Section Rel.
  Context {opc : Type}.
  Abbreviation mf := (mfun opc vreg).
  Abbreviation mb := (mblock opc vreg).

  Definition uses_blk (blk : mb) (v : vreg) : Prop :=
    (exists d args p, In (d, args) (mb_phis blk) /\ In (p, v) args) \/
    (exists i, In i (mb_body blk) /\ In v (instr_uses i)) \/ In v (term_uses (mb_term blk)).

  Definition Uses (f : mf) (v : vreg) : Prop :=
    exists b blk, PositiveMap.find b (mf_blocks f) = Some blk /\ uses_blk blk v.

  Definition dead (P : vreg -> Prop) (i : minstr opc vreg) : Prop :=
    match i with MOp _ d _ | MCopy d _ | MFrameAddr d _ | MSlotLoad d _ => ~ P d | _ => False end.

  Definition shrink (kp : vreg -> bool) (ki : minstr opc vreg -> bool) (blk : mb) : mb :=
    mkMBlock (filter (fun '(d, _) => kp d) (mb_phis blk)) (filter ki (mb_body blk)) (mb_term blk).

  Definition Rel (f g : mf) : Prop :=
    mf_params g = mf_params f /\ mf_objs g = mf_objs f /\ mf_nslots g = mf_nslots f /\
    mf_entry g = mf_entry f /\
    exists kp ki, mf_blocks g = PositiveMap.map (shrink kp ki) (mf_blocks f) /\
      (forall d, kp d = false -> ~ Uses g d) /\ (forall i, ki i = false -> dead (Uses g) i).

  Lemma uses_shrink kp ki blk v : uses_blk (shrink kp ki blk) v -> uses_blk blk v.
  Proof.
    unfold uses_blk, shrink; cbn.
    intros [(d & args & p & H1 & H2)|[(i & H1 & H2)|H]].
    - left. apply filter_In in H1 as [H1 _]. eauto.
    - right; left. apply filter_In in H1 as [H1 _]. eauto.
    - auto.
  Qed.

  Lemma Uses_map f g kp ki v :
    mf_blocks g = PositiveMap.map (shrink kp ki) (mf_blocks f) -> Uses g v -> Uses f v.
  Proof.
    intros Hg (b & blk & Hb & Hu). rewrite Hg, find_map in Hb.
    destruct (PositiveMap.find b (mf_blocks f)) as [blk0|] eqn:E; cbn in Hb; [|discriminate].
    injection Hb as <-. exists b, blk0. eauto using uses_shrink.
  Qed.

  Lemma dead_mono (P Q : vreg -> Prop) i : (forall v, P v -> Q v) -> dead Q i -> dead P i.
  Proof. destruct i; cbn; auto. Qed.

  Lemma fold_mono {A} (G : PositiveSet.t -> A -> PositiveSet.t) l s v :
    (forall s x, PositiveSet.In v s -> PositiveSet.In v (G s x)) -> PositiveSet.In v s ->
    PositiveSet.In v (fold_left G l s).
  Proof. revert s; induction l; cbn; auto. Qed.

  Lemma fold_in {A} (G : PositiveSet.t -> A -> PositiveSet.t) l s x v :
    (forall s x, PositiveSet.In v s -> PositiveSet.In v (G s x)) -> In x l ->
    (forall s, PositiveSet.In v (G s x)) -> PositiveSet.In v (fold_left G l s).
  Proof.
    revert s; induction l as [|a l IH]; cbn; intros s Hm Hx Hg; [contradiction|].
    destruct Hx as [<-|Hx]; [apply fold_mono; auto|auto].
  Qed.

  Lemma used_sound f v : Uses f v -> PositiveSet.In v (used_vregs f).
  Proof.
    intros (b & blk & Hb & Hu). unfold used_vregs. rewrite PositiveMap.fold_1.
    apply PositiveMap.elements_correct in Hb.
    eapply fold_in; [|exact Hb|].
    - intros s [k blk'] H. cbn. apply PositiveSet.union_spec. left.
      apply fold_mono; [intros; apply PositiveSet.union_spec; auto|].
      apply fold_mono; [intros s' [? ?] ?; apply PositiveSet.union_spec; auto|auto].
    - intros s. cbn. apply PositiveSet.union_spec.
      destruct Hu as [(d & args & p & H1 & H2)|[(i & H1 & H2)|H]].
      + left. apply fold_mono; [intros; apply PositiveSet.union_spec; auto|].
        eapply fold_in; [intros s' [? ?] ?; apply PositiveSet.union_spec; auto|exact H1|].
        intros s'. apply PositiveSet.union_spec. right. apply set_of_In, in_map_iff. exists (p, v). auto.
      + left. eapply fold_in; [intros; apply PositiveSet.union_spec; auto|exact H1|].
        intros s'. apply PositiveSet.union_spec. right. now apply set_of_In.
      + right. now apply set_of_In.
  Qed.

  Lemma dce_once_rel f : Rel f (dce_once f).
  Proof.
    do 4 (split; [reflexivity|]).
    exists (fun d => PositiveSet.mem d (used_vregs f)),
           (fun i => negb (dead_instr (used_vregs f) i)).
    split; [reflexivity|]. split.
    - intros d Hd HU. eapply Uses_map in HU; [|reflexivity]. apply used_sound in HU.
      apply PositiveSet.mem_spec in HU. congruence.
    - intros i Hi. apply negb_false_iff in Hi.
      destruct i; cbn in *; try discriminate; intros HU; apply negb_true_iff in Hi;
        eapply Uses_map in HU; try reflexivity; apply used_sound, PositiveSet.mem_spec in HU; congruence.
  Qed.

  Lemma Rel_trans f g h : Rel f g -> Rel g h -> Rel f h.
  Proof.
    intros (P1 & O1 & N1 & E1 & kp1 & ki1 & B1 & K1 & I1) (P2 & O2 & N2 & E2 & kp2 & ki2 & B2 & K2 & I2).
    do 4 (split; [congruence|]).
    exists (fun d => kp1 d && kp2 d), (fun i => ki1 i && ki2 i). split; [|split].
    - rewrite B2, B1. apply map_map_ext. intros blk. unfold shrink; cbn. f_equal.
      + rewrite filter_filter. apply filter_ext. now intros [? ?].
      + apply filter_filter.
    - intros d H. apply andb_false_iff in H as [H|H]; [|auto].
      intros Hu. apply (K1 d H). eapply Uses_map; eauto.
    - intros i H. apply andb_false_iff in H as [H|H]; [|auto].
      eapply dead_mono; [|apply I1; exact H]. intros v Hv. eapply Uses_map; eauto.
  Qed.

  Lemma dce_iter_rel n f : Rel f (dce_iter (S n) f).
  Proof.
    revert f; induction n as [|n IH]; intros f; [apply dce_once_rel|].
    change (dce_iter (S (S n)) f) with (dce_iter (S n) (dce_once f)).
    eapply Rel_trans; [apply dce_once_rel|apply IH].
  Qed.

  Lemma dce_rel f : Rel f (dce f).
  Proof. apply dce_iter_rel. Qed.
End Rel.

(** ** Simulation *)

Section Sim.
  Context (T : TargetData) (e : env).
  Abbreviation mf := (mfun (opc T) vreg).
  Abbreviation CE := (@call_eq CallC).
  Abbreviation CA := (@ans_eq CallC).

  Definition agree (P : vreg -> Prop) (s t : @mstate vreg) : Prop :=
    (forall v, P v -> ms_regs s v = ms_regs t v) /\ ms_slots s = ms_slots t /\ ms_mem s = ms_mem t.

  Lemma agree_set P s t d v :
    agree P s t -> agree P (set_reg (R := vreg) Pos.eqb s d v) (set_reg (R := vreg) Pos.eqb t d v).
  Proof.
    unfold agree, set_reg, upd; cbn. intros (H1 & H2 & H3). split; auto.
    intros x Hx. destruct (Pos.eqb x d); auto.
  Qed.

  Lemma agree_set_l P s t d v : ~ P d -> agree P s t -> agree P (set_reg (R := vreg) Pos.eqb s d v) t.
  Proof.
    unfold agree, set_reg, upd; cbn. intros Hd (H1 & H2 & H3). split; auto.
    intros x Hx. destruct (Pos.eqb_spec x d); [subst; contradiction|auto].
  Qed.

  Lemma rd_agree P s t r : agree P s t -> P r -> rd s r = rd t r.
  Proof. intros [H _] Hr. unfold rd. now rewrite H. Qed.

  Lemma rds_agree P s t l : agree P s t -> (forall u, In u l -> P u) -> rds s l = rds t l.
  Proof.
    intros H Hl. induction l as [|a l IH]; cbn; auto.
    rewrite (rd_agree P s t a) by (auto; apply Hl; now left).
    rewrite IH by (intros; apply Hl; now right). reflexivity.
  Qed.

  Lemma rds_any {S R2} RR (s : @mstate vreg) l (k : list i64 -> itree (CallC +' CgE) S)
    (t : itree (CallC +' CgE) R2) :
    (forall vs, frefines CE CA RR (k vs) t) -> frefines CE CA RR (ITree.bind (rds s l) k) t.
  Proof.
    revert k; induction l as [|a l IH]; intros k H; cbn [rds]; unfold frefines in *.
    - now rewrite bind_ret_l.
    - rewrite bind_bind. unfold rd. destruct (ms_regs s a); cbn [of_opt]; [|fail_l].
      rewrite bind_ret_l, bind_bind. apply IH. intros vs. now rewrite bind_ret_l.
  Qed.

  Section Fun.
    Context (fn : fname) (f g : mf) (sp : Z) (P : vreg -> Prop) (Ho : mf_objs g = mf_objs f).

    Lemma instr_kept s t i : agree P s t -> (forall u, In u (instr_uses i) -> P u) ->
      frefines CE CA (agree P) (exec_instr T e (R := vreg) Pos.eqb fn f sp s i) (exec_instr T e (R := vreg) Pos.eqb fn g sp t i).
    Proof.
      intros H Hu. pose proof H as (Hr & Hs & Hm). unfold frefines.
      destruct i; cbn [exec_instr instr_uses] in *.
      - rewrite (rds_agree P s t) by auto.
        eapply ruttc_bind; [apply frefines_id_refl|]. intros vs _ <-.
        destruct (op_sem T o vs); cbn [of_opt]; [|fail_l].
        rewrite !bind_ret_l. apply ruttc_ret. now apply agree_set.
      - rewrite (rd_agree P s t) by (auto; apply Hu; cbn; auto).
        eapply ruttc_bind; [apply frefines_id_refl|]. intros v _ <-. apply ruttc_ret. now apply agree_set.
      - rewrite Ho. apply ruttc_ret. now apply agree_set.
      - rewrite (rd_agree P s t), Hm by (auto; apply Hu; cbn; auto).
        eapply ruttc_bind; [apply frefines_id_refl|]. intros a _ <-.
        destruct (ld_spec T o) as [[[n sx] off]|]; [|fail_l].
        eapply ruttc_bind; [apply frefines_id_refl|]. intros x _ <-. apply ruttc_ret. now apply agree_set.
      - rewrite (rd_agree P s t s0), (rd_agree P s t base), Hm by (auto; apply Hu; cbn; auto).
        eapply ruttc_bind; [apply frefines_id_refl|]. intros x _ <-.
        eapply ruttc_bind; [apply frefines_id_refl|]. intros a _ <-.
        destruct (st_spec T o) as [[n off]|]; [|fail_l].
        eapply ruttc_bind; [apply frefines_id_refl|]. intros m' _ <-. apply ruttc_ret.
        split; cbn; auto.
      - rewrite Hs. eapply ruttc_bind; [apply frefines_id_refl|]. intros v _ <-.
        apply ruttc_ret. now apply agree_set.
      - rewrite (rd_agree P s t), Hs by (auto; apply Hu; cbn; auto).
        eapply ruttc_bind; [apply frefines_id_refl|]. intros v _ <-. apply ruttc_ret. split; cbn; auto.
      - rewrite (rds_agree P s t), Hm by auto.
        eapply ruttc_bind; [apply frefines_id_refl|]. intros vs _ <-.
        eapply ruttc_bind; [apply frefines_id_refl|]. intros [r m'] _ <-.
        apply ruttc_ret. apply agree_set. split; cbn; auto.
      - fail_l.
    Qed.

    Lemma instr_dead s t i : agree P s t -> dead P i ->
      frefines CE CA (agree P) (exec_instr T e (R := vreg) Pos.eqb fn f sp s i) (Ret t).
    Proof.
      intros H Hd. unfold frefines.
      destruct i; cbn [dead] in Hd; try contradiction; cbn [exec_instr].
      - apply rds_any. intros vs. unfold frefines. destruct (op_sem T o vs); cbn [of_opt]; [|fail_l].
        rewrite bind_ret_l. apply ruttc_ret. now apply agree_set_l.
      - unfold rd. destruct (ms_regs s s0); cbn [of_opt]; [|fail_l].
        rewrite bind_ret_l. apply ruttc_ret. now apply agree_set_l.
      - apply ruttc_ret. now apply agree_set_l.
      - destruct (ms_slots s slot); cbn [of_opt]; [|fail_l].
        rewrite bind_ret_l. apply ruttc_ret. now apply agree_set_l.
    Qed.

    Lemma body_sim ki l : (forall i, ki i = false -> dead P i) ->
      (forall i, In i l -> ki i = true -> forall u, In u (instr_uses i) -> P u) ->
      forall s t, agree P s t ->
      frefines CE CA (agree P) (exec_body T e (R := vreg) Pos.eqb fn f sp s l)
                                (exec_body T e (R := vreg) Pos.eqb fn g sp t (filter ki l)).
    Proof.
      intros Hki. induction l as [|a l IH]; intros Hu s t H; cbn [exec_body filter].
      - now apply ruttc_ret.
      - destruct (ki a) eqn:K; cbn [exec_body].
        + eapply ruttc_bind; [apply instr_kept; auto; apply Hu; auto; now left|].
          intros s' t' H'. apply IH; auto. intros i Hi Ki u Hu'; apply (Hu i); auto; now right.
        + eapply frefines_skip with (k2 := fun x => exec_body T e (R := vreg) Pos.eqb fn g sp x (filter ki l));
            [apply instr_dead; auto|].
          intros s' t' H'. apply IH; auto. intros i Hi Ki u Hu'; apply (Hu i); auto; now right.
    Qed.

    Definition phi_step (pred : bid) (st : @mstate vreg) :=
      fun (acc : itree (CallC +' CgE) (list (vreg * i64))) (x : vreg * list (bid * vreg)) =>
        let '(d, args) := x in
        l <- acc;;
        match find (fun '(p, _) => Pos.eqb p pred) args with
        | Some (_, r) => v <- rd st r;; Ret ((d, v) :: l)
        | None => fail "phi: no argument for predecessor"
        end.

    Definition RL (ls lt : list (vreg * i64)) : Prop :=
      forall s0 t0, agree P s0 t0 ->
        agree P (fold_left (fun st '(d, v) => set_reg (R := vreg) Pos.eqb st d v) (rev ls) s0)
                (fold_left (fun st '(d, v) => set_reg (R := vreg) Pos.eqb st d v) (rev lt) t0).

    Lemma phi_fold pred s t kp : agree P s t -> (forall d, kp d = false -> ~ P d) ->
      forall phis, (forall d args p r, In (d, args) phis -> kp d = true -> In (p, r) args -> P r) ->
      forall acc_s acc_t, frefines CE CA RL acc_s acc_t ->
      frefines CE CA RL (fold_left (phi_step pred s) phis acc_s)
                        (fold_left (phi_step pred t) (filter (fun '(d, _) => kp d) phis) acc_t).
    Proof.
      intros H Hkp phis. induction phis as [|[d args] phis IH]; intros Hu acc_s acc_t Hacc;
        cbn [fold_left filter]; [auto|].
      destruct (kp d) eqn:K; cbn [fold_left]; apply IH; try (intros; eapply Hu; eauto; now right);
        unfold phi_step, frefines in *.
      - eapply ruttc_bind; [exact Hacc|]. intros ls lt Hl.
        destruct (find (fun '(p, _) => Pos.eqb p pred) args) as [[p r]|] eqn:F; [|fail_l].
        apply find_some in F as [F _].
        rewrite (rd_agree P s t r) by (eauto; eapply Hu; eauto; now left).
        unfold rd. destruct (ms_regs t r); cbn [of_opt]; [|fail_l].
        rewrite !bind_ret_l. apply ruttc_ret.
        intros s0 t0 H0. cbn [rev]. rewrite !fold_left_app. cbn. apply agree_set. now apply Hl.
      - rewrite <- (bind_ret_r acc_t). eapply ruttc_bind; [exact Hacc|]. intros ls lt Hl.
        destruct (find (fun '(p, _) => Pos.eqb p pred) args) as [[p r]|]; [|fail_l].
        unfold rd. destruct (ms_regs s r); cbn [of_opt]; [|fail_l].
        rewrite bind_ret_l. apply ruttc_ret.
        intros s0 t0 H0. cbn [rev]. rewrite fold_left_app. cbn. apply agree_set_l; auto.
    Qed.
  End Fun.

  Section Block.
    Context (fn : fname) (f g : mf) (sp : Z) (kp : vreg -> bool) (ki : minstr (opc T) vreg -> bool)
      (Ho : mf_objs g = mf_objs f) (Hb : mf_blocks g = PositiveMap.map (shrink kp ki) (mf_blocks f))
      (Hkp : forall d, kp d = false -> ~ Uses g d) (Hki : forall i, ki i = false -> dead (Uses g) i).

    Lemma block_sim pred cur s t : agree (Uses g) s t ->
      frefines CE CA (sum_rel (fun '(b, s) '(b', t) => b = b' /\ agree (Uses g) s t) eq)
        (mir_block T e (R := vreg) Pos.eqb fn f sp pred cur s) (mir_block T e (R := vreg) Pos.eqb fn g sp pred cur t).
    Proof.
      intros H. unfold mir_block, frefines. rewrite Hb, find_map.
      destruct (PositiveMap.find cur (mf_blocks f)) as [blk|] eqn:B; cbn [option_map of_opt]; [|fail_l].
      assert (Hg : PositiveMap.find cur (mf_blocks g) = Some (shrink kp ki blk))
        by (now rewrite Hb, find_map, B).
      assert (HU : forall u, uses_blk (shrink kp ki blk) u -> Uses g u) by (intros; exists cur; eauto).
      rewrite !bind_ret_l. unfold phi_move, ITree.map. rewrite !bind_bind.
      eapply ruttc_bind.
      { cbn [shrink mb_phis]. apply (phi_fold (Uses g) pred s t kp H Hkp).
        - intros d args p r Hd K Hr. apply HU. left. exists d, args, p. split; auto.
          cbn. apply filter_In. auto.
        - apply ruttc_ret. intros s0 t0 H0. exact H0. }
      intros ls lt Hl. rewrite !bind_ret_l.
      eapply ruttc_bind.
      { cbn [shrink mb_body]. apply body_sim; auto.
        intros i Hi K u Hu. apply HU. right; left. exists i. split; auto. cbn. apply filter_In. auto. }
      intros s1 t1 H1. cbn [shrink mb_term].
      assert (HT : forall u, In u (term_uses (mb_term blk)) -> Uses g u) by (intros; apply HU; now right; right).
      destruct (mb_term blk) eqn:Tm; cbn [term_uses] in HT.
      - rewrite (rd_agree (Uses g) s1 t1 r) by (auto; apply HT; now left).
        eapply ruttc_bind; [apply frefines_id_refl|]. intros v _ <-.
        destruct H1 as (_ & _ & Hm). rewrite Hm, Ho. apply ruttc_ret. now constructor.
      - apply ruttc_ret. constructor. cbn. auto.
      - rewrite (rds_agree (Uses g) s1 t1 ss) by auto.
        eapply ruttc_bind; [apply frefines_id_refl|]. intros vs _ <-.
        destruct (br_sem T o vs); cbn [of_opt]; [|fail_l].
        rewrite !bind_ret_l. apply ruttc_ret. constructor. cbn. auto.
      - fail_l.
      - fail_l.
    Qed.
  End Block.

  Lemma rel_sim f g : Rel f g -> forall name args m sp,
    frefines_id (mir_v T e name f args m sp) (mir_v T e name g args m sp).
  Proof.
    intros (Hp & Ho & _ & He & kp & ki & Hb & Hkp & Hki) name args m sp.
    unfold mir_v, mir_fun, frefines_id, frefines. rewrite Hp, Ho, He.
    eapply ruttc_bind; [apply frefines_id_refl|]. intros m1 _ <-.
    destruct (bind_regs _ _ _ _); cbn [of_opt]; [|fail_l]. rewrite !bind_ret_l.
    unfold run_cfg.
    eapply ruttc_iter with (II := fun '(p, c, s) '(p', c', t) => p = p' /\ c = c' /\ agree (Uses g) s t).
    2: { cbn. split; [auto|split; [auto|]]. split; auto. }
    intros [[p c] s] [[p' c'] t] (<- & <- & H).
    eapply ruttc_bind; [eapply block_sim; eauto|].
    intros r1 r2 Hr. destruct Hr as [[b s'] [b' t'] Hx|x y Hx]; apply ruttc_ret; constructor; cbn in *.
    - destruct Hx as [<- Hx]. auto.
    - auto.
  Qed.

  (** P7. *)
  Theorem dce_correct f name args m sp : wf_mssa T f ->
    frefines_id (mir_v T e name f args m sp) (mir_v T e name (dce f) args m sp).
  Proof. intros _. apply rel_sim, dce_rel. Qed.
End Sim.

(** ** Preservation of machine SSA form *)

Section WF.
  Context {opc : Type} (f g : mfun opc vreg) (kp : vreg -> bool) (ki : minstr opc vreg -> bool)
    (Hp : mf_params g = mf_params f) (Hen : mf_entry g = mf_entry f)
    (Hb : mf_blocks g = PositiveMap.map (shrink kp ki) (mf_blocks f))
    (Hkp : forall d, kp d = false -> ~ Uses g d) (Hki : forall i, ki i = false -> dead (Uses g) i).

  Lemma elements_g : PositiveMap.elements (mf_blocks g) =
    map (fun '(k, v) => (k, shrink kp ki v)) (PositiveMap.elements (mf_blocks f)).
  Proof. rewrite Hb. apply elements_map. Qed.

  Lemma find_g b : PositiveMap.find b (mf_blocks g) = option_map (shrink kp ki) (PositiveMap.find b (mf_blocks f)).
  Proof. rewrite Hb. apply find_map. Qed.

  Lemma ids_g : block_ids g = block_ids f.
  Proof. unfold block_ids. rewrite elements_g, List.map_map. apply List.map_ext. now intros [? ?]. Qed.

  Lemma preds_g b : preds g b = preds f b.
  Proof.
    unfold preds, fun_blocks. rewrite elements_g.
    induction (PositiveMap.elements (mf_blocks f)) as [|[k v] l IH]; cbn; [auto|].
    destruct (existsb (Pos.eqb b) (mterm_succs (mb_term v))); cbn; now rewrite IH.
  Qed.

  Lemma reach_g fuel seen work : reach fuel g seen work = reach fuel f seen work.
  Proof.
    revert seen work; induction fuel as [|fuel IH]; intros seen work; cbn; [auto|].
    destruct work as [|b work]; [auto|]. destruct (PositiveSet.mem b seen); [auto|].
    rewrite find_g. destruct (PositiveMap.find b (mf_blocks f)); cbn; apply IH.
  Qed.

  Lemma dom_g : dominators g = dominators f.
  Proof.
    assert (Hs : forall all D, dom_step g all D = dom_step f all D).
    { intros all D. unfold dom_step. rewrite ids_g, Hen. generalize (PositiveMap.empty PositiveSet.t).
      induction (block_ids f) as [|a l IH]; intros acc; cbn; [auto|]. rewrite preds_g. apply IH. }
    assert (He : forall D D', dom_eq g D D' = dom_eq f D D') by (intros; unfold dom_eq; now rewrite ids_g).
    unfold dominators. rewrite ids_g, Hen.
    match goal with |- dom_iter ?n g ?a ?D = _ => generalize n D end.
    intros n; induction n as [|n IH]; intros D; cbn; [auto|]. rewrite Hs, He. destruct dom_eq; auto.
  Qed.

  Lemma fst_def_sites (h : mfun opc vreg) : map fst (def_sites h) = mf_params h ++
    flat_map (fun '(_, blk) => map fst (mb_phis blk) ++ flat_map instr_defs (mb_body blk))
             (PositiveMap.elements (mf_blocks h)).
  Proof.
    unfold def_sites. rewrite List.map_app, List.map_map. cbn. rewrite List.map_id. f_equal.
    induction (PositiveMap.elements (mf_blocks h)) as [|[b blk] l IH]; cbn; [auto|].
    rewrite !List.map_app, IH, List.map_map. f_equal. f_equal.
    - apply List.map_ext. now intros [? ?].
    - generalize 0. induction (mb_body blk) as [|i body IHb]; intros k; cbn; [auto|].
      rewrite List.map_app, List.map_map, IHb. cbn. now rewrite List.map_id.
  Qed.

  Lemma nodup_g : NoDup (map fst (def_sites f)) -> NoDup (map fst (def_sites g)).
  Proof.
    apply NoDup_subl. rewrite !fst_def_sites, elements_g, Hp. apply subl_app; [apply subl_refl|].
    apply subl_flat_map_map. intros [k v]. cbn.
    apply subl_app; [apply subl_map, subl_filter|apply subl_flat_map_filter].
  Qed.

  Lemma in_def_sites (h : mfun opc vreg) v s : In (v, s) (def_sites h) ->
    (s = DParam /\ In v (mf_params h)) \/
    (exists b blk args, In (b, blk) (PositiveMap.elements (mf_blocks h)) /\ s = DPhi b /\ In (v, args) (mb_phis blk)) \/
    (exists b blk j ins, In (b, blk) (PositiveMap.elements (mf_blocks h)) /\ s = DInstr b j /\
       nth_error (mb_body blk) j = Some ins /\ In v (instr_defs ins)).
  Proof.
    unfold def_sites. intros H. apply in_app_or in H as [H|H].
    - left. apply in_map_iff in H as (x & E & Hx). injection E as -> <-. auto.
    - right. apply in_flat_map in H as ([b blk] & Hin & H). apply in_app_or in H as [H|H].
      + left. apply in_map_iff in H as ([d a] & E & Hd). injection E as -> <-. eauto 6.
      + right. apply in_flat_map in H as ([j ins] & Hj & H). apply in_map_iff in H as (d & E & Hd).
        injection E as -> <-. apply combine_seq_nth in Hj as (j' & -> & Hj). cbn. eauto 10.
  Qed.

  Definition cnt (b : bid) (j : nat) : nat :=
    match PositiveMap.find b (mf_blocks f) with
    | Some blk => List.length (filter ki (firstn j (mb_body blk))) | None => j end.

  Definition sigma (s : defsite) : defsite :=
    match s with DInstr b j => DInstr b (cnt b j) | s => s end.

  Lemma In_elements_g b blk : In (b, blk) (PositiveMap.elements (mf_blocks f)) ->
    In (b, shrink kp ki blk) (PositiveMap.elements (mf_blocks g)).
  Proof. intros H. rewrite elements_g. apply in_map_iff. exists (b, blk). auto. Qed.

  Lemma site_g u s : NoDup (map fst (def_sites f)) -> Uses g u -> site_of f u = Some s ->
    site_of g u = Some (sigma s) /\
    (forall b j, s = DInstr b j -> exists blk ins, PositiveMap.find b (mf_blocks f) = Some blk /\
       nth_error (mb_body blk) j = Some ins /\ ki ins = true).
  Proof.
    intros NDf HU Hs. pose proof (nodup_g NDf) as NDg.
    apply (site_of_spec f) in Hs; auto. rewrite (site_of_spec g); auto.
    apply in_def_sites in Hs as [[-> Hv]|[(b & blk & args & Hin & -> & Hd)|(b & blk & j & ins & Hin & -> & Hn & Hd)]].
    - split; [|discriminate]. unfold def_sites. apply in_or_app. left. apply in_map_iff.
      exists u. rewrite Hp. auto.
    - split; [|discriminate]. destruct (kp u) eqn:K; [|exfalso; eapply Hkp; eauto].
      unfold def_sites. apply in_or_app. right. apply in_flat_map. exists (b, shrink kp ki blk).
      split; [now apply In_elements_g|]. cbn. apply in_or_app. left. apply in_map_iff.
      exists (u, args). split; [auto|]. apply filter_In. auto.
    - assert (Hf : PositiveMap.find b (mf_blocks f) = Some blk) by now apply PositiveMap.elements_complete.
      destruct (ki ins) eqn:K.
      2:{ exfalso. apply Hki in K. destruct ins; cbn in K, Hd; try contradiction;
          destruct Hd as [<-|[]]; contradiction. }
      split; [|intros b' j' E; injection E as <- <-; eauto].
      cbn. unfold cnt. rewrite Hf.
      unfold def_sites. apply in_or_app. right. apply in_flat_map. exists (b, shrink kp ki blk).
      split; [now apply In_elements_g|]. cbn. apply in_or_app. right. apply in_flat_map.
      exists (List.length (filter ki (firstn j (mb_body blk))), ins). split.
      + apply (In_combine_seq _ 0). now apply nth_filter_fwd.
      + apply in_map_iff. eauto.
  Qed.

  Lemma dom_use_sigma D s b i i' : dom_use D (Some s) b i = true ->
    (forall j, s = DInstr b j -> j < i -> cnt b j < i') -> dom_use D (Some (sigma s)) b i' = true.
  Proof.
    destruct s as [|b'|b' j]; cbn; auto. intros H Hc.
    destruct (Pos.eqb b b') eqn:E; [|exact H]. apply Pos.eqb_eq in E. subst.
    apply Nat.ltb_lt. apply Nat.ltb_lt in H. auto.
  Qed.

  Lemma forallb_g (P : bid * mblock opc vreg -> bool) : (forall k v, P (k, shrink kp ki v) = P (k, v)) ->
    forallb P (PositiveMap.elements (mf_blocks g)) = forallb P (PositiveMap.elements (mf_blocks f)).
  Proof.
    intros HP. rewrite elements_g. induction (PositiveMap.elements (mf_blocks f)) as [|[k v] l IH];
      cbn [map forallb]; [reflexivity|]. now rewrite HP, IH.
  Qed.

  Ltac cond_true E := match goal with |- (if negb ?c then _ else _) = _ =>
    let X := fresh in assert (X : c = true) by (rewrite <- E; reflexivity); rewrite X; cbn [negb] end.

  Theorem wf_rel : check_mssa f = OK tt -> check_mssa g = OK tt.
  Proof.
    intros H. unfold check_mssa in *. cbv zeta in *.
    rewrite ids_g, Hen, reach_g, preds_g, find_g, dom_g.
    destruct (existsb (Pos.eqb (mf_entry f)) (block_ids f)) eqn:E1; cbn [negb res_bind] in *; [|discriminate].
    rewrite forallb_g by reflexivity.
    match type of H with (if negb ?c then _ else _) = _ => destruct c eqn:E2; cbn [negb res_bind] in H; [|discriminate] end.
    try cond_true E2.
    destruct (nodup_pos (map fst (def_sites f))) eqn:E3; cbn [negb res_bind] in H; [|discriminate].
    assert (NDf := nodup_pos_NoDup _ E3).
    rewrite (nodup_pos_complete _ (nodup_g NDf)). cbn [negb].
    match type of H with (if negb ?c then _ else _) = _ => destruct c eqn:E4; cbn [negb res_bind] in H; [|discriminate] end.
    try cond_true E4.
    destruct (preds f (mf_entry f)); cbn [negb] in *; [|discriminate].
    match type of H with (if negb ?c then _ else _) = _ => destruct c eqn:E5; cbn [negb] in H; [|discriminate] end.
    match goal with |- (if negb ?c then _ else _) = _ => assert (E5g : c = true); [|rewrite E5g; cbn [negb]] end.
    { destruct (PositiveMap.find (mf_entry f) (mf_blocks f)) as [eb|]; cbn [option_map shrink mb_phis]; [|reflexivity].
      destruct (mb_phis eb); cbn in *; congruence. }
    destruct (dominators f) as [|D]; cbn [res_bind] in *; [discriminate|].
    match type of H with (if ?c then _ else _) = _ => destruct c eqn:E6; [clear H|discriminate] end.
    match goal with |- (if ?c then _ else _) = _ => assert (Eg : c = true); [|now rewrite Eg] end.
    apply forallb_forall. intros [b bg] Hin. rewrite elements_g in Hin.
    apply in_map_iff in Hin as ([b0 blk] & E & Hin). injection E as <- <-.
    pose proof (PositiveMap.elements_complete _ _ _ Hin) as Hf.
    assert (HU : forall u, uses_blk (shrink kp ki blk) u -> Uses g u)
      by (intros u Hu; exists b0, (shrink kp ki blk); rewrite find_g, Hf; auto).
    rewrite forallb_forall in E6. specialize (E6 _ Hin). cbn beta iota in E6 |- *.
    rewrite !andb_true_iff in E6 |- *. destruct E6 as [[Eph Ebody] Eterm].
    cbn [shrink mb_phis mb_body mb_term].
    split; [split|].
    - apply forallb_forall. intros [d args] Hd. apply filter_In in Hd as [Hd Kd].
      rewrite forallb_forall in Eph. specialize (Eph _ Hd). cbn beta iota in Eph |- *.
      rewrite !andb_true_iff in Eph |- *. destruct Eph as [[[N1 N2] N3] N4]. rewrite preds_g.
      split; [split; [split|]|]; auto.
      rewrite forallb_forall in N4 |- *. intros [p r] Hpr. specialize (N4 _ Hpr). cbn beta iota in N4 |- *.
      destruct (site_of f r) as [s|] eqn:Sf; [|discriminate].
      destruct (site_g r s NDf) as [Sg Hk]; auto.
      { apply HU. left. exists d, args, p. split; auto. cbn. apply filter_In; auto. }
      rewrite Sg, find_g. destruct (PositiveMap.find p (mf_blocks f)) as [pblk|] eqn:Pf;
        cbn [option_map shrink mb_body].
      + eapply dom_use_sigma; [exact N4|]. intros j -> _.
        destruct (Hk p j eq_refl) as (blk' & ins & Hf' & Hn & K). rewrite Pf in Hf'. injection Hf' as <-.
        unfold cnt. rewrite Pf. pose proof (cnt_all ki _ _ _ Hn K). lia.
      + eapply dom_use_sigma; [exact N4|]. intros j -> _.
        destruct (Hk p j eq_refl) as (? & ? & Hf' & _). congruence.
    - apply forallb_forall. intros [i ins] Hi. apply combine_seq_nth in Hi as (i0 & -> & Hi).
      destruct (nth_filter_bwd _ _ _ _ Hi) as (j & Hj & K & ->).
      rewrite forallb_forall in Ebody. specialize (Ebody _ (In_combine_seq _ 0 _ _ Hj)).
      cbn beta iota in Ebody |- *. change (0 + ?x) with x in *.
      rewrite forallb_forall in Ebody |- *. intros u Hu. specialize (Ebody _ Hu).
      destruct (site_of f u) as [s|] eqn:Sf; [|discriminate].
      destruct (site_g u s NDf) as [Sg Hk]; auto.
      { apply HU. right; left. exists ins. split; auto. cbn. apply filter_In. split; auto.
        eapply nth_error_In; eauto. }
      rewrite Sg. eapply dom_use_sigma; [exact Ebody|]. intros j' -> Hlt.
      destruct (Hk b0 j' eq_refl) as (blk' & ins' & Hf' & Hn & K'). rewrite Hf in Hf'. injection Hf' as <-.
      unfold cnt. rewrite Hf. eapply cnt_lt; eauto.
    - rewrite forallb_forall in Eterm |- *. intros u Hu. specialize (Eterm _ Hu).
      destruct (site_of f u) as [s|] eqn:Sf; [|discriminate].
      destruct (site_g u s NDf) as [Sg Hk]; auto.
      { apply HU. right; right. exact Hu. }
      rewrite Sg. eapply dom_use_sigma; [exact Eterm|]. intros j' -> Hlt.
      destruct (Hk b0 j' eq_refl) as (blk' & ins' & Hf' & Hn & K'). rewrite Hf in Hf'. injection Hf' as <-.
      unfold cnt. rewrite Hf. eapply cnt_all; eauto.
  Qed.
End WF.

(** P7, postcondition. *)
Theorem dce_wf (T : TargetData) (f : mfun (opc T) vreg) : wf_mssa T f -> wf_mssa T (dce f).
Proof.
  unfold wf_mssa. destruct (dce_rel f) as (Hp & _ & _ & He & kp & ki & Hb & Hkp & Hki).
  eapply wf_rel; eauto.
Qed.
