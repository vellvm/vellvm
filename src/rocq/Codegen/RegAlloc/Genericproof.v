(** * P8: applying a valid colouring preserves the semantics; hence [regalloc] is correct. *)

From Stdlib Require Import ZArith List String Bool PArith Program Lia.
From Stdlib Require Import FSets.FMapPositive MSets.MSetPositive.
From ITree Require Import ITree Eq HeterogeneousRelations.
From Vellvm Require Import Utils.rutt_cutoff Numeric.Integers.
From Vellvm.Codegen Require Import Sem.Word Sem.CMem.
From Vellvm.Codegen Require Import Sem.Events Sem.FunSem Lib.Res Lib.Refine Lib.RuttcFacts
  IR.MIR Target.Desc Analysis.Dom Analysis.Live Analysis.SSA Analysis.Domproof
  Analysis.Liveproof Analysis.SSAproof RegAlloc.Interface RegAlloc.Generic.
Import ListNotations ITreeNotations.
Local Open Scope itree_scope.
Local Open Scope nat_scope.

Lemma fail_l {D1 D2 R1 R2} RC RC' (RR : R1 -> R2 -> Prop) msg (t : itree (D2 +' CgE) R2) :
  @frefines D1 D2 _ _ RC RC' RR (fail msg) t.
Proof. unfold fail, cg_abort. apply ruttc_trigger_cutl. now do 2 constructor. Qed.

Lemma fail_bind_l {D1 D2 R1 R2 S} RC RC' (RR : R1 -> R2 -> Prop) msg
  (k : S -> itree (D1 +' CgE) R1) (t : itree (D2 +' CgE) R2) :
  @frefines D1 D2 _ _ RC RC' RR (ITree.bind (fail msg) k) t.
Proof. unfold fail, cg_abort, frefines. rewrite bind_bind. apply ruttc_trigger_cutl. now do 2 constructor. Qed.

Lemma ub_l {D1 D2 R1 R2} RC RC' (RR : R1 -> R2 -> Prop) msg (t : itree (D2 +' CgE) R2) :
  @frefines D1 D2 _ _ RC RC' RR (ub msg) t.
Proof. unfold ub, cg_abort. apply ruttc_trigger_cutl. now do 2 constructor. Qed.

Lemma ub_bind_l {D1 D2 R1 R2 S} RC RC' (RR : R1 -> R2 -> Prop) msg
  (k : S -> itree (D1 +' CgE) R1) (t : itree (D2 +' CgE) R2) :
  @frefines D1 D2 _ _ RC RC' RR (ITree.bind (ub msg) k) t.
Proof. unfold ub, cg_abort, frefines. rewrite bind_bind. apply ruttc_trigger_cutl. now do 2 constructor. Qed.

Ltac cutl := first [apply fail_l | apply fail_bind_l | apply ub_l | apply ub_bind_l].

Lemma find_app' {A} (p : A -> bool) l1 l2 :
  find p (l1 ++ l2) = match find p l1 with Some x => Some x | None => find p l2 end.
Proof. induction l1 as [|a l1 IH]; simpl; [auto|]. destruct (p a); auto. Qed.

Abbreviation FR RR t1 t2 := (frefines (@call_eq CallC) (@ans_eq CallC) RR t1 t2).

Section Proof.
  Context (T : TargetData) (e : env) (s : vreg -> preg T).

  Lemma preg_eqb_spec a b : reflect (a = b) (preg_eqb T a b).
  Proof. unfold preg_eqb. destruct (preg_eq T a b); constructor; auto. Qed.

  (** Overwrites in order: last write wins. *)
  Definition upds {R} (eqb : R -> R -> bool) (l : list (R * i64)) (rs : R -> option i64) (x : R) :=
    match find (fun '(d, _) => eqb x d) (rev l) with Some (_, v) => Some v | None => rs x end.

  Lemma fold_set_reg {R} (eqb : R -> R -> bool) l (st : @mstate R) x :
    ms_regs (fold_left (fun st '(d, v) => set_reg eqb st d v) l st) x = upds eqb l (ms_regs st) x /\
    ms_slots (fold_left (fun st '(d, v) => set_reg eqb st d v) l st) = ms_slots st /\
    ms_mem (fold_left (fun st '(d, v) => set_reg eqb st d v) l st) = ms_mem st.
  Proof.
    unfold upds. induction l as [|[d v] l IH] using rev_ind; [auto|].
    rewrite fold_left_app, rev_app_distr. simpl. unfold upd.
    destruct IH as (IH1 & IH2 & IH3). rewrite IH2, IH3. split; [|auto].
    destruct (eqb x d); auto.
  Qed.

  Lemma bind_regs_spec {R} (eqb : R -> R -> bool) ps vs rs rs' :
    bind_regs eqb ps vs rs = Some rs' -> forall x, rs' x = upds eqb (combine ps vs) rs x.
  Proof.
    revert vs rs; induction ps as [|p ps IH]; intros [|v vs] rs H x; simpl in H; try discriminate.
    - injection H as <-. reflexivity.
    - rewrite (IH _ _ H). unfold upds, upd. simpl. rewrite find_app'.
      destruct (find _ (rev (combine ps vs))) as [[]|]; simpl; auto. destruct (eqb x p); auto.
  Qed.

  Lemma bind_regs_None {R} (eqb : R -> R -> bool) ps vs rs :
    bind_regs eqb ps vs rs = None <-> List.length ps <> List.length vs.
  Proof.
    revert vs rs; induction ps as [|p ps IH]; intros [|v vs] rs; simpl; try (split; [discriminate || lia|]; auto; lia).
    rewrite IH. lia.
  Qed.

  Definition hmap (dv : vreg * i64) : preg T * i64 := (s (fst dv), snd dv).

  Lemma find_map_inj (l : list (vreg * i64)) v :
    (forall d y, In (d, y) l -> s d = s v -> d = v) ->
    find (fun '(d, _) => preg_eqb T (s v) d) (map hmap l) =
    option_map hmap (find (fun '(d, _) => Pos.eqb v d) l).
  Proof.
    induction l as [|[d y] l IH]; intros H; simpl; [auto|].
    destruct (preg_eqb_spec (s v) (s d)) as [E|E]; destruct (Pos.eqb_spec v d) as [->|N]; auto.
    - exfalso. apply N. symmetry. apply (H d y); auto. left; auto.
    - congruence.
    - apply IH. intros d' y' Hd' E'. apply (H d' y'); [right|]; auto.
  Qed.

  Lemma combine_map_l (ps : list vreg) (vs : list i64) :
    combine (map s ps) vs = map hmap (combine ps vs).
  Proof. revert vs; induction ps; intros [|]; simpl; f_equal; auto. Qed.

  (** Register agreement on a set [P] of source vregs. *)
  Definition agree (P : vreg -> Prop) (rs : vreg -> option i64) (rt : preg T -> option i64) :=
    forall v x, P v -> rs v = Some x -> rt (s v) = Some x.

  Definition st_rel (P : vreg -> Prop) (a : @mstate vreg) (b : @mstate (preg T)) :=
    agree P (ms_regs a) (ms_regs b) /\ ms_slots a = ms_slots b /\ ms_mem a = ms_mem b.

  Lemma upds_agree P Q l rs rt :
    (forall v, Q v -> forall d, In d (map fst l) -> s d = s v -> d = v) ->
    (forall v, Q v -> ~ In v (map fst l) -> P v) ->
    agree P rs rt -> agree Q (upds (R := vreg) Pos.eqb l rs) (upds (preg_eqb T) (map hmap l) rt).
  Proof.
    intros Hinj Hout A v x Qv H.
    change (match find (fun '(d, _) => Pos.eqb v d) (rev l) with Some (_, y) => Some y | None => rs v end = Some x) in H.
    unfold upds. rewrite <- map_rev, find_map_inj.
    2:{ intros d y Hd E. apply in_rev in Hd. apply (Hinj v Qv); auto.
        apply in_map_iff. exists (d, y); auto. }
    destruct (find (fun '(d, _) => Pos.eqb v d) (rev l)) as [[d y]|] eqn:F; cbn; [exact H|].
    apply (A v x); auto. apply Hout; auto. intros I.
    apply in_map_iff in I as [[d y] [<- I]]. apply in_rev in I.
    eapply find_none in F; eauto. simpl in F. now rewrite Pos.eqb_refl in F.
  Qed.

  Lemma st_rel_mono P Q a b : (forall v, Q v -> P v) -> st_rel P a b -> st_rel Q a b.
  Proof. intros H (A & B & C). split; [|auto]. intros v x Qv. apply A; auto. Qed.

  Lemma rd_ok P (st : @mstate vreg) st' v : st_rel P st st' -> P v ->
    FR (@Logic.eq _) (rd st v) (rd st' (s v)).
  Proof.
    intros (A & _ & _) Pv. unfold rd, of_opt.
    destruct (ms_regs st v) as [x|] eqn:E; [rewrite (A v x Pv E); now apply frefines_ret|cutl].
  Qed.

  Lemma rds_ok P (st : @mstate vreg) st' l : st_rel P st st' -> Forall P l ->
    FR (@Logic.eq _) (rds st l) (rds st' (map s l)).
  Proof.
    intros H. induction 1 as [|v l Pv _ IH]; simpl; [now apply frefines_ret|].
    eapply frefines_bind; [eapply rd_ok; eauto|intros ? ? <-].
    eapply frefines_bind; [exact IH|intros ? ? <-]. now apply frefines_ret.
  Qed.

  Lemma find_args (args : list (bid * vreg)) pred :
    find (fun '(p, _) => Pos.eqb p pred) (map (fun '(p, r) => (p, s r)) args) =
    option_map (fun '(p, r) => (p, s r)) (find (fun '(p, _) => Pos.eqb p pred) args).
  Proof. induction args as [|[p r] l IH]; simpl; [auto|]. destruct (Pos.eqb p pred); auto. Qed.

  Definition phi_step {R} (pred : bid) (st : @mstate R) :=
    fun (acc : itree (CallC +' CgE) (list (R * i64))) (x : R * list (bid * R)) =>
      let '(d, args) := x in
      l <- acc;;
      match find (fun '(p, _) => Pos.eqb p pred) args with
      | Some (_, r) => v <- rd st r;; Ret ((d, v) :: l)
      | None => fail "phi: no argument for predecessor"
      end.

  Context (f : mfun (opc T) vreg) (L : live_info) (HL : liveness f = OK L)
    (Hnophi : forall blk, PositiveMap.find (mf_entry f) (mf_blocks f) = Some blk -> mb_phis blk = [])
    (C2 : forall b i v u, defines T f b i v -> PositiveSet.In u (live_after L f b i) -> u <> v -> s u <> s v)
    (C3 : forall b, inj_on T s (PositiveSet.union (sget (l_in L) b) (phidefs f b)))
    (C4 : inj_on T s (PositiveSet.union (set_of (mf_params f)) (sget (l_in L) (mf_entry f)))).

  Abbreviation f' := (apply_coloring s f).
  Definition live b i v := live_at f v b i.
  Definition eliv p c v := PositiveSet.In v (phiargs f c p) \/ (~ PositiveSet.In v (phidefs f c) /\ live_at f v c 0).

  Lemma l_in_live b v : live_at f v b 0 -> PositiveSet.In v (sget (l_in L) b).
  Proof. apply (proj1 (proj2 (liveness_exact f L HL))). Qed.

  Lemma def_upd b blk i ins d x (st : @mstate vreg) st' :
    block_of f b = Some blk -> nth_error (mb_body blk) i = Some ins -> instr_defs ins = [d] ->
    st_rel (live b i) st st' ->
    st_rel (live b (S i)) (set_reg (R := vreg) Pos.eqb st d x) (set_reg (preg_eqb T) st' (s d) x).
  Proof.
    intros B N D (A & Hs & Hm). split; [|auto]. intros v y Lv. unfold set_reg, upd; simpl.
    destruct (Pos.eqb_spec v d) as [->|Ne].
    - destruct (preg_eqb_spec (s d) (s d)); congruence.
    - assert (Hi : (i < List.length (mb_body blk))%nat) by (apply nth_error_Some; congruence).
      destruct (preg_eqb_spec (s v) (s d)) as [E|_].
      { exfalso. refine (C2 b i d v _ _ Ne E).
        - exists blk, ins. rewrite D. intuition auto with datatypes.
        - now apply (live_after_exact f L HL b blk i v B Hi). }
      apply A. eapply la_pass; eauto. rewrite D. intros [<-|[]]; auto.
  Qed.

  Lemma no_def b blk i ins (st : @mstate vreg) st' :
    block_of f b = Some blk -> nth_error (mb_body blk) i = Some ins -> instr_defs ins = [] ->
    st_rel (live b i) st st' -> st_rel (live b (S i)) st st'.
  Proof. intros B N D. apply st_rel_mono. intros v Lv. eapply la_pass; eauto. rewrite D. auto. Qed.

  Lemma instr_ok fn sp b blk i ins st st' :
    block_of f b = Some blk -> nth_error (mb_body blk) i = Some ins -> st_rel (live b i) st st' ->
    FR (st_rel (live b (S i))) (exec_instr T e (R := vreg) Pos.eqb fn f sp st ins)
       (exec_instr T e (preg_eqb T) fn f' sp st' (map_instr s ins)).
  Proof.
    intros B N H. pose proof H as (A & Hs & Hm).
    assert (U : forall v, In v (instr_uses ins) -> live b i v) by (intros; eapply la_use; eauto).
    assert (DU : forall d x a a', instr_defs ins = [d] -> st_rel (live b i) a a' ->
      st_rel (live b (S i)) (set_reg (R := vreg) Pos.eqb a d x) (set_reg (preg_eqb T) a' (s d) x))
      by (intros; eapply def_upd; eauto).
    assert (ND : forall a a', instr_defs ins = [] -> st_rel (live b i) a a' -> st_rel (live b (S i)) a a')
      by (intros; eapply no_def; eauto).
    destruct ins as [o d ss|d x|d k|o d x|o x y|d k|x k|d g args|g site]; simpl; simpl in U, DU, ND.
    - eapply frefines_bind; [eapply rds_ok; eauto; apply Forall_forall; auto|intros ? ? <-].
      eapply frefines_bind; [apply frefines_id_refl|intros ? ? <-]. apply frefines_ret. apply DU; auto.
    - eapply frefines_bind; [eapply rd_ok; eauto|intros ? ? <-]. apply frefines_ret. apply DU; auto.
    - apply frefines_ret. apply DU; auto.
    - eapply frefines_bind; [eapply rd_ok; eauto|intros ? ? <-].
      destruct (ld_spec T o) as [[[n sx] off]|]; [|cutl]. rewrite Hm.
      eapply frefines_bind; [apply frefines_id_refl|intros ? ? <-]. apply frefines_ret. apply DU; auto.
    - eapply frefines_bind; [eapply rd_ok; eauto|intros ? ? <-].
      eapply frefines_bind; [eapply rd_ok; eauto|intros ? ? <-].
      destruct (st_spec T o) as [[n off]|]; [|cutl]. rewrite Hm.
      eapply frefines_bind; [apply frefines_id_refl|intros ? ? <-]. apply frefines_ret.
      apply ND; [reflexivity|]. split; simpl; auto.
    - rewrite Hs. eapply frefines_bind; [apply frefines_id_refl|intros ? ? <-]. apply frefines_ret. apply DU; auto.
    - eapply frefines_bind; [eapply rd_ok; eauto|intros ? ? <-]. apply frefines_ret.
      apply ND; [reflexivity|]. split; simpl; [auto|].
      rewrite Hs. rewrite Hm. auto.
    - eapply frefines_bind; [eapply rds_ok; eauto; apply Forall_forall; auto|intros ? ? <-].
      rewrite Hm. eapply frefines_bind; [apply frefines_id_refl|intros [r m'] ? <-]. apply frefines_ret.
      apply DU; [reflexivity|]. split; simpl; auto.
    - cutl.
  Qed.

  Lemma body_ok fn sp b blk : block_of f b = Some blk ->
    forall l i st st', (forall j x, nth_error l j = Some x -> nth_error (mb_body blk) (i + j) = Some x) ->
    st_rel (live b i) st st' ->
    FR (st_rel (live b (i + List.length l))) (exec_body T e (R := vreg) Pos.eqb fn f sp st l)
       (exec_body T e (preg_eqb T) fn f' sp st' (map (map_instr s) l)).
  Proof.
    intros B l. induction l as [|ins l IH]; intros i st st' Hn H; simpl.
    - apply frefines_ret. now rewrite Nat.add_0_r.
    - eapply frefines_bind; [eapply instr_ok; eauto; rewrite <- (Nat.add_0_r i); now apply (Hn 0)|].
      intros a a' Ha. replace (i + S (List.length l)) with (S i + List.length l) by lia.
      apply IH; auto. intros j x Hj. replace (S i + j) with (i + S j) by lia. now apply Hn.
  Qed.

  Lemma phis_ok pred c blk (st : @mstate vreg) st' : block_of f c = Some blk -> st_rel (eliv pred c) st st' ->
    forall phis pre acc acc', incl phis (mb_phis blk) ->
    FR (fun l l' => l' = map hmap l /\ map fst l = rev pre) acc acc' ->
    FR (fun l l' => l' = map hmap l /\ map fst l = rev (pre ++ map fst phis))
       (fold_left (phi_step pred st) phis acc)
       (fold_left (phi_step pred st') (map (fun '(d, args) => (s d, map (fun '(p, r) => (p, s r)) args)) phis) acc').
  Proof.
    intros B H phis. induction phis as [|[d args] phis IH]; intros pre acc acc' Hi Ha; simpl.
    - now rewrite app_nil_r.
    - replace (pre ++ d :: map fst phis) with ((pre ++ [d]) ++ map fst phis) by now rewrite <- app_assoc.
      apply IH; [intros x Hx; apply Hi; right; auto|].
      unfold phi_step. eapply frefines_bind; [exact Ha|intros l l' [-> Hl]].
      rewrite find_args.
      destruct (find (fun '(p, _) => Pos.eqb p pred) args) as [[q r]|] eqn:F; simpl; [|cutl].
      eapply frefines_bind; [eapply rd_ok; eauto|intros ? ? <-].
      + left. unfold phiargs. rewrite B. apply set_of_In, in_flat_map. exists (d, args).
        split; [apply Hi; left; auto|]. apply find_some in F as [F E].
        apply in_map_iff. exists (q, r). split; [auto|]. apply filter_In. auto.
      + apply frefines_ret. split; [reflexivity|]. simpl. rewrite Hl, rev_app_distr. reflexivity.
  Qed.

  Lemma phi_move_ok pred c blk (st : @mstate vreg) st' : block_of f c = Some blk -> st_rel (eliv pred c) st st' ->
    FR (st_rel (live c 0)) (phi_move (R := vreg) Pos.eqb pred (mb_phis blk) st)
      (phi_move (preg_eqb T) pred (map (fun '(d, args) => (s d, map (fun '(p, r) => (p, s r)) args)) (mb_phis blk)) st').
  Proof.
    intros B H. unfold phi_move, ITree.map, frefines. rewrite !bind_bind.
    eapply frefines_bind.
    { apply (phis_ok pred c blk st st' B H (mb_phis blk) [] (Ret []) (Ret [])); [apply incl_refl|].
      apply frefines_ret. auto. }
    intros l l' [-> Hl]. unfold frefines. rewrite !bind_ret_l. apply frefines_ret.
    rewrite <- map_rev. destruct H as (A & Hs & Hm).
    pose proof (fold_set_reg (R := vreg) Pos.eqb (rev l) st) as Fs.
    pose proof (fold_set_reg (preg_eqb T) (map hmap (rev l)) st') as Ft.
    split; [|split].
    2:{ etransitivity; [apply (proj1 (proj2 (Fs xH)))|].
        etransitivity; [|symmetry; apply (proj1 (proj2 (Ft (s xH))))]. exact Hs. }
    2:{ etransitivity; [apply (proj2 (proj2 (Fs xH)))|].
        etransitivity; [|symmetry; apply (proj2 (proj2 (Ft (s xH))))]. exact Hm. }
    assert (Hd : forall d, In d (map fst (rev l)) <-> PositiveSet.In d (phidefs f c)).
    { intros d. unfold phidefs. rewrite B, set_of_In, map_rev, <- in_rev.
      change (In d (@map (vreg * i64) vreg fst l) <-> In d (map fst (mb_phis blk))).
      rewrite Hl, <- in_rev. simpl. tauto. }
    intros v x Lv Hv. etransitivity; [apply (proj1 (Ft (s v)))|].
    refine (upds_agree (eliv pred c) _ _ _ _ _ _ A v x Lv _).
    3:{ etransitivity; [symmetry; apply (proj1 (Fs v))|exact Hv]. }
    - intros u Lu d Id E. apply (C3 c); [apply PositiveSet.union_spec; right; now apply Hd
                                       |apply PositiveSet.union_spec; left; now apply l_in_live|auto].
    - intros u Lu NI. right. split; [|auto]. now rewrite <- Hd.
  Qed.

  Lemma find_ok msg cur :
    FR (fun x y => y = map_block s x /\ PositiveMap.find cur (mf_blocks f) = Some x)
      (of_opt msg (PositiveMap.find cur (mf_blocks f))) (of_opt msg (PositiveMap.find cur (mf_blocks f'))).
  Proof.
    change (mf_blocks f') with (PositiveMap.map (map_block s) (mf_blocks f)). rewrite find_map.
    destruct (PositiveMap.find cur (mf_blocks f)); simpl; [apply frefines_ret; auto|cutl].
  Qed.

  Lemma block_ok fn sp pred cur (st : @mstate vreg) st' : st_rel (eliv pred cur) st st' ->
    FR (sum_rel (fun x y => fst x = fst y /\ st_rel (eliv cur (fst x)) (snd x) (snd y)) (@Logic.eq (i64 * cmem)))
      (mir_block T e (R := vreg) Pos.eqb fn f sp pred cur st) (mir_block T e (preg_eqb T) fn f' sp pred cur st').
  Proof.
    intros H. unfold mir_block.
    eapply frefines_bind; [apply find_ok|intros blk ? [-> B]].
    eapply frefines_bind; [apply (phi_move_ok pred cur blk st st' B H)|intros a a' Ha].
    eapply frefines_bind; [apply (body_ok fn sp cur blk B (mb_body blk) 0 a a'); [intros; simpl; auto|exact Ha]|].
    intros c c' Hc. simpl in Hc.
    assert (Hsucc : forall n, In n (mterm_succs (mb_term blk)) -> st_rel (eliv cur n) c c').
    { intros n Hn. eapply st_rel_mono; [|exact Hc]. intros v [Hv|[Hv1 Hv2]]; [eapply la_phi|eapply la_succ]; eauto. }
    change (mb_term (map_block s blk)) with (map_term s (mb_term blk)).
    destruct (mb_term blk) as [r|n|o ss bt bf| |] eqn:Et; simpl.
    - eapply frefines_bind; [eapply rd_ok; [exact Hc|eapply la_term; [exact B|try rewrite Et; simpl; auto]]|intros ? ? <-].
      apply frefines_ret. constructor. destruct Hc as (_ & _ & Hm). f_equal. f_equal. exact Hm.
    - apply frefines_ret. constructor. simpl. split; auto. apply Hsucc. try rewrite Et; simpl; auto.
    - eapply frefines_bind; [eapply rds_ok; [exact Hc|]|intros ? ? <-].
      { apply Forall_forall. intros; eapply la_term; [exact B|try rewrite Et; simpl; auto]. }
      eapply frefines_bind; [apply frefines_id_refl|intros [] ? <-]; apply frefines_ret; constructor; simpl;
        (split; [auto|]); apply Hsucc; try rewrite Et; simpl; auto.
    - cutl.
    - cutl.
  Qed.

  Lemma eliv_entry v : eliv (mf_entry f) (mf_entry f) v -> live (mf_entry f) 0 v.
  Proof.
    intros [H|[_ H]]; [|exact H]. exfalso. unfold phiargs, block_of in H.
    destruct (PositiveMap.find (mf_entry f) (mf_blocks f)) eqn:B.
    - rewrite (Hnophi _ eq_refl) in H. simpl in H. apply set_of_In in H. exact H.
    - apply PositiveSet.empty_spec in H. exact H.
  Qed.

  Lemma fun_ok fn args m sp :
    FR (@Logic.eq (i64 * cmem)) (mir_fun T e (R := vreg) Pos.eqb fn f args m sp) (mir_fun T e (preg_eqb T) fn f' args m sp).
  Proof.
    unfold mir_fun. eapply frefines_bind; [apply frefines_id_refl|intros m1 ? <-].
    change (mf_params f') with (map s (mf_params f)). change (mf_entry f') with (mf_entry f).
    destruct (bind_regs (R := vreg) Pos.eqb (mf_params f) args (fun _ => None)) as [rs|] eqn:E.
    2:{ unfold of_opt; simpl option_map; cutl. }
    destruct (bind_regs (preg_eqb T) (map s (mf_params f)) args (fun _ => None)) as [rt|] eqn:E'.
    2:{ exfalso. apply bind_regs_None in E'. rewrite length_map in E'.
        assert (HN := proj2 (bind_regs_None (R := vreg) Pos.eqb (mf_params f) args (fun _ => None)) E'). congruence. }
    eapply frefines_bind with (RT := fun x y => x = rs /\ y = rt); [apply frefines_ret; auto|intros ? ? [-> ->]].
    unfold run_cfg.
    eapply frefines_iter with (II := fun x y => fst (fst x) = fst (fst y) /\ snd (fst x) = snd (fst y) /\
                                       st_rel (eliv (fst (fst x)) (snd (fst x))) (snd x) (snd y)).
    - intros [[p c] a] [[p' c'] a'] (H1 & H2 & H3); simpl in *; subst.
      eapply frefines_bind; [apply block_ok; exact H3|]. intros r r' Hr.
      destruct Hr as [[n x] [n' x'] [Hn Hx]|? ? <-]; simpl in *; subst; apply frefines_ret; constructor; simpl; auto.
    - simpl. split; [auto|split; [auto|]]. split; simpl; [|auto].
      intros v x Ev Hv. apply eliv_entry in Ev.
      etransitivity; [apply (bind_regs_spec _ _ _ _ _ E' (s v))|]. rewrite combine_map_l.
      refine (upds_agree (fun _ => True) (live (mf_entry f) 0) (combine (mf_params f) args) (fun _ => None) (fun _ => None) _ _ _ v x Ev _).
      + intros u Lu d Id E0. apply (C4 d u); auto.
        * apply PositiveSet.union_spec. left. apply set_of_In.
          apply in_map_iff in Id as [[d' y] [<- Id]]. eapply in_combine_l; eauto.
        * apply PositiveSet.union_spec. right. now apply l_in_live.
      + auto.
      + intros ? ? _ Hn. discriminate.
      + etransitivity; [symmetry; apply (bind_regs_spec _ _ _ _ _ E v)|exact Hv].
  Qed.
End Proof.

Theorem apply_coloring_correct (T : TargetData) (e : env) (s : vreg -> preg T) f name args m sp :
  wf_mssa T f -> valid_coloring T f s ->
  frefines_id (mir_fun T e (R := vreg) Pos.eqb name f args m sp)
              (mir_fun T e (preg_eqb T) name (apply_coloring s f) args m sp).
Proof.
  intros W (L & HL & _ & C2 & C3 & C4).
  exact (fun_ok T e s f L HL (ssa_entry_nophi _ (check_mssa_sound _ W)) C2 C3 C4 name args m sp).
Qed.

Theorem regalloc_correct (T : TargetData) `{RegAllocator T} (e : env) f f' name args m sp :
  wf_mssa T f -> regalloc f = OK f' ->
  frefines_id (mir_v T e name f args m sp) (mir_fun T e (preg_eqb T) name f' args m sp).
Proof.
  intros W R. unfold regalloc, regalloc_with in R.
  apply res_bind_ok in R as (f1 & E1 & R). apply res_bind_ok in R as (c & E2 & R).
  injection R as <-.
  eapply frefines_id_trans; [exact (ra_spill_sound T e name f f1 args m sp W E1)|].
  apply apply_coloring_correct; [eapply ra_spill_wf; eauto|].
  apply (ra_color_sound T); [eapply ra_spill_wf; eauto|exact E2].
Qed.
