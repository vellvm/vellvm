(** * Correctness of scheduling (P5): [sd_fun] on [f] refines-equals [mir_fun] on [schedule T f]. *)

From Stdlib Require Import ZArith List String Bool PArith Lia SetoidList.
From Stdlib Require Import FSets.FMapPositive.
From ITree Require Import ITree Eq HeterogeneousRelations.
From Vellvm Require Import Numeric.Integers Utils.rutt_cutoff.
From Vellvm.Codegen Require Import Lib.Res Lib.Refine Sem.Events Sem.Word Sem.CMem Sem.FunSem
  IR.SDag IR.SDagSem IR.MIR Target.Desc ISel.Schedule RISCV.Lowering RISCV.Target.
Import ListNotations ITreeNotations.
Local Open Scope itree_scope.

Abbreviation FR := (frefines (@call_eq CallC) (@ans_eq CallC)).

Lemma fr_fail_l {A B} (RR : A -> B -> Prop) msg (t : itree (CallC +' CgE) B) :
  FR RR (fail msg) t.
Proof. unfold fail, cg_abort. apply ruttc_trigger_cutl. constructor. constructor. Qed.

Lemma fr_ub_l {A B} (RR : A -> B -> Prop) msg (t : itree (CallC +' CgE) B) :
  FR RR (ub msg) t.
Proof. unfold ub, cg_abort. apply ruttc_trigger_cutl. constructor. constructor. Qed.

Lemma fr_oom {A B} (RR : A -> B -> Prop) msg msg' :
  FR RR (oom msg : itree (CallC +' CgE) A) (oom msg').
Proof. unfold oom, cg_abort. apply ruttc_trigger_cutr. constructor. constructor. Qed.

Lemma fr_call {A B} (RR : A -> B -> Prop) g args m sp
  (k1 : i64 * cmem -> itree (CallC +' CgE) A) (k2 : i64 * cmem -> itree (CallC +' CgE) B) :
  (forall a, FR RR (k1 a) (k2 a)) ->
  FR RR (trigger (CCall g args m sp) >>= k1) (trigger (CCall g args m sp) >>= k2).
Proof.
  intros H. eapply ruttc_bind with (RR := @Logic.eq (i64 * cmem)).
  - apply ruttc_trigger.
    + constructor. constructor.
    + intros a b HA. inv_sums. exact (ans_eq_inv _ _ _ _ _ HA).
  - intros ? ? <-. apply H.
Qed.

Lemma decode_le_range bs : 0 <= decode_le bs < 2 ^ (8 * Z.of_nat (List.length bs)).
Proof.
  induction bs as [|b bs IH]; cbn [decode_le List.length]; [lia|].
  pose proof (unsigned_range b) as Hb. change (@modulus 8) with 256 in Hb.
  replace (8 * Z.of_nat (S (List.length bs))) with (8 + 8 * Z.of_nat (List.length bs)) by lia.
  rewrite Z.pow_add_r by lia. change (2 ^ 8) with 256. lia.
Qed.

Lemma load_range m a n v : load m a n = Some v -> 0 <= v < 2 ^ (8 * Z.of_nat n).
Proof.
  unfold load, peek. destruct all_acc; intros H; inversion H; subst.
  pose proof (decode_le_range (map (byte_at m) (range a n))).
  unfold range in H0. now rewrite !length_map, length_seq in H0.
Qed.

Lemma mod64 : @modulus 64 = 2 ^ 64.
Proof. reflexivity. Qed.

Lemma unsigned_repr_small (v : Z) : 0 <= v < 2 ^ 64 -> unsigned (repr v : i64) = v.
Proof. intros. rewrite unsigned_repr_eq, mod64. now apply Z.mod_small. Qed.

Lemma unsigned_repr_norm (v : Z) : unsigned (repr v : i64) = norm 64 v.
Proof. now rewrite unsigned_repr_eq, mod64. Qed.

Lemma fr_fail_bind {A B C} (RR : A -> B -> Prop) msg (k : C -> itree (CallC +' CgE) A)
  (t : itree (CallC +' CgE) B) : FR RR (fail msg >>= k) t.
Proof. unfold frefines, fail, cg_abort. rewrite bind_bind. apply ruttc_trigger_cutl. constructor. constructor. Qed.

Lemma fr_ub_bind {A B C} (RR : A -> B -> Prop) msg (k : C -> itree (CallC +' CgE) A)
  (t : itree (CallC +' CgE) B) : FR RR (ub msg >>= k) t.
Proof. unfold frefines, ub, cg_abort. rewrite bind_bind. apply ruttc_trigger_cutl. constructor. constructor. Qed.

Lemma map_u64 (ws : list i64) : map u64 (map unsigned ws) = ws.
Proof. induction ws; cbn; f_equal; auto. apply repr_unsigned. Qed.

Lemma u64_unsigned (w : i64) : u64 (unsigned w) = w.
Proof. apply repr_unsigned. Qed.

Lemma vr_of_ok nv i x : vr_of nv i = OK x -> PositiveMap.find i nv = Some x.
Proof. unfold vr_of. destruct PositiveMap.find; intros H; inversion H; auto. Qed.

Section Proof.
  Context (T : TargetData) (e : env).
  (** shortcut: only zero-extending loads of at most 8 bytes (RV64 has only [ld]); lift when
      sign-extending or narrow loads are selected. *)
  Hypothesis Hld : forall o n sx off, ld_spec T o = Some (n, sx, off) -> sx = false /\ (n <= 8)%nat.
  (** Every vreg of the source function is below [B]; scheduling allocates from [B] up. *)
  Context (B : vreg).

  Definition regs_rel (sr : PositiveMap.tree Z) (mr : vreg -> option i64) : Prop :=
    forall r v, (r < B)%positive -> PositiveMap.find r sr = Some v ->
      exists w, mr r = Some w /\ v = unsigned w.
  Definition srel (s : sstate) (m : @mstate positive) : Prop :=
    regs_rel (s_regs s) (ms_regs m) /\ s_mem s = ms_mem m.

  Lemma set_reg_other (m : @mstate positive) d w r : r <> d -> ms_regs (set_reg Pos.eqb m d w) r = ms_regs m r.
  Proof. intros H. cbn. unfold upd. now rewrite (proj2 (Pos.eqb_neq r d) H). Qed.

  Lemma set_reg_same (m : @mstate positive) d w : ms_regs (set_reg Pos.eqb m d w) d = Some w.
  Proof. cbn. unfold upd. now rewrite Pos.eqb_refl. Qed.

  Lemma srel_fresh s m d w : srel s m -> (B <= d)%positive -> srel s (set_reg Pos.eqb m d w).
  Proof.
    intros [HR HM] Hd; split; [|exact HM]. intros r v Hr Hf.
    rewrite set_reg_other by lia. eauto.
  Qed.

  Lemma srel_both s m r w :
    srel s m -> srel (mkSt (PositiveMap.add r (unsigned w) (s_regs s)) (s_mem s)) (set_reg Pos.eqb m r w).
  Proof.
    intros [HR HM]; split; [|exact HM]. intros r' v Hr Hf. cbn in Hf.
    destruct (Pos.eq_dec r' r) as [->|Hne].
    - rewrite PositiveMap.gss in Hf. inversion Hf. rewrite set_reg_same. eauto.
    - rewrite PositiveMap.gso in Hf by auto. rewrite set_reg_other by auto. eauto.
  Qed.

  Definition froms (d : sdag (opc T)) (r : vreg) : Prop :=
    exists j nd, PositiveMap.find j (d_nodes d) = Some nd /\ n_op nd = SCopyFromReg r.

  (** Copies read and write source vregs only; no DAG writes a vreg it also reads. *)
  Definition wf_copies (d : sdag (opc T)) : Prop :=
    forall j nd r, PositiveMap.find j (d_nodes d) = Some nd ->
      (n_op nd = SCopyFromReg r -> (r < B)%positive) /\
      (n_op nd = SCopyToReg r -> (r < B)%positive /\ ~ froms d r).

  Definition INV d (nv : PositiveMap.tree vreg) (n : vreg) (ne : PositiveMap.tree Z) s (m : @mstate positive)
    (l : list nid) : Prop :=
    (B <= n)%positive /\ srel s m /\ NoDup l /\ (forall i, In i l -> PositiveMap.find i nv = None) /\
    forall i r, PositiveMap.find i nv = Some r ->
      (r < n)%positive /\ ((B <= r)%positive \/ froms d r) /\
      exists w, PositiveMap.find i ne = Some (unsigned w) /\ ms_regs m r = Some w.

  Lemma inv_nodef d nv n ne s m i l v s' m' :
    INV d nv n ne s m (i :: l) -> srel s' m' ->
    (forall j r0, PositiveMap.find j nv = Some r0 -> ms_regs m' r0 = ms_regs m r0) ->
    INV d nv n (PositiveMap.add i v ne) s' m' l.
  Proof.
    intros (HB & _ & HND & HL & HE) HS HP. inversion HND; subst.
    assert (Hi : PositiveMap.find i nv = None) by (apply HL; now left).
    split; [auto|]. split; [exact HS|]. split; [auto|]. split; [intros; apply HL; now right|].
    intros j r Hj. destruct (HE _ _ Hj) as (? & ? & w & ? & ?).
    assert (j <> i) by congruence. repeat split; auto. exists w.
    rewrite PositiveMap.gso by auto. rewrite HP with (j := j); auto.
  Qed.

  Lemma inv_def d nv n ne s m i l s' m' n' r w v :
    INV d nv n ne s m (i :: l) -> srel s' m' ->
    (forall j r0, PositiveMap.find j nv = Some r0 -> ms_regs m' r0 = ms_regs m r0) ->
    (n <= n')%positive -> (r < n')%positive -> ((B <= r)%positive \/ froms d r) ->
    ms_regs m' r = Some w -> v = unsigned w ->
    INV d (PositiveMap.add i r nv) n' (PositiveMap.add i v ne) s' m' l.
  Proof.
    intros (HB & _ & HND & HL & HE) HS HP Hn Hr Hfr Hw ->. inversion HND; subst.
    assert (Hi : PositiveMap.find i nv = None) by (apply HL; now left).
    split; [lia|]. split; [exact HS|]. split; [auto|]. split.
    { intros j Hj. rewrite PositiveMap.gso by congruence. apply HL; now right. }
    intros j r0 Hj. destruct (Pos.eq_dec j i) as [->|Hne].
    - rewrite PositiveMap.gss in Hj. inversion Hj; subst. repeat split; auto.
      exists w. now rewrite PositiveMap.gss.
    - rewrite PositiveMap.gso in Hj by auto. destruct (HE _ _ Hj) as (? & ? & w' & ? & ?).
      repeat split; auto; [lia|]. exists w'. rewrite PositiveMap.gso by auto.
      rewrite HP with (j := j); auto.
  Qed.

  Lemma inv_fresh d nv n ne s m i l s' m' w v :
    INV d nv n ne s m (i :: l) -> s_regs s' = s_regs s -> s_mem s' = ms_mem m' ->
    ms_regs m' = ms_regs m -> v = unsigned w ->
    INV d (PositiveMap.add i n nv) (Pos.succ n) (PositiveMap.add i v ne) s'
        (set_reg Pos.eqb m' n w) l.
  Proof.
    intros HI Hs Hm Hr Hv. pose proof HI as (HB & [HR _] & _ & _ & HE).
    eapply inv_def; eauto; try lia.
    - apply srel_fresh; auto. split; auto. rewrite Hs, Hr. exact HR.
    - intros j r0 Hj. destruct (HE _ _ Hj) as (? & _). rewrite set_reg_other by lia. now rewrite Hr.
    - apply set_reg_same.
  Qed.

  Lemma args_ok d nv n ne s m l args xs :
    INV d nv n ne s m l -> res_map (vr_of nv) args = OK xs ->
    exists ws, opt_all (map (fun a => PositiveMap.find a ne) args) = Some (map unsigned ws) /\
      Forall2 (fun x w => ms_regs m x = Some w) xs ws.
  Proof.
    intros (_ & _ & _ & _ & HE) H. apply res_map_ok in H.
    induction H as [|a x args xs Ha _ IH].
    - exists []. auto.
    - destruct IH as (ws & H1 & H2). apply vr_of_ok in Ha.
      destruct (HE _ _ Ha) as (_ & _ & w & Hne & Hm).
      exists (w :: ws). cbn. rewrite Hne, H1. cbn. auto.
  Qed.

  Lemma rd_some (m : @mstate positive) (x : positive) w : ms_regs m x = Some w -> @rd positive m x = Ret w.
  Proof. unfold rd. now intros ->. Qed.

  Lemma rds_ok (m : @mstate positive) xs ws :
    Forall2 (fun x w => ms_regs m x = Some w) xs ws -> @rds positive m xs ≈ Ret ws.
  Proof.
    induction 1; cbn [rds]; [reflexivity|]. rewrite (rd_some _ _ _ H).
    rewrite bind_ret_l, IHForall2, bind_ret_l. reflexivity.
  Qed.

  Lemma node_ok fcur (mf : mfun (opc T) positive) sp d nv n i nd nv' n' c ne s m l :
    wf_copies d -> PositiveMap.find i (d_nodes d) = Some nd ->
    sched_node T nv n i nd = OK (nv', n', c) -> INV d nv n ne s m (i :: l) ->
    FR (fun '(v, s') m' => INV d nv' n' (PositiveMap.add i v ne) s' m' l)
       (eval_node T e fcur (mf_objs mf) sp d ne s nd) (exec_body T e Pos.eqb fcur mf sp m c).
  Proof.
    intros Hwf Hnd Hs HI. unfold frefines.
    pose proof HI as (HB & [HR HM] & HND & HL & HE).
    destruct nd as [op args ty]. unfold sched_node in Hs; cbn [n_op n_args] in Hs.
    unfold eval_node; cbn [n_op n_args n_ty].
    destruct op; try discriminate Hs.
    - (* SFrameIndex *)
      destruct args; [|discriminate]. inversion Hs; subst. cbn [opt_all map of_opt]; cbv beta iota fix delta [exec_body exec_instr].
      rewrite !bind_ret_l. apply ruttc_ret.
      eapply inv_fresh; eauto. now rewrite unsigned_repr_norm.
    - (* SCopyFromReg *)
      destruct args; [|discriminate]. inversion Hs; subst. cbn [opt_all map of_opt]; cbv beta iota fix delta [exec_body].
      rewrite bind_ret_l. destruct (PositiveMap.find r (s_regs s)) as [v|] eqn:Hf.
      2: { apply fr_fail_bind. }
      cbn [of_opt]. rewrite bind_ret_l. apply ruttc_ret.
      destruct (Hwf i _ r Hnd) as [Hlt _]. specialize (Hlt eq_refl).
      destruct (HR _ _ Hlt Hf) as (w & Hw & ->).
      eapply inv_def; eauto; try lia. split; auto. right. exists i, (mkNode (SCopyFromReg r) [] ty). auto.
    - (* SCopyToReg *)
      destruct args as [|a [|]]; try discriminate.
      apply res_bind_ok in Hs as (x & Hx & Hs). inversion Hs; subst.
      apply vr_of_ok in Hx. destruct (HE _ _ Hx) as (_ & _ & w & Hne & Hw).
      cbn [opt_all map]. rewrite Hne. cbn [option_map opt_all of_opt]; cbv beta iota fix delta [exec_body exec_instr].
      rewrite !bind_ret_l. rewrite (rd_some _ _ _ Hw). rewrite !bind_ret_l. apply ruttc_ret.
      destruct (Hwf i _ r Hnd) as [_ Hto]. destruct (Hto eq_refl) as [Hlt Hnf].
      eapply inv_nodef; eauto.
      + now apply srel_both.
      + intros j r0 Hj. destruct (HE _ _ Hj) as (_ & Hfr & _). apply set_reg_other.
        intros ->. destruct Hfr; [lia | contradiction].
    - (* SCall *)
      destruct (res_map (vr_of nv) args) as [|xs] eqn:Hxs; [discriminate|]. cbn in Hs.
      inversion Hs; subst. destruct (args_ok _ _ _ _ _ _ _ _ _ HI Hxs) as (ws & Ho & Hf2).
      rewrite Ho. cbn [of_opt]; cbv beta iota fix delta [exec_body exec_instr]. rewrite !bind_ret_l, bind_bind, (rds_ok _ _ _ Hf2),
        bind_ret_l, map_u64, HM, bind_bind.
      apply fr_call. intros [r m']. unfold frefines. rewrite !bind_ret_l. apply ruttc_ret.
      eapply inv_fresh; eauto.
    - (* SMach *)
      destruct (res_map (vr_of nv) args) as [|xs] eqn:Hxs; [discriminate|]. cbn in Hs.
      destruct (args_ok _ _ _ _ _ _ _ _ _ HI Hxs) as (ws & Ho & Hf2).
      rewrite Ho. cbn [of_opt]. rewrite bind_ret_l. unfold mach_eval.
      destruct (ld_spec T o) as [[[ln sx] off]|] eqn:Hl; destruct (st_spec T o) as [[sn soff]|] eqn:Hst.
      + destruct xs as [|x1 [|]]; try discriminate. inversion Hs; subst.
        inversion Hf2 as [|? w1 ? ? Hw1 Hf3]; subst. inversion Hf3; subst.
        destruct (Hld _ _ _ _ Hl) as [-> Hn8].
        cbn [map]; cbv beta iota fix delta [exec_body exec_instr]. rewrite (rd_some _ _ _ Hw1). rewrite bind_ret_l, Hl.
        rewrite u64_unsigned, HM.
        destruct (load (ms_mem m) (unsigned (add w1 (repr off))) ln) as [v|] eqn:Hld'.
        2: { cbn [of_opt_ub]. rewrite bind_bind. apply fr_ub_bind. }
        cbn [of_opt_ub]. rewrite ?bind_ret_l, ?bind_ret_r, ?bind_ret_l. apply ruttc_ret.
        eapply inv_fresh; eauto. rewrite unsigned_repr_small; auto.
        apply load_range in Hld'. assert (2 ^ (8 * Z.of_nat ln) <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia). lia.
      + destruct xs as [|x1 [|]]; try discriminate. inversion Hs; subst.
        inversion Hf2 as [|? w1 ? ? Hw1 Hf3]; subst. inversion Hf3; subst.
        destruct (Hld _ _ _ _ Hl) as [-> Hn8].
        cbn [map]; cbv beta iota fix delta [exec_body exec_instr]. rewrite (rd_some _ _ _ Hw1). rewrite bind_ret_l, Hl.
        rewrite u64_unsigned, HM.
        destruct (load (ms_mem m) (unsigned (add w1 (repr off))) ln) as [v|] eqn:Hld'.
        2: { cbn [of_opt_ub]. rewrite bind_bind. apply fr_ub_bind. }
        cbn [of_opt_ub]. rewrite ?bind_ret_l, ?bind_ret_r, ?bind_ret_l. apply ruttc_ret.
        eapply inv_fresh; eauto. rewrite unsigned_repr_small; auto.
        apply load_range in Hld'. assert (2 ^ (8 * Z.of_nat ln) <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia). lia.
      + destruct xs as [|x1 [|x2 [|]]]; try discriminate. inversion Hs; subst.
        inversion Hf2 as [|? w1 ? ? Hw1 Hf3]; subst. inversion Hf3 as [|? w2 ? ? Hw2 Hf4]; subst.
        inversion Hf4; subst.
        cbn [map]; cbv beta iota fix delta [exec_body exec_instr]. rewrite (rd_some _ _ _ Hw1), (rd_some _ _ _ Hw2).
        rewrite !bind_ret_l, Hst, u64_unsigned, HM.
        destruct (store (ms_mem m) (unsigned (add w2 (repr soff))) sn (unsigned w1)) as [m'|] eqn:Hsto.
        2: { cbn [of_opt_ub]. rewrite bind_bind. apply fr_ub_bind. }
        cbn [of_opt_ub]. rewrite ?bind_ret_l, ?bind_ret_r, ?bind_ret_l. apply ruttc_ret.
        eapply inv_nodef; eauto. split; auto.
      + inversion Hs; subst. cbv beta iota fix delta [exec_body exec_instr].
        rewrite (rds_ok _ _ _ Hf2), !bind_ret_l, bind_bind, map_u64.
        destruct (op_sem T o ws) as [r|] eqn:Hop.
        2: { cbn [of_opt]. rewrite bind_bind. apply fr_fail_bind. }
        cbn [of_opt]. rewrite ?bind_ret_l, ?bind_ret_r, ?bind_ret_l. apply ruttc_ret.
        eapply inv_fresh; eauto.
  Qed.

  Lemma regs_rel_set sr mr r w :
    regs_rel sr mr -> regs_rel (PositiveMap.add r (unsigned w) sr) (upd Pos.eqb mr r w).
  Proof.
    intros HR r' v Hr Hf. unfold upd.
    destruct (Pos.eq_dec r' r) as [->|Hne].
    - rewrite PositiveMap.gss in Hf. inversion Hf. rewrite Pos.eqb_refl. eauto.
    - rewrite PositiveMap.gso in Hf by auto. rewrite (proj2 (Pos.eqb_neq r' r) Hne). eauto.
  Qed.

  (** ** Nodes of one DAG. *)
  Definition sstep (dg : sdag (opc T)) :=
    fun (acc : res (PositiveMap.tree vreg * vreg * list (minstr (opc T) vreg))) (i : nid) =>
      do '(nv, next, code) <- acc;
      match PositiveMap.find i (d_nodes dg) with
      | Some n => do '(nv, next, c) <- sched_node T nv next i n; OK (nv, next, code ++ c)
      | None => Error "schedule: missing node"
      end.

  Lemma sstep_err dg l msg : fold_left (sstep dg) l (inl msg) = inl msg.
  Proof. induction l; cbn; auto. Qed.

  Lemma sstep_ok dg nv n code i : sstep dg (OK (nv, n, code)) i =
    match PositiveMap.find i (d_nodes dg) with
    | Some nd => res_bind (sched_node T nv n i nd) (fun x => let '(nv, next, c) := x in OK (nv, next, code ++ c))
    | None => Error "schedule: missing node"
    end.
  Proof. reflexivity. Qed.

  Lemma sched_node_mono nv n i nd nv' n' c :
    sched_node T nv n i nd = OK (nv', n', c) -> (n <= n')%positive.
  Proof.
    unfold sched_node, res_bind.
    destruct (n_op nd), (n_args nd) as [|a [|]]; cbn; try discriminate;
      repeat match goal with |- context [match ?x with _ => _ end] => destruct x end;
      intros H; inversion H; lia.
  Qed.

  Lemma sstep_fold dg l : forall nv n code0 nv' n' code,
    fold_left (sstep dg) l (OK (nv, n, code0)) = OK (nv', n', code) ->
    (n <= n')%positive /\ exists rest, code = code0 ++ rest.
  Proof.
    induction l as [|i l IH]; cbn [fold_left]; intros nv n code0 nv' n' code H.
    - inversion H; subst. split; [lia|]. exists []. now rewrite app_nil_r.
    - rewrite sstep_ok in H.
      destruct (PositiveMap.find i (d_nodes dg)) as [nd|]; [|unfold Error in H; now rewrite sstep_err in H].
      destruct (sched_node T nv n i nd) as [|[[nv1 n1] c]] eqn:Hs; cbn [res_bind] in H;
        [now rewrite sstep_err in H|]. apply sched_node_mono in Hs. destruct (IH _ _ _ _ _ _ H) as (? & rest & ->).
      split; [lia|]. exists (c ++ rest). now rewrite app_assoc.
  Qed.

  Lemma exec_body_app fcur (mf : mfun (opc T) positive) sp m c r :
    exec_body T e Pos.eqb fcur mf sp m (c ++ r) ≈
    (m' <- exec_body T e Pos.eqb fcur mf sp m c;; exec_body T e Pos.eqb fcur mf sp m' r).
  Proof.
    revert m; induction c as [|ins c IH]; intros m; cbn [app exec_body].
    - now rewrite bind_ret_l.
    - rewrite bind_bind. apply eutt_eq_bind. intros m'. apply IH.
  Qed.

  Lemma nodes_ok fcur (mf : mfun (opc T) positive) sp d (Hwf : wf_copies d) l :
    forall nv n code0 rest nv' n' ne s m,
    fold_left (sstep d) l (OK (nv, n, code0)) = OK (nv', n', code0 ++ rest) ->
    INV d nv n ne s m l ->
    FR (fun '(ne', s') m' => INV d nv' n' ne' s' m' [])
       (eval_nodes T e fcur (mf_objs mf) sp d l ne s) (exec_body T e Pos.eqb fcur mf sp m rest).
  Proof.
    unfold frefines. induction l as [|i l IH]; intros nv n code0 rest nv' n' ne s m H HI; cbn [fold_left eval_nodes] in H |- *.
    - injection H as <- <- Hc. rewrite <- (app_nil_r code0) in Hc at 1. apply app_inv_head in Hc. subst.
      cbn. apply ruttc_ret. exact HI.
    - rewrite sstep_ok in H.
      destruct (PositiveMap.find i (d_nodes d)) as [nd|] eqn:Hnd; [|unfold Error in H; now rewrite sstep_err in H].
      destruct (sched_node T nv n i nd) as [|[[nv1 n1] c]] eqn:Hs; cbn [res_bind] in H;
        [now rewrite sstep_err in H|]. destruct (sstep_fold _ _ _ _ _ _ _ _ H) as (_ & rest' & Hr).
      rewrite <- app_assoc in Hr. apply app_inv_head in Hr. subst rest.
      rewrite app_assoc in H.
      cbn [of_opt]. rewrite bind_ret_l, exec_body_app.
      eapply ruttc_bind. { eapply node_ok; eauto. }
      intros [v s'] m' HI'. eapply IH; eauto.
  Qed.

  (** ** Phis. *)
  Definition pstep (pred : bid) (st : @mstate positive) :=
    fun (acc : itree (CallC +' CgE) (list (positive * i64))) (x : positive * list (bid * positive)) =>
      let '(d, args) := x in
      l <- acc;;
      match find (fun '(p, _) => Pos.eqb p pred) args with
      | Some (_, r) => v <- rd st r;; Ret ((d, v) :: l)
      | None => fail "phi: no argument for predecessor"
      end.

  Lemma pstep_proper pred st phis : forall t t', t ≈ t' ->
    fold_left (pstep pred st) phis t ≈ fold_left (pstep pred st) phis t'.
  Proof.
    induction phis as [|[d args] phis IH]; intros t t' H; cbn; auto.
    apply IH. unfold pstep. rewrite H. reflexivity.
  Qed.

  Definition phis_below (phis : list (vreg * list (bid * vreg))) : Prop :=
    forall x args p r, In (x, args) phis -> In (p, r) args -> (r < B)%positive.

  Lemma phis_fold pred (st : @mstate positive) regs phis vs :
    regs_rel regs (ms_regs st) -> phis_below phis ->
    opt_all (map (fun '(x, args) =>
            match find (fun '(p, _) => Pos.eqb p pred) args with
            | Some (_, r) => option_map (fun v => (x, v)) (PositiveMap.find r regs)
            | None => None
            end) phis) = Some vs ->
    exists ws, Forall2 (fun '(x, v) '(d, w) => x = d /\ v = unsigned w) vs ws /\
      forall l, fold_left (pstep pred st) phis (Ret l) ≈ Ret (rev ws ++ l).
  Proof.
    intros HR. revert vs. induction phis as [|[x args] phis IH]; cbn; intros vs Hb H.
    - inversion H; subst. exists []. split; [constructor | intros; reflexivity].
    - match type of H with context [find ?g args] => destruct (find g args) as [[p0 r]|] eqn:Hfd end; [|cbn in H; discriminate].
      destruct (PositiveMap.find r regs) as [v|] eqn:Hv; [|cbn in H; discriminate]. cbn in H.
      destruct (opt_all _) as [vs'|] eqn:Ho; [|cbn in H; discriminate]. cbn in H. inversion H; subst.
      destruct (IH vs') as (ws & Hf & Hl); auto.
      { intros ? ? ? ? ? ?; eapply Hb; [right|]; eauto. }
      assert (Hr : (r < B)%positive).
      { apply find_some in Hfd as [Hin _]. eapply Hb; [left; reflexivity | exact Hin]. }
      destruct (HR _ _ Hr Hv) as (w & Hw & ->).
      exists ((x, w) :: ws). split; [constructor; auto|].
      intros l. rewrite pstep_proper.
      2: { unfold pstep. rewrite bind_ret_l. match goal with |- context [find ?g args] => replace (find g args) with (Some (p0, r)) by (symmetry; exact Hfd) end. rewrite (rd_some _ _ _ Hw), bind_ret_l. reflexivity. }
      rewrite Hl. cbn. now rewrite <- app_assoc.
  Qed.

  Lemma phis_set vs ws mem : Forall2 (fun '(x, v) '(d, w) => x = d /\ v = unsigned w) vs ws ->
    forall regs st, srel (mkSt regs mem) st ->
    srel (mkSt (fold_left (fun rs '(x, v) => PositiveMap.add x v rs) vs regs) mem)
         (fold_left (fun st '(d, v) => set_reg Pos.eqb st d v) ws st).
  Proof.
    induction 1 as [|[x v] [d w] vs ws [-> ->] _ IH]; cbn; auto.
    intros regs st H. apply IH. apply (srel_both (mkSt regs mem)). exact H.
  Qed.

  Lemma phi_ok pred (st : @mstate positive) s phis regs' :
    srel s st -> phis_below phis -> phi_assign pred phis (s_regs s) = Some regs' ->
    exists st', phi_move Pos.eqb pred phis st ≈ Ret st' /\ srel (mkSt regs' (s_mem s)) st'.
  Proof.
    intros [HR HM] Hb H. unfold phi_assign in H.
    destruct (opt_all _) as [vs|] eqn:Ho; [|discriminate]. inversion H; subst.
    destruct (phis_fold pred st _ _ _ HR Hb Ho) as (ws & Hf & Hl).
    exists (fold_left (fun st '(d, v) => set_reg Pos.eqb st d v) ws st). split.
    - unfold phi_move. change (fold_left _ phis (Ret [])) with (fold_left (pstep pred st) phis (Ret [])).
      rewrite Hl. unfold ITree.map. rewrite !bind_ret_l, app_nil_r, rev_involutive. reflexivity.
    - apply phis_set; auto. split; auto.
  Qed.

  (** ** One block. *)
  Definition brel := sum_rel (fun (x : bid * sstate) (y : bid * @mstate positive) =>
                                fst x = fst y /\ srel (snd x) (snd y)) (@Logic.eq (i64 * cmem)).

  Lemma block_ok fcur (f : sfun (opc T)) (mf : mfun (opc T) positive) sp pred c s m b mb next next' :
    mf_objs mf = sf_objs f ->
    PositiveMap.find c (sf_blocks f) = Some b -> PositiveMap.find c (mf_blocks mf) = Some mb ->
    sched_block T next b = OK (mb, next') -> (B <= next)%positive ->
    NoDup (d_order (sb_dag b)) -> wf_copies (sb_dag b) -> phis_below (sb_phis b) -> srel s m ->
    FR brel (sd_block T e fcur f sp pred c s) (mir_block T e Pos.eqb fcur mf sp pred c m).
  Proof.
    intros Hobj Hb Hmb Hs HB HND Hwf Hph HS. unfold frefines, sd_block, mir_block.
    rewrite Hb, Hmb. cbn [of_opt]. rewrite !bind_ret_l.
    unfold sched_block in Hs. apply res_bind_ok in Hs as ([[nv n] code] & Hf & Hs).
    change (fold_left (sstep (sb_dag b)) (d_order (sb_dag b)) (OK (PositiveMap.empty _, next, []))
            = OK (nv, n, code)) in Hf.
    apply res_bind_ok in Hs as (t & Ht & Hs). inversion Hs; subst mb. cbn [mb_phis mb_body mb_term].
    destruct (phi_assign pred (sb_phis b) (s_regs s)) as [regs|] eqn:Hpa.
    2: { cbn [of_opt]. apply fr_fail_bind. }
    destruct (phi_ok _ _ _ _ _ HS Hph Hpa) as (st & Hpm & HS').
    cbn [of_opt]. rewrite bind_ret_l, Hpm, bind_ret_l, <- Hobj.
    eapply ruttc_bind.
    { eapply (nodes_ok fcur mf sp _ Hwf _ _ _ [] code); [exact Hf|].
      split; [auto|]. split; [exact HS'|]. split; [auto|]. split.
      - intros; apply PositiveMap.gempty.
      - intros i r Hi. now rewrite PositiveMap.gempty in Hi. }
    intros [ne' s'] m' HI. pose proof HI as (_ & [HR HM] & _).
    destruct (d_term (sb_dag b)) eqn:Hterm; try discriminate Ht.
    - (* STRet *)
      apply res_bind_ok in Ht as (x & Hx & Ht). inversion Ht; subst.
      apply vr_of_ok in Hx. destruct HI as (_ & _ & _ & _ & HE). destruct (HE _ _ Hx) as (_ & _ & w & Hne & Hw).
      unfold get. rewrite Hne. cbn [of_opt]. rewrite (rd_some _ _ _ Hw), !bind_ret_l.
      apply ruttc_ret. constructor. now rewrite u64_unsigned, HM, Hobj.
    - (* STBr *)
      inversion Ht; subst. apply ruttc_ret. constructor. split; [reflexivity | split; auto].
    - (* STMach *)
      apply res_bind_ok in Ht as (xs & Hxs & Ht). inversion Ht; subst.
      destruct (args_ok _ _ _ _ _ _ _ _ _ HI Hxs) as (ws & Ho & Hf2).
      rewrite Ho. cbn [of_opt]. rewrite (rds_ok _ _ _ Hf2), !bind_ret_l, map_u64.
      destruct (br_sem T o ws) as [cnd|]; cbn [of_opt].
      + rewrite !bind_ret_l. apply ruttc_ret. constructor. split; [reflexivity | split; auto].
      + apply fr_fail_bind.
  Qed.
End Proof.

(** ** Whole function. *)
Section Fun.
  Context (T : TargetData).

  Definition gstep :=
    fun (acc : res (PositiveMap.tree (mblock (opc T) vreg) * vreg)) (kb : positive * sblock (opc T)) =>
      let '(k, b) := kb in
      do '(bs, next) <- acc;
      do '(mb, next) <- sched_block T next b;
      OK (PositiveMap.add k mb bs, next).

  Lemma gstep_err l msg : fold_left gstep l (inl msg) = inl msg.
  Proof. induction l as [|[]]; cbn; auto. Qed.

  Lemma sched_block_mono next b mb next' :
    sched_block T next b = OK (mb, next') -> (next <= next')%positive.
  Proof.
    unfold sched_block. intros H. apply res_bind_ok in H as ([[nv n] code] & Hf & H).
    change (fold_left (sstep T (sb_dag b)) (d_order (sb_dag b)) (OK (PositiveMap.empty _, next, []))
            = OK (nv, n, code)) in Hf.
    apply sstep_fold in Hf as [Hn _]. apply res_bind_ok in H as (t & _ & H). inversion H; subst. exact Hn.
  Qed.

  Lemma gfold l : forall bs0 n0 bs n,
    fold_left gstep l (OK (bs0, n0)) = OK (bs, n) -> NoDup (map fst l) ->
    (forall k, ~ In k (map fst l) -> PositiveMap.find k bs = PositiveMap.find k bs0) /\
    (forall k b, In (k, b) l -> exists nx mb nx', PositiveMap.find k bs = Some mb /\
       sched_block T nx b = OK (mb, nx') /\ (n0 <= nx)%positive).
  Proof.
    induction l as [|[k b] l IH]; cbn [fold_left map]; intros bs0 n0 bs n H HND.
    - inversion H; subst. split; [auto | intros ? ? []].
    - cbv beta iota delta [gstep res_bind OK] in H.
      destruct (sched_block T n0 b) as [|[mb n1]] eqn:Hb; cbv beta iota in H; [now rewrite gstep_err in H|].
      inversion HND as [|? ? Hk HND']; subst.
      destruct (IH _ _ _ _ H HND') as [Hout Hin]. pose proof (sched_block_mono _ _ _ _ Hb).
      split.
      + intros k' Hk'. rewrite Hout by (intro; apply Hk'; now right).
        rewrite PositiveMap.gso; auto. intros ->. apply Hk'. now left.
      + intros k' b' [Heq|Hin'].
        * inversion Heq; subst. exists n0, mb, n1. split; [|split; auto; lia].
          rewrite Hout by auto. apply PositiveMap.gss.
        * destruct (Hin _ _ Hin') as (nx & mb' & nx' & ? & ? & ?). exists nx, mb', nx'. split; auto. split; auto. lia.
  Qed.

  Lemma nodupA_keys {A} (l : list (positive * A)) :
    NoDupA (@PositiveMap.eq_key A) l -> NoDup (map fst l).
  Proof.
    induction 1 as [|[k a] l Hk _ IH]; constructor; auto. intros Hin.
    apply Hk. apply in_map_iff in Hin as ([k' a'] & Heq & Hin). apply InA_alt.
    exists (k', a'). split; auto. unfold PositiveMap.eq_key, PositiveMap.E.eq. cbn in *. auto.
  Qed.

  Lemma schedule_blocks f (mf : mfun (opc T) positive) : schedule T f = OK mf ->
    mf_objs mf = sf_objs f /\ mf_params mf = sf_params f /\ mf_entry mf = sf_entry f /\
    forall k b, PositiveMap.find k (sf_blocks f) = Some b ->
      exists nx mb nx', PositiveMap.find k (mf_blocks mf) = Some mb /\
        sched_block T nx b = OK (mb, nx') /\ (sf_vmax T f <= nx)%positive.
  Proof.
    unfold schedule. intros H. destruct (wf_sched_b T f); [|discriminate]. cbn [negb] in H.
    apply res_bind_ok in H as ([bs n] & Hf & H). inversion H; subst; cbn.
    change (fold_left gstep (PositiveMap.elements (sf_blocks f)) (OK (PositiveMap.empty _, sf_vmax T f))
            = OK (bs, n)) in Hf.
    destruct (gfold _ _ _ _ _ Hf) as [_ Hin]. { apply nodupA_keys, PositiveMap.elements_3w. }
    repeat split; auto. intros k b Hk. apply Hin. now apply PositiveMap.elements_correct.
  Qed.
End Fun.

Lemma bind_params_ok B ps : forall vs sr (mr : positive -> option i64) sr', regs_rel B sr mr -> bind_params ps vs sr = Some sr' ->
  exists mr', bind_regs Pos.eqb ps vs mr = Some mr' /\ regs_rel B sr' mr'.
Proof.
  induction ps as [|p ps IH]; intros [|v vs] sr mr sr' HR H; cbn in *; try discriminate.
  - inversion H; subst. eauto.
  - eapply IH; eauto. now apply regs_rel_set.
Qed.

(** Well-formedness of a selected DAG function needed by scheduling: no duplicate node in an
    evaluation order, copies and phi arguments on source vregs (below [sf_vmax]), and no block
    that writes (CopyToReg) a vreg it also reads (CopyFromReg). *)
Definition wf_sched T (f : sfun (opc T)) : Prop :=
  forall k b, PositiveMap.find k (sf_blocks f) = Some b ->
    NoDup (d_order (sb_dag b)) /\ wf_copies T (sf_vmax T f) (sb_dag b) /\
    phis_below (sf_vmax T f) (sb_phis b).

Lemma nodup_b_sound l : forall seen, nodup_b seen l = true ->
  NoDup l /\ forall x, In x l -> PositiveMap.find x seen = None.
Proof.
  induction l as [|x l IH]; cbn; intros seen H.
  - split; [constructor | tauto].
  - destruct (PositiveMap.find x seen) eqn:Hx; [discriminate|].
    destruct (IH _ H) as [HND Hl]. split.
    + constructor; auto. intros Hin. specialize (Hl _ Hin). now rewrite PositiveMap.gss in Hl.
    + intros y [<-|Hy]; auto. specialize (Hl _ Hy).
      destruct (Pos.eq_dec y x) as [->|Hne]; [now rewrite PositiveMap.gss in Hl|].
      now rewrite PositiveMap.gso in Hl.
Qed.

Lemma copies_ok_b_sound T B d : copies_ok_b T B d = true -> wf_copies T B d.
Proof.
  unfold copies_ok_b. intros H j nd r Hj. rewrite forallb_forall in H.
  specialize (H _ (PositiveMap.elements_correct _ _ Hj)). cbn in H.
  split; intros Hop; rewrite Hop in H.
  - now apply Pos.ltb_lt.
  - apply andb_prop in H as [H1 H2]. split; [now apply Pos.ltb_lt|].
    intros (j' & nd' & Hj' & Hop'). apply negb_true_iff in H2.
    assert (existsb (fun '(_, n') => is_from T r n') (PositiveMap.elements (d_nodes d)) = true) as Hc.
    { apply existsb_exists. exists (j', nd'). split; [now apply PositiveMap.elements_correct|].
      unfold is_from. rewrite Hop'. apply Pos.eqb_refl. }
    congruence.
Qed.

Lemma phis_ok_b_sound B phis : phis_ok_b B phis = true -> phis_below B phis.
Proof.
  unfold phis_ok_b. intros H x args p r Hin Hr. rewrite forallb_forall in H.
  specialize (H _ Hin). cbn in H. rewrite forallb_forall in H. specialize (H _ Hr). cbn in H.
  now apply Pos.ltb_lt.
Qed.

Lemma wf_sched_b_sound T f : wf_sched_b T f = true -> wf_sched T f.
Proof.
  unfold wf_sched_b. intros H k b Hk. rewrite forallb_forall in H.
  specialize (H _ (PositiveMap.elements_correct _ _ Hk)). cbn in H.
  apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  split; [now apply (nodup_b_sound _ _ H1)|].
  split; [now apply copies_ok_b_sound | now apply phis_ok_b_sound].
Qed.

Lemma schedule_wf T f mf : schedule T f = OK mf -> wf_sched T f.
Proof.
  unfold schedule. intros H. apply wf_sched_b_sound.
  destruct (wf_sched_b T f); [reflexivity | discriminate].
Qed.

Lemma rv_Hld : forall o n sx off, ld_spec T_rv o = Some (n, sx, off) -> sx = false /\ (n <= 8)%nat.
Proof. intros o n sx off H. cbn in H. destruct o; inversion H; subst; auto. Qed.

Theorem schedule_correct T e
  (Hld : forall o n sx off, ld_spec T o = Some (n, sx, off) -> sx = false /\ (n <= 8)%nat)
  (p : sprog (opc T)) fn f (mf : mfun (opc T) positive) args mem sp :
  PositiveMap.find fn p = Some f -> schedule T f = OK mf ->
  frefines_id (sd_fun T e p fn args mem sp) (mir_fun T e Pos.eqb fn mf args mem sp).
Proof.
  intros Hp Hs. pose proof (schedule_wf _ _ _ Hs) as Hwf. destruct (schedule_blocks T _ _ Hs) as (Hobj & Hpar & Hent & Hblk).
  set (B := sf_vmax T f) in *.
  unfold frefines_id, frefines, sd_fun, mir_fun. rewrite Hp. cbn [of_opt]. rewrite bind_ret_l, Hobj.
  unfold enter. destruct (sp - fsz e fn <? stk_limit e).
  { unfold oom, cg_abort. rewrite !bind_bind. apply ruttc_trigger_cutr. constructor. constructor. }
  rewrite !bind_ret_l.
  destruct (bind_params (sf_params f) args (PositiveMap.empty Z)) as [regs|] eqn:Hbp.
  2: { cbn [of_opt]. apply fr_fail_bind. }
  destruct (bind_params_ok B _ _ _ (fun _ : positive => None) _ ltac:(intros ? ? ? Hf; now rewrite PositiveMap.gempty in Hf) Hbp)
    as (rs & Hrs & HR).
  rewrite Hpar, Hrs. cbn [of_opt]. rewrite !bind_ret_l. unfold run_cfg. rewrite Hent.
  eapply ruttc_iter with (II := fun (x : bid * bid * sstate) (y : bid * bid * @mstate positive) =>
    fst (fst x) = fst (fst y) /\ snd (fst x) = snd (fst y) /\ srel B (snd x) (snd y)).
  2: { cbn. split; [reflexivity | split; [reflexivity | split; auto]]. }
  intros [[p1 c1] s1] [[p2 c2] m2] (Hpp & Hcc & HS). cbn in Hpp, Hcc, HS. subst p2 c2.
  destruct (PositiveMap.find c1 (sf_blocks f)) as [b|] eqn:Hb.
  2: { unfold sd_block. rewrite Hb. cbn [of_opt]. rewrite bind_bind. apply fr_fail_bind. }
  destruct (Hblk _ _ Hb) as (nx & mb & nx' & Hmb & Hsb & Hnx).
  destruct (Hwf _ _ Hb) as (HND & Hcp & Hph).
  eapply ruttc_bind. { eapply block_ok; eauto. }
  intros r1 r2 Hr. inversion Hr as [[b1 s1'] [b2 m2'] [Hb12 HS'] | x y Hxy]; subst; cbn in *.
  - apply ruttc_ret. constructor. cbn. auto.
  - apply ruttc_ret. constructor. reflexivity.
Qed.
