(** * P19: spilling is correct. *)

From Stdlib Require Import ZArith NArith List String Bool PArith Arith Lia Cantor.
From Stdlib Require Import FSets.FMapPositive MSets.MSetPositive SetoidList.
From ITree Require Import ITree Eq HeterogeneousRelations.
From Vellvm Require Import Numeric.Integers Utils.rutt_cutoff.
From Vellvm.Codegen Require Import Lib.Res Lib.Refine Sem.Events Sem.Word Sem.CMem Sem.FunSem
  IR.MIR Target.Desc Analysis.Dom Analysis.Live Analysis.SSA RegAlloc.Interface RegAlloc.Spill.
Import ListNotations ITreeNotations.
Local Open Scope itree_scope.

Abbreviation E := (CallC +' CgE).
Abbreviation FR := (frefines (@call_eq CallC) (@ans_eq CallC)).

(** ** Generic facts on trees *)

Definition Fails {A} (t : itree E A) : Prop :=
  exists (ev : CgE void) (k : void -> itree E A), cut_src void ev /\ t ≈ Vis (inr1 ev) k.

Lemma Fails_fail {A} msg : Fails (A := A) (fail msg).
Proof.
  exists (CgFail msg), (fun v : void => match v with end); split; [constructor|].
  unfold fail, cg_abort, trigger. rewrite bind_vis. apply eqit_Vis. intros [].
Qed.

Lemma Fails_bind {A B} (t : itree E A) (k : A -> itree E B) : Fails t -> Fails (ITree.bind t k).
Proof.
  intros (ev & k' & H & Ht). exists ev, (fun v => ITree.bind (k' v) k); split; auto.
  rewrite Ht, bind_vis. reflexivity.
Qed.

Lemma Fails_l {A B} (RR : A -> B -> Prop) t u : Fails t -> FR RR t u.
Proof.
  intros (ev & k & H & Ht). eapply ruttc_eutt_l; [exact Ht|].
  rcstep. cbn. apply EqCutL. now constructor.
Qed.

Lemma fr_refl {A} (t : itree E A) : FR Logic.eq t t.
Proof. exact (frefines_id_refl t). Qed.

Lemma fr_bind_same {A B C} (RR : B -> C -> Prop) (t : itree E A) k1 k2 :
  (forall x, FR RR (k1 x) (k2 x)) -> FR RR (ITree.bind t k1) (ITree.bind t k2).
Proof. intros H. eapply ruttc_bind; [apply fr_refl|]. intros ? ? <-. apply H. Qed.

Lemma Fails_eutt {A} (t u : itree E A) : t ≈ u -> Fails u -> Fails t.
Proof. intros H (ev & k & Hc & Hu). exists ev, k; split; auto. now rewrite H. Qed.

Lemma Fails_bind_ret {A B} (x : A) (k : A -> itree E B) : Fails (k x) -> Fails (ITree.bind (Ret x) k).
Proof. apply Fails_eutt. now rewrite bind_ret_l. Qed.

Abbreviation ms := (@mstate vreg).

(** ** Facts on the MIR semantics *)
Section MIRFacts.
  Context (T : TargetData) (e : env) (fn : fname) (sp : Z).
  Abbreviation mi := (minstr (opc T) vreg).
  Abbreviation xb := (exec_body T e (R := vreg) Pos.eqb fn).
  Abbreviation xi := (exec_instr T e (R := vreg) Pos.eqb fn).

  Lemma exec_body_app f (s : ms) l1 l2 :
    xb f sp s (l1 ++ l2) ≈ ITree.bind (xb f sp s l1) (fun s' => xb f sp s' l2).
  Proof.
    revert s; induction l1 as [|i l1 IH]; intros s; cbn.
    - now rewrite bind_ret_l.
    - rewrite bind_bind. setoid_rewrite IH. reflexivity.
  Qed.

  Lemma rd_ext (s1 s2 : ms) r1 r2 : ms_regs s1 r1 = ms_regs s2 r2 -> rd s1 r1 = rd s2 r2.
  Proof. unfold rd. now intros ->. Qed.

  Lemma rds_ext (s1 s2 : ms) l1 l2 : map (ms_regs s1) l1 = map (ms_regs s2) l2 -> rds s1 l1 = rds s2 l2.
  Proof.
    revert l2; induction l1 as [|r l1 IH]; intros [|r2 l2] H; cbn in *; try discriminate; auto.
    injection H as H1 H2. rewrite (rd_ext _ _ _ _ H1), (IH _ H2). reflexivity.
  Qed.

  Lemma rd_fails (s : ms) r : ms_regs s r = None -> Fails (rd s r).
  Proof. unfold rd. intros ->. apply Fails_fail. Qed.

  Lemma rds_fails (s : ms) l : (exists r, In r l /\ ms_regs s r = None) -> Fails (rds s l).
  Proof.
    induction l as [|r l IH]; intros (u & Hu & Hn); [destruct Hu|]. cbn.
    destruct Hu as [<- | Hu].
    - apply Fails_bind, rd_fails, Hn.
    - unfold rd at 1. destruct (ms_regs s r) eqn:Hr; cbn.
      + apply Fails_bind_ret, Fails_bind, IH. eauto.
      + apply Fails_bind, Fails_fail.
  Qed.

  Lemma rd_some (s : ms) r x : ms_regs s r = Some x -> rd s r = Ret x.
  Proof. unfold rd. now intros ->. Qed.

  Lemma exec_instr_fails f (s : ms) (i : mi) :
    (exists u, In u (instr_uses i) /\ ms_regs s u = None) -> Fails (xi f sp s i).
  Proof.
    intros (u & Hu & Hn). destruct i; cbn in Hu |- *; try contradiction.
    - apply Fails_bind, rds_fails; eauto.
    - destruct Hu as [<-|[]]. apply Fails_bind, rd_fails, Hn.
    - destruct Hu as [<-|[]]. apply Fails_bind, rd_fails, Hn.
    - destruct Hu as [<-|[<-|[]]].
      + apply Fails_bind, rd_fails, Hn.
      + destruct (ms_regs s s0) eqn:H0.
        * rewrite (rd_some _ _ _ H0). apply Fails_bind_ret, Fails_bind, rd_fails, Hn.
        * apply Fails_bind, rd_fails, H0.
    - destruct Hu as [<-|[]]. apply Fails_bind, rd_fails, Hn.
    - apply Fails_bind, rds_fails; eauto.
  Qed.

  Lemma loads_spec f (L : list (vreg * nat)) : forall (t : ms),
    (forall r k, In (r, k) L -> ms_slots t k <> None) ->
    exists t', xb f sp t (map (@ld (opc T)) L) ≈ Ret t' /\ ms_slots t' = ms_slots t /\
      ms_mem t' = ms_mem t /\ (forall r, ~ In r (map fst L) -> ms_regs t' r = ms_regs t r) /\
      (forall r k, In (r, k) L -> (forall k', In (r, k') L -> k' = k) -> ms_regs t' r = ms_slots t k).
  Proof.
    induction L as [|[r k] L IH]; intros t Hs; cbn.
    - exists t; split; [reflexivity|]; split; [auto|split; [auto|split; [auto|intros ? ? []]]].
    - destruct (ms_slots t k) as [v|] eqn:Hk; [|exfalso; apply (Hs r k); [now left | assumption]].
      destruct (IH (set_reg Pos.eqb t r v)) as (t' & H1 & H2 & H3 & H4 & H5).
      { intros r0 k0 Hin. apply (Hs r0 k0). now right. }
      exists t'. cbn in *. split; [|split; [|split; [|split]]]; auto.
      + unfold ld at 1. cbn. rewrite !bind_ret_l. exact H1.
      + intros r0 Hn. rewrite H4 by tauto. cbn. unfold upd.
        destruct (Pos.eqb_spec r0 r); [subst; tauto | auto].
      + intros r0 k0 Hin Hu.
        destruct (in_dec Pos.eq_dec r0 (map fst L)) as [Hm|Hm].
        * apply in_map_iff in Hm as ([? k1] & <- & Hm). cbn.
          cbn in Hu. assert (k1 = k0) as <- by (apply Hu; auto).
          apply (H5 _ k1 Hm). intros; apply Hu; auto.
        * rewrite H4 by auto. cbn. unfold upd.
          destruct Hin as [Heq | Hin]; [injection Heq as <- <-; now rewrite Pos.eqb_refl|].
          exfalso. apply Hm. apply in_map_iff. exists (r0, k0); auto.
  Qed.

  Lemma sts_spec f (L : list (vreg * nat)) : forall (t : ms),
    (forall r k, In (r, k) L -> ms_regs t r <> None) ->
    exists t', xb f sp t (map (@st (opc T)) L) ≈ Ret t' /\ ms_regs t' = ms_regs t /\
      ms_mem t' = ms_mem t /\ (forall k, (forall r, ~ In (r, k) L) -> ms_slots t' k = ms_slots t k) /\
      (forall r k, In (r, k) L -> (forall r', In (r', k) L -> ms_regs t r' = ms_regs t r) ->
                   ms_slots t' k = ms_regs t r).
  Proof.
    induction L as [|[r k] L IH]; intros t Hs; cbn.
    - exists t; split; [reflexivity|]; split; [auto|split; [auto|split; [auto|intros ? ? []]]].
    - unfold rd at 1.
      destruct (ms_regs t r) as [v|] eqn:Hr; [|exfalso; apply (Hs r k); [now left | assumption]].
      cbn [of_opt].
      set (t1 := mkMS (ms_regs t) (fun j => if Nat.eqb j k then Some v else ms_slots t j) (ms_mem t)).
      destruct (IH t1) as (t' & H1 & H2 & H3 & H4 & H5).
      { intros r0 k0 Hin. apply (Hs r0 k0). now right. }
      exists t'. cbn in *. split; [|split; [|split; [|split]]]; auto.
      + rewrite !bind_ret_l. exact H1.
      + intros k0 Hn. rewrite H4 by (intros r0 Hin; apply (Hn r0); auto). cbn.
        destruct (Nat.eqb_spec k0 k); [subst; exfalso; apply (Hn r); auto | auto].
      + intros r0 k0 Hin Hu.
        destruct (existsb (fun rk => Nat.eqb (snd rk) k0) L) eqn:Hex.
        * apply existsb_exists in Hex as ([r1 k1] & Hin1 & Hk1). cbn in Hk1.
          apply Nat.eqb_eq in Hk1; subst k1.
          rewrite (H5 r1 k0 Hin1).
          -- cbn. transitivity (ms_regs t r0); [apply Hu; now right | reflexivity].
          -- intros r' Hr'. cbn. rewrite (Hu r') by now right. now rewrite (Hu r1) by now right.
        * rewrite H4.
          -- cbn. destruct Hin as [Heq | Hin].
             ++ injection Heq as <- <-. rewrite Nat.eqb_refl. now rewrite Hr.
             ++ exfalso. assert (existsb (fun rk => Nat.eqb (snd rk) k0) L = true) as Hc
                  by (apply existsb_exists; exists (r0, k0); cbn; rewrite Nat.eqb_refl; auto).
                congruence.
          -- intros r1 Hin1. assert (existsb (fun rk => Nat.eqb (snd rk) k0) L = true) as Hc
               by (apply existsb_exists; exists (r1, k0); cbn; rewrite Nat.eqb_refl; auto).
             congruence.
  Qed.
End MIRFacts.

(** ** Facts on the fresh names and slots *)

Lemma fold_max_ge l : forall a, (a <= fold_left Pos.max l a)%positive.
Proof. induction l as [|x l IH]; intros a; cbn; [lia|]. etransitivity; [|apply IH]. lia. Qed.

Lemma fold_max_in l : forall a r, In r l -> (r <= fold_left Pos.max l a)%positive.
Proof.
  induction l as [|x l IH]; intros a r H; [destruct H|]. cbn. destruct H as [<-|H]; auto.
  etransitivity; [|apply fold_max_ge]. lia.
Qed.

Lemma fold_nmax_ge l : forall a, (a <= fold_left Nat.max l a)%nat.
Proof. induction l as [|x l IH]; intros a; cbn; [lia|]. etransitivity; [|apply IH]. lia. Qed.

Lemma fold_nmax_in l : forall a r, In r l -> (r <= fold_left Nat.max l a)%nat.
Proof.
  induction l as [|x l IH]; intros a r H; [destruct H|]. cbn. destruct H as [<-|H]; auto.
  etransitivity; [|apply fold_nmax_ge]. lia.
Qed.

Lemma index_of_inj u v l : In u l -> In v l -> index_of u l = index_of v l -> u = v.
Proof.
  induction l as [|x l IH]; intros Hu Hv H; [destruct Hu|]. cbn in H.
  destruct (Pos.eqb_spec x u), (Pos.eqb_spec x v); subst; auto; try discriminate.
  destruct Hu as [->|Hu]; [congruence|]. destruct Hv as [->|Hv]; [congruence|].
  injection H. auto.
Qed.

Lemma cantor_inj p q : Cantor.to_nat p = Cantor.to_nat q -> p = q.
Proof. intros H. rewrite <- (Cantor.cancel_of_to p), H. apply Cantor.cancel_of_to. Qed.

Lemma cpair_spec x y : cpair (N.of_nat x) (N.of_nat y) = N.of_nat (Cantor.to_nat (x, y)).
Proof.
  rewrite Cantor.to_nat_spec2. unfold cpair.
  now rewrite Nat2N.inj_add, Nat2N.inj_div, Nat2N.inj_mul, Nat2N.inj_succ, Nat2N.inj_add.
Qed.

Section Names.
  Context {opc : Type} (S : PositiveSet.t) (f : mfun opc vreg).

  Lemma find_in b blk : PositiveMap.find b (mf_blocks f) = Some blk -> In (b, blk) (fun_blocks f).
  Proof. intros H. apply PositiveMap.elements_correct, H. Qed.

  Lemma regs_vmax r : In r (regs_list f) -> (r <= vmax f)%positive.
  Proof. apply fold_max_in. Qed.

  Lemma block_regs_vmax b blk r :
    PositiveMap.find b (mf_blocks f) = Some blk -> In r (block_regs blk) -> (r <= vmax f)%positive.
  Proof.
    intros Hb Hr. apply regs_vmax. unfold regs_list. apply in_or_app; right.
    apply in_flat_map. exists (b, blk); split; auto. now apply find_in.
  Qed.

  Lemma instr_vmax b blk ins r :
    PositiveMap.find b (mf_blocks f) = Some blk -> In ins (mb_body blk) ->
    In r (instr_defs ins ++ instr_uses ins) -> (r <= vmax f)%positive.
  Proof.
    intros Hb Hi Hr. eapply block_regs_vmax; eauto. unfold block_regs.
    apply in_or_app; right; apply in_or_app; left. apply in_flat_map; eauto.
  Qed.

  Lemma term_vmax b blk r :
    PositiveMap.find b (mf_blocks f) = Some blk -> In r (term_uses (mb_term blk)) -> (r <= vmax f)%positive.
  Proof.
    intros Hb Hr. eapply block_regs_vmax; eauto. unfold block_regs.
    apply in_or_app; right; apply in_or_app; right; auto.
  Qed.

  Lemma phi_vmax b blk d args :
    PositiveMap.find b (mf_blocks f) = Some blk -> In (d, args) (mb_phis blk) ->
    (d <= vmax f)%positive /\ forall q v, In (q, v) args -> (v <= vmax f)%positive.
  Proof.
    intros Hb Hp. split; [|intros q v Hq]; eapply block_regs_vmax; eauto; unfold block_regs;
      apply in_or_app; left; apply in_flat_map; exists (d, args); split; auto; [now left|].
    right. apply in_map_iff. exists (q, v); auto.
  Qed.

  Lemma param_vmax r : In r (mf_params f) -> (r <= vmax f)%positive.
  Proof. intros H. apply regs_vmax. apply in_or_app; now left. Qed.

  Lemma vname_eq b s j :
    vname f b s j = Pos.of_succ_nat (Pos.to_nat (vmax f) + Cantor.to_nat (Pos.to_nat b, Cantor.to_nat (s, j))).
  Proof. unfold vname. rewrite cpair_spec, <- (positive_nat_N b), cpair_spec. lia. Qed.

  Lemma vname_gt b s j : (vmax f < vname f b s j)%positive.
  Proof.
    rewrite vname_eq. apply Pos2Nat.inj_lt. rewrite SuccNat2Pos.id_succ.
    pose proof (Cantor.to_nat_non_decreasing (Pos.to_nat b) (Cantor.to_nat (s, j))).
    pose proof (Pos2Nat.is_pos b). lia.
  Qed.

  Lemma vname_jreg b s j : vname f b s j <> jreg f.
  Proof.
    rewrite vname_eq. unfold jreg. intros H. apply (f_equal Pos.to_nat) in H.
    rewrite SuccNat2Pos.id_succ, Pos2Nat.inj_succ in H.
    pose proof (Cantor.to_nat_non_decreasing (Pos.to_nat b) (Cantor.to_nat (s, j))).
    pose proof (Pos2Nat.is_pos b). lia.
  Qed.

  Lemma jreg_gt : (vmax f < jreg f)%positive.
  Proof. unfold jreg. lia. Qed.

  Lemma vname_inj b s j b' s' j' : vname f b s j = vname f b' s' j' -> b = b' /\ s = s' /\ j = j'.
  Proof.
    rewrite !vname_eq. intros H. apply SuccNat2Pos.inj in H. apply Nat.add_cancel_l in H.
    apply cantor_inj in H. pose proof (f_equal fst H) as Hb. pose proof (f_equal snd H) as H2.
    cbn [fst snd] in Hb, H2. apply cantor_inj in H2.
    injection H2 as -> ->.
    split; auto. now apply Pos2Nat.inj.
  Qed.

  Lemma slot_ge v : (sbase f <= slot S f v)%nat.
  Proof. unfold slot. lia. Qed.

  Lemma slot_inj u v : spilled S u = true -> spilled S v = true -> slot S f u = slot S f v -> u = v.
  Proof.
    unfold spilled, slot. intros Hu Hv H. apply Nat.add_cancel_l in H.
    apply PositiveSet.mem_spec in Hu, Hv. apply PositiveSet.elements_spec1 in Hu, Hv.
    apply SetoidList.InA_alt in Hu as (? & <- & Hu). apply SetoidList.InA_alt in Hv as (? & <- & Hv).
    eapply index_of_inj; eauto.
  Qed.

  Lemma sbase_gt b blk ins k :
    PositiveMap.find b (mf_blocks f) = Some blk -> In ins (mb_body blk) -> In k (instr_slots ins) ->
    (k < sbase f)%nat.
  Proof.
    intros Hb Hi Hk. unfold sbase. apply Nat.lt_le_trans with (Datatypes.S k); [lia|]. apply fold_nmax_in.
    apply in_map. apply in_flat_map. exists (b, blk); split; [now apply find_in|]. apply in_flat_map; eauto.
  Qed.
End Names.

(** ** Lists with indices *)

Lemma In_concat_mapi {A B} (g : nat -> A -> list B) l : forall n x,
  In x (List.concat (mapi g n l)) <-> exists j a, nth_error l j = Some a /\ In x (g (n + j)%nat a).
Proof.
  induction l as [|a l IH]; intros n x; cbn.
  - split; [intros []|]. intros (j & ? & H & _). destruct j; discriminate.
  - rewrite in_app_iff, IH. split.
    + intros [H | (j & b & Hj & H)]; [exists O, a; rewrite Nat.add_0_r; auto|].
      exists (Datatypes.S j), b; split; auto. now replace (n + Datatypes.S j)%nat with (Datatypes.S n + j)%nat by lia.
    + intros ([|j] & b & Hj & H); cbn in Hj.
      * injection Hj as <-. rewrite Nat.add_0_r in H. auto.
      * right. exists j, b; split; auto. now replace (Datatypes.S n + j)%nat with (n + Datatypes.S j)%nat by lia.
Qed.

Lemma nth_error_mapi {A B} (g : nat -> A -> B) l : forall n j,
  nth_error (mapi g n l) j = option_map (g (n + j)%nat) (nth_error l j).
Proof.
  induction l as [|a l IH]; intros n [|j]; cbn; auto.
  - now rewrite Nat.add_0_r.
  - rewrite IH. now replace (Datatypes.S n + j)%nat with (n + Datatypes.S j)%nat by lia.
Qed.

Lemma map_mapi_ext {A B C} (g : nat -> A -> B) (h : B -> C) (h' : A -> C) l : forall n,
  (forall j a, nth_error l j = Some a -> h (g (n + j)%nat a) = h' a) -> map h (mapi g n l) = map h' l.
Proof.
  induction l as [|a l IH]; intros n H; cbn; auto. f_equal.
  - specialize (H O a eq_refl). now rewrite Nat.add_0_r in H.
  - apply IH. intros j b Hj. replace (Datatypes.S n + j)%nat with (n + Datatypes.S j)%nat by lia.
    exact (H (Datatypes.S j) b Hj).
Qed.

Lemma uses_ren {opc} (r : nat -> vreg -> vreg) (i : minstr opc vreg) :
  instr_uses (ren_uses r i) = mapi r 0 (instr_uses i).
Proof. destruct i; reflexivity. Qed.

Lemma defs_ren {opc} (r : nat -> vreg -> vreg) (i : minstr opc vreg) :
  instr_defs (ren_uses r i) = instr_defs i.
Proof. destruct i; reflexivity. Qed.

Lemma Forall2_mapi {A B} (P : A -> B -> Prop) (g : nat -> A -> B) l : forall n,
  (forall i a, nth_error l i = Some a -> P a (g (n + i)%nat a)) -> Forall2 P l (mapi g n l).
Proof.
  induction l as [|a l IH]; intros n H; cbn; constructor.
  - specialize (H O a eq_refl). now rewrite Nat.add_0_r in H.
  - apply IH. intros i x Hi. replace (Datatypes.S n + i)%nat with (n + Datatypes.S i)%nat by lia.
    exact (H (Datatypes.S i) x Hi).
Qed.

(** ** Parallel phi moves *)
Section Phi.
  Context (pred : bid) (s t : ms).
  Abbreviation phi := (vreg * list (bid * vreg))%type.

  Definition AR (a a' : bid * vreg) : Prop :=
    fst a = fst a' /\ (fst a = pred -> forall x, ms_regs s (snd a) = Some x -> ms_regs t (snd a') = Some x).
  Definition PR (p p' : phi) : Prop := fst p = fst p' /\ Forall2 AR (snd p) (snd p').

  Lemma find_rel args args' : Forall2 AR args args' ->
    (find (fun '(q, _) => Pos.eqb q pred) args = None /\ find (fun '(q, _) => Pos.eqb q pred) args' = None) \/
    exists r r', find (fun '(q, _) => Pos.eqb q pred) args = Some (pred, r) /\
                 find (fun '(q, _) => Pos.eqb q pred) args' = Some (pred, r') /\
                 forall x, ms_regs s r = Some x -> ms_regs t r' = Some x.
  Proof.
    induction 1 as [|[q r] [q' r'] args args' [Hq Ha] _ IH]; cbn in *; [now left|]. subst q'.
    destruct (Pos.eqb_spec q pred); [subst; right; exists r, r'; auto | exact IH].
  Qed.

  Abbreviation step := (fun (st : ms) (acc : itree E (list (vreg * i64))) (p : phi) =>
    let '(d, args) := p in
    l <- acc;;
    match find (fun '(p, _) => Pos.eqb p pred) args with
    | Some (_, r) => v <- rd st r;; Ret ((d, v) :: l)
    | None => fail "phi: no argument for predecessor"
    end).

  Lemma fold_fails (st : ms) phis : forall acc, Fails acc -> Fails (fold_left (step st) phis acc).
  Proof. induction phis as [|[d args] phis IH]; intros acc H; cbn; auto. apply IH, Fails_bind, H. Qed.

  Lemma phi_fold phis phis' : Forall2 PR phis phis' -> forall acc acc' l0,
    acc ≈ Ret l0 -> acc' ≈ Ret l0 ->
    Fails (fold_left (step s) phis acc) \/
    exists l, fold_left (step s) phis acc ≈ Ret l /\ fold_left (step t) phis' acc' ≈ Ret l /\
              map fst l = rev (map fst phis) ++ map fst l0.
  Proof.
    induction 1 as [|[d args] [d' args'] phis phis' [Hd Ha] _ IH]; intros acc acc' l0 H1 H2; cbn in *.
    - right; exists l0; auto.
    - subst d'. destruct (find_rel _ _ Ha) as [[-> ->] | (r & r' & -> & -> & Hr)].
      + left. apply fold_fails. apply (Fails_eutt _ (fail "phi: no argument for predecessor")).
        { rewrite H1, bind_ret_l. reflexivity. }
        apply Fails_fail.
      + destruct (ms_regs s r) as [x|] eqn:Hx.
        * match goal with |- Fails (fold_left _ _ ?A) \/ exists _, _ /\ fold_left _ _ ?B ≈ _ /\ _ =>
            destruct (IH A B ((d, x) :: l0)) as [?|(l & Hl1 & Hl2 & Hl3)]; [| |now left|] end.
          -- rewrite H1, bind_ret_l. unfold rd. rewrite Hx. cbn. now rewrite bind_ret_l.
          -- rewrite H2, bind_ret_l. unfold rd. rewrite (Hr x eq_refl). cbn. now rewrite bind_ret_l.
          -- right. exists l. split; [|split]; auto. rewrite Hl3. cbn. now rewrite <- app_assoc.
        * left. apply fold_fails. apply (Fails_eutt _ (v <- rd s r;; Ret ((d, v) :: l0))).
          { rewrite H1, bind_ret_l. reflexivity. }
          apply Fails_bind, rd_fails, Hx.
  Qed.
End Phi.

Definition setall (vs : list (vreg * i64)) (st : ms) : ms :=
  fold_left (fun (st : ms) '((d, v) : vreg * i64) => set_reg (R := vreg) Pos.eqb st d v) vs st.

Lemma setall_spec vs : forall (st : ms),
  ms_slots (setall vs st) = ms_slots st /\ ms_mem (setall vs st) = ms_mem st /\
  (forall r, ~ In r (map fst vs) -> ms_regs (setall vs st) r = ms_regs st r) /\
  (forall r, In r (map fst vs) -> ms_regs (setall vs st) r <> None).
Proof.
  induction vs as [|[d v] vs IH]; intros st; cbn.
  - repeat split; auto.
  - destruct (IH (set_reg Pos.eqb st d v)) as (H1 & H2 & H3 & H4). cbn in *.
    split; [|split; [|split]]; auto.
    + intros r Hn. rewrite H3 by tauto. unfold upd. destruct (Pos.eqb_spec r d); [subst; tauto|auto].
    + intros r [->|Hin]; auto. destruct (in_dec Pos.eq_dec r (map fst vs)); auto.
      rewrite H3 by auto. unfold upd. now rewrite Pos.eqb_refl.
Qed.

Lemma setall_eq vs : forall (s t : ms) r,
  (In r (map fst vs) \/ ms_regs t r = ms_regs s r) -> ms_regs (setall vs t) r = ms_regs (setall vs s) r.
Proof.
  induction vs as [|[d v] vs IH]; intros s t r H; cbn in *.
  - destruct H as [[]|]; auto.
  - apply IH. cbn. unfold upd. destruct (Pos.eqb_spec r d); auto.
    destruct H as [[<-|]|]; auto; tauto.
Qed.

Lemma phi_move_sim pred (s t : ms) phis phis' : Forall2 (PR pred s t) phis phis' ->
  Fails (phi_move Pos.eqb pred phis s) \/
  exists vs, phi_move Pos.eqb pred phis s ≈ Ret (setall vs s) /\
             phi_move Pos.eqb pred phis' t ≈ Ret (setall vs t) /\ map fst vs = map fst phis.
Proof.
  intros H. unfold phi_move.
  destruct (phi_fold pred s t phis phis' H (Ret []) (Ret []) [] (reflexivity _) (reflexivity _))
    as [Hf | (l & Hl1 & Hl2 & Hl3)].
  - left. apply Fails_bind. unfold ITree.map. apply Fails_bind, Hf.
  - right. exists (rev l). split; [|split].
    + unfold ITree.map. rewrite Hl1, !bind_ret_l. reflexivity.
    + unfold ITree.map. rewrite Hl2, !bind_ret_l. reflexivity.
    + rewrite map_rev, Hl3, app_nil_r. apply rev_involutive.
Qed.


Lemma fr_prefix {A B} (RR : A -> B -> Prop) (P : ms -> ms -> Prop) (s1 : ms) (u : itree E ms)
  (K1 : ms -> itree E A) (K2 : ms -> itree E B) :
  FR P (Ret s1) u -> (forall s t, P s t -> FR RR (K1 s) (K2 t)) -> FR RR (K1 s1) (ITree.bind u K2).
Proof.
  intros H1 H2. eapply ruttc_eutt_l; [symmetry; apply eq_sub_eutt, (bind_ret_l s1 K1)|].
  eapply ruttc_bind; eauto.
Qed.

Lemma bind_regs_spec ps : forall vs (rs0 rs : vreg -> option i64), bind_regs Pos.eqb ps vs rs0 = Some rs ->
  forall v, rs v <> None <-> (In v ps \/ rs0 v <> None).
Proof.
  induction ps as [|p ps IH]; intros [|x vs] rs0 rs H v; cbn in H; try discriminate.
  - injection H as <-. cbn. tauto.
  - rewrite (IH _ _ _ H v). cbn. unfold upd. destruct (Pos.eqb_spec v p).
    + subst. split; intros _; [left; now left | right; discriminate].
    + assert (p <> v) by congruence. tauto.
Qed.

Lemma wf_entry {opc} (f : mfun opc vreg) : check_mssa f = OK tt ->
  forall b blk, PositiveMap.find b (mf_blocks f) = Some blk -> ~ In (mf_entry f) (mterm_succs (mb_term blk)).
Proof.
  intros H b blk Hb Hin.
  assert (Hp : preds f (mf_entry f) <> []).
  { unfold preds. intros Hn. assert (Hf : In (b, blk) (filter (fun '(_, blk) => existsb (Pos.eqb (mf_entry f)) (mterm_succs (mb_term blk))) (fun_blocks f))).
    { apply filter_In; split; [now apply find_in|]. apply existsb_exists. exists (mf_entry f). now rewrite Pos.eqb_refl. }
    destruct (filter _ _); [destruct Hf | discriminate]. }
  destruct (preds f (mf_entry f)) eqn:Hpr; [now apply Hp|].
  unfold check_mssa in H. rewrite Hpr in H.
  replace (match b0 :: l with [] => true | _ => false end) with false in H by reflexivity.
  repeat (match type of H with
          | (if negb false then _ else _) = _ => cbn [negb] in H; discriminate H
          | (if ?c then _ else _) = _ => destruct c; [discriminate|]
          | _ => cbv zeta in H
          end).
Qed.


Lemma Forall2_diag' {A} (P : A -> A -> Prop) l : (forall x, In x l -> P x x) -> Forall2 P l l.
Proof. induction l; constructor; auto using in_eq, in_cons. Qed.

Lemma uniq_succs_in {opc} (t0 : mterm opc vreg) n : In n (mterm_succs t0) -> In n (uniq_succs t0).
Proof. destruct t0; cbn; auto. destruct (Pos.eqb_spec bt bf); subst; cbn; tauto. Qed.

(** ** Simulation *)
Section Sim.
  Context (T : TargetData) (e : env) (fn : fname) (sp : Z) (S : PositiveSet.t) (f : mfun (opc T) vreg).
  Abbreviation xb := (exec_body T e (R := vreg) Pos.eqb fn).
  Abbreviation xi := (exec_instr T e (R := vreg) Pos.eqb fn).
  Abbreviation f' := (spill_set S f).

  Definition MR0 (s t : ms) : Prop :=
    (forall r, (r <= vmax f)%positive -> ms_regs t r = ms_regs s r) /\
    (forall k, (k < sbase f)%nat -> ms_slots t k = ms_slots s k) /\ ms_mem t = ms_mem s.
  Definition R3 (s t : ms) : Prop :=
    forall v x, spilled S v = true -> ms_regs s v = Some x -> ms_slots t (slot S f v) = Some x.
  Definition R4 (t : ms) : Prop := forall v, In v (junk_set S f) -> ms_slots t (slot S f v) <> None.
  Definition MR (s t : ms) : Prop := MR0 s t /\ R3 s t /\ R4 t.

  Definition sL (ds : list vreg) : list (vreg * nat) := map (fun d => (d, slot S f d)) (filter (spilled S) ds).

  Lemma sL_in ds r k : In (r, k) (sL ds) -> In r ds /\ spilled S r = true /\ k = slot S f r.
  Proof.
    unfold sL. intros (d & Heq & Hin)%in_map_iff. injection Heq as <- <-.
    apply filter_In in Hin as [? ?]. auto.
  Qed.

  Lemma stores_post ds (s' t2 : ms) :
    MR0 s' t2 -> R4 t2 ->
    (forall v x, spilled S v = true -> ~ In v ds -> ms_regs s' v = Some x -> ms_slots t2 (slot S f v) = Some x) ->
    (forall d, In d ds -> ms_regs t2 d = ms_regs s' d /\ ms_regs s' d <> None) ->
    FR MR (Ret s') (xb f' sp t2 (stores S f ds)).
  Proof.
    intros (H1 & H2 & Hmem) H4 H3 Hd.
    destruct (sts_spec T e fn sp f' (sL ds) t2) as (t3 & Hx & Hr & Hm & Hk & Hv).
    { intros r k (Hin & _ & _)%sL_in. destruct (Hd r Hin) as [-> ?]; auto. }
    eapply ruttc_eutt_r; [symmetry; exact Hx|]. apply ruttc_ret.
    assert (Huniq : forall r k r', In (r, k) (sL ds) -> In (r', k) (sL ds) -> r' = r).
    { intros r k r' (_ & Hs1 & ->)%sL_in (_ & Hs2 & Heq)%sL_in. eapply slot_inj; eauto. }
    assert (Hnot : forall k, (forall r, In (r, k) (sL ds) -> False) -> ms_slots t3 k = ms_slots t2 k).
    { intros k Hn. apply Hk. intros r Hin. eapply Hn; eauto. }
    split; [split; [|split]|split].
    - intros r Hr'. rewrite Hr. auto.
    - intros k Hk'. rewrite Hnot; auto. intros r (_ & _ & ->)%sL_in. pose proof (slot_ge S f r). lia.
    - congruence.
    - intros v x Hs Hx'. destruct (in_dec Pos.eq_dec v ds) as [Hin|Hin].
      + assert (Hv' : In (v, slot S f v) (sL ds)) by (apply in_map_iff; exists v; split; auto; apply filter_In; auto).
        rewrite (Hv v _ Hv'). { destruct (Hd v Hin) as [-> _]; auto. }
        intros r' Hr'. now rewrite (Huniq _ _ _ Hv' Hr').
      + rewrite Hnot; [apply H3; auto|]. intros r (Hr0 & Hsr & Heq)%sL_in.
        apply Hin. rewrite (slot_inj S f v r Hs Hsr Heq). auto.
    - intros v Hv' Hn.
      destruct (existsb (fun rk => Nat.eqb (snd rk) (slot S f v)) (sL ds)) eqn:Hex.
      + apply existsb_exists in Hex as ([r k] & Hin & Hk'). cbn in Hk'. apply Nat.eqb_eq in Hk'; subst k.
        rewrite (Hv r _ Hin) in Hn. { apply sL_in in Hin as (Hin & _). apply (Hd r Hin). destruct (Hd r Hin) as [<- _]. auto. }
        intros r' Hr'. now rewrite (Huniq _ _ _ Hin Hr').
      + rewrite Hnot in Hn; [apply (H4 v Hv' Hn)|]. intros r Hin.
        assert (existsb (fun rk => Nat.eqb (snd rk) (slot S f v)) (sL ds) = true) as Hc
          by (apply existsb_exists; exists (r, slot S f v); cbn; rewrite Nat.eqb_refl; auto).
        congruence.
  Qed.

  Definition Qi (ds : list vreg) (s' t2 : ms) : Prop :=
    MR0 s' t2 /\ R4 t2 /\
    (forall v x, spilled S v = true -> ~ In v ds -> ms_regs s' v = Some x -> ms_slots t2 (slot S f v) = Some x) /\
    (forall d, In d ds -> ms_regs t2 d = ms_regs s' d /\ ms_regs s' d <> None).

  Lemma post_set (s t : ms) d v : (d <= vmax f)%positive -> MR0 s t -> R3 s t -> R4 t ->
    Qi [d] (set_reg Pos.eqb s d v) (set_reg Pos.eqb t d v).
  Proof.
    intros Hd (H1 & H2 & Hm) H3 H4. unfold Qi, MR0, R4 in *. cbn. unfold upd.
    split; [split; [|split]|split; [|split]]; auto.
    - intros r Hr. destruct (Pos.eqb r d); auto.
    - intros u x Hs Hn. destruct (Pos.eqb_spec u d); [subst; exfalso; apply Hn; now left|]. apply H3; auto.
    - intros d' [<-|[]]. rewrite Pos.eqb_refl. split; congruence.
  Qed.

  Lemma post_nodef (s t : ms) : MR0 s t -> R3 s t -> R4 t -> Qi [] s t.
  Proof. intros H0 H3 H4. split; [|split; [|split]]; auto. intros ? []. Qed.

  Lemma instr_core b blk (ins : minstr (opc T) vreg) (r : nat -> vreg -> vreg) (s t1 : ms) :
    PositiveMap.find b (mf_blocks f) = Some blk -> In ins (mb_body blk) ->
    MR0 s t1 -> R3 s t1 -> R4 t1 ->
    map (ms_regs t1) (mapi r 0 (instr_uses ins)) = map (ms_regs s) (instr_uses ins) ->
    FR (Qi (instr_defs ins)) (xi f sp s ins) (xi f' sp t1 (ren_uses r ins)).
  Proof.
    intros Hb Hi H0 H3 H4 HU.
    assert (Hd : forall d, In d (instr_defs ins) -> (d <= vmax f)%positive)
      by (intros d Hd'; eapply instr_vmax; eauto; apply in_or_app; auto).
    pose proof H0 as (H1 & H2 & Hm).
    destruct ins as [o d ss | d x | d k | o d bb | o x bb | d k | x k | d g args | g site];
      cbn [ren_uses instr_uses instr_defs exec_instr] in HU, Hd |- *.
    - rewrite (rds_ext t1 s _ _ HU). apply fr_bind_same; intros vs. apply fr_bind_same; intros v.
      apply ruttc_ret, post_set; auto; apply Hd; now left.
    - injection HU as HU. rewrite (rd_ext t1 s _ _ HU). apply fr_bind_same; intros v.
      apply ruttc_ret, post_set; auto; apply Hd; now left.
    - apply ruttc_ret, post_set; auto; apply Hd; now left.
    - injection HU as HU. rewrite (rd_ext t1 s _ _ HU). apply fr_bind_same; intros a.
      destruct (ld_spec T o) as [[[n sx] off]|]; [|apply Fails_l, Fails_fail].
      rewrite Hm. apply fr_bind_same; intros v. apply ruttc_ret, post_set; auto; apply Hd; now left.
    - injection HU as HU1 HU2. rewrite (rd_ext t1 s _ _ HU1), (rd_ext t1 s _ _ HU2).
      apply fr_bind_same; intros v. apply fr_bind_same; intros a.
      destruct (st_spec T o) as [[n off]|]; [|apply Fails_l, Fails_fail].
      rewrite Hm. apply fr_bind_same; intros m'. apply ruttc_ret, post_nodef; auto. split; [|split]; auto.
    - assert (Hk : (k < sbase f)%nat) by (eapply sbase_gt; eauto; now left).
      rewrite (H2 k Hk). apply fr_bind_same; intros v. apply ruttc_ret, post_set; auto; apply Hd; now left.
    - injection HU as HU. rewrite (rd_ext t1 s _ _ HU). apply fr_bind_same; intros v.
      assert (Hk : (k < sbase f)%nat) by (eapply sbase_gt; eauto; now left).
      apply ruttc_ret, post_nodef.
      + split; [|split]; auto. intros k' Hk'. cbn. destruct (Nat.eqb k' k); auto.
      + intros u y Hs Hy. cbn. pose proof (slot_ge S f u).
        destruct (Nat.eqb_spec (slot S f u) k); [lia|]. exact (H3 u y Hs Hy).
      + intros u Hu. cbn. pose proof (slot_ge S f u).
        destruct (Nat.eqb_spec (slot S f u) k); [lia|]. exact (H4 u Hu).
    - rewrite (rds_ext t1 s _ _ HU). apply fr_bind_same; intros vs. rewrite Hm.
      apply fr_bind_same; intros [rv m'].
      apply ruttc_ret, post_set; [apply Hd; now left | split; [|split]; auto | exact H3 | exact H4].
    - apply Fails_l, Fails_fail.
  Qed.

  Lemma rl_in b site us r k : In (r, k) (rl S f b site us) ->
    exists j u, nth_error us j = Some u /\ spilled S u = true /\ r = vname f b site j /\ k = slot S f u.
  Proof.
    unfold rl. intros (j & u & Hj & Hin)%In_concat_mapi. exists j, u.
    destruct (spilled S u) eqn:Hs; [|destruct Hin]. destruct Hin as [[= <- <-]|[]]. auto.
  Qed.

  Lemma rl_fst b site us r : In r (map fst (rl S f b site us)) -> (vmax f < r)%positive.
  Proof.
    intros ([r' k] & <- & (j & u & _ & _ & -> & _)%rl_in)%in_map_iff. apply vname_gt.
  Qed.

  Lemma rl_get b site us j u : nth_error us j = Some u -> spilled S u = true ->
    In (vname f b site j, slot S f u) (rl S f b site us) /\
    (forall k', In (vname f b site j, k') (rl S f b site us) -> k' = slot S f u).
  Proof.
    intros Hj Hs. split.
    - unfold rl. apply In_concat_mapi. exists j, u. rewrite Hs. split; [auto|now left].
    - intros k' (j' & u' & Hj' & _ & Hn & ->)%rl_in.
      apply vname_inj in Hn as (_ & _ & ->). congruence.
  Qed.

  Lemma instr_sim b blk ins site (s t : ms) :
    PositiveMap.find b (mf_blocks f) = Some blk -> In ins (mb_body blk) -> MR s t ->
    FR MR (xi f sp s ins) (xb f' sp t (spill_instr S f b site ins)).
  Proof.
    intros Hb Hi (H0 & H3 & H4).
    destruct (existsb (fun u => match ms_regs s u with None => true | Some _ => false end) (instr_uses ins)) eqn:Hex.
    { apply Fails_l, exec_instr_fails. apply existsb_exists in Hex as (u & Hu & Hn).
      exists u; split; auto. destruct (ms_regs s u); congruence. }
    assert (Hset : forall u, In u (instr_uses ins) -> exists x, ms_regs s u = Some x).
    { intros u Hu. destruct (ms_regs s u) eqn:Hr; eauto. exfalso.
      assert (existsb (fun u => match ms_regs s u with None => true | Some _ => false end) (instr_uses ins) = true)
        by (apply existsb_exists; exists u; rewrite Hr; auto). congruence. }
    assert (Huv : forall u, In u (instr_uses ins) -> (u <= vmax f)%positive)
      by (intros; eapply instr_vmax; eauto; apply in_or_app; auto).
    unfold spill_instr, reloads.
    destruct (loads_spec T e fn sp f' (rl S f b site (instr_uses ins)) t) as (t1 & Hx & Hs1 & Hm1 & Hr1 & Hv1).
    { intros r k (j & u & Hj & Hsu & -> & ->)%rl_in.
      destruct (Hset u) as [x Hx']; [eapply nth_error_In; eauto|]. rewrite (H3 u x Hsu Hx'). discriminate. }
    unfold frefines. rewrite exec_body_app, Hx, bind_ret_l. cbn [exec_body].
    eapply ruttc_eutt_l; [symmetry; apply eq_sub_eutt, bind_ret_r|].
    pose proof H0 as (H1 & H2 & Hm).
    assert (H01 : MR0 s t1).
    { split; [|split].
      - intros r Hr. rewrite Hr1; auto. intros Hin%rl_fst. lia.
      - intros k Hk. rewrite Hs1. auto.
      - congruence. }
    eapply ruttc_bind.
    - eapply instr_core; eauto.
      + intros v x Hv Hx'. rewrite Hs1. eauto.
      + intros v Hv. rewrite Hs1. eauto.
      + apply map_mapi_ext. intros j u Hj. cbn. unfold rn.
        destruct (spilled S u) eqn:Hsu.
        * destruct (rl_get b site _ j u Hj Hsu) as [Hin Hu].
          rewrite (Hv1 _ _ Hin Hu).
          destruct (Hset u) as [x Hx']; [eapply nth_error_In; eauto|]. rewrite Hx'. eauto.
        * apply H01. apply Huv. eapply nth_error_In; eauto.
    - intros s' t2 HQ. destruct HQ as (? & ? & ? & ?). apply stores_post; auto.
  Qed.

  Lemma body_sim b blk (g : nat -> minstr (opc T) vreg -> list (minstr (opc T) vreg)) :
    PositiveMap.find b (mf_blocks f) = Some blk ->
    (forall i ins, exists site, g i ins = spill_instr S f b site ins) ->
    forall l n (s t : ms), (forall i, In i l -> In i (mb_body blk)) -> MR s t ->
    FR MR (xb f sp s l) (xb f' sp t (List.concat (mapi g n l))).
  Proof.
    intros Hb Hg l; induction l as [|i l IH]; intros n s t Hl HM; cbn [mapi List.concat exec_body].
    - now apply ruttc_ret.
    - unfold frefines. rewrite exec_body_app. destruct (Hg n i) as [site ->].
      eapply ruttc_bind; [eapply instr_sim; eauto; apply Hl; now left|].
      intros s' t' HM'. apply IH; auto. intros; apply Hl; now right.
  Qed.

  Definition el (p s0 : bid) : list (vreg * nat) :=
    if is_entry f s0 then [] else
    match PositiveMap.find s0 (mf_blocks f) with
    | None => []
    | Some blk =>
        List.concat (mapi (fun i '(_, args) =>
          List.concat (mapi (fun j '(q, v) =>
            if Pos.eqb q p && spilled S v then [(vname f s0 i j, slot S f v)] else []) 0 args))
          0 (mb_phis blk))
    end.

  Lemma edge_loads_el p s0 : edge_loads S f p s0 = map ld (el p s0).
  Proof. unfold edge_loads, el. destruct (is_entry f s0); auto. destruct PositiveMap.find; auto. Qed.

  Lemma concat_edges p l : List.concat (map (edge_loads S f p) l) = map ld (List.concat (map (el p) l)).
  Proof. induction l as [|x l IH]; cbn; auto. now rewrite edge_loads_el, IH, map_app. Qed.

  Lemma el_in p s0 r k : In (r, k) (el p s0) ->
    exists blk i j d args v, PositiveMap.find s0 (mf_blocks f) = Some blk /\
      nth_error (mb_phis blk) i = Some (d, args) /\ nth_error args j = Some (p, v) /\
      spilled S v = true /\ r = vname f s0 i j /\ k = slot S f v.
  Proof.
    unfold el. destruct (is_entry f s0); [intros []|]. destruct (PositiveMap.find s0 _) as [blk|] eqn:Hb; [|intros []].
    intros (i & [d args] & Hi & Hin)%In_concat_mapi. apply In_concat_mapi in Hin as (j & [q v] & Hj & Hin).
    destruct (Pos.eqb_spec q p), (spilled S v) eqn:Hs; cbn in Hin; try (exfalso; exact Hin).
    destruct Hin as [[= <- <-]|[]]. subst q. exists blk, i, j, d, args, v. repeat split; auto.
  Qed.

  Lemma el_get p s0 blk i j d args v : is_entry f s0 = false ->
    PositiveMap.find s0 (mf_blocks f) = Some blk ->
    nth_error (mb_phis blk) i = Some (d, args) -> nth_error args j = Some (p, v) -> spilled S v = true ->
    In (vname f s0 i j, slot S f v) (el p s0).
  Proof.
    intros He Hb Hi Hj Hs. unfold el. rewrite He, Hb. apply In_concat_mapi. exists i, (d, args); split; auto.
    apply In_concat_mapi. exists j, (p, v); split; auto. rewrite Pos.eqb_refl, Hs. now left.
  Qed.

  Lemma junk_in s0 blk i j d args q v :
    PositiveMap.find s0 (mf_blocks f) = Some blk ->
    nth_error (mb_phis blk) i = Some (d, args) -> nth_error args j = Some (q, v) -> spilled S v = true ->
    In v (junk_set S f).
  Proof.
    intros Hb Hi Hj Hs. unfold junk_set. apply filter_In; split; auto.
    apply in_flat_map. exists (s0, blk); split; [now apply find_in|].
    apply in_flat_map. exists (d, args); split; [eapply nth_error_In; eauto|].
    apply in_map_iff. exists (q, v); split; auto. eapply nth_error_In; eauto.
  Qed.

  Lemma stores_app ds1 ds2 : stores S f (ds1 ++ ds2) = stores S f ds1 ++ stores S f ds2.
  Proof. unfold stores. now rewrite filter_app, !map_app. Qed.

  Definition Edge (p c : bid) (s t : ms) : Prop :=
    forall blk i j d args v x, PositiveMap.find c (mf_blocks f) = Some blk ->
      nth_error (mb_phis blk) i = Some (d, args) -> nth_error args j = Some (p, v) ->
      spilled S v = true -> ms_regs s v = Some x -> ms_regs t (vname f c i j) = Some x.

  Definition Pre (p c : bid) (s t : ms) : Prop :=
    MR0 s t /\
    ((c = mf_entry f /\ (forall v, ms_regs s v <> None -> In v (mf_params f)) /\
                        (forall v, In v (mf_params f) -> ms_regs s v <> None)) \/
     (c <> mf_entry f /\ R3 s t /\ R4 t /\ Edge p c s t)).

  Lemma prefix_sim c blk p (s t : ms) vs :
    PositiveMap.find c (mf_blocks f) = Some blk -> Pre p c s t -> map fst vs = map fst (mb_phis blk) ->
    FR MR (Ret (setall vs s))
       (xb f' sp (setall vs t) ((if is_entry f c then entry_prefix S f else []) ++ stores S f (map fst (mb_phis blk)))).
  Proof.
    intros Hb [H0 HP] Hvs.
    destruct (setall_spec vs s) as (Ss & Ms & Rs & Ds). destruct (setall_spec vs t) as (St & Mt & Rt & Dt).
    rewrite Hvs in Rs, Ds, Rt, Dt.
    assert (Hphi : forall d, In d (map fst (mb_phis blk)) -> (d <= vmax f)%positive).
    { intros d ([d' args] & <- & Hin)%in_map_iff. exact (proj1 (phi_vmax f c blk d' args Hb Hin)). }
    pose proof H0 as (H1 & H2 & Hm).
    assert (H01 : MR0 (setall vs s) (setall vs t)).
    { split; [|split].
      - intros r Hr. apply setall_eq. right. auto.
      - intros k Hk. rewrite Ss, St. auto.
      - congruence. }
    destruct HP as [(Hc & Hpi & Hps) | (Hc & H3 & H4 & HE)].
    - unfold is_entry. rewrite Hc, Pos.eqb_refl. unfold entry_prefix. rewrite <- app_assoc, <- stores_app.
      set (ds := mf_params f ++ map fst (mb_phis blk)).
      assert (Hds : forall d, In d ds -> ms_regs (setall vs t) d = ms_regs (setall vs s) d /\ ms_regs (setall vs s) d <> None).
      { intros d Hd. assert (d <= vmax f)%positive.
        { apply in_app_iff in Hd as [Hd|Hd]; [now apply param_vmax | auto]. }
        split; [now apply H01|]. destruct (in_dec Pos.eq_dec d (map fst (mb_phis blk))); [now apply Ds|].
        rewrite Rs by auto. apply Hps. apply in_app_iff in Hd as [|]; tauto. }
      assert (Hr3 : forall v x, spilled S v = true -> ~ In v ds -> ms_regs (setall vs s) v = Some x -> False).
      { intros v x _ Hn Hx. apply Hn. apply in_or_app. destruct (in_dec Pos.eq_dec v (map fst (mb_phis blk))); auto.
        left. apply Hpi. rewrite <- Rs by auto. congruence. }
      destruct (junk_set S f) as [|v0 J] eqn:HJ; cbn [app].
      + apply stores_post; auto.
        * intros v Hv. rewrite HJ in Hv. destruct Hv.
        * intros v x Hs Hn Hx. exfalso. eauto.
      + cbn [exec_body exec_instr]. unfold frefines. rewrite bind_ret_l, exec_body_app.
        match goal with |- context [xb f' sp ?T0 (map st ?L)] =>
          destruct (sts_spec T e fn sp f' L T0) as (t2 & Hx & Hr2 & Hm2 & Hk2 & Hv2) end.
        { intros r k (v & [= <- _] & _)%in_map_iff. cbn. unfold upd. rewrite Pos.eqb_refl. discriminate. }
        rewrite Hx, bind_ret_l. apply stores_post; auto.
        * split; [|split].
          -- intros r Hr. rewrite Hr2. cbn. unfold upd. pose proof (jreg_gt f).
             destruct (Pos.eqb_spec r (jreg f)); [lia|]. now apply H01.
          -- intros k Hk. rewrite Hk2; [now apply H01|]. intros r (v & [= _ <-] & _)%in_map_iff.
             pose proof (slot_ge S f v). lia.
          -- rewrite Hm2. cbn. congruence.
        * intros v Hv. rewrite HJ in Hv. rewrite (Hv2 (jreg f)).
          -- cbn. unfold upd. rewrite Pos.eqb_refl. discriminate.
          -- apply in_map_iff. exists v; auto.
          -- intros r' (v' & [= <- _] & _)%in_map_iff. reflexivity.
        * intros v x Hs Hn Hx'. exfalso. eauto.
        * intros d Hd. rewrite Hr2. cbn. unfold upd. pose proof (jreg_gt f).
          assert (d <= vmax f)%positive.
          { apply in_app_iff in Hd as [Hd|Hd]; [now apply param_vmax | auto]. }
          destruct (Pos.eqb_spec d (jreg f)); [lia|]. auto.
    - unfold is_entry. destruct (Pos.eqb_spec c (mf_entry f)); [contradiction|]. cbn [app].
      apply stores_post; auto.
      + intros v Hv. rewrite St. auto.
      + intros v x Hs Hn Hx. rewrite St. apply H3; auto. rewrite <- Rs; auto.
      + intros d Hd. split; [apply H01; auto | apply Ds; auto].
  Qed.

  Definition Post (c : bid) : (bid * ms + i64 * cmem) -> (bid * ms + i64 * cmem) -> Prop :=
    sum_rel (fun a b => fst a = fst b /\ Pre c (fst a) (snd a) (snd b)) Logic.eq.

  Lemma fr_prefix_xb {A B} (RR : A -> B -> Prop) P (s1 : ms) (l : list (minstr (opc T) vreg)) (u : itree E ms)
    (K1 : ms -> itree E A) (K2 : ms -> itree E B) :
    FR P (Ret s1) u -> (forall s t, P s t -> FR RR (ITree.bind (xb f sp s l) K1) (K2 t)) ->
    FR RR (ITree.bind (xb f sp s1 l) K1) (ITree.bind u K2).
  Proof. intros H1 H2. exact (fr_prefix RR P s1 u (fun s => ITree.bind (xb f sp s l) K1) K2 H1 H2). Qed.

  Lemma names_uniq c blk site us n0 r k k' :
    PositiveMap.find c (mf_blocks f) = Some blk -> (List.length (mb_phis blk) <= site)%nat ->
    In (r, k) (List.concat (map (el c) n0) ++ rl S f c site us) ->
    In (r, k') (List.concat (map (el c) n0) ++ rl S f c site us) -> k' = k.
  Proof.
    intros Hb Hle.
    assert (HE : forall r k, In (r, k) (List.concat (map (el c) n0)) ->
      exists n blk' i j d args v, PositiveMap.find n (mf_blocks f) = Some blk' /\
        nth_error (mb_phis blk') i = Some (d, args) /\ nth_error args j = Some (c, v) /\
        r = vname f n i j /\ k = slot S f v).
    { intros r0 k0 (l & (n & <- & _)%in_map_iff & Hin)%in_concat.
      apply el_in in Hin as (blk' & i & j & d & args & v & ? & ? & ? & _ & ? & ?).
      exists n, blk', i, j, d, args, v; auto. }
    assert (HEE : forall k k', In (r, k) (List.concat (map (el c) n0)) -> In (r, k') (List.concat (map (el c) n0)) -> k' = k).
    { intros k1 k2 (n & blk1 & i & j & d & args & v & Hb1 & Hi & Hj & -> & ->)%HE
        (n' & blk2 & i' & j' & d' & args' & v' & Hb2 & Hi' & Hj' & Hn & ->)%HE.
      apply vname_inj in Hn as (<- & <- & <-). rewrite Hb1 in Hb2. injection Hb2 as <-.
      rewrite Hi in Hi'. injection Hi' as <- <-. rewrite Hj in Hj'. now injection Hj' as <-. }
    assert (HER : forall k k', In (r, k) (List.concat (map (el c) n0)) -> In (r, k') (rl S f c site us) -> False).
    { intros k1 k2 (n & blk1 & i & j & d & args & v & Hb1 & Hi & Hj & -> & ->)%HE
        (j' & u & _ & _ & Hn & _)%rl_in.
      apply vname_inj in Hn as (-> & Hn2 & _). rewrite Hb in Hb1. injection Hb1 as <-.
      assert (i < List.length (mb_phis blk))%nat by (apply nth_error_Some; congruence). lia. }
    intros [H1|H1]%in_app_iff [H2|H2]%in_app_iff.
    - eauto.
    - exfalso; eauto.
    - exfalso; eauto.
    - apply rl_in in H1 as (j & u & Hj & Hs & -> & ->). apply (rl_get c site us j u Hj Hs). auto.
  Qed.

  Lemma term_loads c blk (s t : ms) site :
    PositiveMap.find c (mf_blocks f) = Some blk -> site = (List.length (mb_phis blk) + List.length (mb_body blk))%nat ->
    MR s t -> (forall u, In u (term_uses (mb_term blk)) -> ms_regs s u <> None) ->
    exists t', xb f' sp t (List.concat (map (edge_loads S f c) (uniq_succs (mb_term blk))) ++
                          reloads S f c site (term_uses (mb_term blk))) ≈ Ret t' /\
      MR s t' /\ (forall n, In n (uniq_succs (mb_term blk)) -> is_entry f n = false -> Edge c n s t') /\
      map (ms_regs t') (mapi (rn S f c site) 0 (term_uses (mb_term blk))) = map (ms_regs s) (term_uses (mb_term blk)).
  Proof.
    intros Hb Hsite ((H1 & H2 & Hm) & H3 & H4) Hset.
    rewrite concat_edges. unfold reloads. rewrite <- map_app.
    set (us := term_uses (mb_term blk)).
    set (L := List.concat (map (el c) (uniq_succs (mb_term blk))) ++ rl S f c site us).
    assert (Hle : (List.length (mb_phis blk) <= site)%nat) by lia.
    destruct (loads_spec T e fn sp f' L t) as (t' & Hx & Hs' & Hm' & Hr' & Hv').
    { intros r k [Hin|Hin]%in_app_iff.
      - apply in_concat in Hin as (l & (n & <- & _)%in_map_iff & Hin).
        apply el_in in Hin as (blk' & i & j & d & args & v & Hb' & Hi & Hj & Hs & -> & ->).
        apply H4. eapply junk_in; eauto.
      - apply rl_in in Hin as (j & u & Hj & Hs & -> & ->).
        destruct (ms_regs s u) as [x|] eqn:Hx; [|exfalso; apply (Hset u); [eapply nth_error_In; eauto|auto]].
        rewrite (H3 u x Hs Hx). discriminate. }
    assert (Hfresh : forall r, (r <= vmax f)%positive -> ms_regs t' r = ms_regs t r).
    { intros r Hr. apply Hr'. intros ([r0 k] & <- & Hin)%in_map_iff. cbn in Hr.
      apply in_app_iff in Hin as [Hin|Hin].
      - apply in_concat in Hin as (l & (n & <- & _)%in_map_iff & Hin).
        apply el_in in Hin as (blk' & i & j & d & args & v & _ & _ & _ & _ & -> & _).
        pose proof (vname_gt f n i j). lia.
      - assert (In r0 (map fst (rl S f c site us))) by (apply in_map_iff; exists (r0, k); auto).
        pose proof (rl_fst c site us r0 H). lia. }
    exists t'. split; [exact Hx|]. split; [|split].
    - split; [split; [|split]|split].
      + intros r Hr. rewrite Hfresh; auto.
      + intros k Hk. rewrite Hs'. auto.
      + congruence.
      + intros v x Hs Hx'. rewrite Hs'. eauto.
      + intros v Hv. rewrite Hs'. eauto.
    - intros n Hn He blk' i j d args v x Hb' Hi Hj Hs Hx'.
      assert (Hin : In (vname f n i j, slot S f v) L).
      { apply in_or_app. left. apply in_concat. exists (el c n). split; [apply in_map; auto|].
        eapply el_get; eauto. }
      rewrite (Hv' _ _ Hin); [eauto|]. intros k' Hk'. exact (names_uniq c blk site us _ _ _ _ Hb Hle Hin Hk').
    - apply map_mapi_ext. intros j u Hj. cbn. unfold rn.
      destruct (spilled S u) eqn:Hsu.
      + assert (Hin : In (vname f c site j, slot S f u) L)
          by (apply in_or_app; right; apply (rl_get c site us j u Hj Hsu)).
        rewrite (Hv' _ _ Hin); [|intros k' Hk'; exact (names_uniq c blk site us _ _ _ _ Hb Hle Hin Hk')].
        destruct (ms_regs s u) as [x|] eqn:Hxu; [|exfalso; apply (Hset u); [eapply nth_error_In; eauto|auto]].
        eauto.
      + rewrite Hfresh; [apply H1|]; eapply term_vmax; eauto; eapply nth_error_In; eauto.
  Qed.

  Lemma block_sim p c (s t : ms) :
    (forall b blk, PositiveMap.find b (mf_blocks f) = Some blk -> ~ In (mf_entry f) (mterm_succs (mb_term blk))) ->
    Pre p c s t ->
    FR (Post c) (mir_block T e Pos.eqb fn f sp p c s) (mir_block T e Pos.eqb fn f' sp p c t).
  Proof.
    intros Hent HP. unfold mir_block. cbn [mf_blocks spill_set]. rewrite PositiveMap.gmapi.
    match goal with |- context [of_opt _ ?o1] => destruct o1 as [blk|] eqn:Hb end;
      match goal with |- context [option_map ?g ?o2] => rewrite (Hb : o2 = _) end; cbn [option_map of_opt].
    2: { apply Fails_l, Fails_bind, Fails_fail. }
    unfold frefines. rewrite !bind_ret_l. unfold spill_block. cbn [mb_phis mb_body mb_term].
    assert (Hphis : Forall2 (PR p s t) (mb_phis blk) (spill_phis S f c (mb_phis blk))).
    { pose proof HP as [(H1 & _ & _) _].
      destruct HP as [_ [(Hc & _ & _) | (Hc & H3 & H4 & HE)]].
      - unfold spill_phis, is_entry. rewrite Hc, Pos.eqb_refl. apply Forall2_diag'.
        intros [d args] Hin. split; auto. apply Forall2_diag'. intros [q v] Hq. split; auto.
        intros _ x Hx. cbn in *. rewrite H1; auto. exact (proj2 (phi_vmax f c blk d args Hb Hin) q v Hq).
      - unfold spill_phis, is_entry. destruct (Pos.eqb_spec c (mf_entry f)); [contradiction|].
        apply Forall2_mapi. intros i [d args] Hi. cbn. split; auto.
        apply Forall2_mapi. intros j [q v] Hj. cbn. split; auto. intros Hq x Hx. cbn in Hq, Hx |- *. subst q. unfold rn.
        destruct (spilled S v) eqn:Hs; [eapply HE; eauto|].
        rewrite H1; auto. exact (proj2 (phi_vmax f c blk d args Hb (nth_error_In _ _ Hi)) p v (nth_error_In _ _ Hj)). }
    destruct (phi_move_sim p s t _ _ Hphis) as [Hf | (vs & Hs1 & Ht1 & Hvs)].
    { apply Fails_l, Fails_bind, Hf. }
    rewrite Hs1, Ht1, !bind_ret_l.
    rewrite app_assoc, exec_body_app, bind_bind.
    apply fr_prefix_xb with (P := MR); [apply (prefix_sim c blk p); auto|].
    intros s2 t2 HM2. unfold frefines. rewrite exec_body_app, bind_bind.
    eapply ruttc_bind; [apply (body_sim c blk); auto; intros; eexists; reflexivity|].
    intros s3 t3 HM3. clear s2 t2 HM2.
    assert (Hc' : forall n, In n (mterm_succs (mb_term blk)) -> is_entry f n = false).
    { intros n Hn. unfold is_entry. destruct (Pos.eqb_spec n (mf_entry f)); auto. subst. exfalso. eapply Hent; eauto. }
    assert (HPre : forall t4, MR s3 t4 -> (forall n, In n (uniq_succs (mb_term blk)) -> is_entry f n = false -> Edge c n s3 t4) ->
              forall n, In n (mterm_succs (mb_term blk)) -> Pre c n s3 t4).
    { intros t4 (H0 & H3 & H4) HE n Hn. split; auto. right. split; [|split; [|split]]; auto.
      - intros ->. specialize (Hc' _ Hn). unfold is_entry in Hc'. now rewrite Pos.eqb_refl in Hc'.
      - apply HE; auto. now apply uniq_succs_in. }
    set (tm := @mb_term (opc T) vreg blk) in *.
    change (@mb_term (opc T) positive blk) with tm in *.
    assert (Hterm' : @mb_term (opc T) vreg blk = tm) by reflexivity.
    assert (Hterm'' : @mb_term (opc T) positive blk = tm) by reflexivity.
    clearbody tm.
    destruct tm as [r | n | o ss bt bf | |]; pose proof Hterm' as Hterm;
      cbn [ren_term term_uses uniq_succs mterm_succs] in *.
    - destruct (ms_regs s3 r) as [x|] eqn:Hx; [|apply Fails_l, Fails_bind, rd_fails, Hx].
      destruct (term_loads c blk s3 t3 _ Hb eq_refl HM3) as (t4 & Hx4 & HM4 & HE4 & HU4).
      { rewrite ?Hterm', ?Hterm''. intros u [<-|[]]. congruence. }
      try rewrite Hterm' in Hx4; try rewrite Hterm'' in Hx4; try rewrite Hterm' in HE4; try rewrite Hterm' in HU4. cbn in HU4. rewrite Hx4, bind_ret_l.
      injection HU4 as HU4. change (@rd positive) with (@rd vreg). rewrite (rd_ext t4 s3 _ _ HU4). apply fr_bind_same; intros v.
      apply ruttc_ret. constructor. destruct HM4 as ((_ & _ & Hm4) & _). change (@ms_mem positive t4) with (@ms_mem vreg t4). rewrite Hm4. reflexivity.
    - destruct (term_loads c blk s3 t3 _ Hb eq_refl HM3) as (t4 & Hx4 & HM4 & HE4 & HU4).
      { rewrite ?Hterm', ?Hterm''. intros u []. }
      try rewrite Hterm' in Hx4; try rewrite Hterm'' in Hx4; try rewrite Hterm' in HE4. rewrite Hx4, bind_ret_l. apply ruttc_ret. constructor. cbn.
      split; auto. apply HPre; auto. now left.
    - destruct (existsb (fun u => match ms_regs s3 u with None => true | Some _ => false end) ss) eqn:Hex.
      { apply Fails_l, Fails_bind, rds_fails. apply existsb_exists in Hex as (u & Hu & Hn).
        exists u; split; auto. destruct (ms_regs s3 u); congruence. }
      destruct (term_loads c blk s3 t3 _ Hb eq_refl HM3) as (t4 & Hx4 & HM4 & HE4 & HU4).
      { rewrite ?Hterm', ?Hterm''. intros u Hu Hn.
        assert (existsb (fun u => match ms_regs s3 u with None => true | Some _ => false end) ss = true)
          by (apply existsb_exists; exists u; rewrite Hn; auto). congruence. }
      try rewrite Hterm' in Hx4; try rewrite Hterm'' in Hx4; try rewrite Hterm' in HE4; try rewrite Hterm' in HU4. rewrite Hx4, bind_ret_l.
      cbn [term_uses] in HU4. change (@rds positive) with (@rds vreg). rewrite (rds_ext t4 s3 _ _ HU4). apply fr_bind_same; intros vs'. apply fr_bind_same; intros b.
      apply ruttc_ret. constructor. cbn. split; auto. apply HPre; auto. destruct b; cbn; auto.
    - apply Fails_l, Fails_fail.
    - apply Fails_l, Fails_fail.
  Qed.
End Sim.

Lemma spill_set_correct_sem T e name S f args m sp :
  wf_mssa T f -> frefines_id (mir_v T e name f args m sp) (mir_v T e name (spill_set S f) args m sp).
Proof.
  intros Hwf. pose proof (wf_entry f Hwf) as Hent.
  unfold mir_v, mir_fun. cbn [mf_objs mf_params mf_entry spill_set].
  apply fr_bind_same; intros m1. unfold vreg in *.
  match goal with |- context [of_opt _ ?o] => destruct o as [rs|] eqn:Hbr end;
    cbn [of_opt].
  2: { apply Fails_l, Fails_bind, Fails_fail. }
  unfold frefines. rewrite !bind_ret_l. unfold run_cfg.
  eapply ruttc_iter with (II := fun (a b : bid * bid * ms) =>
    fst (fst a) = fst (fst b) /\ snd (fst a) = snd (fst b) /\ Pre T S f (fst (fst a)) (snd (fst a)) (snd a) (snd b)).
  - intros [[p c] s] [[p' c'] t] (Hp & Hc & HP). cbn in Hp, Hc, HP. subst p' c'.
    eapply ruttc_bind; [apply block_sim; eauto|].
    intros r1 r2 HR. unfold Post in HR. destruct HR as [a b Hab|x y Hxy]; [destruct a as [n s'], b as [n' t'], Hab as [Hn HP']; cbn in Hn, HP'|].
    + subst n'. apply ruttc_ret. constructor. cbn. auto.
    + subst. apply ruttc_ret. constructor. auto.
  - cbn. split; [auto|split; [auto|]]. split; [split; [|split]; auto|]. left. split; [auto|split].
    + intros v Hv. apply (bind_regs_spec _ _ _ _ Hbr v) in Hv as [?|[]]; auto.
    + intros v Hv. apply (bind_regs_spec _ _ _ _ Hbr v). auto.
Qed.

Theorem spill_set_correct T e name S f args m sp :
  wf_mssa T f -> frefines_id (mir_v T e name f args m sp) (mir_v T e name (spill_set S f) args m sp).
Proof. apply spill_set_correct_sem. Qed.
