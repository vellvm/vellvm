(** * P17: flattening. The [Asm] program (one [mrec] over functions) is refined by the RVM
    running the laid-out image (one flat [ITree.iter] over machine states). *)

From Stdlib Require Import ZArith NArith List String PArith Bool Lia.
From Stdlib Require Import FSets.FMapPositive.
From Coinduction Require Import all.
From ITree Require Import ITree Eq HeterogeneousRelations Interp.RecursionFacts.
From Vellvm Require Import Numeric.Integers Utils.rutt_cutoff.
From Vellvm.Codegen Require Import Lib.Res Lib.Refine Sem.Events Sem.Word Sem.CMem Sem.FunSem
  IR.MIR IR.MAbi IR.Asm Target.Desc IR.SDag RISCV.Target RISCV.Lowering RISCV.Instr
  RISCV.Machine Emit.Image Emit.Layout.
From Vellvm.Codegen Require Compiler ISel.Build.
Import ListNotations ITreeNotations.
Local Open Scope itree_scope.
Open Scope Z_scope.

(** ** Positions: the index of an instruction in the image, labels excluded. *)

Definition is_lab (i : ai) : bool := match i with ALabel _ => true | _ => false end.

Fixpoint nl (code : list ai) : nat :=
  match code with [] => O | i :: c => ((if is_lab i then 0 else 1) + nl c)%nat end.

Definition posn (code : list ai) (k : nat) : nat := nl (firstn k code).

Lemma posn_S code k i :
  nth_error code k = Some i -> posn code (S k) = (posn code k + if is_lab i then 0 else 1)%nat.
Proof.
  unfold posn; revert k; induction code as [|j code IH]; intros [|k] H; cbn in *; try discriminate.
  - inversion H; subst; cbn; lia.
  - rewrite (IH k H); lia.
Qed.

Lemma posn_le code k : (posn code k <= nl code)%nat.
Proof.
  unfold posn; revert k; induction code as [|j code IH]; intros [|k]; cbn; try lia.
  specialize (IH k); lia.
Qed.

Lemma posn_cons i code k :
  posn (i :: code) (S k) = ((if is_lab i then 0 else 1) + posn code k)%nat.
Proof. reflexivity. Qed.

(** ** Labels *)

Lemma fun_labels_fst f pc code acc :
  fst (fun_labels f pc code acc) = pc + 4 * Z.of_nat (nl code).
Proof.
  revert pc acc; induction code as [|i code IH]; intros pc acc; [cbn [fun_labels fst nl]; lia|].
  destruct i; cbn [fun_labels]; rewrite IH; cbn [is_lab nl]; lia.
Qed.

Lemma fun_labels_in f pc code acc x :
  In x (snd (fun_labels f pc code acc)) ->
  In x acc \/ exists k l, nth_error code k = Some (ALabel l) /\
                     x = (pc + 4 * Z.of_nat (posn code k), LBlock f l).
Proof.
  revert pc acc; induction code as [|i code IH]; intros pc acc H; cbn in H; auto.
  assert (Hs : forall k l, nth_error code k = Some (ALabel l) ->
            exists k', nth_error (i :: code) k' = Some (ALabel l) /\
                  posn (i :: code) k' = ((if is_lab i then 0 else 1) + posn code k)%nat)
    by (intros k l Hk; exists (S k); split; auto).
  destruct i; apply IH in H as [H|(k & l & Hk & ->)];
    try (destruct (Hs k l Hk) as (k' & Hk' & Hp); right; exists k', l; split; [exact Hk'|];
         rewrite Hp; cbn [is_lab]; rewrite ?Nat2Z.inj_add; f_equal; lia);
    try (left; exact H).
  destruct H as [<-|H]; auto.
  right; exists O, b; split; [reflexivity|]. cbn [posn firstn nl]; f_equal; lia.
Qed.

Fixpoint starts (pc : Z) (fs : list (fname * afun ropc rreg)) : list (fname * afun ropc rreg * Z) :=
  match fs with
  | [] => []
  | (f, a) :: fs => (f, a, pc) :: starts (pc + 4 * Z.of_nat (nl (af_code a))) fs
  end.

Lemma fold_labels_in fs pc acc x :
  In x (snd (fold_left (fun '(pc, acc) '(f, a) => fun_labels f pc (af_code a) ((pc, LFun f) :: acc))
                       fs (pc, acc))) ->
  In x acc \/ exists f a s, In (f, a, s) (starts pc fs) /\
     (x = (s, LFun f) \/ exists k l, nth_error (af_code a) k = Some (ALabel l) /\
                                 x = (s + 4 * Z.of_nat (posn (af_code a) k), LBlock f l)).
Proof.
  revert pc acc; induction fs as [|[f a] fs IH]; intros pc acc H; cbn [fold_left] in H; auto.
  destruct (fun_labels f pc (af_code a) ((pc, LFun f) :: acc)) as [pc' acc'] eqn:E.
  pose proof (fun_labels_fst f pc (af_code a) ((pc, LFun f) :: acc)) as Hf.
  rewrite E in Hf; cbn [fst] in Hf; subst pc'.
  apply IH in H as [H|(g & b & s & Hin & Hx)].
  - change acc' with (snd (pc + 4 * Z.of_nat (nl (af_code a)), acc')) in H; rewrite <- E in H.
    apply fun_labels_in in H as [[<-|H]|(k & l & Hk & ->)]; auto.
    + right; exists f, a, pc; cbn; auto.
    + right; exists f, a, pc; split; [cbn; auto|]. right; eauto.
  - right; exists g, b, s; split; [cbn; auto | exact Hx].
Qed.

Lemma starts_in pc fs f a s : In (f, a, s) (starts pc fs) -> In (f, a) fs.
Proof.
  revert pc; induction fs as [|[g b] fs IH]; intros pc H; cbn in *; [easy|].
  destruct H as [H|H]; [inversion H; subst; auto | right; eauto].
Qed.

Lemma nodup_in_fun {A} (l : list (fname * A)) f a b :
  NoDup (map fst l) -> In (f, a) l -> In (f, b) l -> a = b.
Proof.
  induction l as [|[g c] l IH]; cbn; [easy|]; intros ND Ha Hb; inversion ND; subst.
  destruct Ha as [Ha|Ha], Hb as [Hb|Hb]; try (inversion Ha; inversion Hb; congruence).
  - inversion Ha; subst. exfalso; apply H1. apply (in_map fst) in Hb; auto.
  - inversion Hb; subst. exfalso; apply H1. apply (in_map fst) in Ha; auto.
  - eauto.
Qed.

Lemma nodup_starts pc fs f a s a' s' :
  NoDup (map fst fs) -> In (f, a, s) (starts pc fs) -> In (f, a', s') (starts pc fs) ->
  a = a' /\ s = s'.
Proof.
  revert pc; induction fs as [|[g b] fs IH]; intros pc ND H H'; cbn in *; [easy|].
  inversion ND; subst.
  destruct H as [H|H], H' as [H'|H']; try (inversion H; inversion H'; subst; auto; fail).
  - inversion H; subst. apply starts_in, (in_map fst) in H'; contradiction.
  - inversion H'; subst. apply starts_in, (in_map fst) in H; contradiction.
  - eauto.
Qed.

(** ** Lowering one function *)

Lemma enc_ok_inv i ri : enc_ok i = OK ri -> ri = i.
Proof. unfold enc_ok, OK, Error; destruct (rv_encode i); intros H; inversion H; auto. Qed.

Lemma lower_fun_cons labs f pc i code :
  lower_fun labs f pc (i :: code) =
  if is_lab i then lower_fun labs f pc code
  else (do r <- lower_ai labs f pc i;
        do '(rs, ras) <- lower_fun labs f (pc + 4) code;
        OK (r :: rs, match i with ACall _ site => ((f, site), pc + 4) :: ras | _ => ras end)).
Proof. destruct i; reflexivity. Qed.

Lemma lower_fun_spec labs f code : forall pc c r,
  lower_fun labs f pc code = OK (c, r) ->
  List.length c = nl code /\
  (forall k i, nth_error code k = Some i -> is_lab i = false ->
     exists ri, lower_ai labs f (pc + 4 * Z.of_nat (posn code k)) i = OK ri /\
           nth_error c (posn code k) = Some ri) /\
  (forall x, In x r -> exists k g site, nth_error code k = Some (ACall g site) /\
                              x = ((f, site), pc + 4 * Z.of_nat (posn code k) + 4)).
Proof.
  induction code as [|i code IH]; intros pc c r H.
  - inversion H; subst; split; [reflexivity|split]; [intros [|] ? Hk; discriminate | intros x []].
  - rewrite lower_fun_cons in H. destruct (is_lab i) eqn:Li.
    + apply IH in H as (Hl & Hi & Hr). split; [cbn [nl]; rewrite Li; exact Hl|split].
      * intros [|k] j Hk Lj; cbn in Hk; [inversion Hk; subst; congruence|].
        rewrite posn_cons, Li; cbn [Nat.add]. now apply Hi.
      * intros x Hx; apply Hr in Hx as (k & g & site & Hk & ->).
        exists (S k), g, site; split; auto. rewrite posn_cons, Li; reflexivity.
    + apply res_bind_ok in H as (ri & Hri & H).
      apply res_bind_ok in H as ([rs ras] & Hrs & H). inversion H; subst; clear H.
      apply IH in Hrs as (Hl & Hi & Hr). repeat split.
      * cbn [List.length nl]; rewrite Li; cbn [Nat.add]; lia.
      * intros [|k] j Hk Lj; cbn in Hk.
        -- inversion Hk; subst. exists ri; cbn [posn firstn nl]. rewrite Z.add_0_r; auto.
        -- rewrite posn_cons, Li. cbn [Nat.add].
           destruct (Hi k j Hk Lj) as (rj & H1 & H2). exists rj; split; auto.
           rewrite <- H1; f_equal; lia.
      * intros x Hx.
        assert (Hx' : (exists site g, i = ACall g site /\ x = ((f, site), pc + 4)) \/ In x ras)
          by (destruct i; cbn in Hx; try (destruct Hx; eauto); eauto).
        destruct Hx' as [(site & g & -> & ->)|Hx'].
        -- exists O, g, site; split; auto. cbn [posn firstn nl]; f_equal; lia.
        -- apply Hr in Hx' as (k & g & site & Hk & ->).
           exists (S k), g, site; split; auto. rewrite posn_cons, Li. f_equal; cbn [Nat.add]; lia.
Qed.

(** ** The code fold of [layout] *)

Definition lay_step (labs : list (Z * label)) :=
  fun (acc : res (list rv_instr * list ((fname * positive) * Z) * Z)) '((f, a) : fname * afun ropc rreg) =>
    do '(code, ras, pc) <- acc;
    do '(c, r) <- lower_fun labs f pc (af_code a);
    OK (code ++ c, ras ++ r, pc + 4 * Z.of_nat (List.length c)).

Lemma fold_err labs fs msg : fold_left (lay_step labs) fs (inl msg) = inl msg.
Proof. induction fs as [|[f a] fs IH]; [reflexivity|exact IH]. Qed.

Lemma fold_code_spec labs base fs : forall code0 ras0 pc0 code ras pcE,
  fold_left (lay_step labs) fs (OK (code0, ras0, pc0)) = OK (code, ras, pcE) ->
  pc0 = base + 4 * Z.of_nat (List.length code0) ->
  (exists post, code = code0 ++ post) /\
  (forall f a s, In (f, a, s) (starts pc0 fs) -> exists pre c r post,
     code = pre ++ c ++ post /\ (List.length code0 <= List.length pre)%nat /\
     s = base + 4 * Z.of_nat (List.length pre) /\ lower_fun labs f s (af_code a) = OK (c, r)) /\
  (forall x, In x ras -> In x ras0 \/ exists f a s c r, In (f, a, s) (starts pc0 fs) /\
                                      lower_fun labs f s (af_code a) = OK (c, r) /\ In x r).
Proof.
  induction fs as [|[f a] fs IH]; intros code0 ras0 pc0 code ras pcE H Hpc.
  - inversion H; subst. repeat split; auto.
    + exists []; now rewrite app_nil_r.
    + easy.
  - cbn [fold_left] in H. change (lay_step labs (OK (code0, ras0, pc0)) (f, a)) with (res_bind (lower_fun labs f pc0 (af_code a)) (fun x => match x with (c, r) => OK (code0 ++ c, ras0 ++ r, pc0 + 4 * Z.of_nat (List.length c)) end)) in H.
    destruct (lower_fun labs f pc0 (af_code a)) as [msg|[c r]] eqn:Hc;
      [cbn [res_bind] in H; rewrite fold_err in H; discriminate|].
    cbn [res_bind] in H.
    pose proof (lower_fun_spec _ _ _ _ _ _ Hc) as (Hl & _ & _).
    apply IH in H as ((post & ->) & Hs & Hr);
      [| rewrite Hpc, length_app, Hl; lia].
    repeat split.
    + exists (c ++ post); now rewrite app_assoc.
    + intros g b s Hin. cbn in Hin. destruct Hin as [Hin|Hin].
      * inversion Hin; subst. exists code0, c, r, post; repeat split; auto.
        now rewrite app_assoc.
      * rewrite Hl in Hs. destruct (Hs g b s Hin) as (pre & c' & r' & post' & E & Hle & Hs' & Hc').
        exists pre, c', r', post'; repeat split; auto. rewrite length_app in Hle; lia.
    + intros x Hx. apply Hr in Hx as [Hx|(g & b & s & c' & r' & Hin & Hc' & Hx)].
      * apply in_app_or in Hx as [Hx|Hx]; auto.
        right; exists f, a, pc0, c, r; cbn; auto.
      * right; exists g, b, s, c', r'; cbn. rewrite Hl in Hin. auto.
Qed.

Lemma fold_ras labs fs : forall code0 ras0 pc0 code ras pcE,
  fold_left (lay_step labs) fs (OK (code0, ras0, pc0)) = OK (code, ras, pcE) ->
  incl ras0 ras /\
  (forall f a s c r, In (f, a, s) (starts pc0 fs) -> lower_fun labs f s (af_code a) = OK (c, r) ->
                incl r ras).
Proof.
  induction fs as [|[f a] fs IH]; intros code0 ras0 pc0 code ras pcE H.
  - inversion H; subst. split; [apply incl_refl | easy].
  - cbn [fold_left] in H. change (lay_step labs (OK (code0, ras0, pc0)) (f, a)) with (res_bind (lower_fun labs f pc0 (af_code a)) (fun x => match x with (c, r) => OK (code0 ++ c, ras0 ++ r, pc0 + 4 * Z.of_nat (List.length c)) end)) in H.
    destruct (lower_fun labs f pc0 (af_code a)) as [msg|[c r]] eqn:Hc;
      [cbn [res_bind] in H; rewrite fold_err in H; discriminate|].
    cbn [res_bind] in H.
    pose proof (lower_fun_spec _ _ _ _ _ _ Hc) as (Hl & _ & _).
    apply IH in H as (H1 & H2). split.
    + intros x Hx; apply H1, in_or_app; auto.
    + intros g b s c' r' Hin Hc'. cbn in Hin. destruct Hin as [Hin|Hin].
      * inversion Hin; subst. rewrite Hc in Hc'. inversion Hc'; subst.
        intros x Hx; apply H1, in_or_app; auto.
      * rewrite Hl in H2. eapply H2; eauto.
Qed.

Lemma find_label_sound b code : forall n j,
  find_label T_rv b n code = Some j -> (n <= j)%nat /\ nth_error code (j - n) = Some (ALabel b).
Proof.
  induction code as [|i code IH]; intros n j H; cbn in H; [discriminate|].
  destruct i;
    try (apply IH in H as (H1 & H2); split; [lia|];
         replace (j - n)%nat with (S (j - S n)) by lia; exact H2).
  destruct (Pos.eqb b b0) eqn:E.
  - inversion H; subst. apply Pos.eqb_eq in E; subst. split; [lia|]. now rewrite Nat.sub_diag.
  - apply IH in H as (H1 & H2); split; [lia|].
    replace (j - n)%nat with (S (j - S n)) by lia; exact H2.
Qed.

(** ** Well-formedness the proof needs beyond a successful [layout] *)

Definition wf_code (code : list ai) : Prop :=
  (forall k k' l, nth_error code k = Some (ALabel l) -> nth_error code k' = Some (ALabel l) -> k = k') /\
  (forall k k' g g' site, nth_error code k = Some (ACall g site) ->
                     nth_error code k' = Some (ACall g' site) -> k = k').

Definition wf_aprog (ap : aprog ropc rreg) : Prop :=
  NoDup (map fst (ap_funs ap)) /\ forall f a, In (f, a) (ap_funs ap) -> wf_code (af_code a).

Section Facts.
  Context (ap : aprog ropc rreg) (main : fname) (base limit top : Z) (img : image).
  Hypothesis LAY : layout ap main base limit top = OK img.
  Hypothesis NODUP : NoDup (map fst (ap_funs ap)).

  Abbreviation ST := (starts (base + 12) (ap_funs ap)).
  Abbreviation labs := (img_labels img).

  Lemma layout_inv : exists tm ras pcE,
    addr_of labs (LFun main) = OK tm /\
    labs = (base + 8, LOom) :: all_labels (base + 12) (ap_funs ap) /\
    fold_left (lay_step labs) (ap_funs ap) (OK ([JAL 1 (tm - base); JAL 0 0; JAL 0 0], [], base + 12))
      = OK (img_code img, ras, pcE) /\
    img_ra_l img = ras /\ img_base img = base /\ img_halt img = base + 4 /\
    img_oom img = base + 8 /\ img_stk_top img = top /\ img_stk_limit img = limit.
  Proof.
    unfold layout in LAY.
    apply res_bind_ok in LAY as (tm & Htm & L).
    apply res_bind_ok in L as (stub & Hstub & L).
    apply res_bind_ok in L as ([[code ras] pcE] & Hf & L).
    injection L as <-; cbn.
    apply res_map_ok in Hstub.
    inversion Hstub as [|? ? ? ? H1 Hs2]; subst.
    inversion Hs2 as [|? ? ? ? H2 Hs3]; subst.
    inversion Hs3 as [|? ? ? ? H3 Hs4]; subst.
    inversion Hs4; subst.
    apply enc_ok_inv in H1, H2, H3; subst.
    exists tm, ras, pcE; repeat split; auto.
  Qed.

  Lemma st_code f a s : In (f, a, s) ST ->
    exists pre c r post, img_code img = pre ++ c ++ post /\ (3 <= List.length pre)%nat /\
      s = base + 4 * Z.of_nat (List.length pre) /\ lower_fun labs f s (af_code a) = OK (c, r) /\
      incl r (img_ra_l img).
  Proof.
    intros Hin. destruct layout_inv as (tm & ras & pcE & _ & _ & Hf & Hras & _).
    pose proof Hf as Hf'.
    apply fold_code_spec with (base := base) in Hf as (_ & Hs & _); [|reflexivity].
    destruct (Hs f a s Hin) as (pre & c & r & post & E & Hle & Hs' & Hc).
    exists pre, c, r, post; repeat split; auto.
    apply fold_ras in Hf' as (_ & Hr). rewrite Hras. eapply Hr; eauto.
  Qed.

  Lemma fetch_at f a s k i : In (f, a, s) ST ->
    nth_error (af_code a) k = Some i -> is_lab i = false ->
    exists ri, lower_ai labs f (s + 4 * Z.of_nat (posn (af_code a) k)) i = OK ri /\
          fetch img (s + 4 * Z.of_nat (posn (af_code a) k)) = Some ri.
  Proof.
    intros Hin Hk Li.
    destruct (st_code f a s Hin) as (pre & c & r & post & E & Hle & -> & Hc & _).
    pose proof (lower_fun_spec _ _ _ _ _ _ Hc) as (Hl & Hi & _).
    destruct (Hi k i Hk Li) as (ri & H1 & H2). exists ri; split; auto.
    destruct layout_inv as (_ & _ & _ & _ & _ & _ & _ & Hb & _).
    unfold fetch. rewrite Hb, E.
    replace (base + 4 * Z.of_nat (List.length pre) + 4 * Z.of_nat (posn (af_code a) k) - base)
      with (4 * Z.of_nat (List.length pre + posn (af_code a) k)) by lia.
    replace ((0 <=? 4 * Z.of_nat (List.length pre + posn (af_code a) k)) &&
             (4 * Z.of_nat (List.length pre + posn (af_code a) k) mod 4 =? 0)) with true.
    2:{ symmetry; apply andb_true_intro; split; [apply Z.leb_le; lia|].
        apply Z.eqb_eq. rewrite Z.mul_comm, Z_mod_mult; reflexivity. }
    rewrite Z.mul_comm, Z_div_mult by lia. rewrite Nat2Z.id.
    rewrite nth_error_app2 by lia. rewrite Nat.add_comm, Nat.add_sub.
    rewrite nth_error_app1; auto. apply nth_error_Some; congruence.
  Qed.

  Lemma pc_bounds f a s p : In (f, a, s) ST -> (p <= nl (af_code a))%nat ->
    base + 12 <= s + 4 * Z.of_nat p <= base + 4 * Z.of_nat (List.length (img_code img)) /\
    exists q, s + 4 * Z.of_nat p = base + 4 * q.
  Proof.
    intros Hin Hp.
    destruct (st_code f a s Hin) as (pre & c & r & post & E & Hle & -> & Hc & _).
    pose proof (lower_fun_spec _ _ _ _ _ _ Hc) as (Hl & _ & _).
    rewrite E, !length_app. split; [lia|].
    exists (Z.of_nat (List.length pre) + Z.of_nat p); lia.
  Qed.

  Lemma find_lab_in l t :
    find (fun '(_, l') => label_eqb l l') labs = Some t ->
    exists x, t = x /\ In x labs /\ label_eqb l (snd x) = true.
  Proof.
    intros H. exists t; split; auto.
    destruct t as [z l']. pose proof (find_some _ _ H) as [H1 H2]. auto.
  Qed.

  Lemma labs_in x : In x labs ->
    x = (base + 8, LOom) \/
    exists f a s, In (f, a, s) ST /\
      (x = (s, LFun f) \/ exists k l, nth_error (af_code a) k = Some (ALabel l) /\
                                 x = (s + 4 * Z.of_nat (posn (af_code a) k), LBlock f l)).
  Proof.
    destruct layout_inv as (_ & _ & _ & _ & -> & _).
    intros [H|H]; auto. right.
    apply fold_labels_in in H as [[]|H]; exact H.
  Qed.

  Lemma addr_fun g t : addr_of labs (LFun g) = OK t -> exists a, In (g, a, t) ST.
  Proof.
    unfold addr_of. destruct (find _ labs) as [[z l']|] eqn:F; [|discriminate].
    intros H; inversion H; subst.
    apply find_some in F as [Hin Heq].
    apply labs_in in Hin as [E|(f & a & s & Hst & [E|(k & l & _ & E)])];
      inversion E; subst; cbn in Heq; try discriminate.
    apply Pos.eqb_eq in Heq; subst. eauto.
  Qed.

  Lemma addr_block f a s l t : In (f, a, s) ST -> addr_of labs (LBlock f l) = OK t ->
    exists k, nth_error (af_code a) k = Some (ALabel l) /\ t = s + 4 * Z.of_nat (posn (af_code a) k).
  Proof.
    intros Hst. unfold addr_of. destruct (find _ labs) as [[z l']|] eqn:F; [|discriminate].
    intros H; inversion H; subst.
    apply find_some in F as [Hin Heq].
    apply labs_in in Hin as [E|(f' & a' & s' & Hst' & [E|(k & l2 & Hk & E)])];
      inversion E; subst; cbn in Heq; try discriminate.
    apply andb_prop in Heq as [H1 H2]; apply Pos.eqb_eq in H1, H2; subst.
    destruct (nodup_starts _ _ _ _ _ _ _ NODUP Hst Hst') as [<- <-]. eauto.
  Qed.

  Lemma addr_oom t : addr_of labs LOom = OK t -> t = base + 8.
  Proof.
    destruct layout_inv as (_ & _ & _ & _ & -> & _).
    cbn. intros H; inversion H; auto.
  Qed.

  Lemma ra_at f a s k g site : In (f, a, s) ST -> wf_code (af_code a) ->
    nth_error (af_code a) k = Some (ACall g site) ->
    img_ra img f site = repr (s + 4 * Z.of_nat (posn (af_code a) k) + 4).
  Proof.
    intros Hst (_ & Wc) Hk.
    destruct (st_code f a s Hst) as (pre & c & r & post & _ & _ & _ & Hc & Hincl).
    pose proof (lower_fun_spec _ _ _ _ _ _ Hc) as (_ & _ & Hr).
    unfold img_ra.
    match goal with |- context [find ?p ?l] => destruct (find p l) as [[[f' site'] t]|] eqn:F end.
    - apply find_some in F as [Hin Heq]. apply andb_prop in Heq as [H1 H2].
      apply Pos.eqb_eq in H1, H2; subst.
      destruct layout_inv as (tm & ras & pcE & _ & _ & Hf & Hras & _).
      rewrite Hras in Hin.
      apply fold_code_spec with (base := base) in Hf as (_ & _ & Hc'); [|reflexivity].
      apply Hc' in Hin as [[]|(g' & a' & s' & c' & r' & Hst' & Hl' & Hx)].
      pose proof (lower_fun_spec _ _ _ _ _ _ Hl') as (_ & _ & Hr').
      apply Hr' in Hx as (k' & g'' & site'' & Hk' & E). inversion E; subst.
      destruct (nodup_starts _ _ _ _ _ _ _ NODUP Hst Hst') as [<- <-].
      rewrite (Wc _ _ _ _ _ Hk Hk'). reflexivity.
    - exfalso.
      assert (Hx : In ((f, site), s + 4 * Z.of_nat (posn (af_code a) k) + 4) (img_ra_l img)).
      { apply Hincl.
        (* the entry of this call site *)
        clear -Hc Hk. revert s c r Hc k Hk.
        induction (af_code a) as [|i code IH]; intros s c r Hc k Hk; [destruct k; discriminate|].
        rewrite lower_fun_cons in Hc. destruct k as [|k]; cbn in Hk.
        - inversion Hk; subst. cbn [is_lab] in Hc.
          apply res_bind_ok in Hc as (ri & _ & Hc).
          apply res_bind_ok in Hc as ([rs ras] & _ & Hc). inversion Hc; subst.
          left. cbn [posn firstn nl]. f_equal; lia.
        - destruct (is_lab i) eqn:Li.
          + rewrite posn_cons, Li. eapply IH; eauto.
          + apply res_bind_ok in Hc as (ri & _ & Hc).
            apply res_bind_ok in Hc as ([rs ras] & Hrs & Hc). inversion Hc; subst.
            assert (In ((f, site), s + 4 + 4 * Z.of_nat (posn code k) + 4) ras) by (eapply IH; eauto).
            rewrite posn_cons, Li.
            replace (s + 4 * Z.of_nat (1 + posn code k) + 4) with (s + 4 + 4 * Z.of_nat (posn code k) + 4) by lia.
            destruct i; auto; right; auto. }
      apply (find_none _ _ F) in Hx. cbn in Hx. rewrite !Pos.eqb_refl in Hx. discriminate.
  Qed.

  Lemma find_fun fn a' a s :
    option_map snd (find (fun '(g, _) => Pos.eqb fn g) (ap_funs ap)) = Some a' ->
    In (fn, a, s) ST -> a' = a.
  Proof.
    match goal with |- context [find ?p ?l] => destruct (find p l) as [[g b]|] eqn:F end; [|discriminate]. cbn; intros H; inversion H; subst.
    intros Hst. apply find_some in F as [Hin Heq]. apply Pos.eqb_eq in Heq; subst.
    eapply nodup_in_fun; eauto. eapply starts_in; eauto.
  Qed.
End Facts.

(** ** Registers *)

Lemma rnum_inj (a b : rreg) : rnum a = rnum b -> a = b.
Proof.
  destruct a as [x Hx], b as [y Hy]; cbn; intros ->; f_equal.
  apply Eqdep_dec.UIP_dec; decide equality.
Qed.

(** Register [x0] is hardwired to 0 on both sides ([rd] on the Asm side). *)
Definition rrel (rs : rreg -> i64) (ms : rvm_state) : Prop :=
  (forall r, rnum r <> 0%N -> rs r = rget ms (rnum r)) /\ rget ms 0 = Integers.zero.

Lemma rget_rset p b rs n v m : (n <> 0)%N ->
  rget (mkRVM p (rset n v rs) b) m = if (m =? n)%N then v else rget (mkRVM p rs b) m.
Proof.
  intros Hn; unfold rget, rset; cbn [regs].
  rewrite (proj2 (N.eqb_neq _ _) Hn).
  destruct (N.eqb_spec m n) as [->|Hmn].
  - now rewrite PositiveMap.gss.
  - rewrite PositiveMap.gso; auto. intros E; apply Hmn.
    apply N.succ_inj. rewrite <- !N.succ_pos_spec, E. reflexivity.
Qed.

Lemma rrel_upd rs ms p b d v : rrel rs ms ->
  rrel (rupd T_rv rs d v) (mkRVM p (rset (rnum d) v (regs ms)) b).
Proof.
  intros [R R0]. destruct (N.eq_dec (rnum d) 0) as [Hd|Hd].
  - rewrite Hd. split; [|exact R0]. intros r Hr. unfold rupd, preg_eqb; cbn [preg_eq T_rv].
    destruct (rreg_eq r d) as [->|_]; [contradiction|]. now apply R.
  - split.
    + intros r Hr. unfold rupd, preg_eqb. rewrite rget_rset by auto. cbn [preg_eq T_rv].
      destruct (rreg_eq r d) as [->|Hrd].
      * now rewrite N.eqb_refl.
      * destruct (N.eqb_spec (rnum r) (rnum d)) as [E|_]; [apply rnum_inj in E; contradiction|].
        now apply R.
    + rewrite rget_rset by auto. destruct (N.eqb_spec 0 (rnum d)); [lia|exact R0].
Qed.

Lemma rrel_same rs ms p b : rrel rs ms -> rrel rs (mkRVM p (regs ms) b).
Proof. auto. Qed.

Lemma rnum_zero : rnum r_zero = 0%N.
Proof. reflexivity. Qed.

Lemma rd_rel rs ms r : rrel rs ms -> rd T_rv rs r = rget ms (rnum r).
Proof.
  intros [R R0]. unfold rd, preg_eqb; cbn [preg_eq zero T_rv].
  destruct (rreg_eq r r_zero) as [->|Hr].
  - rewrite rnum_zero, R0. reflexivity.
  - apply R. intros E. apply Hr, rnum_inj. now rewrite E.
Qed.

Lemma land_m2 x : Z.even x = true -> Z.land x (-2) = x.
Proof.
  intros H. apply Z.bits_inj'; intros n Hn. rewrite Z.land_spec.
  destruct (Z.eq_dec n 0) as [->|Hn0].
  - rewrite Z.bit0_odd, <- Z.negb_even, H. reflexivity.
  - replace (-2) with (Z.lnot (2 ^ 0)) by reflexivity.
    rewrite Z.lnot_spec, Z.pow2_bits_eqb by lia.
    rewrite (proj2 (Z.eqb_neq 0 n)) by lia. apply andb_true_r.
Qed.

(** ** The closed top level *)

Definition env_of (img : image) : env :=
  {| fsz := img_fsz img; stk_limit := img_stk_limit img; stk_top := img_stk_top img; ra_of := img_ra img |}.

Definition ms_start (img : image) (args : list i64) : rvm_state :=
  mkRVM (img_base img) (rset 1 (repr (img_halt img)) (regs (rvm_init img args))) cmem_empty.

(** [main]'s registers: [sp = img_stk_top], [ra = img_halt], [args] in [a0..a7], others 0. *)
Definition asm_regs0 (img : image) (args : list i64) : preg T_rv -> i64 :=
  fun r => rget (ms_start img args) (rnum r).

Definition asm_main (ap : aprog ropc rreg) (main : fname) (img : image) (args : list i64)
  : itree CgE i64 :=
  '(rs, _) <- asm_prog T_rv (env_of img) ap _ (AbiCall T_rv main (asm_regs0 img args) cmem_empty);;
  Ret (rs r_a0).

Definition rvm_body (img : image) (ms : rvm_state) : itree CgE (rvm_state + i64) :=
  match rvm_step img ms with
  | RNext ms' => Ret (inl ms')
  | RHalt v => Ret (inr v)
  | ROom => oom "out of stack"
  | RFail m => fail m
  end.

Lemma rvm_iter img args : rvm img args = ITree.iter (rvm_body img) (rvm_init img args).
Proof. reflexivity. Qed.

Lemma tgt_next img ms ms' : rvm_step img ms = RNext ms' ->
  ITree.iter (rvm_body img) ms ≅ Tau (ITree.iter (rvm_body img) ms').
Proof. intros H. rewrite unfold_iter. unfold rvm_body at 1. rewrite H, bind_ret_l. reflexivity. Qed.

Lemma tgt_halt img ms v : rvm_step img ms = RHalt v -> ITree.iter (rvm_body img) ms ≅ Ret v.
Proof. intros H. rewrite unfold_iter. unfold rvm_body at 1. rewrite H, bind_ret_l. reflexivity. Qed.

Abbreviation RMON := (@ruttc_mon CgE CgE i64 i64 cut_src cut_oom FF4 FF6 (@Logic.eq i64)).

Lemma tgt_oom img ms (c : Chain RMON) t1 : rvm_step img ms = ROom ->
  RMON (elem c) t1 (ITree.iter (rvm_body img) ms).
Proof.
  intros H. rewrite unfold_iter. unfold rvm_body at 1. rewrite H.
  unfold oom, cg_abort. rewrite !bind_bind, bind_trigger.
  cbn [ruttc_mon body]; unfold ruttc_. cbn. apply EqCutR. constructor.
Qed.

Lemma mon_tau (c : Chain RMON) t1 t2 : elem c t1 t2 -> RMON (elem c) (Tau t1) (Tau t2).
Proof. intros; cbn [ruttc_mon body]; unfold ruttc_; cbn. now apply EqTau. Qed.
Lemma mon_tauL (c : Chain RMON) t1 t2 : RMON (elem c) t1 t2 -> RMON (elem c) (Tau t1) t2.
Proof. intros; cbn [ruttc_mon body] in *; unfold ruttc_ in *; cbn. now apply EqTauL. Qed.
Lemma mon_tauR (c : Chain RMON) t1 t2 : RMON (elem c) t1 t2 -> RMON (elem c) t1 (Tau t2).
Proof. intros; cbn [ruttc_mon body] in *; unfold ruttc_ in *; cbn. now apply EqTauR. Qed.
Lemma mon_ret (c : Chain RMON) v : RMON (elem c) (Ret v) (Ret v).
Proof. cbn [ruttc_mon body]; unfold ruttc_; cbn. now apply EqRet. Qed.

Definition rvm_exec (img : image) (ms : rvm_state) (i : rv_instr) : rvm_out :=
  let p := pc ms in
  let nxt := p + 4 in
  match i with
  | RR f rd a b => RNext (mkRVM nxt (rset rd (rr_sem f (rget ms a) (rget ms b)) (regs ms)) (bytes ms))
  | RI f rd a imm => RNext (mkRVM nxt (rset rd (ri_sem f (rget ms a) imm) (regs ms)) (bytes ms))
  | LD rd a off =>
      let ad := unsigned (add (rget ms a) (repr off)) in
      if in_stack img ad then RNext (mkRVM nxt (rset rd (repr (peek (bytes ms) ad 8)) (regs ms)) (bytes ms))
      else RFail "load outside the stack"
  | SD s a off =>
      let ad := unsigned (add (rget ms a) (repr off)) in
      if in_stack img ad then RNext (mkRVM nxt (regs ms) (poke (bytes ms) ad 8 (unsigned (rget ms s))))
      else RFail "store outside the stack"
  | BR f a b off => RNext (mkRVM (if br_sem f (rget ms a) (rget ms b) then p + off else nxt) (regs ms) (bytes ms))
  | JAL rd off => RNext (mkRVM (p + off) (rset rd (repr nxt) (regs ms)) (bytes ms))
  | JALR rd a off =>
      let t := Z.land (unsigned (add (rget ms a) (repr off))) (-2) in
      RNext (mkRVM t (rset rd (repr nxt) (regs ms)) (bytes ms))
  end.

Lemma rvm_step_fetch img ms i : pc ms <> img_halt img -> pc ms <> img_oom img ->
  fetch img (pc ms) = Some i -> rvm_step img ms = rvm_exec img ms i.
Proof.
  intros H1 H2 F. unfold rvm_step.
  rewrite (proj2 (Z.eqb_neq _ _) H1), (proj2 (Z.eqb_neq _ _) H2), F. reflexivity.
Qed.

Lemma op_rr o f x y : rv_rfun o = Some f -> rv_op_sem o [x; y] = Some (rr_sem f x y).
Proof. destruct o; cbn; intros H; inversion H; reflexivity. Qed.

Lemma op_ri o f imm x : rv_ifun o = Some (f, imm) -> rv_op_sem o [x] = Some (ri_sem f x imm).
Proof. destruct o; cbn; intros H; inversion H; reflexivity. Qed.

Lemma op_br c f x y : rv_bfun c = Some f -> rv_br_sem (RBcc c) [x; y] = Some (br_sem f x y).
Proof. destruct c; cbn; intros H; inversion H; reflexivity. Qed.

Lemma reg2_inv ss a b : reg2 ss = OK (a, b) -> ss = [a; b].
Proof. destruct ss as [|x [|y [|]]]; cbn; intros H; inversion H; auto. Qed.

Lemma reg1_inv ss a : reg1 ss = OK a -> ss = [a].
Proof. destruct ss as [|x [|]]; cbn; intros H; inversion H; auto. Qed.

Ltac nth_rw Hk :=
  match goal with |- context [@nth_error ?A ?c ?k] =>
    match type of Hk with _ = ?r =>
      let H := fresh in assert (H : @nth_error A c k = r) by exact Hk; rewrite H; clear H end end.

Ltac fl_rw Hj :=
  match goal with |- context [find_label T_rv ?b ?n ?c] =>
    match type of Hj with _ = ?r =>
      let H := fresh in assert (H : find_label T_rv b n c = r) by exact Hj; rewrite H; clear H end end.

Section Sim.
  Context (ap : aprog ropc rreg) (main : fname) (base limit top : Z) (img : image).
  Hypothesis LAY : layout ap main base limit top = OK img.
  Hypothesis WF : wf_aprog ap.
  Hypothesis BASE0 : 0 <= base.
  Hypothesis BASE2 : Z.even base = true.
  Hypothesis FIT : base + 4 * Z.of_nat (List.length (img_code img)) <= @max_unsigned 64%positive.

  Abbreviation ST := (starts (base + 12) (ap_funs ap)).
  Abbreviation E := (env_of img).
  Abbreviation RF := (rreg -> i64).

  Definition actx : CallA T_rv ~> itree (CallA T_rv +' CgE) :=
    fun _ c => match c with AbiCall g rs m =>
      a <- of_opt "unknown function" (option_map snd (find (fun '(g', _) => Pos.eqb g g') (ap_funs ap)));;
      asm_fun T_rv E g a rs m end.

  Lemma asm_prog_eq {X} (d : CallA T_rv X) : asm_prog T_rv E ap X d = mrec actx d.
  Proof. reflexivity. Qed.

  Lemma src_next {I} (f : I -> itree (CallA T_rv +' CgE) (I + RF * cmem)) x x' (K : RF * cmem -> itree (CallA T_rv +' CgE) i64) :
    f x ≅ Ret (inl x') ->
    interp_mrec actx (ITree.bind (ITree.iter f x) K)
    ≅ Tau (interp_mrec actx (ITree.bind (ITree.iter f x') K)).
  Proof.
    intros H. rewrite (unfold_iter f x). rewrite H, bind_ret_l. cbn.
    rewrite bind_tau, unfold_interp_mrec. reflexivity.
  Qed.

  Lemma src_ret {I} (f : I -> itree (CallA T_rv +' CgE) (I + RF * cmem)) x y (K : RF * cmem -> itree (CallA T_rv +' CgE) i64) :
    f x ≅ Ret (inr y) ->
    interp_mrec actx (ITree.bind (ITree.iter f x) K) ≅ interp_mrec actx (K y).
  Proof. intros H. rewrite unfold_iter, H, bind_ret_l. cbn. rewrite bind_ret_l. reflexivity. Qed.

  Lemma src_fail (c : Chain RMON) {I} (f : I -> itree (CallA T_rv +' CgE) (I + RF * cmem)) x
    (K : RF * cmem -> itree (CallA T_rv +' CgE) i64) msg {A} (k : A -> _) t2 :
    f x ≅ ITree.bind (fail msg) k ->
    RMON (elem c) (interp_mrec actx (ITree.bind (ITree.iter f x) K)) t2.
  Proof.
    intros H. rewrite unfold_iter, H. unfold fail, cg_abort. rewrite !bind_bind, bind_trigger.
    rewrite unfold_interp_mrec. cbn [ruttc_mon body]; unfold ruttc_. cbn. apply EqCutL. constructor.
  Qed.

  Inductive stk : (RF * cmem -> itree (CallA T_rv +' CgE) i64) -> Z -> Prop :=
  | stk_top K : (forall x, K x ≅ Ret (fst x r_a0)) -> stk K (img_halt img)
  | stk_frame K fn a s k ra0 sp0 K' R :
      In (fn, a, s) ST -> stk K' R -> ra0 = repr R ->
      (forall x, K x ≅ Tau (ITree.bind (ITree.iter (asm_step T_rv E fn (af_code a) ra0 sp0)
                                          (S k, mkFS T_rv (fst x) (snd x))) K')) ->
      stk K (s + 4 * Z.of_nat (posn (af_code a) (S k))).

  Lemma pc_ok fn a s p : In (fn, a, s) ST -> (p <= nl (af_code a))%nat ->
    s + 4 * Z.of_nat p <> img_halt img /\ s + 4 * Z.of_nat p <> img_oom img.
  Proof.
    intros Hst Hp.
    destruct (pc_bounds ap main base limit top img LAY fn a s p Hst Hp) as [[H1 _] _].
    destruct (layout_inv ap main base limit top img LAY) as (_ & _ & _ & _ & _ & _ & _ & _ & Hh & Ho & _).
    rewrite Hh, Ho; lia.
  Qed.

  Lemma code_len3 : (3 <= List.length (img_code img))%nat.
  Proof.
    destruct (layout_inv ap main base limit top img LAY) as (tm & ras & pcE & _ & _ & Hf & _).
    apply fold_code_spec with (base := base) in Hf as ((post & ->) & _); [|reflexivity].
    rewrite length_app; cbn; lia.
  Qed.

  Lemma stk_range K R : stk K R ->
    exists q, R = base + 4 * q /\ 1 <= q /\ R <= base + 4 * Z.of_nat (List.length (img_code img)).
  Proof.
    intros [K0 _ | K0 fn a s k ra0 sp0 K' R' Hst _ _ _].
    - destruct (layout_inv ap main base limit top img LAY) as (_ & _ & _ & _ & _ & _ & _ & _ & -> & _).
      pose proof code_len3. exists 1; lia.
    - destruct (pc_bounds ap main base limit top img LAY fn a s _ Hst (posn_le _ (S k)))
        as [[H1 H2] [q Hq]].
      exists q; lia.
  Qed.

  Lemma ret_land K R : stk K R -> Z.land (unsigned (@repr 64%positive R)) (-2) = R.
  Proof.
    intros H. destruct (stk_range K R H) as (q & -> & H1 & H2).
    rewrite unsigned_repr by lia. apply land_m2.
    rewrite Z.even_add, BASE2, Z.even_mul. reflexivity.
  Qed.

  Lemma src_fail' (c : Chain RMON) {I} (f : I -> itree (CallA T_rv +' CgE) (I + RF * cmem)) x
    (K : RF * cmem -> itree (CallA T_rv +' CgE) i64) msg t2 :
    f x ≅ fail msg -> RMON (elem c) (interp_mrec actx (ITree.bind (ITree.iter f x) K)) t2.
  Proof. intros H. eapply src_fail. rewrite H. symmetry. apply bind_ret_r. Qed.

  Lemma src_call {I} (f : I -> itree (CallA T_rv +' CgE) (I + RF * cmem)) x g rs1 m (h : RF * cmem -> I)
    (K : RF * cmem -> itree (CallA T_rv +' CgE) i64) :
    f x ≅ ITree.bind (ITree.trigger (inl1 (AbiCall T_rv g rs1 m))) (fun r => Ret (inl (h r))) ->
    interp_mrec actx (ITree.bind (ITree.iter f x) K)
    ≅ Tau (interp_mrec actx (ITree.bind (actx _ (AbiCall T_rv g rs1 m))
                               (fun r => Tau (ITree.bind (ITree.iter f (h r)) K)))).
  Proof.
    intros H. rewrite unfold_iter, H, !bind_bind, bind_trigger, unfold_interp_mrec. cbn.
    apply eqit_Tau. apply eq_itree_mrec. eapply eq_itree_bind; [reflexivity|].
    intros r ? <-. rewrite bind_ret_l. cbn beta iota. rewrite bind_tau. reflexivity.
  Qed.

  Lemma mrec_fail (c : Chain RMON) msg {A} (k : A -> itree (CallA T_rv +' CgE) i64) t2 :
    RMON (elem c) (interp_mrec actx (ITree.bind (fail msg) k)) t2.
  Proof.
    unfold fail, cg_abort. rewrite !bind_bind, bind_trigger.
    rewrite unfold_interp_mrec. cbn [ruttc_mon body]; unfold ruttc_. cbn. apply EqCutL. constructor.
  Qed.

  Lemma rupd_same rs r v : rupd T_rv rs r v r = v.
  Proof. unfold rupd, preg_eqb. destruct (preg_eq T_rv r r); congruence. Qed.

  Lemma Hpc_next (a : afun ropc rreg) s k i ms :
    nth_error (af_code a) k = Some i -> is_lab i = false ->
    pc ms = s + 4 * Z.of_nat (posn (af_code a) k) ->
    pc ms + 4 = s + 4 * Z.of_nat (posn (af_code a) (S k)).
  Proof. intros Hk Li Hpc. rewrite (posn_S _ _ _ Hk), Li, Nat2Z.inj_add. lia. Qed.

  Lemma sim : forall fn a s k rs m K ra0 sp0 R ms,
    In (fn, a, s) ST -> pc ms = s + 4 * Z.of_nat (posn (af_code a) k) -> rrel rs ms -> bytes ms = m ->
    ra0 = repr R -> stk K R ->
    ruttc cut_src cut_oom FF4 FF6 (@Logic.eq i64)
      (interp_mrec actx (ITree.bind (ITree.iter (asm_step T_rv E fn (af_code a) ra0 sp0) (k, mkFS T_rv rs m)) K))
      (ITree.iter (rvm_body img) ms).
  Proof.
    coinduction c CIH.
    intros fn a s k.
    remember (List.length (af_code a) - k)%nat as n eqn:Hn. revert k Hn.
    induction n as [n IHn] using (well_founded_induction lt_wf).
    intros k Hn rs m K ra0 sp0 R ms Hst Hpc Hrel Hm Hra Hstk.
    pose proof (proj2 WF fn a (starts_in _ _ _ _ _ Hst)) as Wc.
    destruct (nth_error (af_code a) k) as [i|] eqn:Hk.
    2:{ eapply src_fail. unfold asm_step. cbn [fs_regs]. nth_rw Hk. cbn [of_opt]. reflexivity. }
    assert (Hkl : (k < List.length (af_code a))%nat) by (apply nth_error_Some; congruence).
    destruct (pc_ok fn a s (posn (af_code a) k) Hst (posn_le _ _)) as [Hnh Hno].
    rewrite <- Hpc in Hnh, Hno.
    destruct i as [o d ss | o d b | o s0 b | g site | l | l | o ss l | | ].
    - (* AOp *)
      destruct (fetch_at ap main base limit top img LAY fn a s k _ Hst Hk eq_refl) as (ri & Hlow & Hf).
      rewrite <- Hpc in Hf.
      cbn [lower_ai] in Hlow.
      destruct (rv_rfun o) as [f|] eqn:Ho; [|destruct (rv_ifun o) as [[fi imm]|] eqn:Ho2]; [ | | discriminate].
      + apply res_bind_ok in Hlow as ([x y] & Hss & Hlow). apply enc_ok_inv in Hlow; subst ri.
        apply reg2_inv in Hss; subst ss.
        rewrite (src_next _ _ (S k, mkFS T_rv (rupd T_rv rs d (rr_sem f (rd T_rv rs x) (rd T_rv rs y))) m)).
        2:{ unfold asm_step. cbn [fs_regs fs_mem]. nth_rw Hk. cbn [of_opt]. rewrite bind_ret_l.
            cbn [frm_instr fs_regs fs_mem]. unfold exec_op, rget_all. cbn [map].
            change (op_sem T_rv) with rv_op_sem. rewrite (op_rr _ _ _ _ Ho). cbn [of_opt].
            rewrite !bind_ret_l. reflexivity. }
        rewrite (tgt_next img ms _ (rvm_step_fetch img ms _ Hnh Hno Hf)).
        apply mon_tau. eapply CIH; [exact Hst | | | exact Hm | exact Hra | exact Hstk].
        * cbn [pc]. eapply Hpc_next; eauto.
        * rewrite !(rd_rel _ _ _ Hrel). apply rrel_upd, Hrel.
      + apply res_bind_ok in Hlow as (x & Hss & Hlow). apply enc_ok_inv in Hlow; subst ri.
        apply reg1_inv in Hss; subst ss.
        rewrite (src_next _ _ (S k, mkFS T_rv (rupd T_rv rs d (ri_sem fi (rd T_rv rs x) imm)) m)).
        2:{ unfold asm_step. cbn [fs_regs fs_mem]. nth_rw Hk. cbn [of_opt]. rewrite bind_ret_l.
            cbn [frm_instr fs_regs fs_mem]. unfold exec_op, rget_all. cbn [map].
            change (op_sem T_rv) with rv_op_sem. rewrite (op_ri _ _ _ _ Ho2). cbn [of_opt].
            rewrite !bind_ret_l. reflexivity. }
        rewrite (tgt_next img ms _ (rvm_step_fetch img ms _ Hnh Hno Hf)).
        apply mon_tau. eapply CIH; [exact Hst | | | exact Hm | exact Hra | exact Hstk].
        * cbn [pc]. eapply Hpc_next; eauto.
        * rewrite !(rd_rel _ _ _ Hrel). apply rrel_upd, Hrel.
    - (* ALoad *)
      destruct (fetch_at ap main base limit top img LAY fn a s k _ Hst Hk eq_refl) as (ri & Hlow & Hf).
      rewrite <- Hpc in Hf.
      destruct o; cbn [lower_ai] in Hlow; try discriminate.
      apply enc_ok_inv in Hlow; subst ri.
      destruct (MAbi.in_stack E (unsigned (add (rd T_rv rs b) (repr off))) 8) eqn:Hin.
      + rewrite (src_next _ _ (S k, mkFS T_rv (rupd T_rv rs d (repr (peek m (unsigned (add (rd T_rv rs b) (repr off))) 8))) m)).
        2:{ unfold asm_step. cbn [fs_regs fs_mem]. nth_rw Hk. cbn [of_opt]. rewrite bind_ret_l.
            cbn [frm_instr fs_regs fs_mem ld_spec T_rv rv_ld_spec]. rewrite Hin. cbv beta iota.
            rewrite !bind_ret_l. reflexivity. }
        assert (Hin' : in_stack img (unsigned (add (rget ms (rnum b)) (repr off))) = true)
          by (rewrite <- (rd_rel _ _ _ Hrel); exact Hin).
        assert (HT : rvm_step img ms = RNext (mkRVM (pc ms + 4) (rset (rnum d) (repr (peek (bytes ms) (unsigned (add (rget ms (rnum b)) (repr off))) 8)) (regs ms)) (bytes ms))).
        { rewrite (rvm_step_fetch img ms _ Hnh Hno Hf). unfold rvm_exec. cbv zeta. rewrite Hin'. reflexivity. }
        rewrite (tgt_next img ms _ HT).
        apply mon_tau. eapply CIH; [exact Hst | | | exact Hm | exact Hra | exact Hstk].
        * cbn [pc]. eapply Hpc_next; eauto.
        * rewrite (rd_rel _ _ _ Hrel), Hm. apply rrel_upd, Hrel.
      + eapply src_fail. unfold asm_step. cbn [fs_regs fs_mem]. nth_rw Hk. cbn [of_opt]. rewrite bind_ret_l.
        cbn [frm_instr fs_regs fs_mem ld_spec T_rv rv_ld_spec]. rewrite Hin. cbv beta iota. reflexivity.
    - (* AStore *)
      destruct (fetch_at ap main base limit top img LAY fn a s k _ Hst Hk eq_refl) as (ri & Hlow & Hf).
      rewrite <- Hpc in Hf.
      destruct o; cbn [lower_ai] in Hlow; try discriminate.
      apply enc_ok_inv in Hlow; subst ri.
      destruct (MAbi.in_stack E (unsigned (add (rd T_rv rs b) (repr off))) 8) eqn:Hin.
      + rewrite (src_next _ _ (S k, mkFS T_rv rs (poke m (unsigned (add (rd T_rv rs b) (repr off))) 8 (unsigned (rd T_rv rs s0))))).
        2:{ unfold asm_step. cbn [fs_regs fs_mem]. nth_rw Hk. cbn [of_opt]. rewrite bind_ret_l.
            cbn [frm_instr fs_regs fs_mem st_spec T_rv rv_st_spec]. rewrite Hin. cbv beta iota.
            rewrite !bind_ret_l. reflexivity. }
        assert (Hin' : in_stack img (unsigned (add (rget ms (rnum b)) (repr off))) = true)
          by (rewrite <- (rd_rel _ _ _ Hrel); exact Hin).
        assert (HT : rvm_step img ms = RNext (mkRVM (pc ms + 4) (regs ms) (poke (bytes ms) (unsigned (add (rget ms (rnum b)) (repr off))) 8 (unsigned (rget ms (rnum s0)))))).
        { rewrite (rvm_step_fetch img ms _ Hnh Hno Hf). unfold rvm_exec. cbv zeta. rewrite Hin'. reflexivity. }
        rewrite (tgt_next img ms _ HT).
        apply mon_tau. eapply CIH; [exact Hst | | | | exact Hra | exact Hstk].
        * cbn [pc]. eapply Hpc_next; eauto.
        * exact (rrel_same _ _ _ _ Hrel).
        * cbn [bytes]. rewrite !(rd_rel _ _ _ Hrel), Hm. reflexivity.
      + eapply src_fail. unfold asm_step. cbn [fs_regs fs_mem]. nth_rw Hk. cbn [of_opt]. rewrite bind_ret_l.
        cbn [frm_instr fs_regs fs_mem st_spec T_rv rv_st_spec]. rewrite Hin. cbv beta iota. reflexivity.
    - (* ACall *)
      destruct (fetch_at ap main base limit top img LAY fn a s k _ Hst Hk eq_refl) as (ri & Hlow & Hf).
      rewrite <- Hpc in Hf.
      cbn [lower_ai] in Hlow. apply res_bind_ok in Hlow as (t & Ht & Hlow). apply enc_ok_inv in Hlow; subst ri.
      destruct (addr_fun ap main base limit top img LAY g t Ht) as (ag & Hstg).
      set (rs1 := rupd T_rv rs (ra T_rv) (ra_of E fn site)).
      rewrite (src_call _ _ g rs1 m (fun r => (S k, mkFS T_rv (fst r) (snd r)))).
      2:{ unfold asm_step. cbn [fs_regs fs_mem]. nth_rw Hk. cbn [of_opt]. rewrite bind_ret_l.
          cbn [frm_instr fs_regs fs_mem]. rewrite bind_bind.
          eapply eq_itree_bind; [reflexivity|]. intros [rs' m'] ? <-. cbv beta iota.
          rewrite bind_ret_l. reflexivity. }
      change (actx _ (AbiCall T_rv g rs1 m)) with
        (ITree.bind (of_opt "unknown function" (option_map snd (find (fun '(g', _) => Pos.eqb g g') (ap_funs ap))))
                    (fun a => asm_fun T_rv E g a rs1 m)).
      destruct (option_map snd (find (fun '(g', _) => Pos.eqb g g') (ap_funs ap))) as [ag'|] eqn:Hfind.
      2:{ apply mon_tauL. cbn [of_opt]. rewrite bind_bind. apply mrec_fail. }
      pose proof (find_fun ap base (proj1 WF) g ag' ag t Hfind Hstg) as ->.
      cbn [of_opt]. rewrite bind_ret_l. unfold asm_fun.
      rewrite (tgt_next img ms _ (rvm_step_fetch img ms _ Hnh Hno Hf)).
      apply mon_tau.
      pose proof (ra_at ap main base limit top img LAY (proj1 WF) fn a s k g site Hst Wc Hk) as Hra_at.
      eapply CIH with (R := s + 4 * Z.of_nat (posn (af_code a) (S k))); [exact Hstg | | | exact Hm | | ].
      + cbn [pc]. rewrite Hpc. cbn [posn firstn nl]. lia.
      + unfold rs1. replace (ra_of E fn site) with (@repr 64%positive (pc ms + 4)).
        * apply rrel_upd, Hrel.
        * cbn [ra_of E env_of]. rewrite Hra_at, Hpc. reflexivity.
      + unfold rs1. rewrite rupd_same. cbn [ra_of env_of]. rewrite Hra_at.
        rewrite (posn_S _ _ _ Hk). cbn [is_lab]. f_equal. lia.
      + eapply stk_frame; [exact Hst | exact Hstk | exact Hra | intros x; reflexivity].
    - (* ALabel *)
      rewrite (src_next _ _ (S k, mkFS T_rv rs m)).
      2:{ unfold asm_step. cbn [fs_regs fs_mem]. nth_rw Hk. cbn [of_opt]. rewrite bind_ret_l. reflexivity. }
      apply mon_tauL.
      eapply (IHn (List.length (af_code a) - S k)%nat);
        [lia | reflexivity | exact Hst | | exact Hrel | exact Hm | exact Hra | exact Hstk].
      rewrite Hpc, (posn_S _ _ _ Hk). cbn [is_lab]. rewrite Nat.add_0_r. reflexivity.
    - (* AJmp *)
      destruct (fetch_at ap main base limit top img LAY fn a s k _ Hst Hk eq_refl) as (ri & Hlow & Hf).
      rewrite <- Hpc in Hf.
      cbn [lower_ai] in Hlow. apply res_bind_ok in Hlow as (t & Ht & Hlow). apply enc_ok_inv in Hlow; subst ri.
      destruct (addr_block ap main base limit top img LAY (proj1 WF) fn a s l t Hst Ht) as (k' & Hk' & ->).
      destruct (find_label T_rv l 0 (af_code a)) as [j|] eqn:Hj.
      + pose proof Hj as Hj0. apply find_label_sound in Hj as [_ Hj]. rewrite Nat.sub_0_r in Hj.
        pose proof (proj1 Wc _ _ _ Hj Hk') as ->.
        rewrite (src_next _ _ (k', mkFS T_rv rs m)).
        2:{ unfold asm_step. cbn [fs_regs fs_mem]. nth_rw Hk. cbn [of_opt]. rewrite bind_ret_l.
            cbv beta iota. unfold goto. fl_rw Hj0. cbn [of_opt]. rewrite bind_ret_l. reflexivity. }
        rewrite (tgt_next img ms _ (rvm_step_fetch img ms _ Hnh Hno Hf)).
        apply mon_tau. eapply CIH; [exact Hst | | | exact Hm | exact Hra | exact Hstk].
        * cbn [pc]. rewrite Hpc. lia.
        * exact (rrel_same _ _ _ _ Hrel).
      + eapply src_fail. unfold asm_step. cbn [fs_regs fs_mem]. nth_rw Hk. cbn [of_opt]. rewrite bind_ret_l.
        cbv beta iota. unfold goto. fl_rw Hj. cbn [of_opt]. reflexivity.
    - (* ABr *)
      destruct (fetch_at ap main base limit top img LAY fn a s k _ Hst Hk eq_refl) as (ri & Hlow & Hf).
      rewrite <- Hpc in Hf.
      destruct o; cbn [lower_ai] in Hlow; try discriminate.
      match type of Hlow with context [rv_bfun ?cc] => destruct (rv_bfun cc) as [bf|] eqn:Hbf; [|discriminate] end. cbn [res_bind] in Hlow.
      apply res_bind_ok in Hlow as (bf' & Hbf' & Hlow). inversion Hbf'; subst bf'.
      apply res_bind_ok in Hlow as ([x y] & Hss & Hlow). apply reg2_inv in Hss; subst ss.
      apply res_bind_ok in Hlow as (t & Ht & Hlow). apply enc_ok_inv in Hlow; subst ri.
      destruct (addr_block ap main base limit top img LAY (proj1 WF) fn a s l t Hst Ht) as (k' & Hk' & ->).
      destruct (br_sem bf (rd T_rv rs x) (rd T_rv rs y)) eqn:Hb.
      + destruct (find_label T_rv l 0 (af_code a)) as [j|] eqn:Hj.
        * pose proof Hj as Hj0. apply find_label_sound in Hj as [_ Hj]. rewrite Nat.sub_0_r in Hj.
          pose proof (proj1 Wc _ _ _ Hj Hk') as ->.
          rewrite (src_next _ _ (k', mkFS T_rv rs m)).
          2:{ unfold asm_step. cbn [fs_regs fs_mem]. nth_rw Hk. cbn [of_opt]. rewrite bind_ret_l.
              cbv beta iota. change (Desc.br_sem T_rv) with rv_br_sem. unfold rget_all. cbn [map].
              rewrite (op_br _ _ _ _ Hbf). cbn [of_opt]. rewrite bind_ret_l. rewrite Hb.
              unfold goto. fl_rw Hj0. cbn [of_opt]. rewrite bind_ret_l. reflexivity. }
          rewrite (tgt_next img ms _ (rvm_step_fetch img ms _ Hnh Hno Hf)).
          apply mon_tau. eapply CIH; [exact Hst | | | exact Hm | exact Hra | exact Hstk].
          -- cbn [pc rvm_exec]. rewrite <- !(rd_rel _ _ _ Hrel), Hb. rewrite Hpc. lia.
          -- exact (rrel_same _ _ _ _ Hrel).
        * eapply src_fail. unfold asm_step. cbn [fs_regs fs_mem]. nth_rw Hk. cbn [of_opt]. rewrite bind_ret_l.
          cbv beta iota. change (Desc.br_sem T_rv) with rv_br_sem. unfold rget_all. cbn [map].
          rewrite (op_br _ _ _ _ Hbf). cbn [of_opt]. rewrite bind_ret_l. rewrite Hb.
          unfold goto. fl_rw Hj. cbn [of_opt]. reflexivity.
      + rewrite (src_next _ _ (S k, mkFS T_rv rs m)).
        2:{ unfold asm_step. cbn [fs_regs fs_mem]. nth_rw Hk. cbn [of_opt]. rewrite bind_ret_l.
            cbv beta iota. change (Desc.br_sem T_rv) with rv_br_sem. unfold rget_all. cbn [map].
            rewrite (op_br _ _ _ _ Hbf). cbn [of_opt]. rewrite bind_ret_l. rewrite Hb. reflexivity. }
        rewrite (tgt_next img ms _ (rvm_step_fetch img ms _ Hnh Hno Hf)).
        apply mon_tau. eapply CIH; [exact Hst | | | exact Hm | exact Hra | exact Hstk].
        * cbn [pc rvm_exec]. rewrite <- !(rd_rel _ _ _ Hrel), Hb. eapply Hpc_next; eauto.
        * exact (rrel_same _ _ _ _ Hrel).
    - (* ARet *)
      destruct (fetch_at ap main base limit top img LAY fn a s k _ Hst Hk eq_refl) as (ri & Hlow & Hf).
      rewrite <- Hpc in Hf.
      cbn [lower_ai] in Hlow. inversion Hlow; subst ri.
      destruct (eq (rs (ra T_rv)) ra0) eqn:E1;
        [|eapply src_fail'; unfold asm_step; cbn [fs_regs fs_mem]; nth_rw Hk; cbn [of_opt];
          rewrite bind_ret_l; cbv beta iota; rewrite E1; cbn [andb]; reflexivity].
      destruct (eq (rs (sp T_rv)) sp0) eqn:E2;
        [|eapply src_fail'; unfold asm_step; cbn [fs_regs fs_mem]; nth_rw Hk; cbn [of_opt];
          rewrite bind_ret_l; cbv beta iota; rewrite E1, E2; cbn [andb]; reflexivity].
      pose proof (eq_spec (rs (ra T_rv)) ra0) as Era. rewrite E1 in Era.
      rewrite (src_ret _ _ (rs, m)).
      2:{ unfold asm_step. cbn [fs_regs fs_mem]. nth_rw Hk. cbn [of_opt]. rewrite bind_ret_l.
          cbv beta iota. rewrite E1, E2. reflexivity. }
      assert (HT : rvm_step img ms = RNext (mkRVM R (regs ms) (bytes ms))).
      { rewrite (rvm_step_fetch img ms _ Hnh Hno Hf). unfold rvm_exec. cbv zeta. do 2 f_equal.
        replace (rget ms 1) with (@repr 64%positive R).
        - change (@repr 64%positive 0) with (@Integers.zero 64%positive). rewrite add_zero.
          eapply ret_land; eauto.
        - rewrite <- Hra, <- Era. apply (proj1 Hrel r_ra). discriminate. }
      rewrite (tgt_next img ms _ HT).
      destruct Hstk as [K0 HK | K0 fn' a' s' k' ra0' sp0' K' R' Hst' Hstk' Hra' HK].
      + rewrite (HK (rs, m)). cbn [fst]. rewrite unfold_interp_mrec. cbn [_interp_mrec observe].
        assert (HH : rvm_step img (mkRVM (img_halt img) (regs ms) (bytes ms)) = RHalt (rget ms 10)).
        { unfold rvm_step. cbn [pc]. rewrite Z.eqb_refl. reflexivity. }
        rewrite (tgt_halt img _ _ HH). apply mon_tauR.
        replace (rs r_a0) with (rget ms 10) by (symmetry; apply (proj1 Hrel r_a0); discriminate).
        apply mon_ret.
      + rewrite (HK (rs, m)). cbn [fst snd]. rewrite unfold_interp_mrec. cbn [_interp_mrec observe].
        apply mon_tau. eapply CIH; [exact Hst' | reflexivity | exact (rrel_same _ _ _ _ Hrel) | exact Hm
                                    | exact Hra' | exact Hstk'].
    - (* AOom *)
      destruct (fetch_at ap main base limit top img LAY fn a s k _ Hst Hk eq_refl) as (ri & Hlow & Hf).
      rewrite <- Hpc in Hf.
      cbn [lower_ai] in Hlow. apply res_bind_ok in Hlow as (t & Ht & Hlow). apply enc_ok_inv in Hlow; subst ri.
      apply (addr_oom ap main base limit top img LAY) in Ht; subst t.
      destruct (layout_inv ap main base limit top img LAY) as (_ & _ & _ & _ & _ & _ & _ & _ & Hh & Ho & _).
      rewrite (tgt_next img ms _ (rvm_step_fetch img ms _ Hnh Hno Hf)).
      apply mon_tauR. apply tgt_oom.
      unfold rvm_step. cbn [pc rvm_exec].
      replace (pc ms + (base + 8 - (s + 4 * Z.of_nat (posn (af_code a) k)))) with (img_oom img) by lia.
      rewrite (proj2 (Z.eqb_neq _ _)) by lia. rewrite Z.eqb_refl. reflexivity.
  Qed.
End Sim.

Lemma find1_rset n v rs : PositiveMap.find 1%positive (rset n v rs) = PositiveMap.find 1%positive rs.
Proof.
  unfold rset. destruct (N.eqb_spec n 0) as [->|Hn]; [reflexivity|].
  rewrite PositiveMap.gso; auto. intros E. apply Hn, N.succ_inj.
  rewrite <- !N.succ_pos_spec, <- E. reflexivity.
Qed.

Lemma rget_init0 img args : rget (ms_start img args) 0 = Integers.zero.
Proof.
  unfold rget, ms_start, rvm_init. cbn [regs]. change (N.succ_pos 0) with 1%positive.
  rewrite find1_rset.
  generalize (combine [10; 11; 12; 13; 14; 15; 16; 17]%N args).
  assert (H0 : PositiveMap.find 1%positive (rset 2 (repr (img_stk_top img)) (PositiveMap.empty i64)) = None)
    by (rewrite find1_rset; apply PositiveMap.gempty).
  revert H0. generalize (rset 2 (repr (img_stk_top img)) (PositiveMap.empty i64)).
  intros t H0 l. revert t H0; induction l as [|[r v] l IH]; intros t H0; cbn [fold_left]; [now rewrite H0|].
  apply IH. now rewrite find1_rset.
Qed.

Theorem flatten_correct ap main base limit top img args :
  layout ap main base limit top = OK img -> wf_aprog ap ->
  0 <= base -> Z.even base = true ->
  base + 4 * Z.of_nat (List.length (img_code img)) <= @max_unsigned 64%positive ->
  refines (@Logic.eq i64) (asm_main ap main img args) (rvm img args).
Proof.
  intros LAY WF B0 B2 FIT. unfold refines, asm_main.
  rewrite (asm_prog_eq ap img). unfold mrec.
  set (K := fun x : (rreg -> i64) * cmem => Ret (fst x r_a0) : itree (CallA T_rv +' CgE) i64).
  assert (EQ : ITree.bind (interp_mrec (actx ap img) (actx ap img _ (AbiCall T_rv main (asm_regs0 img args) cmem_empty)))
                 (fun '(rs, _) => Ret (rs r_a0))
               ≅ interp_mrec (actx ap img) (ITree.bind (actx ap img _ (AbiCall T_rv main (asm_regs0 img args) cmem_empty)) K)).
  { rewrite interp_mrec_bind. apply eqit_bind; [reflexivity|]. intros [rs m].
    unfold K. rewrite unfold_interp_mrec. reflexivity. }
  rewrite EQ; clear EQ.
  destruct (layout_inv ap main base limit top img LAY) as (tm & ras & pcE & Htm & _ & Hf & _ & Hb & Hh & Ho & _).
  destruct (addr_fun ap main base limit top img LAY main tm Htm) as (a & Hst).
  unfold actx at 2.
  destruct (option_map snd (find (fun '(g', _) => Pos.eqb main g') (ap_funs ap))) as [a'|] eqn:Hfind.
  2:{ cbn [of_opt]. rewrite bind_bind. step. exact (mrec_fail ap img (chain_gfp _) _ _ _). }
  pose proof (find_fun ap base (proj1 WF) main a' a tm Hfind Hst) as ->.
  cbn [of_opt]. rewrite bind_ret_l. unfold asm_fun.
  (* the target's first step is [jal ra, main] *)
  set (ms1 := mkRVM tm (rset 1 (repr (img_halt img)) (regs (rvm_init img args))) cmem_empty).
  assert (S1 : rvm_step img (rvm_init img args) = RNext ms1).
  { apply fold_code_spec with (base := base) in Hf as ((post & Hc) & _); [|reflexivity].
    assert (F : fetch img base = Some (JAL 1 (tm - base))).
    { unfold fetch. rewrite Hb, Z.sub_diag, Hc. reflexivity. }
    unfold rvm_init. rewrite (rvm_step_fetch img _ (JAL 1 (tm - base))); cbn [pc]; rewrite ?Hb, ?Hh, ?Ho; try lia; [|exact F].
    unfold ms1. cbn. rewrite Hh. f_equal. f_equal. lia. }
  rewrite rvm_iter, (tgt_next img _ _ S1), tau_euttge.
  eapply (sim ap main base limit top img LAY WF B0 B2 FIT main a tm 0 _ _ K _ _ (img_halt img) ms1); auto.
  - unfold ms1, posn; cbn [pc firstn nl]; lia.
  - split.
    + intros r _. reflexivity.
    + exact (rget_init0 img args).
  - unfold asm_regs0, ms_start. cbn [ra T_rv]. rewrite rget_rset by discriminate. reflexivity.
  - apply stk_top. reflexivity.
Qed.

(** ** Discharging the hypotheses inside [compile] *)

Lemma nodup_pos_sound l : nodup_pos l = true -> NoDup l.
Proof.
  induction l as [|x l IH]; cbn; intros H; [constructor|].
  apply andb_prop in H as [H1 H2]. constructor; auto.
  intros Hin. apply negb_true_iff in H1. rewrite <- not_true_iff_false in H1. apply H1.
  apply existsb_exists. exists x; split; auto. apply Pos.eqb_refl.
Qed.

Lemma nodup_app_disj {A} (l l' : list A) x : NoDup (l ++ l') -> In x l -> In x l' -> False.
Proof.
  induction l as [|a l IH]; cbn; intros N H1 H2; [easy|].
  inversion N; subst. destruct H1 as [->|H1]; eauto.
  apply H3, in_or_app; auto.
Qed.

Lemma nodup_flat {A} (g : A -> list positive) code : NoDup (flat_map g code) ->
  forall k k' i i' x, nth_error code k = Some i -> nth_error code k' = Some i' ->
  In x (g i) -> In x (g i') -> k = k'.
Proof.
  induction code as [|a code IH]; intros N k k' i i' x Hk Hk' Hi Hi';
    [destruct k; discriminate|].
  cbn in N. destruct k, k'; cbn in Hk, Hk'; auto.
  - inversion Hk; subst. exfalso. eapply (nodup_app_disj _ _ x N); auto.
    apply in_flat_map. exists i'; split; auto. eapply nth_error_In; eauto.
  - inversion Hk'; subst. exfalso. eapply (nodup_app_disj _ _ x N); auto.
    apply in_flat_map. exists i; split; auto. eapply nth_error_In; eauto.
  - f_equal. eapply IH; eauto. eapply NoDup_app_remove_l; eauto.
Qed.

Lemma wf_aprog_b_sound (ap : aprog ropc rreg) : wf_aprog_b ap = true -> wf_aprog ap.
Proof.
  unfold wf_aprog_b. intros H. apply andb_prop in H as [H1 H2]. split; [now apply nodup_pos_sound|].
  intros f a Hin. rewrite forallb_forall in H2. specialize (H2 _ Hin). cbn in H2.
  apply andb_prop in H2 as [HL HS].
  apply nodup_pos_sound in HL, HS. split.
  - intros k k' l Hk Hk'. eapply (nodup_flat _ _ HL k k' _ _ l Hk Hk'); cbn; auto.
  - intros k k' g g' site Hk Hk'. eapply (nodup_flat _ _ HS k k' _ _ site Hk Hk'); cbn; auto.
Qed.

(** ** Every instruction of a laid-out image is encodable, and no ALU instruction writes [x0]
    (Sail decodes such a write as a hint). *)

Definition instr_ok (i : rv_instr) : Prop :=
  rv_encode i <> None /\ match i with RR _ rd _ _ | RI _ rd _ _ => rd <> 0%N | _ => True end.

Lemma enc_ok_some i r : enc_ok i = OK r -> r = i /\ rv_encode i <> None.
Proof.
  unfold enc_ok, OK, Error. destruct (rv_encode i); intros H; inversion H; split; [reflexivity|discriminate].
Qed.

Lemma lower_ai_ok labs f pc i r : lower_ai labs f pc i = OK r ->
  (forall o d ss, i = AOp o d ss -> d <> r_zero) -> instr_ok r.
Proof.
  intros H Hd.
  assert (Hz : forall d : rreg, d <> r_zero -> rnum d <> 0%N).
  { intros d N E. apply N, rnum_inj. now rewrite rnum_zero. }
  destruct i as [o d ss|o d b|o s b|g site|l|l|o ss l| |]; cbn in H.
  - specialize (Hz d (Hd _ _ _ eq_refl)).
    destruct (rv_rfun o) as [rf|].
    + apply res_bind_ok in H as ([a b] & _ & H). apply enc_ok_some in H as [-> He]. split; assumption.
    + destruct (rv_ifun o) as [[fi imm]|]; [|discriminate].
      apply res_bind_ok in H as (a & _ & H). apply enc_ok_some in H as [-> He]. split; assumption.
  - destruct o; try discriminate. apply enc_ok_some in H as [-> He]. split; [assumption|exact I].
  - destruct o; try discriminate. apply enc_ok_some in H as [-> He]. split; [assumption|exact I].
  - apply res_bind_ok in H as (t & _ & H). apply enc_ok_some in H as [-> He]. split; [assumption|exact I].
  - discriminate.
  - apply res_bind_ok in H as (t & _ & H). apply enc_ok_some in H as [-> He]. split; [assumption|exact I].
  - destruct o; try discriminate. apply res_bind_ok in H as (bf & _ & H).
    apply res_bind_ok in H as ([a b] & _ & H). apply res_bind_ok in H as (t & _ & H).
    apply enc_ok_some in H as [-> He]. split; [assumption|exact I].
  - inversion H; subst. split; [vm_compute; discriminate|exact I].
  - apply res_bind_ok in H as (t & _ & H). apply enc_ok_some in H as [-> He]. split; [assumption|exact I].
Qed.

Lemma lower_fun_ok labs f : forall code pc c ras, lower_fun labs f pc code = OK (c, ras) ->
  (forall o d ss, In (AOp o d ss) code -> d <> r_zero) -> Forall instr_ok c.
Proof.
  induction code as [|i code IH]; intros pc c ras H Hd.
  - inversion H; subst. constructor.
  - rewrite lower_fun_cons in H. destruct (is_lab i) eqn:Li.
    + eapply IH; [exact H|]. intros; eapply Hd; right; eauto.
    + apply res_bind_ok in H as (r & Hr & H). apply res_bind_ok in H as ([rs ras'] & Hrs & H).
      inversion H; subst. constructor.
      * eapply lower_ai_ok; [exact Hr|]. intros o d ss ->. eapply Hd. left. reflexivity.
      * eapply IH; [exact Hrs|]. intros; eapply Hd; right; eauto.
Qed.

Lemma fold_code_ok labs fs : forall code0 ras0 pc0 code ras pcE,
  fold_left (lay_step labs) fs (OK (code0, ras0, pc0)) = OK (code, ras, pcE) ->
  Forall instr_ok code0 ->
  (forall f a o d ss, In (f, a) fs -> In (AOp o d ss) (af_code a) -> d <> r_zero) ->
  Forall instr_ok code.
Proof.
  induction fs as [|[f a] fs IH]; intros code0 ras0 pc0 code ras pcE H H0 Hd.
  - inversion H; subst. exact H0.
  - cbn [fold_left] in H.
    change (lay_step labs (OK (code0, ras0, pc0)) (f, a)) with (res_bind (lower_fun labs f pc0 (af_code a)) (fun x => match x with (c, r) => OK (code0 ++ c, ras0 ++ r, pc0 + 4 * Z.of_nat (List.length c)) end)) in H.
    destruct (lower_fun labs f pc0 (af_code a)) as [msg|[c r]] eqn:Hc;
      [cbn [res_bind] in H; rewrite fold_err in H; discriminate|].
    cbn [res_bind] in H. eapply IH; [exact H| |].
    + apply Forall_app. split; [exact H0|]. eapply lower_fun_ok; [exact Hc|].
      intros o d ss Hin. eapply Hd; [left; reflexivity|exact Hin].
    + intros g b o d ss Hin. eapply Hd. right. exact Hin.
Qed.

Lemma layout_code_ok ap main base limit top img : layout ap main base limit top = OK img ->
  (forall f a o d ss, In (f, a) (ap_funs ap) -> In (AOp o d ss) (af_code a) -> d <> r_zero) ->
  Forall instr_ok (img_code img).
Proof.
  intros L Hd. unfold layout in L.
  apply res_bind_ok in L as (tm & Htm & L).
  apply res_bind_ok in L as (stub & Hstub & L).
  apply res_bind_ok in L as ([[code ras] pcE] & Hf & L).
  injection L as <-. cbn [img_code].
  apply res_map_ok in Hstub.
  inversion Hstub as [|? ? ? ? H1 Hs2]; subst.
  inversion Hs2 as [|? ? ? ? H2 Hs3]; subst.
  inversion Hs3 as [|? ? ? ? H3 Hs4]; subst.
  inversion Hs4; subst.
  apply enc_ok_some in H1 as [-> E1], H2 as [-> E2], H3 as [-> E3].
  eapply fold_code_ok; [exact Hf| |exact Hd].
  repeat constructor; assumption.
Qed.

Lemma compile_inv p entry img : Compiler.compile p entry = OK img ->
  exists main ap, Build.fname_of p entry = Some main /\
    Compiler.compile_asm T_rv Compiler.rv_stk_limit p = OK ap /\ wf_aprog_b ap = true /\
    layout ap main Compiler.rv_base Compiler.rv_stk_limit Compiler.rv_stk_top = OK img /\
    Compiler.rv_base + 4 * Z.of_nat (List.length (img_code img)) <= Compiler.rv_stk_limit.
Proof.
  unfold Compiler.compile. intros H.
  apply res_bind_ok in H as (main & Hm & H).
  destruct (Build.fname_of p entry) eqn:Fm; [|discriminate]. inversion Hm; subst.
  apply res_bind_ok in H as (ap & Ha & H).
  apply res_bind_ok in H as (u & Hw & H).
  destruct (wf_aprog_b ap) eqn:W; [|discriminate].
  apply res_bind_ok in H as (img' & Hl & H).
  destruct (Z.leb_spec (Compiler.rv_base + 4 * Z.of_nat (List.length (img_code img'))) Compiler.rv_stk_limit)
    as [Hs|]; [|discriminate].
  inversion H; subst. exists main, ap. repeat split; auto.
Qed.

Theorem compile_flatten_correct p entry img args : Compiler.compile p entry = OK img ->
  exists main ap, Build.fname_of p entry = Some main /\
    Compiler.compile_asm T_rv Compiler.rv_stk_limit p = OK ap /\
    refines (@Logic.eq i64) (asm_main ap main img args) (rvm img args).
Proof.
  intros H. destruct (compile_inv _ _ _ H) as (main & ap & Hm & Ha & W & L & S).
  exists main, ap. repeat split; auto.
  eapply flatten_correct; [exact L | apply wf_aprog_b_sound, W | | reflexivity | eapply Z.le_trans; [exact S | apply Z.leb_le; reflexivity]].
  unfold Compiler.rv_base; lia.
Qed.
