(** * Correctness of the calling convention (pass 15, plan P13). *)

From Stdlib Require Import ZArith String List Bool PArith Lia.
From Stdlib Require Import FSets.FMapPositive.
From ITree Require Import ITree Eq HeterogeneousRelations.
From Vellvm Require Import Utils.rutt_cutoff Numeric.Integers.
From Vellvm.Codegen Require Import Lib.Res Lib.Refine Sem.Events Sem.Word Sem.CMem Sem.FunSem
  IR.MIR IR.MAbi Target.Desc Machine.Parmove Machine.CallConv.
Import ListNotations ITreeNotations.
Local Open Scope itree_scope.
Open Scope Z_scope.

(** ** Generic facts about [frefines]. *)
Section Gen.
  Context {D1 D2 : Type -> Type} (RC : prerel D1 D2) (RC' : postrel D1 D2).

  Lemma fr_fail_l {R1 R2 A} (RR : R1 -> R2 -> Prop) msg (k : A -> itree (D1 +' CgE) R1) t :
    frefines RC RC' RR (ITree.bind (fail msg) k) t.
  Proof. unfold frefines, fail, cg_abort. rewrite bind_bind. apply ruttc_trigger_cutl. do 2 constructor. Qed.

  Lemma fr_fail_l0 {R1 R2} (RR : R1 -> R2 -> Prop) msg t :
    frefines RC RC' RR (fail msg) t.
  Proof. unfold fail, cg_abort. apply ruttc_trigger_cutl. do 2 constructor. Qed.

  Lemma fr_ub_l {R1 R2 A} (RR : R1 -> R2 -> Prop) msg (k : A -> itree (D1 +' CgE) R1) t :
    frefines RC RC' RR (ITree.bind (ub msg) k) t.
  Proof. unfold frefines, ub, cg_abort. rewrite bind_bind. apply ruttc_trigger_cutl. do 2 constructor. Qed.

  Lemma fr_oom_r {R1 R2 A} (RR : R1 -> R2 -> Prop) msg (k : A -> itree (D2 +' CgE) R2) t :
    frefines RC RC' RR t (ITree.bind (oom msg) k).
  Proof. unfold frefines, oom, cg_abort. rewrite bind_bind. apply ruttc_trigger_cutr. do 2 constructor. Qed.

  Lemma fr_oom_r0 {R1 R2} (RR : R1 -> R2 -> Prop) msg t :
    frefines RC RC' RR t (oom msg).
  Proof. unfold oom, cg_abort. apply ruttc_trigger_cutr. do 2 constructor. Qed.

  Lemma sum_postrel_inl_inv A B (c : D1 A) a (d : D2 B) b :
    @sum_postrel D1 CgE D2 CgE RC' FF6 A B (inl1 c) a (inl1 d) b -> RC' A B c a d b.
  Proof. intros H. apply sum_postrel_inv in H. exact H. Qed.

  Lemma fr_call {R1 R2 A B} (RR : R1 -> R2 -> Prop) (c : D1 A) (d : D2 B)
    (k1 : A -> itree (D1 +' CgE) R1) (k2 : B -> itree (D2 +' CgE) R2) :
    RC A B c d -> (forall a b, RC' A B c a d b -> frefines RC RC' RR (k1 a) (k2 b)) ->
    frefines RC RC' RR (ITree.bind (trigger c) k1) (ITree.bind (trigger d) k2).
  Proof.
    intros H Hk. apply ruttc_trigger'.
    - cbn. constructor. exact H.
    - intros a b Hab. apply Hk. cbn in Hab. apply sum_postrel_inl_inv. exact Hab.
  Qed.
End Gen.

(** ** Lists and maps. *)
Lemma nodupa_nodup {A} (l : list (positive * A)) :
  SetoidList.NoDupA (@PositiveMap.eq_key A) l -> NoDup (map fst l).
Proof.
  induction 1 as [|[k x] l Hn Hd IH]; constructor; auto.
  intros Hin. apply Hn. apply in_map_iff in Hin as [[k' y] [Hk Hin]]. cbn in Hk; subst k'.
  apply SetoidList.InA_alt. exists (k, y). split; [reflexivity | auto].
Qed.

Lemma elements_nodup {A} (m : PositiveMap.tree A) : NoDup (map fst (PositiveMap.elements m)).
Proof. apply nodupa_nodup, PositiveMap.elements_3w. Qed.

(** A [res]-fold that adds one entry per element. *)
Lemma fold_step_ok {X Y S : Type} (step : res (PositiveMap.tree Y * S) -> bid * X -> res (PositiveMap.tree Y * S))
  (P : bid -> X -> Y -> Prop)
  (Hstep : forall acc b x r, step acc (b, x) = OK r ->
     exists bs s y, acc = OK (bs, s) /\ P b x y /\ fst r = PositiveMap.add b y bs) :
  forall l acc r, NoDup (map fst l) -> fold_left step l acc = OK r ->
  (exists bs s, acc = OK (bs, s) /\ forall k, ~ In k (map fst l) -> PositiveMap.find k (fst r) = PositiveMap.find k bs) /\
  (forall b x, In (b, x) l -> exists y, P b x y /\ PositiveMap.find b (fst r) = Some y).
Proof.
  induction l as [|[b x] l IH]; intros acc r Hnd H; cbn in *.
  - subst. destruct r as [bs s]. split; [exists bs, s; auto | tauto].
  - inversion Hnd as [|? ? Hn Hnd']; subst.
    destruct (IH _ _ Hnd' H) as [(bs1 & s1 & Hacc & Hk) Hin].
    destruct (Hstep _ _ _ _ Hacc) as (bs & s & y & -> & HP & Hf). cbn in Hf; subst.
    split.
    + exists bs, s. split; auto. intros k Hk'. rewrite Hk by tauto.
      rewrite PositiveMap.gso; [reflexivity | intros ->; tauto].
    + intros b' x' [Heq | Hi].
      * inversion Heq; subst. exists y. split; auto. rewrite Hk by auto. apply PositiveMap.gss.
      * auto.
Qed.

Lemma fold_add_find {Y} (l : list (bid * Y)) m0 b y :
  NoDup (map fst l) -> In (b, y) l ->
  PositiveMap.find b (fold_left (fun m '(b, blk) => PositiveMap.add b blk m) l m0) = Some y.
Proof.
  assert (Hkeep : forall (l : list (bid * Y)) (m0 : PositiveMap.tree Y) k, ~ In k (map fst l) ->
    PositiveMap.find k (fold_left (fun m '(b, blk) => PositiveMap.add b blk m) l m0) = PositiveMap.find k m0).
  { clear. induction l as [|[b' y'] l IH]; intros m1 k Hk; cbn in *; auto.
    rewrite IH by tauto. apply PositiveMap.gso. intros ->; tauto. }
  revert m0; induction l as [|[b' y'] l IH]; intros m0 Hnd Hin; cbn in *; [contradiction|].
  inversion Hnd as [|? ? Hn Hnd']; subst.
  destruct Hin as [Heq | Hin].
  - inversion Heq; subst. rewrite Hkeep by auto. apply PositiveMap.gss.
  - auto.
Qed.

Lemma in_fst_combine {A B} (x : A) (l1 : list A) (l2 : list B) : In x (map fst (combine l1 l2)) -> In x l1.
Proof.
  revert l2; induction l1; intros [|y l2]; cbn; try tauto.
  intros [H|H]; [left; auto | right; eapply IHl1; eauto].
Qed.

Lemma nodup_fst_combine {A B} (l1 : list A) (l2 : list B) : NoDup l1 -> NoDup (map fst (combine l1 l2)).
Proof.
  revert l2; induction l1 as [|a l1 IH]; intros [|y l2] H; cbn; try constructor;
    inversion H; subst; auto.
  intros Hin; apply in_fst_combine in Hin; auto.
Qed.

Lemma in_firstn_l {A} (x : A) n l : In x (firstn n l) -> In x l.
Proof.
  revert l; induction n; intros [|y l]; cbn; try tauto.
  intros [H|H]; [left; auto | right; eauto].
Qed.

#[export] Instance frefines_eutt {D1 D2 R1 R2} RC RC' (RR : R1 -> R2 -> Prop) :
  Morphisms.Proper (Morphisms.respectful (eutt Logic.eq) (Morphisms.respectful (eutt Logic.eq) iff))
    (@frefines D1 D2 R1 R2 RC RC' RR).
Proof. unfold frefines. apply ruttc_eutt. Qed.

#[export] Instance frefines_eq_itree {D1 D2 R1 R2} RC RC' (RR : R1 -> R2 -> Prop) :
  Morphisms.Proper (Morphisms.respectful (eq_itree Logic.eq) (Morphisms.respectful (eq_itree Logic.eq) iff))
    (@frefines D1 D2 R1 R2 RC RC' RR).
Proof.
  intros ? ? H1 ? ? H2. apply frefines_eutt; apply eq_sub_eutt; auto.
Qed.

Section Gen2.
  Context {D1 D2 : Type -> Type} (RC : prerel D1 D2) (RC' : postrel D1 D2).

  Lemma fr_of_opt_l {R1 R2 A} (RR : R1 -> R2 -> Prop) msg (o : option A) (k : A -> itree (D1 +' CgE) R1) t :
    (forall x, o = Some x -> frefines RC RC' RR (k x) t) ->
    frefines RC RC' RR (ITree.bind (of_opt msg o) k) t.
  Proof. intros H. destruct o; cbn. rewrite bind_ret_l; auto. apply fr_fail_l. Qed.

  Lemma fr_of_opt_ub_l {R1 R2 A} (RR : R1 -> R2 -> Prop) msg (o : option A) (k : A -> itree (D1 +' CgE) R1) t :
    (forall x, o = Some x -> frefines RC RC' RR (k x) t) ->
    frefines RC RC' RR (ITree.bind (of_opt_ub msg o) k) t.
  Proof. intros H. destruct o; cbn. rewrite bind_ret_l; auto. apply fr_ub_l. Qed.
End Gen2.

Lemma fr_rds {D2 R1 R2} RC RC' (RR : R1 -> R2 -> Prop) {Rg} (st : @mstate Rg) l
  (k : list i64 -> itree (CallC +' CgE) R1) (t : itree (D2 +' CgE) R2) :
  (forall vs, Forall2 (fun r v => ms_regs st r = Some v) l vs -> frefines RC RC' RR (k vs) t) ->
  frefines RC RC' RR (ITree.bind (rds st l) k) t.
Proof.
  revert k; induction l as [|r l IH]; intros k H; cbn [rds].
  - rewrite bind_ret_l. auto.
  - rewrite bind_bind. unfold MIR.rd. apply fr_of_opt_l. intros v Hv.
    rewrite bind_bind. apply IH. intros vs Hvs. rewrite bind_ret_l. apply H. constructor; auto.
Qed.

Lemma abi_body_app T e fn f sp0 l1 l2 st :
  abi_body T e fn f sp0 st (l1 ++ l2) ≅ ITree.bind (abi_body T e fn f sp0 st l1) (fun st' => abi_body T e fn f sp0 st' l2).
Proof.
  revert st; induction l1 as [|i l1 IH]; intros st; cbn [abi_body app].
  - rewrite bind_ret_l. reflexivity.
  - rewrite bind_bind. apply eq_itree_bind with (UU := Logic.eq); [reflexivity|]. intros ? ? ->. apply IH.
Qed.

(** ** The calling-convention pass. *)
Section CC.
  Context (T : TargetData) (e : env).

  Abbreviation MI := (minstr (opc T) (preg T)).
  Abbreviation MF := (mfun (opc T) (preg T)).
  Abbreviation MB := (mblock (opc T) (preg T)).
  Abbreviation RF := (preg T -> i64).
  Abbreviation MS := (@mstate (preg T)).
  Abbreviation AS := (astate T).

  Lemma peqb_true a b : preg_eqb T a b = true <-> a = b.
  Proof. unfold preg_eqb; destruct (preg_eq T a b); split; congruence. Qed.
  Lemma peqb_refl a : preg_eqb T a a = true.
  Proof. apply peqb_true; auto. Qed.
  Lemma peqb_false a b : a <> b -> preg_eqb T a b = false.
  Proof. intros H; destruct (preg_eqb T a b) eqn:E; auto; apply peqb_true in E; congruence. Qed.

  Lemma rupd_eq (rs : RF) r v : rupd T rs r v r = v.
  Proof. unfold rupd; rewrite peqb_refl; auto. Qed.
  Lemma rupd_neq (rs : RF) r v x : x <> r -> rupd T rs r v x = rs x.
  Proof. intros H; unfold rupd; rewrite peqb_false; auto. Qed.

  (** Sequential and parallel move semantics; identical to those of [Machine/Parmoveproof.v]. *)
  Fixpoint seq_exec (l : list (preg T * preg T)) (rs : RF) : RF :=
    match l with [] => rs | (d, s) :: l => seq_exec l (rupd T rs d (rs s)) end.

  Fixpoint par (ms : list (preg T * preg T)) (rs : RF) (r : preg T) : i64 :=
    match ms with [] => rs r | (d, s) :: ms => if preg_eqb T r d then rs s else par ms rs r end.

  Lemma par_notin ms rs r : ~ In r (map fst ms) -> par ms rs r = rs r.
  Proof.
    induction ms as [|[d s] ms IH]; cbn; auto. intros H.
    rewrite peqb_false by (intros ->; tauto). auto.
  Qed.

  Lemma par_nth ms rs : forall i d s, NoDup (map fst ms) -> nth_error ms i = Some (d, s) -> par ms rs d = rs s.
  Proof.
    induction ms as [|[d' s'] ms IH]; intros [|i] d s Hnd H; cbn in *; try discriminate.
    - inversion H; subst. rewrite peqb_refl; auto.
    - inversion Hnd; subst. rewrite peqb_false; eauto.
      intros ->. apply nth_error_In in H. apply (in_map fst) in H. cbn in H. tauto.
  Qed.

  Lemma par_firstn ds ss rs : NoDup ds -> (length ss <= length ds)%nat ->
    map (par (combine ds ss) rs) (firstn (length ss) ds) = map rs ss.
  Proof.
    revert ss; induction ds as [|d ds IH]; intros [|s ss] Hnd Hl; cbn in *; auto; try lia.
    inversion Hnd; subst. rewrite peqb_refl. f_equal.
    rewrite <- (IH ss) by (auto; lia). apply map_ext_in. intros x Hx.
    apply in_firstn_l in Hx. rewrite peqb_false; auto. intros ->; tauto.
  Qed.

  Lemma rd_nz (rs : RF) r : r <> zero T -> MAbi.rd T rs r = rs r.
  Proof. intros H; unfold MAbi.rd; rewrite peqb_false; auto. Qed.

  Lemma abi_copies fn f sp0 l (st : AS) :
    (forall d s, In (d, s) l -> s <> zero T) ->
    abi_body T e fn f sp0 st (map (fun '(d, s) => MCopy d s) l)
    ≅ Ret (mkAS T (seq_exec l (as_regs T st)) (as_slots T st) (as_mem T st)).
  Proof.
    revert st; induction l as [|[d s] l IH]; intros st Hz; cbn [map abi_body seq_exec].
    - destruct st; reflexivity.
    - cbn [abi_instr]. rewrite bind_ret_l. rewrite rd_nz by (eapply Hz; left; eauto).
      rewrite IH by (intros; eapply Hz; right; eauto). reflexivity.
  Qed.

  (** Hypotheses on the target, as in [Target/Proofs.v]; [cc_pm] is [parmove_correct]. *)
  Record cc_target : Prop := {
    cc_pm : forall ms rs r, NoDup (map fst ms) -> ~ In (tmp0 T) (map fst ms) -> r <> tmp0 T ->
      seq_exec (parmove (preg_eqb T) (tmp0 T) ms) rs r = par ms rs r;
    cc_pm_regs : forall ms, NoDup (map fst ms) -> ~ In (tmp0 T) (map fst ms) ->
      forall d s, In (d, s) (parmove (preg_eqb T) (tmp0 T) ms) ->
        (In d (map fst ms) \/ d = tmp0 T) /\ (In s (map snd ms) \/ s = tmp0 T);
    cc_args_nodup : NoDup (arg_regs T);
    cc_tmp0_args : ~ In (tmp0 T) (arg_regs T);
    cc_zero_args : ~ In (zero T) (arg_regs T);
    cc_tmp0_zero : tmp0 T <> zero T;
    cc_sp_args : ~ In (sp T) (arg_regs T);
    cc_ra_args : ~ In (ra T) (arg_regs T);
    cc_sp_ra : sp T <> ra T;
    cc_ret_cs : is_callee_saved T (ret_reg T) = false;
    cc_ret_zero : ret_reg T <> zero T }.

  (** The stack lies in the unsigned range. *)
  Record cc_env : Prop := { ce_limit : 0 <= stk_limit e; ce_fsz : forall g, 0 <= fsz e g }.

  (** Calls: arguments in the first argument registers, [sp] in the [sp] register. *)
  Definition cc_pre : prerel CallC (CallA T) :=
    fun A B c d => match c, d with
      | CCall g vs m sp0, AbiCall g' rs m' =>
          g = g' /\ m = m' /\ unsigned (rs (sp T)) = sp0 /\
          (length vs <= length (arg_regs T))%nat /\ vs = map rs (firstn (length vs) (arg_regs T))
      end.

  (** Answers: the result in [ret_reg], same memory. *)
  Definition cc_post : postrel CallC (CallA T) :=
    fun A B c a d b =>
      match c in CallC A', d in CallA _ B' return A' -> B' -> Prop with
      | CCall _ _ _ _, AbiCall _ _ _ => fun '(v, m1) '(rs', m1') => rs' (ret_reg T) = v /\ m1 = m1'
      end a b.

  (** ** Register discipline of the source. [A] holds the registers of the function (all
      callee-saved); [tmp0] may also be used, but only between a write and a read with no call
      in between (the copies of [phi_elim]). The flag [v] says whether [tmp0] is valid. *)
  Section Disc.
    Context (A : list (preg T)).

    Definition rok (v : bool) (r : preg T) : Prop := In r A \/ (v = true /\ r = tmp0 T).
    Definition dok (d : preg T) : Prop := In d A \/ d = tmp0 T.
    Definition nflag (v : bool) (d : preg T) : bool := if preg_eqb T d (tmp0 T) then true else v.

    Definition iflag (v : bool) (i : MI) : bool :=
      match i with
      | MOp _ d _ | MCopy d _ | MFrameAddr d _ | MLoad _ d _ | MSlotLoad d _ => nflag v d
      | MCall d _ _ => nflag false d
      | _ => v
      end.

    Definition iok (v : bool) (i : MI) : Prop :=
      match i with
      | MOp _ d ss => Forall (rok v) ss /\ dok d
      | MCopy d s => rok v s /\ dok d
      | MFrameAddr d _ | MSlotLoad d _ => dok d
      | MLoad _ d b => rok v b /\ dok d
      | MStore _ s b => rok v s /\ rok v b
      | MSlotStore s _ => rok v s
      | MCall d _ args => Forall (fun r => In r A) args /\ dok d
      | MCallP _ _ => True
      end.

    Fixpoint bok (v : bool) (l : list MI) : Prop :=
      match l with [] => True | i :: l => iok v i /\ bok (iflag v i) l end.
    Fixpoint bflag (v : bool) (l : list MI) : bool :=
      match l with [] => v | i :: l => bflag (iflag v i) l end.

    Definition tok (v : bool) (t : mterm (opc T) (preg T)) : Prop :=
      match t with MRet r => rok v r | MBr _ ss _ _ => Forall (rok v) ss | _ => True end.

    Record cc_fun_ok (f : MF) : Prop := {
      cf_A : forall r, In r A -> is_callee_saved T r = true /\ r <> tmp0 T /\ ~ In r (arg_regs T) /\ r <> zero T;
      cf_params_nodup : NoDup (mf_params f);
      cf_params_A : forall r, In r (mf_params f) -> In r A;
      cf_blocks : forall b blk, PositiveMap.find b (mf_blocks f) = Some blk ->
        mb_phis blk = [] /\ bok false (mb_body blk) /\ tok (bflag false (mb_body blk)) (mb_term blk) /\
        ~ In (mf_entry f) (mterm_succs (mb_term blk)) }.

    Definition match_st (v : bool) (s : MS) (t : AS) : Prop :=
      (forall r x, rok v r -> ms_regs s r = Some x -> as_regs T t r = x) /\
      as_slots T t = ms_slots s /\ as_mem T t = ms_mem s.

    Lemma match_set v s t d x : match_st v s t -> dok d ->
      match_st (nflag v d) (set_reg (preg_eqb T) s d x) (mkAS T (rupd T (as_regs T t) d x) (as_slots T t) (as_mem T t)).
    Proof.
      intros (Hr & Hsl & Hm) Hd. split; [|split; auto]. intros r y Hok Hy. cbn in *.
      unfold upd in Hy. unfold rupd. destruct (preg_eqb T r d) eqn:E.
      - congruence.
      - assert (Hne : r <> d) by (intros ->; rewrite peqb_refl in E; discriminate).
        apply Hr; auto.
        destruct Hok as [H | [Hv ->]]; [left; auto | right; split; auto].
        unfold nflag in Hv. rewrite peqb_false in Hv by auto. auto.
    Qed.
  End Disc.

  Lemma in_snd_combine {X Y} (y : Y) (l1 : list X) (l2 : list Y) : In y (map snd (combine l1 l2)) -> In y l2.
  Proof.
    revert l2; induction l1; intros [|z l2]; cbn; try tauto.
    intros [H|H]; [left; auto | right; eauto].
  Qed.

  Lemma rget_nz (rs : RF) l : (forall r, In r l -> r <> zero T) -> rget_all T rs l = map rs l.
  Proof. intros H. apply map_ext_in. intros r Hr. apply rd_nz; auto. Qed.

  (** The block produced by [callconv] from the block [x] at [b]. *)
  Definition cc_blk (pm : list MI) (entry b : bid) (x y : MB) : Prop :=
    mb_phis y = mb_phis x /\
    exists site site' body, cc_body T site (mb_body x) = OK (body, site') /\
      (forall r, mb_term x = MRet r ->
         mb_body y = (if Pos.eqb b entry then pm ++ body else body) ++ [MCopy (ret_reg T) r] /\ mb_term y = MRetP) /\
      ((forall r, mb_term x <> MRet r) ->
         mb_body y = (if Pos.eqb b entry then pm ++ body else body) /\ mb_term y = mb_term x).

  (** The target state after the parameter moves of the entry block. *)
  Definition pm_st (b : bool) (pml : list (preg T * preg T)) (t : AS) : AS :=
    if b then mkAS T (seq_exec pml (as_regs T t)) (as_slots T t) (as_mem T t) else t.

  Lemma abi_pm fn f sp0 (b : bool) pml body t :
    (forall d s, In (d, s) pml -> s <> zero T) ->
    abi_body T e fn f sp0 t (if b then map (fun '(d, s) => MCopy d s) pml ++ body else body)
    ≅ abi_body T e fn f sp0 (pm_st b pml t) body.
  Proof.
    intros H. destruct b; cbn [pm_st]; [|reflexivity].
    rewrite abi_body_app, abi_copies by auto. rewrite bind_ret_l. reflexivity.
  Qed.

  Lemma bind_regs_len ps : forall vs (st : preg T -> option i64) regs,
    bind_regs (preg_eqb T) ps vs st = Some regs -> length vs = length ps.
  Proof.
    induction ps as [|p ps IH]; intros [|v vs] st regs H; cbn in H; try discriminate; auto.
    cbn. f_equal. eapply IH; eauto.
  Qed.

  Lemma bind_regs_spec (rs : RF) : forall ps al vs st regs,
    bind_regs (preg_eqb T) ps vs st = Some regs -> NoDup ps -> vs = map rs al -> length al = length ps ->
    forall r x, regs r = Some x -> (In r ps -> par (combine ps al) rs r = x) /\ (~ In r ps -> st r = Some x).
  Proof.
    induction ps as [|p ps IH]; intros al vs st regs Hb Hnd Hvs Hl r x Hr.
    - destruct vs; cbn in Hb; [|discriminate]. inversion Hb; subst. split; [intros []|auto].
    - destruct vs as [|v vs]; [discriminate|]. destruct al as [|a al]; [discriminate|].
      cbn in Hb, Hvs, Hl. inversion Hvs; subst. inversion Hnd; subst.
      destruct (IH al _ _ _ Hb ltac:(auto) eq_refl ltac:(lia) r x Hr) as [Hi1 Hi2].
      cbn [combine par]. split.
      + intros [-> | Hin].
        * rewrite peqb_refl. specialize (Hi2 ltac:(auto)). unfold upd in Hi2. rewrite peqb_refl in Hi2. congruence.
        * rewrite peqb_false by (intros ->; auto). auto.
      + intros Hn. assert (Hrp : r <> p) by (intros ->; apply Hn; left; auto).
        specialize (Hi2 ltac:(intros H; apply Hn; right; auto)). unfold upd in Hi2.
        rewrite peqb_false in Hi2 by auto. auto.
  Qed.

  (** ** Simulation of instructions and bodies. *)
  Section Sim.
    Context (Ht : cc_target) (He : cc_env) (A : list (preg T))
      (HA : forall r, In r A -> is_callee_saved T r = true /\ r <> tmp0 T /\ ~ In r (arg_regs T) /\ r <> zero T)
      (fn : fname) (f f' : MF) (Hobjs : mf_objs f' = mf_objs f) (sp0 : Z)
      (Hsp : stk_limit e <= sp0 - fsz e fn) (Hsp0 : sp0 <= @max_unsigned 64).

    Lemma rok_nz v r : rok A v r -> r <> zero T.
    Proof. intros [H | [_ ->]]; [apply HA; auto | apply (cc_tmp0_zero Ht)]. Qed.

    Lemma rok_val v s t r x : match_st A v s t -> rok A v r -> ms_regs s r = Some x ->
      MAbi.rd T (as_regs T t) r = x.
    Proof. intros (Hr & _) Hok Hx. rewrite rd_nz by (eapply rok_nz; eauto). eauto. Qed.

    Lemma rds_val v s t l vs : match_st A v s t -> Forall (rok A v) l ->
      Forall2 (fun r x => ms_regs s r = Some x) l vs -> vs = rget_all T (as_regs T t) l.
    Proof.
      intros Hm Hl H. induction H as [|r x l vs Hx H IH]; cbn; auto.
      inversion Hl; subst. f_equal; [symmetry; eapply rok_val; eauto | auto].
    Qed.

    Lemma instr_sim v s t i : match_st A v s t -> iok A v i -> (forall d g args, i <> MCall d g args) ->
      frefines cc_pre cc_post (fun s' t' => match_st A (iflag v i) s' t')
        (exec_instr T e (preg_eqb T) fn f sp0 s i) (abi_instr T e fn f' sp0 t i).
    Proof.
      intros Hm Hok Hnc. pose proof Hm as (Hr & Hsl & Hmem).
      destruct i as [o d ss | d s0 | d k | o d b | o s0 b | d k | s0 k | d g args | g site];
        cbn [exec_instr abi_instr iok iflag] in *.
      - destruct Hok as [Hss Hd]. apply fr_rds. intros vs Hvs. rewrite (rds_val _ _ _ _ _ Hm Hss Hvs).
        unfold exec_op. rewrite bind_bind.
        destruct (op_sem T o (rget_all T (as_regs T t) ss)) eqn:Ho; cbn [of_opt].
        + rewrite !bind_ret_l. apply frefines_ret. apply match_set; auto.
        + apply fr_fail_l.
      - destruct Hok as [Hs Hd]. unfold MIR.rd. apply fr_of_opt_l. intros x Hx.
        rewrite (rok_val _ _ _ _ _ Hm Hs Hx). apply frefines_ret. apply match_set; auto.
      - rewrite Hobjs. apply frefines_ret. apply match_set; auto.
      - destruct Hok as [Hb Hd]. unfold MIR.rd. apply fr_of_opt_l. intros a Ha.
        rewrite (rok_val _ _ _ _ _ Hm Hb Ha).
        destruct (ld_spec T o) as [[[n sx] off]|]; [|apply fr_fail_l0].
        replace (load (as_mem T t) _ n) with (load (ms_mem s) (unsigned (add a (repr off))) n) by (rewrite Hmem; auto).
        destruct (load (ms_mem s) (unsigned (add a (repr off))) n); cbn [of_opt_ub].
        + rewrite !bind_ret_l. apply frefines_ret. apply match_set; auto.
        + apply fr_ub_l.
      - destruct Hok as [Hs Hb]. unfold MIR.rd. apply fr_of_opt_l. intros x Hx. apply fr_of_opt_l. intros a Ha.
        rewrite (rok_val _ _ _ _ _ Hm Hs Hx), (rok_val _ _ _ _ _ Hm Hb Ha).
        destruct (st_spec T o) as [[n off]|]; [|apply fr_fail_l0].
        replace (store (as_mem T t) _ n _) with (store (ms_mem s) (unsigned (add a (repr off))) n (unsigned x)) by (rewrite Hmem; auto).
        destruct (store (ms_mem s) (unsigned (add a (repr off))) n (unsigned x)); cbn [of_opt_ub].
        + rewrite !bind_ret_l. apply frefines_ret. split; [|split]; cbn; auto.
        + apply fr_ub_l.
      - replace (as_slots T t k) with (ms_slots s k) by (rewrite Hsl; auto). destruct (ms_slots s k) eqn:Hk; cbn [of_opt].
        + rewrite !bind_ret_l. apply frefines_ret. apply match_set; auto.
        + apply fr_fail_l.
      - unfold MIR.rd. apply fr_of_opt_l. intros x Hx. rewrite (rok_val _ _ _ _ _ Hm Hok Hx).
        apply frefines_ret. split; [|split]; cbn; auto. rewrite Hsl; reflexivity.
      - exfalso. eapply Hnc; reflexivity.
      - apply fr_fail_l0.
    Qed.

    Lemma pm_args_nz (args : list (preg T)) : Forall (fun r => In r A) args ->
      forall d s, In (d, s) (parmove (preg_eqb T) (tmp0 T) (combine (arg_regs T) args)) -> s <> zero T.
    Proof.
      intros Hargs d s Hin.
      destruct (cc_pm_regs Ht _ (nodup_fst_combine _ _ (cc_args_nodup Ht))
                 (fun H => cc_tmp0_args Ht (in_fst_combine _ _ _ H)) _ _ Hin) as [_ [Hs | ->]].
      - apply in_snd_combine in Hs. rewrite Forall_forall in Hargs. apply HA; auto.
      - apply (cc_tmp0_zero Ht).
    Qed.

    Lemma pm_args_val (args : list (preg T)) (rs : RF) r : Forall (fun r => In r A) args -> r <> tmp0 T ->
      seq_exec (parmove (preg_eqb T) (tmp0 T) (combine (arg_regs T) args)) rs r =
      par (combine (arg_regs T) args) rs r.
    Proof.
      intros Hargs Hr. apply (cc_pm Ht); auto.
      - apply nodup_fst_combine, (cc_args_nodup Ht).
      - intros H. apply (cc_tmp0_args Ht), (in_fst_combine _ _ _ H).
    Qed.

    Lemma body_sim : forall l site l' site' v s t, cc_body T site l = OK (l', site') -> bok A v l ->
      match_st A v s t ->
      frefines cc_pre cc_post (fun s' t' => match_st A (bflag v l) s' t')
        (exec_body T e (preg_eqb T) fn f sp0 s l) (abi_body T e fn f' sp0 t l').
    Proof.
      induction l as [|i l IH]; intros site l' site' v s t Hcc Hok Hm.
      - cbn in Hcc. inversion Hcc; subst. cbn. apply frefines_ret; auto.
      - destruct Hok as [Hi Hl]. cbn [bflag].
        destruct i as [o d ss | d s0 | d k | o d b | o s0 b | d k | s0 k | d g args | g site0];
          try (cbn [cc_body] in Hcc; destruct (cc_body T site l) as [|[l1 s1]] eqn:Hl1; cbn in Hcc;
               [discriminate|]; inversion Hcc; subst; cbn [exec_body abi_body];
               eapply frefines_bind; [apply instr_sim; eauto; intros; discriminate
                                     | intros s' t' Hm'; eapply IH; eauto]).
        cbn [cc_body] in Hcc. destruct (arg_moves T (arg_regs T) args) as [|mv] eqn:Hmv; cbn in Hcc; [discriminate|].
        destruct (cc_body T (Pos.succ site) l) as [|[l1 s1]] eqn:Hl1; cbn in Hcc; [discriminate|].
        inversion Hcc; subst. clear Hcc.
        unfold arg_moves in Hmv. destruct (Nat.leb (length args) (length (arg_regs T))) eqn:Hlen; [|discriminate].
        inversion Hmv; subst; clear Hmv. apply Nat.leb_le in Hlen.
        destruct Hi as [Hargs Hd]. pose proof Hm as (Hr & Hsl & Hmem).
        cbn [exec_body exec_instr]. rewrite bind_bind. apply fr_rds. intros vs Hvs.
        assert (Hvs' : vs = map (as_regs T t) args).
        { assert (Hrok : Forall (rok A v) args)
            by (eapply Forall_impl; [|exact Hargs]; intros; cbn; left; auto).
          rewrite (rds_val v s t args vs Hm Hrok Hvs).
          apply rget_nz. intros r Hin. rewrite Forall_forall in Hargs. apply HA; auto. }
        rewrite abi_body_app, abi_copies by (apply pm_args_nz; auto). rewrite bind_ret_l.
        cbn [app abi_body abi_instr]. rewrite !bind_bind.
        set (rsm := seq_exec (parmove (preg_eqb T) (tmp0 T) (combine (arg_regs T) args)) (as_regs T t)).
        apply fr_call.
        + cbn [cc_pre as_regs as_mem as_slots]. split; [auto|]. split; [auto|]. split; [|split].
          * rewrite rupd_neq by (apply (cc_sp_ra Ht)). rewrite rupd_eq.
            apply unsigned_repr. pose proof (ce_limit He). pose proof (ce_fsz He fn). lia.
          * apply Forall2_length in Hvs. lia.
          * apply Forall2_length in Hvs. rewrite <- Hvs. rewrite Hvs'.
            rewrite <- (par_firstn (arg_regs T) args (as_regs T t)) by (auto; apply (cc_args_nodup Ht)).
            apply map_ext_in. intros r Hin. apply in_firstn_l in Hin.
            rewrite (rupd_neq _ (ra T)) by (intros ->; apply (cc_ra_args Ht); auto).
            rewrite (rupd_neq _ (sp T)) by (intros ->; apply (cc_sp_args Ht); auto).
            unfold rsm. symmetry. apply pm_args_val; auto. intros ->. apply (cc_tmp0_args Ht); auto.
        + intros [r m'] [rs' m'']. cbn [cc_post]. intros [Hret Hm'']. subst m''.
          rewrite !bind_ret_l.
          eapply IH; eauto.
          cbn [as_regs as_slots as_mem iflag]. rewrite rd_nz by (apply (cc_ret_zero Ht)).
          cbv beta. rewrite (cc_ret_cs Ht), Hret.
          eapply (match_set A false _ (mkAS T _ (as_slots T t) m')); auto.
          split; [|split]; cbn [as_regs as_slots as_mem ms_regs ms_slots ms_mem]; auto.
          intros r0 x [Hin | [? _]]; [|discriminate]. intros Hx.
          destruct (HA r0 Hin) as (Hcs & Hnt & Hna & _). rewrite Hcs. unfold rsm.
          rewrite pm_args_val; auto. rewrite par_notin by (intros H; apply Hna, (in_fst_combine _ _ _ H)).
          apply Hr; auto. left; auto.
    Qed.

    Lemma match_st_false v s t : match_st A v s t -> match_st A false s t.
    Proof.
      intros (Hr & H). split; auto. intros r x [Hin | [? _]]; [|discriminate]. apply Hr. left; auto.
    Qed.

    Definition blk_rel : (bid * MS + i64 * cmem) -> (bid * AS + RF * cmem) -> Prop :=
      sum_rel (fun '(n, s) '(n', t) => n = n' /\ n <> mf_entry f /\ match_st A false s t)
              (fun '(v, m) '(rs, m') => rs (ret_reg T) = v /\ m = m').

    Lemma block_sim pml p c blk blk' s t :
      cc_fun_ok A f ->
      PositiveMap.find c (mf_blocks f) = Some blk ->
      PositiveMap.find c (mf_blocks f') = Some blk' ->
      cc_blk (map (fun '(d, s) => MCopy d s) pml) (mf_entry f) c blk blk' ->
      (forall d s, In (d, s) pml -> s <> zero T) ->
      match_st A false s (pm_st (Pos.eqb c (mf_entry f)) pml t) ->
      frefines cc_pre cc_post blk_rel
        (mir_block T e (preg_eqb T) fn f sp0 p c s) (abi_block T e fn f' sp0 p c t).
    Proof.
      intros Hf Hfb Hfb' HP Hpz Hm.
      destruct (cf_blocks _ _ Hf _ _ Hfb) as (Hphi & Hbok & Htok & Hsucc).
      destruct HP as (Hphi' & site & site' & body & Hcc & Hret & Hnret).
      unfold mir_block, abi_block. rewrite Hfb, Hfb'. cbn [of_opt]. rewrite !bind_ret_l.
      rewrite Hphi', Hphi. unfold phi_move. cbn [fold_left]. rewrite map_ret, !bind_ret_l.
      cbn [rev fold_left].
      destruct (mb_term blk) as [r | b | o ss bt bf | | ] eqn:Htm.
      - destruct (Hret r eq_refl) as [Hb' Htm']. rewrite Hb', Htm'.
        rewrite abi_body_app, bind_bind, abi_pm by auto.
        eapply frefines_bind; [eapply body_sim; eauto|]. intros s' t' Hm'.
        cbn [abi_body abi_instr]. rewrite !bind_ret_l. cbn in Htok.
        unfold MIR.rd. apply fr_of_opt_l. intros x Hx. apply frefines_ret. constructor.
        cbn [as_regs as_mem]. rewrite rupd_eq. split; [eapply rok_val; eauto|].
        rewrite Hobjs. destruct Hm' as (_ & _ & ->). reflexivity.
      - assert (Hn : forall r0, mb_term blk <> MRet r0) by (intros r0; rewrite Htm; discriminate). rewrite Htm in Hn.
        destruct (Hnret Hn) as [Hb' Htm']. rewrite Hb', Htm', abi_pm by auto.
        eapply frefines_bind; [eapply body_sim; eauto|]. intros s' t' Hm'.
        cbn [branch]. rewrite bind_ret_l. apply frefines_ret. constructor.
        cbn in Hsucc. split; [auto|]. split; [intros ->; auto|].
        eapply match_st_false; eauto.
      - assert (Hn : forall r0, mb_term blk <> MRet r0) by (intros r0; rewrite Htm; discriminate). rewrite Htm in Hn.
        destruct (Hnret Hn) as [Hb' Htm']. rewrite Hb', Htm', abi_pm by auto.
        eapply frefines_bind; [eapply body_sim; eauto|]. intros s' t' Hm'.
        cbn in Htok, Hsucc.
        cbn [branch]. rewrite bind_bind. apply fr_rds. intros vs Hvs.
        rewrite (rds_val _ _ _ _ _ Hm' Htok Hvs).
        destruct (br_sem T o (rget_all T (as_regs T t') ss)) as [cb|]; cbn [of_opt].
        + rewrite !bind_ret_l. apply frefines_ret. constructor. split; [auto|].
          split; [destruct cb; intros ->; auto|]. eapply match_st_false; eauto.
        + apply fr_fail_l.
      - assert (Hn : forall r0, mb_term blk <> MRet r0) by (intros r0; rewrite Htm; discriminate). rewrite Htm in Hn.
        destruct (Hnret Hn) as [Hb' Htm']. rewrite Hb', Htm', abi_pm by auto.
        eapply frefines_bind; [eapply body_sim; eauto|]. intros s' t' Hm'. apply fr_fail_l0.
      - assert (Hn : forall r0, mb_term blk <> MRet r0) by (intros r0; rewrite Htm; discriminate). rewrite Htm in Hn.
        destruct (Hnret Hn) as [Hb' Htm']. rewrite Hb', Htm', abi_pm by auto.
        eapply frefines_bind; [eapply body_sim; eauto|]. intros s' t' Hm'. apply fr_fail_l0.
    Qed.
  End Sim.

  (** ** P13: the calling convention, per function. [A] is the set of registers [f] uses
      (besides [tmp0]); a coloured function satisfies [cc_fun_ok] with [A] = [alloc_regs T]. *)
  Theorem callconv_correct A fn f f' args m sp0 rs :
    cc_target -> cc_env -> cc_fun_ok A f -> callconv T f = OK f' ->
    cc_pre _ _ (CCall fn args m sp0) (AbiCall T fn rs m) ->
    frefines cc_pre cc_post (fun a b => cc_post _ _ (CCall fn args m sp0) a (AbiCall T fn rs m) b)
      (mir_fun T e (preg_eqb T) fn f args m sp0) (abi_fun T e fn f' rs m).
  Proof.
    intros Ht He Hf Hcc Hpre. pose proof (cf_A _ _ Hf) as HA.
    cbn [cc_pre] in Hpre. destruct Hpre as (_ & _ & Hsp & Hlen & Hargs).
    unfold callconv in Hcc.
    destruct (arg_moves T (mf_params f) (firstn (length (mf_params f)) (arg_regs T))) as [|pm] eqn:Hpm;
      cbn [res_bind] in Hcc; [discriminate|].
    match type of Hcc with context [fold_left ?st ?l ?a] =>
      destruct (fold_left st l a) as [|[bs s1]] eqn:Hfold end; cbn [res_bind] in Hcc; [discriminate|].
    inversion Hcc; subst f'; clear Hcc.
    set (pml := parmove (preg_eqb T) (tmp0 T) (combine (mf_params f) (firstn (length (mf_params f)) (arg_regs T)))).
    assert (Hpm' : pm = map (fun '(d, s) => MCopy d s) pml).
    { unfold arg_moves in Hpm. rewrite length_firstn in Hpm.
      replace (Nat.min _ _ <=? _)%nat with true in Hpm by (symmetry; apply Nat.leb_le; lia).
      inversion Hpm; auto. }
    assert (Hbl : forall b x, In (b, x) (fun_blocks f) ->
              exists y, cc_blk pm (mf_entry f) b x y /\ PositiveMap.find b bs = Some y).
    { refine (proj2 (fold_step_ok _ (cc_blk pm (mf_entry f)) _ _ _ _ (elements_nodup _) Hfold)).
      intros acc b x r Hs. cbv beta iota in Hs.
      destruct acc as [|[bs0 s0]]; cbn [res_bind] in Hs; [discriminate|].
      destruct (cc_body T s0 (mb_body x)) as [|[body s0']] eqn:Ecc; cbn [res_bind] in Hs; [discriminate|].
      exists bs0, s0.
      destruct (mb_term x) eqn:Et; inversion Hs; subst; eexists; (split; [reflexivity|]);
        (split; [|reflexivity]); (split; [reflexivity|]); exists s0, s0', body; (split; [exact Ecc|]);
        cbn [mb_body mb_term]; split; intros; try (split; congruence); try congruence;
        try (exfalso; eapply H; reflexivity). }
    assert (Hpz : forall d s, In (d, s) pml -> s <> zero T).
    { intros d s Hin.
      destruct (cc_pm_regs Ht _ (nodup_fst_combine _ _ (cf_params_nodup _ _ Hf))
                 (fun H => proj1 (proj2 (HA _ (cf_params_A _ _ Hf _ (in_fst_combine _ _ _ H)))) eq_refl)
                 _ _ Hin) as [_ [Hs | ->]].
      - apply in_snd_combine, in_firstn_l in Hs. intros ->. apply (cc_zero_args Ht); auto.
      - apply (cc_tmp0_zero Ht). }
    unfold mir_fun, abi_fun. cbv zeta. cbn [mf_objs mf_entry mf_blocks]. rewrite Hsp.
    unfold enter. destruct (sp0 - fsz e fn <? stk_limit e) eqn:Elim; [apply fr_oom_r|].
    apply Z.ltb_ge in Elim. rewrite !bind_ret_l. apply fr_of_opt_l. intros regs Hregs.
    assert (Hsp0 : sp0 <= @max_unsigned 64) by (subst sp0; apply unsigned_range_2).
    unfold run_cfg.
    eapply frefines_iter with
      (II := fun '(p, c, s) '(p', c', t) => p = p' /\ c = c' /\ match_st A false s (pm_st (Pos.eqb c (mf_entry f)) pml t)).
    - intros [[p c] s] [[p' c'] t] (-> & -> & Hm).
      eapply frefines_bind with (RT := blk_rel A f).
      + destruct (PositiveMap.find c' (mf_blocks f)) as [blk|] eqn:Hfb.
        * destruct (Hbl c' blk (PositiveMap.elements_correct _ _ Hfb)) as (blk' & HP & Hfb').
          subst pm. eapply block_sim; eauto.
        * unfold mir_block. rewrite Hfb. cbn [of_opt]. apply fr_fail_l.
      + intros r1 r2 Hr. destruct Hr as [[n s'] [n' t'] (-> & Hne & Hm') | [v m1] [rs1 m1'] H];
          apply frefines_ret; constructor.
        * split; [auto|]. split; [auto|]. apply Pos.eqb_neq in Hne. rewrite Hne. exact Hm'.
        * exact H.
    - split; [auto|]. split; [auto|]. rewrite Pos.eqb_refl. cbn [pm_st as_regs as_slots as_mem].
      split; [|split; reflexivity]. intros r x [Hin | [? _]]; [|discriminate]. intros Hx.
      destruct (HA r Hin) as (_ & Hnt & _ & _).
      pose proof (bind_regs_len _ _ _ _ Hregs) as Hl.
      assert (Hal : length (firstn (length (mf_params f)) (arg_regs T)) = length (mf_params f))
        by (rewrite length_firstn; lia).
      destruct (bind_regs_spec rs _ _ _ _ _ Hregs (cf_params_nodup _ _ Hf)
                  ltac:(rewrite Hargs, Hl; reflexivity) Hal r x Hx) as [H1 H2].
      destruct (in_dec (preg_eq T) r (mf_params f)) as [Hin' | Hin']; [|specialize (H2 Hin'); discriminate].
      cbn [as_regs]. unfold pml. rewrite (cc_pm Ht); auto.
      + apply nodup_fst_combine, (cf_params_nodup _ _ Hf).
      + intros H. apply in_fst_combine in H. apply (proj1 (proj2 (HA _ (cf_params_A _ _ Hf _ H)))). reflexivity.
  Qed.
End CC.
