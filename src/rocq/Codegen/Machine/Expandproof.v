(** * P15: correctness of pseudo expansion ([MFrame] → [MFrame]). *)

From Stdlib Require Import ZArith List String Bool PArith Program Lia FunctionalExtensionality.
From Stdlib Require Import FSets.FMapPositive.
From ITree Require Import ITree Eq HeterogeneousRelations Core.KTreeFacts.
From Vellvm Require Import Utils.rutt_cutoff Numeric.Integers.
From Vellvm.Codegen Require Import Sem.Events Sem.Word Sem.FunSem Sem.CMem IR.MIR IR.MAbi
  Target.Desc Target.Proofs Lib.Refine Lib.Res Machine.Expand ISel.LegalizeTypesproof
  RISCV.Target RISCV.Lowering.
Import ListNotations ITreeNotations.
Local Open Scope itree_scope.
Open Scope Z_scope.

Lemma repr_mod_eq (x y : Z) : x mod @modulus 64%positive = y mod @modulus 64%positive -> @repr 64%positive x = repr y.
Proof.
  intros H. apply eqm_samerepr. unfold eqm, eqmod.
  assert (HM : @modulus 64%positive > 0) by (pose proof (@modulus_pos 64%positive); lia).
  exists ((x - y) / @modulus 64%positive).
  assert (Hz : (x - y) mod @modulus 64%positive = 0) by (rewrite Zminus_mod, H, Z.sub_diag; apply Z.mod_0_l; lia).
  pose proof (Z.div_mod (x - y) (@modulus 64%positive) ltac:(lia)). lia.
Qed.

(** One [li] step: [(q << 11) + r] for [c = 2048 q + r]. *)
Lemma li_step_val (c : Z) :
  add (shl (repr (c / 2048)) (repr 11)) (repr (c mod 2048)) = @repr 64%positive c.
Proof.
  assert (HM : @modulus 64%positive = 2 ^ 64) by reflexivity.
  unfold add, shl. apply repr_mod_eq. rewrite !unsigned_repr_eq, HM.
  rewrite (Z.mod_small 11) by lia. rewrite Z.shiftl_mul_pow2 by lia.
  rewrite Z.add_mod_idemp_l, Z.add_mod_idemp_r by lia.
  rewrite <- Z.add_mod_idemp_l by lia. rewrite Z.mul_mod_idemp_l by lia.
  rewrite Z.add_mod_idemp_l by lia.
  f_equal. pose proof (Z.div_mod c 2048 ltac:(lia)). change (2 ^ 11) with 2048. lia.
Qed.

Section Expand.
  Context (T : TargetData) (TP : TargetProofs T) (e : env) (fn : fname).
  Abbreviation mi := (minstr (opc T) (preg T)).

  Lemma rd_zero rs : rd T rs (zero T) = repr 0.
  Proof. unfold rd, preg_eqb. destruct (preg_eq T _ _); congruence. Qed.

  Lemma rd_nz rs d : d <> zero T -> rd T rs d = rs d.
  Proof. unfold rd, preg_eqb. destruct (preg_eq T _ _); congruence. Qed.

  Lemma rd_upd rs d v : d <> zero T -> rd T (rupd T rs d v) d = v.
  Proof.
    intros H. rewrite rd_nz by auto. unfold rupd, preg_eqb. destruct (preg_eq T d d); congruence.
  Qed.

  Lemma rupd_rupd rs d v w : rupd T (rupd T rs d v) d w = rupd T rs d w.
  Proof. apply functional_extensionality; intros x. unfold rupd. now destruct (preg_eqb T x d). Qed.

  Lemma rupd_same rs d : rupd T rs d (rs d) = rs.
  Proof.
    apply functional_extensionality; intros x. unfold rupd, preg_eqb.
    destruct (preg_eq T x d); now subst.
  Qed.

  Lemma frm_body_app st l1 l2 :
    frm_body T e fn st (l1 ++ l2) ≈ ITree.bind (frm_body T e fn st l1) (fun st' => frm_body T e fn st' l2).
  Proof.
    revert st; induction l1 as [|i l1 IH]; intros st; cbn [frm_body app].
    - now rewrite bind_ret_l.
    - rewrite bind_bind. apply eutt_eq_bind. intros st'. apply IH.
  Qed.

  Lemma frm_body_one st i : frm_body T e fn st [i] ≈ frm_instr T e fn st i.
  Proof. cbn [frm_body]. now rewrite bind_ret_r. Qed.

  Lemma op_step st o d s (x : i64) :
    op_sem T o [rd T (fs_regs T st) s] = Some x ->
    frm_instr T e fn st (MOp o d [s]) ≈ Ret (mkFS T (rupd T (fs_regs T st) d x) (fs_mem T st)).
  Proof.
    intros H. cbn [frm_instr]. unfold exec_op, rget_all. cbn [map]. rewrite H. cbn [of_opt].
    now rewrite !bind_ret_l.
  Qed.

  (** [li_seq] loads [c] (modulo 2^64) into [d]. *)
  Theorem li_seq_correct fuel : forall c d l st, li_seq T fuel c d = OK l -> d <> zero T ->
    frm_body T e fn st l ≈ Ret (mkFS T (rupd T (fs_regs T st) d (repr c)) (fs_mem T st)).
  Proof.
    assert (Hsmall : forall c d l st, (do i <- addi T c d (zero T); OK [i]) = OK l ->
      frm_body T e fn st l ≈ Ret (mkFS T (rupd T (fs_regs T st) d (repr c)) (fs_mem T st))).
    { intros c d l st H. unfold addi in H. destruct (mk_addi T c) as [o|] eqn:Ha; cbn in H; inversion H; subst.
      rewrite frm_body_one. apply op_step. rewrite rd_zero, (tp_addi _ TP c o _ Ha).
      f_equal. exact (Integers.add_zero_l _). }
    induction fuel as [|fuel IH]; intros c d l st H Hd; simpl li_seq in H;
      destruct ((-2048 <=? c) && (c <? 2048)) eqn:Ec.
    1, 3: now apply Hsmall.
    1: discriminate.
    apply res_bind_ok in H as (hi & Hhi & H). apply res_bind_ok in H as (lo & Hlo & H).
    inversion H; subst; clear H.
    unfold addi in Hlo. destruct (mk_addi T (c mod 2048)) as [o|] eqn:Ha; cbn in Hlo; inversion Hlo; subst.
    rewrite frm_body_app, (IH _ _ _ _ Hhi Hd), bind_ret_l. cbn [frm_body].
    rewrite op_step by (cbn [fs_regs]; rewrite rd_upd by auto; apply (tp_slli _ TP)).
    rewrite bind_ret_l.
    rewrite op_step by (cbn [fs_regs]; rewrite rd_upd by auto; apply (tp_addi _ TP _ _ _ Ha)).
    rewrite bind_ret_l. cbn [fs_regs fs_mem]. now rewrite !rupd_rupd, li_step_val.
  Qed.

  Definition dst_nz (i : mi) : Prop :=
    match i with MOp _ d _ | MCopy d _ => d <> zero T | _ => True end.

  Context (Hli : forall o c, li_imm T o = Some c -> op_sem T o [] = Some (repr c)).

  Lemma expand_instr_nz i l : expand_instr T i = OK l -> dst_nz i.
  Proof.
    unfold expand_instr. intros H. apply res_bind_ok in H as ([] & Hz & _).
    destruct i; cbn in Hz |- *; auto; destruct (preg_eqb T _ _) eqn:E; try discriminate;
      unfold preg_eqb in E; destruct (preg_eq T _ _); congruence.
  Qed.

  Lemma expand_instr_correct st i l : expand_instr T i = OK l ->
    frm_instr T e fn st i ≈ frm_body T e fn st l.
  Proof.
    intros H. pose proof (expand_instr_nz _ _ H) as Hd.
    unfold expand_instr in H. apply res_bind_ok in H as ([] & _ & H).
    destruct i as [o d ss|d s| | | | | | |]; cbn [dst_nz] in Hd;
      try discriminate; try (inversion H; subst; now rewrite frm_body_one).
    - destruct ss as [|s ss]; [|inversion H; subst; now rewrite frm_body_one].
      destruct (li_imm T o) as [c|] eqn:Hc; [|inversion H; subst; now rewrite frm_body_one].
      rewrite (li_seq_correct _ _ _ _ _ H Hd).
      cbn [frm_instr]. unfold exec_op, rget_all. cbn [map]. rewrite (Hli _ _ Hc). cbn [of_opt].
      now rewrite !bind_ret_l.
    - destruct (preg_eqb T d s) eqn:E.
      + unfold preg_eqb in E. destruct (preg_eq T d s); [subst|discriminate].
        inversion H; subst. cbn [frm_instr frm_body]. rewrite rd_nz, rupd_same by auto.
        now destruct st.
      + unfold addi in H. destruct (mk_addi T 0) as [o|] eqn:Ha; cbn in H; inversion H; subst.
        rewrite frm_body_one. rewrite op_step by (rewrite (tp_addi _ TP _ _ _ Ha); reflexivity).
        cbn [frm_instr]. rewrite (Integers.add_zero (rd T (fs_regs T st) s) : add _ (repr 0) = _). reflexivity.
  Qed.

  Lemma expand_body_correct st body ls : Forall2 (fun i l => expand_instr T i = OK l) body ls ->
    frm_body T e fn st body ≈ frm_body T e fn st (List.concat ls).
  Proof.
    intros H; revert st; induction H as [|i l body ls Hi _ IH]; intros st; [reflexivity|].
    cbn [frm_body List.concat]. rewrite frm_body_app.
    rewrite (expand_instr_correct st i l Hi).
    apply eutt_eq_bind. intros st'. now apply IH.
  Qed.

  Abbreviation mf := (mfun (opc T) (preg T)).

  Lemma fold_add_notin {A} (l : list (positive * A)) m0 b : ~ In b (map fst l) ->
    PositiveMap.find b (fold_left (fun m '(k, x) => PositiveMap.add k x m) l m0) = PositiveMap.find b m0.
  Proof.
    revert m0; induction l as [|[k x] l IH]; intros m0 H; cbn in *; auto.
    rewrite IH by tauto. rewrite PositiveMap.gso; auto.
  Qed.

  Lemma fold_add_in {A} (l : list (positive * A)) m0 b x : NoDup (map fst l) -> In (b, x) l ->
    PositiveMap.find b (fold_left (fun m '(k, x) => PositiveMap.add k x m) l m0) = Some x.
  Proof.
    revert m0; induction l as [|[k y] l IH]; intros m0 Hn H; [contradiction|]. inversion Hn; subst.
    cbn. destruct H as [H|H].
    - inversion H; subst. rewrite fold_add_notin by auto. apply PositiveMap.gss.
    - now apply IH.
  Qed.

  Lemma nodup_elements {A} (m : PositiveMap.tree A) : NoDup (map fst (PositiveMap.elements m)).
  Proof.
    pose proof (PositiveMap.elements_3w m) as H. induction H as [|[k x] l Hn _ IH]; constructor; auto.
    intros Hin. apply Hn. apply in_map_iff in Hin as ([k' y] & Hk & Hin). cbn in Hk; subst.
    clear -Hin. induction l as [|p l IHl]; [contradiction|].
    destruct Hin as [->|Hin]; [now left | right; auto].
  Qed.

  Lemma expand_blocks f f' : expand T f = OK f' ->
    mf_entry f' = mf_entry f /\
    (forall b, PositiveMap.find b (mf_blocks f) = None -> PositiveMap.find b (mf_blocks f') = None) /\
    (forall b blk, PositiveMap.find b (mf_blocks f) = Some blk -> exists body,
       res_map (expand_instr T) (mb_body blk) = OK body /\
       PositiveMap.find b (mf_blocks f') = Some (mkMBlock (mb_phis blk) (List.concat body) (mb_term blk))).
  Proof.
    unfold expand. intros H. apply res_bind_ok in H as (bs & Hbs & H). inversion H; subst; clear H.
    apply res_map_ok in Hbs.
    assert (Hk : map fst bs = map fst (fun_blocks f)).
    { induction Hbs as [|[b blk] y l l' Hy _ IH]; cbn; auto.
      apply res_bind_ok in Hy as (body & _ & Hy). inversion Hy; subst. cbn. now f_equal. }
    cbn [mf_entry mf_blocks]. split; [reflexivity|]. split.
    - intros b Hb. assert (Hn : ~ In b (map fst bs)); [rewrite Hk|rewrite fold_add_notin by exact Hn; apply PositiveMap.gempty].
      intros Hin. apply in_map_iff in Hin as ([b' blk] & Hb' & Hin). cbn in Hb'; subst b'.
      apply PositiveMap.elements_complete in Hin. congruence.
    - intros b blk Hb. apply PositiveMap.elements_correct in Hb. fold (fun_blocks f) in Hb.
      assert (Hnd : NoDup (map fst bs)) by (rewrite Hk; apply nodup_elements).
      enough (exists body, res_map (expand_instr T) (mb_body blk) = OK body /\
                In (b, mkMBlock (mb_phis blk) (List.concat body) (mb_term blk)) bs)
        as (body & Hbody & Hin) by (exists body; split; [exact Hbody | now apply fold_add_in]).
      clear Hk Hnd. induction Hbs as [|[b' blk'] y l l' Hy _ IH]; [contradiction|].
      apply res_bind_ok in Hy as (body & Hbody & Hy). inversion Hy; subst; clear Hy.
      destruct Hb as [Hb|Hb].
      + inversion Hb; subst. exists body. split; [exact Hbody | now left].
      + destruct (IH Hb) as (body' & ? & Hin). exists body'. split; [auto | now right].
  Qed.

  Theorem expand_correct f f' rs m : expand T f = OK f' ->
    frefines_id (frm_fun T e fn f rs m) (frm_fun T e fn f' rs m).
  Proof.
    intros H. destruct (expand_blocks f f' H) as (Hent & Hnone & Hsome).
    eapply ruttc_eutt_r; [| apply frefines_id_refl].
    unfold frm_fun, run_cfg. rewrite Hent. apply eutt_iter. intros [[p c] st].
    apply eutt_eq_bind'; [|reflexivity]. unfold frm_block.
    destruct (PositiveMap.find c (mf_blocks f)) as [blk|] eqn:Hb.
    - destruct (Hsome _ _ Hb) as (body & Hbody & Hb'). rewrite Hb'. cbn [of_opt]. rewrite !bind_ret_l.
      cbn [mb_phis mb_body mb_term]. apply eutt_eq_bind; intros _.
      apply eutt_eq_bind'; [|reflexivity].
      apply expand_body_correct. now apply res_map_ok.
    - rewrite (Hnone _ Hb). cbn [of_opt]. unfold fail, cg_abort. rewrite !bind_bind.
      apply eutt_eq_bind; intros [].
  Qed.

  (** After expansion only real machine instructions remain. *)
  Definition no_pseudos (f : mf) : Prop :=
    forall b blk i, PositiveMap.find b (mf_blocks f) = Some blk -> In i (mb_body blk) ->
      match i with
      | MOp o _ [] => li_imm T o = None
      | MOp _ _ _ | MLoad _ _ _ | MStore _ _ _ | MCallP _ _ => True
      | _ => False
      end.

  Lemma li_seq_shape fuel : forall c d l, li_seq T fuel c d = OK l ->
    Forall (fun i => exists o ss, i = MOp o d ss /\ ss <> []) l.
  Proof.
    induction fuel as [|fuel IH]; intros c d l H; simpl li_seq in H;
      destruct ((-2048 <=? c) && (c <? 2048)); try discriminate;
      try (unfold addi in H; destruct (mk_addi T c); cbn in H; inversion H; subst;
           repeat constructor; do 2 eexists; split; [reflexivity|discriminate]).
    apply res_bind_ok in H as (hi & Hhi & H). apply res_bind_ok in H as (lo & Hlo & H).
    inversion H; subst. unfold addi in Hlo. destruct (mk_addi T (c mod 2048)); cbn in Hlo; inversion Hlo; subst.
    apply Forall_app; split; [eauto|]. repeat constructor; do 2 eexists; split; try reflexivity; discriminate.
  Qed.

  Lemma expand_no_pseudos f f' : expand T f = OK f' -> no_pseudos f'.
  Proof.
    intros H b blk' i Hb Hi. destruct (expand_blocks f f' H) as (_ & Hnone & Hsome).
    destruct (PositiveMap.find b (mf_blocks f)) as [blk|] eqn:Hf; [|now rewrite Hnone in Hb].
    destruct (Hsome _ _ Hf) as (body & Hbody & Hb'). rewrite Hb in Hb'. inversion Hb'; subst; clear Hb'.
    cbn [mb_body] in Hi. apply in_concat in Hi as (l & Hl & Hi).
    apply res_map_ok in Hbody.
    assert (Hx : exists i0, expand_instr T i0 = OK l).
    { clear -Hbody Hl. induction Hbody; [contradiction|]. destruct Hl as [<-|Hl]; eauto. }
    destruct Hx as (i0 & Hi0).
    unfold expand_instr in Hi0. apply res_bind_ok in Hi0 as (_ & _ & Hi0).
    destruct i0 as [o d ss|d s| | | | | | |]; try discriminate;
      try (inversion Hi0; subst; destruct Hi as [<-|[]]; exact I).
    - destruct ss as [|s ss]; [|inversion Hi0; subst; destruct Hi as [<-|[]]; exact I].
      destruct (li_imm T o) as [c|] eqn:Hc; [|inversion Hi0; subst; destruct Hi as [<-|[]]; exact Hc].
      apply li_seq_shape in Hi0. rewrite Forall_forall in Hi0.
      destruct (Hi0 _ Hi) as (o' & ss' & -> & Hss). destruct ss'; [contradiction | exact I].
    - destruct (preg_eqb T d s); [inversion Hi0; subst; destruct Hi|].
      unfold addi in Hi0. destruct (mk_addi T 0); cbn in Hi0; inversion Hi0; subst.
      destruct Hi as [<-|[]]; exact I.
  Qed.

  (** After expansion no [MOp] writes [zero]. *)
  Lemma expand_dst_nz f f' : expand T f = OK f' ->
    forall b blk o d ss, PositiveMap.find b (mf_blocks f') = Some blk -> In (MOp o d ss) (mb_body blk) ->
    d <> zero T.
  Proof.
    intros H b blk' o d ss Hb Hi. destruct (expand_blocks f f' H) as (_ & Hnone & Hsome).
    destruct (PositiveMap.find b (mf_blocks f)) as [blk|] eqn:Hf; [|now rewrite Hnone in Hb].
    destruct (Hsome _ _ Hf) as (body & Hbody & Hb'). rewrite Hb in Hb'. inversion Hb'; subst; clear Hb'.
    cbn [mb_body] in Hi. apply in_concat in Hi as (l & Hl & Hi).
    apply res_map_ok in Hbody.
    assert (Hx : exists i0, expand_instr T i0 = OK l).
    { clear -Hbody Hl. induction Hbody; [contradiction|]. destruct Hl as [<-|Hl]; eauto. }
    destruct Hx as (i0 & Hi0). pose proof (expand_instr_nz i0 l Hi0) as Hd.
    unfold expand_instr in Hi0. apply res_bind_ok in Hi0 as (_ & _ & Hi0).
    destruct i0 as [o0 d0 ss0|d0 s| | | | | | |]; cbn [dst_nz] in Hd; try discriminate;
      try (inversion Hi0; subst; destruct Hi as [Hi|[]]; discriminate Hi).
    - destruct ss0 as [|s ss0]; [|inversion Hi0; subst; destruct Hi as [Hi|[]]; now inversion Hi; subst].
      destruct (li_imm T o0) as [c|] eqn:Hc; [|inversion Hi0; subst; destruct Hi as [Hi|[]]; now inversion Hi; subst].
      apply li_seq_shape in Hi0. rewrite Forall_forall in Hi0.
      destruct (Hi0 _ Hi) as (o' & ss' & E & _). now inversion E; subst.
    - destruct (preg_eqb T d0 s); [inversion Hi0; subst; destruct Hi|].
      unfold addi in Hi0. destruct (mk_addi T 0); cbn in Hi0; inversion Hi0; subst.
      destruct Hi as [Hi|[]]. now inversion Hi; subst.
  Qed.
End Expand.

(** ** The RV64 instance. *)

Lemma li_seq_eq T fuel c d : li_seq T fuel c d =
  if (-2048 <=? c) && (c <? 2048) then (do i <- addi T c d (zero T); OK [i]) else
  match fuel with
  | O => Error "li: constant too large"
  | S fuel =>
      do hi <- li_seq T fuel (c / 2048) d;
      do lo <- addi T (c mod 2048) d d;
      OK (hi ++ [MOp (mk_slli T 11) d [d]; lo])
  end.
Proof. destruct fuel; reflexivity. Qed.

Lemma rv_li_imm o c : li_imm T_rv o = Some c -> op_sem T_rv o [] = Some (repr c).
Proof. destruct o; cbn; intros H; inversion H; reflexivity. Qed.

(** Fuel 7 suffices for every signed 64-bit constant (each step consumes 11 bits). *)
Lemma rv_li_seq_ok fuel : forall c d, -2048 * 2048 ^ Z.of_nat fuel <= c < 2048 * 2048 ^ Z.of_nat fuel ->
  exists l, li_seq T_rv fuel c d = OK l.
Proof.
  assert (Hadd : forall c d s, -2048 <= c < 2048 -> exists i, addi T_rv c d s = OK i).
  { intros c d s Hc. unfold addi. cbn. unfold rv_mk_addi, opt_imm, simm12.
    replace ((-2048 <=? c) && (c <=? 2047))%bool with true by (symmetry; apply andb_true_intro; split; apply Z.leb_le; lia).
    eauto. }
  induction fuel as [|fuel IH]; intros c d Hc; rewrite li_seq_eq;
    destruct ((-2048 <=? c) && (c <? 2048)) eqn:Ec.
  1, 3: rewrite andb_true_iff, Z.leb_le, Z.ltb_lt in Ec; destruct (Hadd c d (zero T_rv) Ec) as (i & ->); eauto.
  - exfalso. rewrite andb_false_iff, Z.leb_gt, Z.ltb_ge in Ec. cbn in Hc. lia.
  - destruct (IH (c / 2048) d) as (hi & ->).
    { rewrite Nat2Z.inj_succ, Z.pow_succ_r in Hc by lia. split.
      - apply Z.div_le_lower_bound; lia.
      - apply Z.div_lt_upper_bound; lia. }
    destruct (Hadd (c mod 2048) d d) as (lo & ->); [pose proof (Z.mod_pos_bound c 2048); lia|].
    cbn. eauto.
Qed.

Corollary rv_li_seq_7 c d : -2 ^ 63 <= c < 2 ^ 63 -> exists l, li_seq T_rv 7 c d = OK l.
Proof. intros H. apply rv_li_seq_ok. cbn. lia. Qed.
