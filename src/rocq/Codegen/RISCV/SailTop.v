(** * P18, top: one RVM step is one Sail step ([step_ok]), the halting and out-of-memory
    tests agree ([obs_ok]), hence [rvm_refines_sail] for
    [installed img args s := Rst img (rvm_init img args) s].
    [rv_init_installed]: the booted Sail state is installed for every image that satisfies
    [img_ok] ([boot_post_ok]: the boot, run on symbolic words and memory).

    [LD]/[SD] come from [RISCV/SailMem.v] ([exec_LD], [exec_SD]), moved to any [good] state
    by [H_LD], [H_SD]. *)

From Stdlib Require Import ZArith NArith List String Bool Lia Eqdep_dec.
From Stdlib Require Import FSets.FMapPositive.
From stdpp Require bitvector.definitions base.
Require SailStdpp.Base.
Require Riscv.rv64d_types Riscv.rv64d.
From ITree Require Import ITree.
From Vellvm Require Import Numeric.Integers Utils.rutt_cutoff.
From Vellvm.Codegen Require Import Lib.Refine Sem.Events Sem.Word Sem.CMem RISCV.Instr RISCV.Machine
  Emit.Image Sail.Embed Sail.Run RISCV.SailInst RISCV.SailBridge RISCV.SailExec RISCV.SailRegs
  RISCV.SailExecOk RISCV.SailDecode RISCV.SailFetch RISCV.SailMem RISCV.SailCorrect.
Import ListNotations.
Open Scope Z_scope.

(** ** Registers *)

Lemma R64_xreg_ne r c : (0 < r < 32)%N -> In c [T.PC; T.nextPC; T.minstret; T.mip] ->
  R64 (xreg r) <> R64 c /\ R64 c <> R64 (xreg r).
Proof.
  intros H Hc. assert (r < 32)%N as H' by lia.
  case32 r H'; try lia; destruct Hc as [<-|[<-|[<-|[<-|[]]]]]; split; discriminate.
Qed.

(* [discriminate] alone also scans the context, which is slow in big proofs. *)
Ltac regne := first
  [ refine (proj1 (R64_xreg_ne _ _ _ _)); [lia | cbn; tauto]
  | refine (proj2 (R64_xreg_ne _ _ _ _)); [lia | cbn; tauto]
  | let E := fresh in intros E; discriminate E ].
Ltac rsimp := cbn [RV.s_regs RV.s_mem];
  repeat first [ rewrite RVRegs.get_set_same | rewrite RVRegs.get_set_other by regne ].

Lemma get_wx_x r rd v t : (0 < r < 32)%N -> (rd < 32)%N ->
  get (R64 (xreg r)) (wx rd v t) = if (r =? rd)%N then v else get (R64 (xreg r)) t.
Proof.
  intros Hr Hd. unfold wx. destruct (N.eqb_spec rd 0) as [->|Nd].
  - replace (r =? 0)%N with false by (symmetry; apply N.eqb_neq; lia). reflexivity.
  - cbn [RV.s_regs]. destruct (N.eqb_spec r rd) as [->|N].
    + apply RVRegs.get_set_same.
    + apply RVRegs.get_set_other. intros E. injection E as E. apply N, xreg_inj; [lia|lia|exact E].
Qed.

Lemma get_wx_c c rd v t : In c [T.PC; T.nextPC; T.minstret; T.mip] -> (rd < 32)%N ->
  get (R64 c) (wx rd v t) = get (R64 c) t.
Proof.
  intros Hc Hd. unfold wx. destruct (N.eqb_spec rd 0); [reflexivity|]. cbn [RV.s_regs].
  apply RVRegs.get_set_other. apply (R64_xreg_ne rd c); [lia | exact Hc].
Qed.

Lemma mem_wx rd v t : RV.s_mem (wx rd v t) = RV.s_mem t.
Proof. unfold wx. destruct (rd =? 0)%N; reflexivity. Qed.

Lemma sequiv_wx rd v s1 s2 : sequiv s1 s2 -> sequiv (wx rd v s1) (wx rd v s2).
Proof. intros H. unfold wx. destruct (rd =? 0)%N; [exact H | now apply sequiv_set]. Qed.

Lemma sequiv_mkS u m : RV.s_mem u = m -> sequiv u (RV.mkS (RV.s_regs u) m).
Proof. intros <-. split; reflexivity. Qed.

(** Two writes to one register: the last one wins. *)
Lemma sequiv_setr2 r v w u : sequiv (setr r v (setr r w u)) (setr r v u).
Proof.
  split; [|reflexivity]. intros r'. cbn [RV.s_regs].
  destruct (T.Decidable_eq_register r' r) as [->|N].
  - now rewrite !RVRegs.get_set_same.
  - now rewrite !RVRegs.get_set_other by exact N.
Qed.

Lemma xval_sequiv a t u : sequiv t u -> xval a t = xval a u.
Proof. intros [H _]. unfold xval. destruct (a =? 0)%N; [reflexivity | exact (H (R64 (xreg a)))]. Qed.

(** ** [good] *)

Lemma good_setr r v t : is_data r = true -> r <> R64 T.mip -> good t -> good (setr r v t).
Proof.
  intros Hd Hm [Hc Hmip]. split; cbn [RV.s_regs].
  - intros r' E. rewrite RVRegs.get_set_other by congruence. now apply Hc.
  - rewrite RVRegs.get_set_other by congruence. exact Hmip.
Qed.

Lemma good_wx rd v t : (rd < 32)%N -> good t -> good (wx rd v t).
Proof.
  intros Hd Hg. unfold wx. destruct (N.eqb_spec rd 0); [exact Hg|].
  apply good_setr; [apply xreg_data; lia | apply xreg_not_mip; lia | exact Hg].
Qed.

Lemma good_pre_m s : good s -> good (pre s) /\ get (R64 T.mip) (pre s) = Z_to_bv 64 128.
Proof.
  intros [Hc Hm]. unfold pre. split; [split|].
  - intros r E. cbn [RV.s_regs].
    destruct (T.Decidable_eq_register r (T.R_bool T.minstret_increment)) as [->|N1].
    + rewrite RVRegs.get_set_same. reflexivity.
    + rewrite RVRegs.get_set_other by exact N1.
      rewrite RVRegs.get_set_other by (intros ->; discriminate). now apply Hc.
  - right. rsimp. reflexivity.
  - rsimp. reflexivity.
Qed.

Lemma good_pre_x s : good s -> good (pre_x s) /\ get (R64 T.mip) (pre_x s) = Z_to_bv 64 128.
Proof.
  intros Hg. destruct (good_pre_m s Hg) as [Hp Hm]. unfold pre_x. split.
  - apply good_setr; [reflexivity | discriminate | exact Hp].
  - rsimp. exact Hm.
Qed.

Lemma good_post s : good s -> good (post s).
Proof. intros Hg. unfold post. apply good_setr; [reflexivity | discriminate |]. apply good_setr; [reflexivity | discriminate | exact Hg]. Qed.

(** ** The states around [execute] *)

Lemma pre_x_x s r : (0 < r < 32)%N -> get (R64 (xreg r)) (pre_x s) = get (R64 (xreg r)) s.
Proof. intros Hr. unfold pre_x, pre. rsimp. reflexivity. Qed.
Lemma pre_x_pc s : get (R64 T.PC) (pre_x s) = get (R64 T.PC) s.
Proof. unfold pre_x, pre. rsimp. reflexivity. Qed.
Lemma pre_x_npc s : get (R64 T.nextPC) (pre_x s) = Ops.add_vec_int (get (R64 T.PC) s) 4.
Proof. unfold pre_x, pre. rsimp. reflexivity. Qed.
Lemma pre_x_mem s : RV.s_mem (pre_x s) = RV.s_mem s.
Proof. reflexivity. Qed.

Lemma post_x s r : (0 < r < 32)%N -> get (R64 (xreg r)) (post s) = get (R64 (xreg r)) s.
Proof. intros Hr. unfold post. rsimp. reflexivity. Qed.
Lemma post_pc s : get (R64 T.PC) (post s) = get (R64 T.nextPC) s.
Proof. unfold post. rsimp. reflexivity. Qed.
Lemma post_mem s : RV.s_mem (post s) = RV.s_mem s.
Proof. reflexivity. Qed.

(** ** Words *)

Lemma uns_repr z : 0 <= z < 2 ^ 64 -> bv_unsigned (to_bv (repr z)) = z.
Proof. intros H. rewrite to_bv_unsigned, unsigned_repr_eq, modulus64. now apply Z.mod_small. Qed.

Lemma bv_pc4 (P : SailStdpp.Values.mword 64) p : bv_unsigned P = p -> Ops.add_vec_int P 4 = to_bv (repr (p + 4)).
Proof.
  intros <-. unfold Ops.add_vec_int.
  assert (@SailStdpp.Values.mword_of_int 64 4 = to_bv (repr 4)) as -> by (apply BV.bv_eq; reflexivity).
  rewrite <- (to_bv_of_bv P) at 1. rewrite v_add. apply BV.bv_eq. rewrite !to_bv_unsigned.
  unfold add. rewrite !unsigned_repr_eq, modulus64. now rewrite <- Zplus_mod.
Qed.

Lemma xval_Rst img ms s a : Rst img ms s -> (a < 32)%N -> xval a (pre_x s) = to_bv (rget ms a).
Proof.
  intros HR Ha. unfold xval. destruct (N.eqb_spec a 0) as [->|N].
  - rewrite (rst_x0 _ _ _ HR). apply BV.bv_eq. reflexivity.
  - rewrite pre_x_x by lia. apply (rst_x _ _ _ HR). lia.
Qed.

(** [nextPC] of [pre_x s] is the fall-through address. *)
Lemma pre_x_fall img ms s : Rst img ms s ->
  sequiv (pre_x s) (setr (R64 T.nextPC) (to_bv (repr (pc ms + 4))) (pre_x s)).
Proof.
  intros HR. rewrite <- (bv_pc4 _ _ (rst_pc _ _ _ HR)). unfold pre_x at 2.
  apply sequiv_sym. eapply sequiv_trans; [apply sequiv_setr2|]. unfold pre_x. apply sequiv_refl.
Qed.

(** ** RVM registers *)

Lemma succ_pos_inj a b : N.succ_pos a = N.succ_pos b -> a = b.
Proof. intros E. apply N.succ_inj. rewrite <- !N.succ_pos_spec. now rewrite E. Qed.

Lemma rget_rset p ms bt rd v r : (0 < r)%N ->
  rget (mkRVM p (rset rd v (regs ms)) bt) r = if (r =? rd)%N then v else rget ms r.
Proof.
  intros Hr. unfold rget, rset. cbn [regs]. destruct (N.eqb_spec rd 0) as [->|Nd].
  - replace (r =? 0)%N with false by (symmetry; apply N.eqb_neq; lia). reflexivity.
  - destruct (N.eqb_spec r rd) as [->|N].
    + now rewrite PositiveMap.gss.
    + rewrite PositiveMap.gso; [reflexivity|]. intros E. apply N. now apply succ_pos_inj.
Qed.

Lemma rget_rset0 p ms bt rd v : rget ms 0 = zero -> rget (mkRVM p (rset rd v (regs ms)) bt) 0 = zero.
Proof.
  intros H. unfold rget, rset in *. cbn [regs]. destruct (N.eqb_spec rd 0); [exact H|].
  rewrite PositiveMap.gso; [exact H|]. intros E. apply n. now apply succ_pos_inj.
Qed.

(** ** Memory *)

Lemma zkey_inj a b : zkey a = zkey b -> a = b.
Proof. destruct a, b; cbn; congruence. Qed.

Lemma write_bytes_spec m ad n x a : RV.write_bytes m ad n x a =
  if (ad <=? a) && (a <? ad + Z.of_nat n) then Z_to_bv 8 (x / 2 ^ (8 * (a - ad))) else m a.
Proof.
  revert ad x. induction n as [|n IH]; intros ad x; cbn [RV.write_bytes].
  - destruct (Z.leb_spec ad a), (Z.ltb_spec a (ad + Z.of_nat 0)); cbn [andb]; try lia; reflexivity.
  - destruct (Z.eqb_spec a ad) as [->|N].
    + rewrite Z.leb_refl, (proj2 (Z.ltb_lt _ _)) by lia. cbn [andb].
      now rewrite Z.sub_diag, Z.mul_0_r, Z.pow_0_r, Z.div_1_r.
    + rewrite IH.
      destruct (Z.leb_spec (ad + 1) a), (Z.ltb_spec a (ad + 1 + Z.of_nat n)),
        (Z.leb_spec ad a), (Z.ltb_spec a (ad + Z.of_nat (S n))); cbn [andb]; try lia; try reflexivity.
      f_equal. rewrite Z.div_div by lia. f_equal.
      replace (8 * (a - ad)) with (8 + 8 * (a - (ad + 1))) by lia. rewrite Z.pow_add_r by lia. reflexivity.
Qed.

Lemma find_poke_bytes bs ad n x a :
  PositiveMap.find (zkey a) (poke_bytes bs ad (encode_le n x)) =
  if (ad <=? a) && (a <? ad + Z.of_nat n) then Some (repr (x / 2 ^ (8 * (a - ad)))) else PositiveMap.find (zkey a) bs.
Proof.
  revert bs ad x. induction n as [|n IH]; intros bs ad x; cbn [encode_le poke_bytes].
  - destruct (Z.leb_spec ad a), (Z.ltb_spec a (ad + Z.of_nat 0)); cbn [andb]; try lia; reflexivity.
  - rewrite IH. destruct (Z.eqb_spec a ad) as [->|N].
    + rewrite (proj2 (Z.leb_gt _ _)) by lia. cbn [andb]. rewrite PositiveMap.gss.
      rewrite Z.leb_refl, (proj2 (Z.ltb_lt _ _)) by lia. cbn [andb].
      now rewrite Z.sub_diag, Z.mul_0_r, Z.pow_0_r, Z.div_1_r.
    + rewrite PositiveMap.gso by (intros E; apply N, zkey_inj, E).
      destruct (Z.leb_spec (ad + 1) a), (Z.ltb_spec a (ad + 1 + Z.of_nat n)),
        (Z.leb_spec ad a), (Z.ltb_spec a (ad + Z.of_nat (S n))); cbn [andb]; try lia; try reflexivity.
      do 2 f_equal. rewrite Z.div_div by lia. f_equal.
      replace (8 * (a - ad)) with (8 + 8 * (a - (ad + 1))) by lia. rewrite Z.pow_add_r by lia. reflexivity.
Qed.

Lemma byte8 (q : Z) : Z_to_bv 8 (unsigned (repr q : i8)) = Z_to_bv 8 q.
Proof.
  apply BV.bv_eq. rewrite !BV.Z_to_bv_unsigned, unsigned_repr_eq. change (@modulus 8) with 256.
  unfold BV.bv_wrap, BV.bv_modulus. cbn [Z.of_N]. change (2 ^ 8) with 256. apply Z.mod_mod. lia.
Qed.

Lemma stack_store (m : Z -> bv 8) cm ad x a :
  m a = Z_to_bv 8 (unsigned (byte_at cm a)) ->
  RV.write_bytes m ad 8 x a = Z_to_bv 8 (unsigned (byte_at (poke cm ad 8 x) a)).
Proof.
  intros H. rewrite write_bytes_spec. unfold byte_at, poke at 1. cbn [cm_bytes].
  rewrite find_poke_bytes. destruct (_ && _); [now rewrite byte8 | exact H].
Qed.

Lemma write_bytes_out m ad n x a : a < ad -> RV.write_bytes m ad n x a = m a.
Proof. intros H. rewrite write_bytes_spec. now rewrite (proj2 (Z.leb_gt _ _)) by lia. Qed.

Lemma read_peek (m : Z -> bv 8) cm ad :
  (forall a, ad <= a < ad + 8 -> m a = Z_to_bv 8 (unsigned (byte_at cm a))) ->
  RV.read_bytes m ad 8 = peek cm ad 8.
Proof.
  intros H. unfold peek.
  change (RV.read_bytes m ad 8) with (RV.read_bytes m ad (List.length (map (byte_at cm) (range ad 8)))).
  apply read_bytes_decode. intros j Hj. cbn [List.length map range seq] in Hj.
  do 8 (destruct j as [|j]; [cbn [nth map range seq]; apply H; lia|]). lia.
Qed.

(** ** Images *)

Lemma img_ok_facts img : img_ok img = true ->
  0x80000000 <= img_base img /\ img_base img + 4 * Z.of_nat (List.length (img_code img)) <= img_stk_limit img /\
  img_stk_limit img <= img_stk_top img /\ img_stk_top img <= 0x100000000 /\
  0 <= img_halt img < 2 ^ 64 /\ 0 <= img_oom img < 2 ^ 64.
Proof.
  unfold img_ok; cbv zeta; intros Hok.
  repeat match type of Hok with (_ && _)%bool = true => apply andb_prop in Hok as [Hok ?] end.
  repeat match goal with
    | C : (_ <=? _) = true |- _ => apply Z.leb_le in C
    | C : (_ <? _) = true |- _ => apply Z.ltb_lt in C
    end.
  lia.
Qed.

(** A state that can run has a representable PC. *)
Lemma alive_pc img ms : img_ok img = true -> alive img ms -> 0 <= pc ms < 2 ^ 64.
Proof.
  intros Hok. pose proof (img_ok_facts _ Hok) as F. unfold alive, rvm_step. cbv zeta.
  destruct (Z.eqb_spec (pc ms) (img_halt img)); [lia|].
  destruct (Z.eqb_spec (pc ms) (img_oom img)); [lia|].
  destruct (fetch img (pc ms)) as [i|] eqn:Hf; [|contradiction]. intros _.
  unfold fetch in Hf. destruct ((0 <=? pc ms - img_base img) && ((pc ms - img_base img) mod 4 =? 0))%bool eqn:C;
    [|discriminate].
  apply andb_prop in C as [C1 C2]. apply Z.leb_le in C1. apply Z.eqb_eq in C2.
  assert (Hq : (Z.to_nat ((pc ms - img_base img) / 4) < List.length (img_code img))%nat)
    by (apply nth_error_Some; congruence).
  apply Nat2Z.inj_lt in Hq. rewrite Z2Nat.id in Hq by (apply Z.div_pos; lia).
  Z.to_euclidean_division_equations; lia.
Qed.

(** ** The relation is invariant under [sequiv] *)

Lemma Rst_sequiv img ms s t : sequiv t s -> Rst img ms s -> Rst img ms t.
Proof.
  intros HS HR. pose proof HS as [Hr Hm]. destruct HR. constructor; auto.
  - eapply good_sequiv; eassumption.
  - now rewrite Hr.
  - intros r R. rewrite Hr. auto.
  - intros a A. rewrite Hm. auto.
  - intros a A. rewrite Hm. auto.
Qed.

(** ** Observations *)

Lemma obs_ok img ms s : Rst img ms s ->
  oom_of img s = (pc ms =? img_oom img) /\
  (pc ms = img_halt img -> halt_of img s = Some (to_bv (rget ms 10))) /\
  (pc ms <> img_halt img -> halt_of img s = None).
Proof.
  intros HR. assert (Hpc : pc_of s = pc ms) by exact (rst_pc _ _ _ HR).
  unfold oom_of, halt_of. rewrite Hpc. split; [reflexivity|]. split.
  - intros ->. rewrite Z.eqb_refl. exact (f_equal Some (rst_x _ _ _ HR 10 ltac:(lia))).
  - intros N. apply Z.eqb_neq in N. now rewrite N.
Qed.

(** ** One step *)

(** The RVM instructions' operand facts, from their encodability. *)
Ltac encx E :=
  cbn [rv_encode] in E; unfold reg_ok, in_range in E;
  repeat match type of E with
    | context [if ?b then _ else _] => let H := fresh "C" in destruct b eqn:H; [|discriminate E]
    end;
  repeat match goal with H : (_ && _)%bool = true |- _ => apply andb_prop in H as [? ?] end;
  repeat match goal with
    | C : (_ <? _)%N = true |- _ => apply N.ltb_lt in C
    | C : (_ <=? _) = true |- _ => apply Z.leb_le in C
    end.

Definition installed (img : image) (args : list i64) (s : RV.sstate) : Prop :=
  Rst img (rvm_init img args) s.

Section Step.
  (** [RISCV/SailMem.v]'s [exec_LD], [exec_SD] on any [good] state, up to [sequiv]: [t] is
      [ovl t (mip t)] up to [sequiv]. *)
  Lemma H_LD t rd a off x : good t -> (rd < 32)%N -> (a < 32)%N -> -2048 <= off < 2048 ->
    xval a t = to_bv x ->
    0x80000000 <= unsigned (add x (repr off)) -> unsigned (add x (repr off)) + 8 <= 2 ^ 32 ->
    xequiv (xexec (Riscv.rv64d.execute (ast_of (LD rd a off))) t)
      (XDone Riscv.rv64d.RETIRE_SUCCESS
         (wx rd (Z_to_bv 64 (RV.read_bytes (RV.s_mem t) (unsigned (add x (repr off))) 8)) t)).
  Proof.
    intros Hg Hrd Ha Ho Hx Hl Hh.
    pose proof (ovl_sequiv t _ Hg eq_refl) as Hov.
    eapply xequiv_trans; [apply xexec_sequiv, sequiv_sym, Hov|].
    rewrite (exec_LD t _ rd a off x (good_sequiv _ _ Hov Hg) Hrd Ha Ho
               ltac:(rewrite (xval_sequiv _ _ _ Hov); exact Hx) Hl Hh).
    cbn [xequiv]. split; [reflexivity|]. now apply sequiv_wx.
  Qed.

  Lemma H_SD t s a off x y : good t -> (s < 32)%N -> (a < 32)%N -> -2048 <= off < 2048 ->
    xval a t = to_bv x -> xval s t = to_bv y ->
    0x80000000 <= unsigned (add x (repr off)) -> unsigned (add x (repr off)) + 8 <= 2 ^ 32 ->
    exists m', xequiv (xexec (Riscv.rv64d.execute (ast_of (SD s a off))) t)
                 (XDone Riscv.rv64d.RETIRE_SUCCESS (RV.mkS (RV.s_regs t) m')) /\
      forall b, m' b = RV.write_bytes (RV.s_mem t) (unsigned (add x (repr off))) 8 (unsigned y) b.
  Proof.
    intros Hg Hs Ha Ho Hx Hy Hl Hh.
    pose proof (ovl_sequiv t _ Hg eq_refl) as Hov.
    destruct (exec_SD t _ s a off x y (good_sequiv _ _ Hov Hg) Hs Ha Ho
                ltac:(rewrite (xval_sequiv _ _ _ Hov); exact Hx)
                ltac:(rewrite (xval_sequiv _ _ _ Hov); exact Hy) Hl Hh) as (m' & E & Hm).
    exists m'. split; [|exact Hm].
    eapply xequiv_trans; [apply xexec_sequiv, sequiv_sym, Hov|]. rewrite E.
    cbn [xequiv]. split; [reflexivity|]. split; [apply (proj1 Hov) | reflexivity].
  Qed.

  (** The generic step: [execute] ends, up to [sequiv], in [x_rd := v], [nextPC := t] and
      memory [m2]; the RVM goes to [t] with [x_rd := v] and bytes [bt']. *)
  Lemma step_gen img ms s i rd v t m2 bt s2 :
    Rst img ms s -> fetch img (pc ms) = Some i -> (rd < 32)%N -> 0 <= t < 2 ^ 64 ->
    (forall a, img_stk_limit img <= a < img_stk_top img -> m2 a = Z_to_bv 8 (unsigned (byte_at bt a))) ->
    (forall a, in_code img a -> m2 a = RV.s_mem s a) ->
    sequiv s2 (RV.mkS (RV.s_regs (wx rd (to_bv v) (setr (R64 T.nextPC) (to_bv (repr t)) (pre_x s)))) m2) ->
    xequiv (xexec (Riscv.rv64d.execute (ast_of i)) (pre_x s)) (XDone Riscv.rv64d.RETIRE_SUCCESS s2) ->
    exists s', RV.sail_exec rv_step s = RV.SDone tt s' /\ Rst img (mkRVM t (rset rd v (regs ms)) bt) s'.
  Proof.
    intros HR Hf Hd Ht Hst Hco HS Hx.
    set (s3 := RV.mkS (RV.s_regs (wx rd (to_bv v) (setr (R64 T.nextPC) (to_bv (repr t)) (pre_x s)))) m2).
    pose proof (rst_good _ _ _ HR) as Hg. destruct (good_pre_x s Hg) as [Hgx Hmx].
    destruct (fetch_bytes _ _ _ _ HR Hf) as (w & Ew & Hh & _).
    assert (Hg3 : good s3).
    { destruct (good_wx rd (to_bv v) (setr (R64 T.nextPC) (to_bv (repr t)) (pre_x s)) Hd
        (good_setr (R64 T.nextPC) _ _ eq_refl ltac:(discriminate) Hgx)) as [G1 G2].
      split; assumption. }
    assert (Hm3 : get (R64 T.mip) s3 = Z_to_bv 64 128).
    { unfold s3; cbn [RV.s_regs]. change (get (R64 T.mip) (wx rd (to_bv v) (setr (R64 T.nextPC) (to_bv (repr t)) (pre_x s))) = Z_to_bv 64 128).
      rewrite get_wx_c by (cbn; tauto || lia). rsimp. exact Hmx. }
    pose proof (step_frame s (enc_bits i) (ast_of i) s3 Hg (fetch_ok _ _ _ _ HR Hf)
      (fun u Hu => decode_ok i u (good_sequiv _ _ Hu (good_pre s Hg)) ltac:(congruence) Hh)
      (xequiv_trans _ _ (XDone Riscv.rv64d.RETIRE_SUCCESS s3) Hx (conj eq_refl HS)) Hg3 Hm3) as SF.
    rewrite sail_exec_xexec. destruct (xexec rv_step s) as [[] s'| |]; cbn [xequiv] in SF; try contradiction.
    exists s'. split; [reflexivity|]. destruct SF as [_ SF]. apply (Rst_sequiv _ _ _ _ SF).
    constructor.
    - exact (rst_img _ _ _ HR).
    - now apply good_post.
    - rewrite post_pc. unfold s3. cbn [RV.s_regs].
      change (bv_unsigned (get (R64 T.nextPC) (wx rd (to_bv v) (setr (R64 T.nextPC) (to_bv (repr t)) (pre_x s)))) = t).
      rewrite get_wx_c by (cbn; tauto || lia). rsimp. now apply uns_repr.
    - apply rget_rset0, (rst_x0 _ _ _ HR).
    - intros r Hr. rewrite post_x by exact Hr. unfold s3. cbn [RV.s_regs].
      change (get (R64 (xreg r)) (wx rd (to_bv v) (setr (R64 T.nextPC) (to_bv (repr t)) (pre_x s))) = to_bv (rget (mkRVM t (rset rd v (regs ms)) bt) r)).
      rewrite get_wx_x, rget_rset by lia. destruct (r =? rd)%N; [reflexivity|].
      rsimp. rewrite pre_x_x by exact Hr. exact (rst_x _ _ _ HR r Hr).
    - intros a Ha. exact (Hst a Ha).
    - intros a Ha. cbn [post RV.s_mem s3]. rewrite Hco by exact Ha. exact (rst_code _ _ _ HR a Ha).
  Qed.

  (** Register-writing instructions that fall through. *)
  Lemma step_reg img ms s i rd v :
    Rst img ms s -> fetch img (pc ms) = Some i -> (rd < 32)%N ->
    xequiv (xexec (Riscv.rv64d.execute (ast_of i)) (pre_x s)) (XDone Riscv.rv64d.RETIRE_SUCCESS (wx rd (to_bv v) (pre_x s))) ->
    exists s', RV.sail_exec rv_step s = RV.SDone tt s' /\ Rst img (mkRVM (pc ms + 4) (rset rd v (regs ms)) (bytes ms)) s'.
  Proof.
    intros HR Hf Hd Hx. destruct (fetch_bytes _ _ _ _ HR Hf) as (w & _ & _ & _ & _ & Hlo & Hhi).
    eapply (step_gen img ms s i rd v (pc ms + 4) (RV.s_mem s) (bytes ms) _ HR Hf Hd ltac:(lia)
      (rst_stack _ _ _ HR) (fun _ _ => eq_refl)); [|exact Hx].
    eapply sequiv_trans; [apply sequiv_wx, (pre_x_fall _ _ _ HR)|]. apply sequiv_mkS.
    now rewrite mem_wx.
  Qed.

  Theorem step_ok img ms s ms' : Rst img ms s -> rvm_step img ms = RNext ms' -> alive img ms' ->
    exists s', RV.sail_exec rv_step s = RV.SDone tt s' /\ Rst img ms' s'.
  Proof.
    intros HR Hs Ha.
    pose proof (alive_pc _ _ (rst_img _ _ _ HR) Ha) as Hpc'.
    pose proof (img_ok_facts _ (rst_img _ _ _ HR)) as (F1 & F2 & F3 & F4 & F5 & F6).
    pose proof (rst_good _ _ _ HR) as Hg. destruct (good_pre_x s Hg) as [Hgx Hmx].
    pose proof (ovl_sequiv (pre_x s) _ Hgx Hmx) as Hov.
    pose proof (rst_pc _ _ _ HR) as Hp.
    assert (Hpo : bv_unsigned (get (R64 T.PC) (ovl (pre_x s) (Z_to_bv 64 128))) = pc ms)
      by (rewrite (proj1 Hov), pre_x_pc; exact Hp).
    assert (Hxo : forall a, (a < 32)%N -> xval a (ovl (pre_x s) (Z_to_bv 64 128)) = to_bv (rget ms a))
      by (intros a Ha'; rewrite (xval_sequiv _ _ _ Hov); now apply (xval_Rst img)).
    assert (Hno : get (R64 T.nextPC) (ovl (pre_x s) (Z_to_bv 64 128)) = to_bv (repr (pc ms + 4)))
      by (rewrite (proj1 Hov), pre_x_npc; exact (bv_pc4 _ _ Hp)).
    assert (Hxe : forall ins, xequiv (xexec (Riscv.rv64d.execute ins) (pre_x s))
                                    (xexec (Riscv.rv64d.execute ins) (ovl (pre_x s) (Z_to_bv 64 128))))
      by (intros; apply xexec_sequiv, sequiv_sym, Hov).
    revert Hs Ha Hpc'. unfold rvm_step. cbv zeta.
    destruct (pc ms =? img_halt img); [discriminate|].
    destruct (pc ms =? img_oom img); [discriminate|].
    destruct (fetch img (pc ms)) as [i|] eqn:Hf; [|discriminate].
    destruct (fetch_bytes _ _ _ _ HR Hf) as (w & Ew & Hh & _ & Hal & Hlo & Hhi).
    destruct i as [f rd a b | f rd a imm | rd a off | sr a off | f a b off | rd off | rd a off].
    - (* RR *)
      intros [= <-] _ _. encx Ew. cbn [hint_free] in Hh. apply negb_true_iff, N.eqb_neq in Hh.
      apply (step_reg img ms s _ rd _ HR Hf ltac:(lia)).
      rewrite (exec_RR _ f rd a b (rget ms a) (rget ms b)) by (lia || now apply (xval_Rst img)).
      apply xequiv_refl.
    - (* RI *)
      intros [= <-] _ _. cbn [rv_encode] in Ew. unfold reg_ok in Ew.
      destruct ((rd <? 32)%N && (a <? 32)%N)%bool eqn:C; [|discriminate].
      apply andb_prop in C as [C1 C2]. apply N.ltb_lt in C1, C2.
      assert (Hi : imm12 f imm <> None) by (destruct (imm12 f imm); [discriminate | discriminate Ew]).
      cbn [hint_free] in Hh. apply negb_true_iff, N.eqb_neq in Hh.
      apply (step_reg img ms s _ rd _ HR Hf ltac:(lia)).
      rewrite (exec_RI _ f rd a (rget ms a) imm) by (lia || assumption || now apply (xval_Rst img)).
      apply xequiv_refl.
    - (* LD *)
      set (ad := unsigned (add (rget ms a) (repr off))).
      unfold in_stack. destruct ((img_stk_limit img <=? ad) && (ad + 8 <=? img_stk_top img))%bool eqn:C;
        [|discriminate]. apply andb_prop in C as [C1 C2]. apply Z.leb_le in C1, C2.
      intros [= <-] _ _. encx Ew.
      apply (step_reg img ms s _ rd _ HR Hf ltac:(lia)).
      eapply xequiv_trans;
        [apply (H_LD _ rd a off (rget ms a)); first [exact Hgx | lia | now apply (xval_Rst img)] |].
      cbn [xequiv]. split; [reflexivity|]. fold ad. rewrite pre_x_mem, to_bv_repr.
      rewrite (read_peek _ (bytes ms)) by (intros; apply (rst_stack _ _ _ HR); lia).
      apply sequiv_refl.
    - (* SD *)
      set (ad := unsigned (add (rget ms a) (repr off))).
      unfold in_stack. destruct ((img_stk_limit img <=? ad) && (ad + 8 <=? img_stk_top img))%bool eqn:C;
        [|discriminate]. apply andb_prop in C as [C1 C2]. apply Z.leb_le in C1, C2.
      intros [= <-] _ _. encx Ew.
      destruct (H_SD (pre_x s) sr a off (rget ms a) (rget ms sr)) as (m' & Hx & Hm');
        try first [exact Hgx | lia | now apply (xval_Rst img)].
      eapply (step_gen img ms s _ 0 zero (pc ms + 4) m' _ _ HR Hf ltac:(lia) ltac:(lia)).
      4: exact Hx.
      + intros b Hb. rewrite Hm'. apply stack_store. rewrite pre_x_mem. apply (rst_stack _ _ _ HR); lia.
      + intros b Hb. unfold in_code in Hb. rewrite Hm', write_bytes_out by lia. reflexivity.
      + apply sequiv_mem. exact (pre_x_fall _ _ _ HR).
    - (* BR *)
      intros [= <-] _ Hpc'. encx Ew.
      eapply (step_gen img ms s _ 0 zero _ (RV.s_mem s) (bytes ms)
               (if br_sem f (rget ms a) (rget ms b)
                then setr (R64 T.nextPC) (to_bv (repr (pc ms + off))) (ovl (pre_x s) (Z_to_bv 64 128))
                else ovl (pre_x s) (Z_to_bv 64 128)) HR Hf ltac:(lia) Hpc' (rst_stack _ _ _ HR) (fun _ _ => eq_refl)).
      + destruct (br_sem f (rget ms a) (rget ms b)); cbn [wx N.eqb].
        * eapply sequiv_trans; [apply sequiv_set, Hov|]. apply sequiv_mkS. reflexivity.
        * eapply sequiv_trans; [exact Hov|]. eapply sequiv_trans; [exact (pre_x_fall _ _ _ HR)|].
          apply sequiv_mkS. reflexivity.
      + eapply xequiv_trans; [apply Hxe|].
        rewrite (exec_BR _ _ f a b off (rget ms a) (rget ms b) (pc ms))
          by first [lia | assumption | apply Hxo; lia | Z.to_euclidean_division_equations; lia].
        apply xequiv_refl.
    - (* JAL *)
      intros [= <-] _ Hpc'. encx Ew.
      eapply (step_gen img ms s _ rd _ _ (RV.s_mem s) (bytes ms) _ HR Hf ltac:(lia) Hpc'
               (rst_stack _ _ _ HR) (fun _ _ => eq_refl)).
      2: { eapply xequiv_trans; [apply Hxe|].
        rewrite (exec_JAL _ _ rd off (pc ms))
          by first [lia | assumption | Z.to_euclidean_division_equations; lia].
        rewrite Hno. apply xequiv_refl. }
      eapply sequiv_trans; [apply sequiv_wx, sequiv_set, Hov|]. apply sequiv_mkS. now rewrite mem_wx.
    - (* JALR *)
      intros [= <-] _ Hpc'. encx Ew.
      eapply (step_gen img ms s _ rd _ _ (RV.s_mem s) (bytes ms) _ HR Hf ltac:(lia) Hpc'
               (rst_stack _ _ _ HR) (fun _ _ => eq_refl)).
      2: { eapply xequiv_trans; [apply Hxe|].
        rewrite (exec_JALR _ _ rd a off (rget ms a)) by first [lia | apply Hxo; lia].
        rewrite Hno. apply xequiv_refl. }
      eapply sequiv_trans; [apply sequiv_wx, sequiv_set, Hov|]. apply sequiv_mkS. now rewrite mem_wx.
  Qed.

  (** [Correctness.v], [P18_sail]. *)
  Theorem rvm_refines_sail : forall img args s, installed img args s ->
    ruttc cut_src (sum_pred1 FF1 cut_oom) FF4 FF6 (fun v w => to_bv v = w)
      (rvm img args) (RV.sail_machine rv_step (halt_of img) (oom_of img) s).
  Proof.
    intros img args s H. exact (machine_refines img (Rst img) (obs_ok img) (step_ok img) _ _ H).
  Qed.
End Step.

(** ** Boot: [rv_init] installs every image that satisfies [img_ok] *)

(* Decisions that produce [left]/[right] before touching any equality proof, so that
   [vm_compute] reaches the constructor: stdpp's and [decide equality]'s rewrite first, and
   the proofs they rewrite with are opaque. *)
Definition leq_dec {A} (D : stdpp.base.EqDecision A) : forall l l' : list A, {l = l'} + {l <> l'}.
Proof.
  fix IH 1. intros [|x k] [|y k'].
  - left; reflexivity.
  - right; discriminate.
  - right; discriminate.
  - destruct (D x y) as [E|N]; [|right; intros H; injection H; auto].
    destruct (IH k k') as [E'|N']; [left; now rewrite E, E' | right; intros H; injection H; auto].
Defined.

Definition opt_eq_dec {A} (D : stdpp.base.EqDecision A) : stdpp.base.EqDecision (option A).
Proof.
  intros [x|] [y|].
  - destruct (D x y) as [E|N]; [left; now rewrite E | right; intros H; injection H; auto].
  - right; discriminate.
  - right; discriminate.
  - left; reflexivity.
Defined.

Definition vec_eq_dec {A} (D : stdpp.base.EqDecision A) (n : Z) : stdpp.base.EqDecision (SailStdpp.Values.vec A n).
Proof.
  intros [l p] [l' p']. destruct (leq_dec D l l') as [E|N].
  - left. subst l'. f_equal. apply UIP_dec, Nat.eq_dec.
  - right. intros H. apply N. exact (f_equal (@projT1 _ _) H).
Defined.

(** Decidable equality of the value of each register. *)
Definition tor_eqdec (r : T.register) : stdpp.base.EqDecision (T.type_of_register r).
Proof.
  destruct r; cbn; try typeclasses eauto.
  - exact T.Decidable_eq_HartState.
  - exact T.Decidable_eq_Privilege.
  - exact (leq_dec T.Decidable_eq_PMA_Region).
  - exact (vec_eq_dec _ 32).
  - exact (vec_eq_dec _ 64).
  - exact (vec_eq_dec _ 64).
  - exact (vec_eq_dec (opt_eq_dec T.Decidable_eq_TLB_Entry) (2 ^ 6)).
Defined.

Definition reg_eqb (r : T.register) (x y : T.type_of_register r) : bool :=
  if tor_eqdec r x y then true else false.

(** Every control register of [rs] holds its value in [rs_boot]. *)
Definition ctrl_ok (rs : T.regstate) : bool :=
  forallb (fun nr => is_data (snd nr) || reg_eqb (snd nr) (RVRegs.reg_get (snd nr) rs) (RVRegs.reg_get (snd nr) rs_boot))
    T.register_list.

Definition reg_in (r : T.register) : bool :=
  existsb (fun nr => if T.Decidable_eq_register r (snd nr) then true else false) T.register_list.

Lemma reg_in_all r : reg_in r = true.
Proof. destruct r as [r|r|r|r|r|r|r|r|r|r|r|r|r|r|r|r|r|r|r|r]; destruct r; vm_compute; reflexivity. Qed.

Lemma ctrl_ok_sound rs : ctrl_ok rs = true ->
  forall r, is_data r = false -> RVRegs.reg_get r rs = RVRegs.reg_get r rs_boot.
Proof.
  intros H r Hd. destruct (proj1 (existsb_exists _ _) (reg_in_all r)) as ([n r'] & Hin & E). cbn [snd] in E.
  destruct (T.Decidable_eq_register r r') as [<-|]; [|discriminate].
  pose proof (proj1 (forallb_forall _ _) H _ Hin) as Hc. cbn [snd] in Hc. rewrite Hd in Hc.
  unfold reg_eqb in Hc. cbn [orb] in Hc. destruct (tor_eqdec r _ _); [assumption | discriminate].
Qed.

(** The x-registers after the boot: [sp], the arguments in [a0..a7], zero elsewhere. *)
Definition boot_x (spw : bv 64) (args : list (bv 64)) (r : N) : bv 64 :=
  if (r =? 2)%N then spw
  else if ((10 <=? r) && (r <? 18))%N then nth (N.to_nat (r - 10)) args (Z_to_bv 64 0)
  else Z_to_bv 64 0.

(** A conjunction over a list: [vm_compute] turns it into equations closed by [split]. *)
Fixpoint all_of {A} (P : A -> Prop) (l : list A) : Prop :=
  match l with [] => True | x :: l => P x /\ all_of P l end.

Lemma all_of_in {A} (P : A -> Prop) l : all_of P l -> forall x, In x l -> P x.
Proof. induction l as [|y l IH]; cbn; [tauto|]. intros [H1 H2] x [<-|Hx]; auto. Qed.

(** What the boot leaves, on any memory [m]: [m] itself, the control registers of [rs_boot],
    no pending interrupt, and the reset vector, [sp] and the arguments in their registers. *)
Definition boot_post (pc sp : Z) (args : list (bv 64)) (m : Z -> bv 8) : Prop :=
  match RV.sail_exec (Boot.boot pc sp args) (RV.mkS T.init_regstate m) with
  | RV.SDone _ s =>
      RV.s_mem s = m /\ ctrl_ok (RV.s_regs s) = true /\ bv_unsigned (get (R64 T.mip) s) = 0 /\
      bv_unsigned (get (R64 T.PC) s) = bv_unsigned (Boot.w64 pc) /\
      all_of (fun r => bv_unsigned (get (R64 (xreg r)) s) = bv_unsigned (boot_x (Boot.w64 sp) args r))
        (map N.of_nat (seq 1 31))
  | RV.SErr _ => False
  end.

(** By computation, for each number of arguments. The two words are abstracted first:
    [vm_compute] does not terminate on [Boot.w64 z] for a variable [z]. *)
Lemma boot_post_ok pc sp args m : boot_post pc sp args m.
Proof.
  unfold boot_post, Boot.boot. generalize (Boot.w64 pc) (Boot.w64 sp). intros pcw spw.
  do 8 (destruct args as [|? args]; [vm_compute; repeat split|]).
  vm_compute; repeat split.
Qed.

Lemma w64_repr z : Boot.w64 z = to_bv (repr z).
Proof. rewrite to_bv_repr. reflexivity. Qed.

Lemma rvm_init_x0 img args : rget (rvm_init img args) 0 = zero.
Proof. do 8 (destruct args as [|? args]; [reflexivity|]). reflexivity. Qed.

Lemma rvm_init_x img args r : (0 < r < 32)%N ->
  to_bv (rget (rvm_init img args) r) = boot_x (to_bv (repr (img_stk_top img))) (map to_bv args) r.
Proof.
  intros Hr. assert (H : (r < 32)%N) by lia.
  do 8 (destruct args as [|? args]; [case32 r H; try lia; reflexivity|]).
  case32 r H; try lia; reflexivity.
Qed.

Lemma img_bytes_length img : (List.length (img_bytes img) <= 4 * List.length (img_code img))%nat.
Proof.
  unfold img_bytes. induction (img_code img) as [|i l IH]; cbn [flat_map List.length]; [lia|].
  rewrite length_app. assert (List.length (word_bytes i) <= 4)%nat; [|lia].
  unfold word_bytes. destruct (rv_encode i); cbn; lia.
Qed.

(** Outside the code the loaded memory is zero. *)
Lemma mem_of_image_out img a : img_base img + 4 * Z.of_nat (List.length (img_code img)) <= a ->
  mem_of_image img a = Z_to_bv 8 0.
Proof.
  intros H. unfold mem_of_image. cbv zeta. pose proof (img_bytes_length img). rewrite length_map.
  replace ((0 <=? a - img_base img) && (a - img_base img <? Z.of_nat (List.length (img_bytes img))))%bool with false;
    [reflexivity|].
  symmetry. apply andb_false_iff. right. apply Z.ltb_ge. lia.
Qed.

Lemma rv_init_installed img args : img_ok img = true -> installed img args (rv_init img (map to_bv args)).
Proof.
  intros Hok. pose proof (img_ok_facts _ Hok) as (F1 & F2 & F3 & F4 & _).
  pose proof (boot_post_ok (img_base img) (img_stk_top img) (map to_bv args) (mem_of_image img)) as B.
  unfold installed, rv_init. cbv zeta. unfold boot_post in B.
  destruct (RV.sail_exec _ _) as [[] s|]; [|contradiction].
  destruct B as (Hm & Hc & Hmip & Hpc & Hx).
  constructor.
  - exact Hok.
  - split; [exact (ctrl_ok_sound _ Hc)|]. left. apply BV.bv_eq. rewrite Hmip. reflexivity.
  - rewrite Hpc, w64_repr, to_bv_unsigned, unsigned_repr_eq, modulus64. cbn [pc rvm_init].
    apply Z.mod_small. lia.
  - apply rvm_init_x0.
  - intros r Hr. rewrite rvm_init_x by exact Hr. rewrite <- w64_repr. apply BV.bv_eq.
    refine (all_of_in _ _ Hx r _). apply in_map_iff. exists (N.to_nat r).
    split; [apply N2Nat.id | apply in_seq; lia].
  - intros a Ha. rewrite Hm, mem_of_image_out by lia. unfold byte_at. cbn [bytes rvm_init cmem_empty cm_bytes].
    rewrite PositiveMap.gempty. reflexivity.
  - intros a _. now rewrite Hm.
Qed.
