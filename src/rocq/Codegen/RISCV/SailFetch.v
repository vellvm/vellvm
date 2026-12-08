(** * P18, instruction fetch.
    - Byte round trip: Sail's [from_bytes_le n (bytes_of_bv (Z_to_bv (8n) x))] is
      [Z_to_bv (8n) x] ([from_bytes_le_1/2/4/8]); built from [upd_byte] (one byte-slice update
      of a prefix) and [upd_full] (a whole-width update).
    - [xexec_fetch]: Sail's [fetch] on a [good] state with an aligned in-RAM PC returns the
      little-endian word at PC (not compressed: its low bits are [11]).
    - [fetch_ok], [fetch_decode_ok]: the fetch/decode premises of [step_frame]. *)

From Stdlib Require Import ZArith NArith List String Bool Lia.
From Ltac2 Require Ltac2.
From stdpp Require bitvector.definitions.
Require Riscv.rv64d_types Riscv.rv64d.
From Vellvm Require Import Numeric.Integers.
From Vellvm.Codegen Require Import Sem.Word RISCV.Instr RISCV.Machine Emit.Image
  Sail.Run RISCV.SailInst RISCV.SailExec RISCV.SailRegs RISCV.SailDecide RISCV.SailDecode RISCV.SailExecOk.
Module MW := SailStdpp.MachineWord.MachineWord.
Import stdpp.bitvector.definitions.
Open Scope Z_scope.

(** ** Byte round trip *)

Lemma testbit_mod_pow2 (x n k : Z) : 0 <= n -> 0 <= k -> Z.testbit (x mod 2 ^ n)%Z k = (k <? n) && Z.testbit x k.
Proof.
  intros Hn Hk. destruct (Z.ltb_spec k n).
  - now rewrite Z.mod_pow2_bits_low.
  - now rewrite Z.mod_pow2_bits_high by lia.
Qed.

Lemma upd_byte (m i : N) (k x : Z) : k = Z.of_N i -> (i + 8 <= m)%N ->
  MW.update_slice (Z_to_bv m (x mod 2 ^ k)) i (bv_extract i 8 (Z_to_bv m x)) = Z_to_bv m (x mod 2 ^ (k + 8)).
Proof.
  intros -> Hm. apply bv_eq. unfold MW.update_slice, MW.slice.
  rewrite !bv_concat_unsigned by lia. rewrite !bv_extract_unsigned, !Z_to_bv_unsigned.
  unfold bv_wrap, bv_modulus.
  apply Z.bits_inj'; intros j Hj.
  repeat first [ rewrite Z.lor_spec | rewrite testbit_mod_pow2 by lia | rewrite Z.shiftr_spec by lia
    | match goal with |- context [Z.testbit (Z.shiftl ?a ?n) j] =>
        let H := fresh in destruct (Z.ltb_spec j n) as [H|H];
        [rewrite (Z.shiftl_spec_low a n j H) | rewrite (Z.shiftl_spec a n j) by lia] end ].
  rewrite ?Z.sub_add, ?Z.add_0_r.
  all: try (replace (j - Z.of_N (i + 8) + Z.of_N (i + 8)) with j by lia).
  all: try (replace (j - Z.of_N i + Z.of_N i) with j by lia).
  all: try (rewrite Z.testbit_neg_r by lia).
  all: repeat match goal with |- context [?a <? ?b] => destruct (Z.ltb_spec a b) end;
    cbn; rewrite ?andb_false_r, ?orb_false_r; try lia; try reflexivity.
Qed.

Lemma upd_full (m : N) (w0 v : bv m) : MW.update_slice w0 0 v = v.
Proof.
  apply bv_eq. unfold MW.update_slice, MW.slice.
  rewrite !bv_concat_unsigned by lia. rewrite !bv_extract_unsigned.
  unfold bv_wrap, bv_modulus. replace (m - m - 0)%N with 0%N by lia. cbn [Z.of_N].
  rewrite Z.pow_0_r, !Z.mod_1_r, Z.shiftl_0_l, Z.lor_0_l, Z.shiftl_0_r, Z.lor_0_r. reflexivity.
Qed.

Lemma Z_to_bv_mod (m : N) (x : Z) : Z_to_bv m (x mod 2 ^ Z.of_N m) = Z_to_bv m x.
Proof. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. apply Zmod_mod. Qed.

Import Riscv.rv64d_types.Defs.

Import Riscv.rv64d_types.Defs.
Ltac fbl := intros;
  cbv - [Z_to_bv bv_extract MW.update_slice];
  match goal with |- _ = Z_to_bv ?m ?x => replace (bv_0 m) with (Z_to_bv m (x mod 2 ^ 0))
      by (apply bv_eq; rewrite Z_to_bv_unsigned, Z.pow_0_r, Z.mod_1_r; reflexivity) end;
  repeat (rewrite upd_byte by (reflexivity || lia));
  apply bv_eq; rewrite !Z_to_bv_unsigned; unfold bv_wrap, bv_modulus; cbn [Z.add Z.of_N];
  apply Zmod_mod.

Lemma from_bytes_le_1 x : Riscv.rv64d.from_bytes_le 1 (bytes_of_bv (n := 1) (Z_to_bv 8 x)) = Z_to_bv 8 x.
Proof. fbl. Qed.
Lemma from_bytes_le_2 x : Riscv.rv64d.from_bytes_le 2 (bytes_of_bv (n := 2) (Z_to_bv 16 x)) = Z_to_bv 16 x.
Proof. fbl. Qed.
Lemma from_bytes_le_4 x : Riscv.rv64d.from_bytes_le 4 (bytes_of_bv (n := 4) (Z_to_bv 32 x)) = Z_to_bv 32 x.
Proof. fbl. Qed.
Lemma from_bytes_le_8 x : Riscv.rv64d.from_bytes_le 8 (bytes_of_bv (n := 8) (Z_to_bv 64 x)) = Z_to_bv 64 x.
Proof. fbl. Qed.

(** ** Fetch on a state *)

Ltac xspec ::= first [ rewrite xexec_pmpCheck by assumption | rewrite xexec_rX by lia | rewrite xexec_wX by lia ].
Ltac2 Set XRun.stops as old := fun () => reference:(Riscv.rv64d.pmpCheck) :: old ().
Lemma xexec_fetch t w : good t ->
  bv_unsigned (get (R64 T.PC) t) mod 4 = 0 -> 0x80000000 <= bv_unsigned (get (R64 T.PC) t) ->
  bv_unsigned (get (R64 T.PC) t) + 4 <= 2 ^ 32 ->
  RV.read_bytes (RV.s_mem t) (bv_unsigned (get (R64 T.PC) t)) 4 = w -> w mod 4 = 3 -> 0 <= w < 2 ^ 32 ->
  xexec (Riscv.rv64d.fetch tt) t = XDone (T.F_Base (Z_to_bv 32 w)) t.
Proof.
intros Hg Ha1 Ha2 Ha3 Hw Hw3 Hwr.
xrun_split.
match goal with |- XDone (if rv64d.isRVC (Operators_mwords.subrange_vec_dec ?W 15 0) then _ else _) _ = _ =>
  assert (EW : W = Z_to_bv 32 w) end.
{ match goal with |- context [Operators_mwords.add_vec_int ?A ?k] =>
    assert (EA : Operators_mwords.add_vec_int A k = get (R64 T.PC) t); [|rewrite EA] end.
  { apply stdpp.bitvector.definitions.bv_eq; xdec_atoms; xnorm_goal.
    cbn [rv64d.bits_of_physaddr rv64d.bits_of_virtaddr].
    unfold rv64d.zero_extend', Operators_mwords.zero_extend, Operators_mwords.extz_vec, MW.zero_extend.
    rewrite bv_zero_extend_unsigned by lia.
    rewrite Z.mul_0_l, Z.mod_0_l, Z.add_0_r by lia. apply Z.mod_small.
    match goal with |- context [Run.bv_unsigned ?x] => pose proof (bv_unsigned_range x) as R end.
    cbn in R. lia. }
  change (N.to_nat 4) with 4%nat. match goal with |- context [RV.read_bytes ?m ?a ?n] => replace (RV.read_bytes m a n) with w by (rewrite <- Hw; reflexivity) end.
  cbv - [Z_to_bv bv_extract MW.update_slice].
  replace (bv_0 32) with (Z_to_bv 32 (w mod 2 ^ 0)) at 2
    by (apply bv_eq; rewrite Z_to_bv_unsigned, Z.pow_0_r, Z.mod_1_r; reflexivity).
  repeat (rewrite upd_byte by (reflexivity || lia)).
  rewrite upd_full. exact (Z_to_bv_mod 32 w). }
rewrite EW.
match goal with |- XDone (if ?c then _ else _) _ = _ => replace c with false; [reflexivity|] end.
symmetry. unfold rv64d.isRVC. clear EW. xdec.
Qed.

(** ** Fetch and decode for an RVM instruction *)

Lemma rv_encode_low i w : rv_encode i = Some w -> w mod 4 = 3.
Proof.
  destruct i; [destruct f..| | |destruct f| |]; intros E; xenc E; Z.to_euclidean_division_equations; lia.
Qed.

Lemma good_pre s : good s -> good (pre s).
Proof.
  intros [Hc _]. split.
  - intros r E. unfold pre. cbn [RV.s_regs].
    destruct (T.Decidable_eq_register r (T.R_bool T.minstret_increment)) as [->|N1].
    + rewrite RVRegs.get_set_same. vm_compute. reflexivity.
    + rewrite RVRegs.get_set_other by exact N1.
      destruct (T.Decidable_eq_register r (R64 T.mip)) as [->|N2]; [discriminate E|].
      rewrite RVRegs.get_set_other by exact N2. now apply Hc.
  - right. unfold pre. cbn [RV.s_regs].
    rewrite RVRegs.get_set_other by discriminate. now rewrite RVRegs.get_set_same.
Qed.

Lemma fetch_ok img ms s i : Rst img ms s -> fetch img (pc ms) = Some i ->
  forall t, sequiv t (pre s) -> xexec (Riscv.rv64d.fetch tt) t = XDone (T.F_Base (enc_bits i)) t.
Proof.
  intros HR Hf t [Hr Hm].
  destruct (fetch_bytes _ _ _ _ HR Hf) as (w & Ew & _ & Hw & A1 & A2 & A3).
  assert (Hpc : get (R64 T.PC) t = get (R64 T.PC) s).
  { rewrite Hr. unfold pre. cbn [RV.s_regs]. rewrite !RVRegs.get_set_other by discriminate. reflexivity. }
  pose proof (rst_pc _ _ _ HR) as Hp. rewrite <- Hpc in Hp.
  unfold enc_bits. rewrite Ew.
  apply xexec_fetch.
  - eapply good_sequiv; [split; eassumption | apply good_pre, (rst_good _ _ _ HR)].
  - lia.
  - lia.
  - lia.
  - rewrite Hp, Hm. exact Hw.
  - exact (rv_encode_low _ _ Ew).
  - exact (rv_encode_range _ _ Ew).
Qed.

Lemma fetch_decode_ok img ms s i : Rst img ms s -> fetch img (pc ms) = Some i ->
  (forall t, sequiv t (pre s) -> xexec (Riscv.rv64d.fetch tt) t = XDone (T.F_Base (enc_bits i)) t) /\
  (forall t, sequiv t (pre s) -> xexec (Riscv.rv64d.ext_decode (enc_bits i)) t = XDone (ast_of i) t).
Proof.
  intros HR Hf. split; [exact (fetch_ok _ _ _ _ HR Hf)|].
  intros t Ht. destruct (fetch_bytes _ _ _ _ HR Hf) as (w & Ew & Hh & _).
  apply decode_ok; [|congruence|exact Hh].
  eapply good_sequiv; [exact Ht | apply good_pre, (rst_good _ _ _ HR)].
Qed.
