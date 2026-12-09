(** * The RVM against Sail RV64, loads and stores: Sail's [LOAD]/[STORE] against RVM's
    [LOAD]/[STORE] of 1, 2, 4 or 8 bytes ([exec_LOAD], [exec_STORE]).

    RVM accepts any address in the stack, so misaligned accesses are covered. In machine mode
    with the boot PMAs (RAM [0x80000000, 2^32), misaligned-atomicity granule 2^4 bytes, no
    misaligned exceptions), Sail performs one access when the address is aligned or the
    access stays in a 16-byte granule, and otherwise splits it into accesses of [2^k] bytes,
    [k = ctz addr] capped by the width. Each case is run symbolically ([xrun_split]); the
    address tests are decided from [ad mod 16]. *)

From Stdlib Require Import ZArith NArith List String Bool Lia.
From Ltac2 Require Ltac2.
From stdpp Require bitvector.definitions.
Require Riscv.rv64d_types Riscv.rv64d.
From Vellvm Require Import Numeric.Integers.
From Vellvm.Codegen Require Import RISCV.SailInst RISCV.Instr RISCV.SailBridge RISCV.SailExec
  RISCV.SailRegs RISCV.SailExecOk RISCV.SailDecide RISCV.SailDecode RISCV.SailFetch.
Import ListNotations.
Module BVD := stdpp.bitvector.definitions.
Open Scope Z_scope.
Set Printing Width 200. Set Printing Depth 20.

Definition pma_regs := Eval vm_compute in T.list_PMA_Region_s rs_boot T.pma_regions.
Ltac ctz_tac := intros H; unfold Ops.count_trailing_zeros, SailStdpp.Values.foreach_Z_down;
  lazy -[Ops.eq_vec Ops.access_vec_dec SailStdpp.Values.mword_of_int];
  rewrite ?eq_vec_Z; xdec_atoms;
  repeat match goal with |- context [Z.eqb ?a ?o] =>
    first [ let E := fresh in assert (E : a = o) by (Z.to_euclidean_division_equations; lia); rewrite (proj2 (Z.eqb_eq a o) E); clear E
          | let E := fresh in assert (E : a <> o) by (Z.to_euclidean_division_equations; lia); first [rewrite (proj2 (Z.eqb_eq a o) E) | rewrite (proj2 (Z.eqb_neq a o) E)]; clear E ] end;
  cbn; reflexivity.
Lemma ctz0 (x : SailStdpp.Values.mword 64) : bv_unsigned x mod 2 = 1 -> Ops.count_trailing_zeros x = 0.
Proof. ctz_tac. Qed.
Lemma ctz1 (x : SailStdpp.Values.mword 64) : bv_unsigned x mod 4 = 2 -> Ops.count_trailing_zeros x = 1.
Proof. ctz_tac. Qed.
Lemma ctz2 (x : SailStdpp.Values.mword 64) : bv_unsigned x mod 8 = 4 -> Ops.count_trailing_zeros x = 2.
Proof. ctz_tac. Qed.
Lemma and_mask (a M : SailStdpp.Values.mword 64) : bv_unsigned M = 2^64 - 16 -> bv_unsigned (Ops.and_vec a M) = bv_unsigned a / 16 * 16.
Proof.
  intros HM. unfold Ops.and_vec, Ops.word_binop, MW.and.
  rewrite stdpp.bitvector.definitions.bv_and_unsigned, HM.
  pose proof (bv_unsigned_range a) as Ha. change (Z.of_N _) with 64 in Ha.
  change (2 ^ 64 - 16) with (Z.land (Z.ones 64) (Z.lnot (Z.ones 4))).
  rewrite Z.land_assoc, Z.land_ones by lia. rewrite Z.mod_small by lia.
  rewrite <- Z.ldiff_land, Z.ldiff_ones_r by lia. rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia. reflexivity.
Qed.
Lemma and_mask12 (a M : SailStdpp.Values.mword 64) : bv_unsigned M = 2^64 - 4096 -> bv_unsigned (Ops.and_vec a M) = bv_unsigned a / 4096 * 4096.
Proof.
  intros HM. unfold Ops.and_vec, Ops.word_binop, MW.and.
  rewrite stdpp.bitvector.definitions.bv_and_unsigned, HM.
  pose proof (bv_unsigned_range a) as Ha. change (Z.of_N _) with 64 in Ha.
  change (2 ^ 64 - 4096) with (Z.land (Z.ones 64) (Z.lnot (Z.ones 12))).
  rewrite Z.land_assoc, Z.land_ones by lia. rewrite Z.mod_small by lia.
  rewrite <- Z.ldiff_land, Z.ldiff_ones_r by lia. rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia. reflexivity.
Qed.
Ltac xand := rewrite ?eq_vec_Z; unfold Ops.sub_vec_int;
  repeat first [ rewrite and_mask by (vm_compute; reflexivity) | rewrite and_mask12 by (vm_compute; reflexivity) ].



Ltac xmag := unfold Riscv.rv64d.within_pma_mag;
  repeat match goal with |- context [Riscv.rv64d.mag_of_pma ?p ?v] =>
    let r := eval vm_compute in (Riscv.rv64d.mag_of_pma p v) in change (Riscv.rv64d.mag_of_pma p v) with r end;
  unfold Riscv.rv64d.allowed_misaligned, Riscv.rv64d.access_within;
  cbn -[Ops.eq_vec Ops.subrange_vec_dec Ops.access_vec_dec Ops.concat_vec bv_unsigned MW.N_to_word Z.eqb Z.leb Z.ltb Z.modulo Z.div Z.rem Z.quot
        Ops.uint Ops.add_vec_int Ops.add_vec Ops.sub_vec Riscv.rv64d.zero_extend' RVRegs.reg_get Ops.and_vec Ops.not_vec Ops.count_trailing_zeros];
  rewrite ?eq_vec_Z; repeat (rewrite and_mask by (vm_compute; reflexivity)).
Ltac xgen := repeat match goal with
  | |- context [@SailStdpp.Instances.generic_eq ?T ?a ?b ?d] => let v := eval vm_compute in (@SailStdpp.Instances.generic_eq T a b d) in change (@SailStdpp.Instances.generic_eq T a b d) with v
  | |- context [@SailStdpp.Instances.generic_neq ?T ?a ?b ?d] => let v := eval vm_compute in (@SailStdpp.Instances.generic_neq T a b d) in change (@SailStdpp.Instances.generic_neq T a b d) with v
  | |- context [SailStdpp.Values.pow2 ?a] => tryif (match a with context [?x] => is_var x end) then fail else
      let v := eval vm_compute in (SailStdpp.Values.pow2 a) in change (SailStdpp.Values.pow2 a) with v
  end.
Ltac xclosed1 := match goal with |- context [xexec ?m _] => match m with
  | context [?t] =>
      lazymatch t with Z.leb _ _ => idtac | Z.eqb _ _ => idtac | Z.ltb _ _ => idtac | Riscv.rv64d.mag_of_pma _ _ => idtac | Ops.count_trailing_zeros _ => idtac | SailStdpp.Values.pow2 _ => idtac
      | @SailStdpp.Instances.generic_eq _ _ _ _ => idtac | @SailStdpp.Instances.generic_neq _ _ _ _ => idtac end;
      tryif (match t with context [?x] => is_var x end) then fail else
      let v := eval vm_compute in t in change t with v
  end end.
Ltac xclosed := progress (repeat xclosed1).
Ltac xside := xgen; xdec_pre; xz.
Ltac xctz := repeat match goal with |- context [Ops.count_trailing_zeros ?x] =>
  first [ rewrite (ctz0 x) by xside | rewrite (ctz1 x) by xside | rewrite (ctz2 x) by xside ] end.
Lemma pma_ram L P w : L = pma_regs -> w = 8 -> 0x80000000 <= bv_unsigned (Riscv.rv64d.bits_of_physaddr P) -> bv_unsigned (Riscv.rv64d.bits_of_physaddr P) + 8 <= 2 ^ 32 ->
  Riscv.rv64d.matching_pma_region L P w = nth_error pma_regs 2.
Proof.
  intros -> -> H1 H2. destruct P as [p]. cbn in H1, H2. unfold Riscv.rv64d.matching_pma_region. cbn [Riscv.rv64d.bits_of_physaddr].
  unfold pma_regs, Riscv.rv64d.matching_pma_region_bits_range, Riscv.rv64d.range_subset, Riscv.rv64d.zopz0zIzJ_u.
  cbn -[bv_unsigned Z.leb Ops.add_vec Ops.sub_vec Ops.uint Riscv.rv64d.zero_extend' Riscv.rv64d.to_bits].
  repeat (match goal with |- context [if ?c then _ else _] => xcase_bool c; cbn iota end).
  reflexivity.
Qed.
Lemma xexec_mmio_r t P w : good t -> 0x80000000 <= bv_unsigned (Riscv.rv64d.bits_of_physaddr P) ->
  bv_unsigned (Riscv.rv64d.bits_of_physaddr P) + w <= 2 ^ 32 -> 1 <= w <= 8 ->
  xexec (Riscv.rv64d.within_mmio_readable P w) t = XDone false t.
Proof.
  intros Hg H1 H2 H3. destruct P as [p]. cbn in H1, H2. unfold Riscv.rv64d.within_mmio_readable.
  xrun_split. reflexivity.
Qed.

(** Page split of an 8-byte access. Its result only matters under address translation, which
    is off in machine mode; what matters is that its assertion holds. *)
Definition page_split_sig (addr : SailStdpp.Values.mword 64) :
  { r : Z * Z | forall s, xexec (Riscv.rv64d.split_on_page_boundary addr 8) s = XDone r s }.
Proof.
  unfold Riscv.rv64d.split_on_page_boundary. lazy zeta.
  destruct (Ops.eq_vec _ _) eqn:E.
  - eexists. intros s. reflexivity.
  - match goal with |- context [Riscv.rv64d_types.Defs.assert_exp' ?b _] => assert (Hb : b = true) end.
    { revert E. xand. xgen. xdec_pre. intros E. apply Z.eqb_neq in E. apply Z.ltb_lt.
      rewrite ?Z.div_1_r. match goal with |- context [Z.modulo ?t 8] => set (a := t); try change t with a in E end.
      destruct (Z.eq_dec (a mod 8) 0) as [H0|H0]; [exfalso; apply E|pose proof (Z.mod_pos_bound a 8); lia].
      try match goal with |- context [@bv_unsigned ?n addr] => change (@bv_unsigned n addr) with a end.
      change (8 mod 18446744073709551616) with 8.
      pose proof (bv_unsigned_range addr) as R. change (Z.of_N _) with 64 in R. change (bv_unsigned addr) with a in R.
      assert (a + 8 <= 18446744073709551616) by (Z.to_euclidean_division_equations; lia).
      rewrite (Z.mod_small (a + 8)), (Z.mod_small (a + 8 - 1)) by lia.
      Z.to_euclidean_division_equations; lia. }
    rewrite Hb. eexists. intros s. reflexivity.
Defined.
Definition page_split addr : Z * Z := proj1_sig (page_split_sig addr).
Lemma xexec_split_page addr s :
  xexec (Riscv.rv64d.split_on_page_boundary addr 8) s = XDone (fst (page_split addr), snd (page_split addr)) s.
Proof. rewrite <- surjective_pairing. exact (proj2_sig (page_split_sig addr) s). Qed.

#[local] Ltac2 Set XRun.stops := fun () =>
  [reference:(Ops.eq_vec); reference:(Ops.subrange_vec_dec); reference:(Ops.access_vec_dec);
   reference:(Ops.concat_vec); reference:(Z.eqb); reference:(Z.leb); reference:(Z.ltb);
   reference:(Riscv.rv64d.rX_bits); reference:(Riscv.rv64d.wX_bits);
   reference:(Riscv.rv64d.pmpCheck); reference:(Riscv.rv64d.matching_pma_region); reference:(Ops.count_trailing_zeros); reference:(Riscv.rv64d_types.Defs.assert_exp'); reference:(Riscv.rv64d.within_mmio_readable); reference:(Riscv.rv64d.split_on_page_boundary)].
Lemma xexec_assert' {E} b msg s (H : b = true) :
  xexec (E := E) (Riscv.rv64d_types.Defs.assert_exp' b msg) s = XDone H s.
Proof. destruct b; [|discriminate]. rewrite (Eqdep_dec.UIP_refl_bool true H). reflexivity. Qed.
Local Ltac xspec ::= first [ rewrite xexec_split_page | match goal with |- context [andb false ?b] => change (andb false b) with false end | match goal with |- context [Riscv.rv64d.within_mmio_readable ?P ?w] => rewrite (xexec_mmio_r _ P w) by first [assumption | xside] end | rewrite xexec_rX by lia | rewrite xexec_wX by lia | rewrite xexec_pmpCheck by assumption | match goal with |- context [Riscv.rv64d.matching_pma_region ?L ?P ?w] => rewrite (pma_ram L P w eq_refl eq_refl) by xside end | match goal with |- context [Ops.count_trailing_zeros ?x] => progress xctz end | progress xclosed | match goal with |- context [xexec (Riscv.rv64d_types.Defs.assert_exp' ?b ?msg) ?s] => rewrite (xexec_assert' b msg s ltac:(xdecide)) end ].
Local Ltac xhook ::= first [ match goal with H : xval ?r ?t = _ |- context [xval ?r ?t] => rewrite H end
  | rewrite v_imm by lia | rewrite v_add; let V := fresh "V" in set (V := to_bv (add _ _)) in * | progress xctz | progress xclosed | xread ].
Local Ltac xdecide ::= first [ reflexivity | xgen; (tryif (match goal with |- context [Riscv.rv64d.within_pma_mag] => idtac | |- context [Riscv.rv64d.allowed_misaligned] => idtac end) then xmag else idtac); xand; xctz; xdec ].

Lemma upd_piece (m i n : N) (k x : Z) : k = Z.of_N i -> (i + n <= m)%N ->
  MW.update_slice (Z_to_bv m (x mod 2 ^ k)) i (Z_to_bv n (x / 2 ^ k)) = Z_to_bv m (x mod 2 ^ (k + Z.of_N n)).
Proof.
  intros -> Hm. apply BVD.bv_eq. unfold MW.update_slice, MW.slice.
  rewrite !BVD.bv_concat_unsigned by lia. rewrite !BVD.bv_extract_unsigned, !BVD.Z_to_bv_unsigned.
  unfold BVD.bv_wrap, BVD.bv_modulus.
  apply Z.bits_inj'; intros j Hj.
  repeat first [ rewrite Z.lor_spec | rewrite testbit_mod_pow2 by lia | rewrite Z.shiftr_spec by lia
    | rewrite Z.div_pow2_bits by lia
    | match goal with |- context [Z.testbit (Z.shiftl ?a ?n) j] =>
        let H := fresh in destruct (Z.ltb_spec j n) as [H|H];
        [rewrite (Z.shiftl_spec_low a n j H) | rewrite (Z.shiftl_spec a n j) by lia] end ].
  all: try (rewrite Z.testbit_neg_r by lia).
  all: rewrite ?Z.add_0_r, ?Z.sub_add.
  all: repeat match goal with |- context [?a <? ?b] => destruct (Z.ltb_spec a b) end;
    cbn; rewrite ?andb_false_r, ?orb_false_r, ?andb_true_r; try lia; try reflexivity.
Qed.
Lemma sext64 (x : bv 64) : BVD.bv_sign_extend 64 x = x.
Proof. apply BVD.bv_eq_signed. rewrite BVD.bv_sign_extend_signed by lia. reflexivity. Qed.
Lemma read_bytes_range m a n : 0 <= RV.read_bytes m a n < 2 ^ (8 * Z.of_nat n).
Proof.
  revert a; induction n as [|n IH]; intros a; cbn [RV.read_bytes]; [cbn; lia|].
  pose proof (bv_unsigned_range (m a)) as H. specialize (IH (a + 1)). change (Z.of_N 8) with 8 in H.
  rewrite Nat2Z.inj_succ, Z.mul_succ_r, Z.pow_add_r by lia. change (2 ^ 8) with 256 in *. nia.
Qed.
Lemma read_bytes_add m a n k : RV.read_bytes m a (n + k) = RV.read_bytes m a n + 2 ^ (8 * Z.of_nat n) * RV.read_bytes m (a + Z.of_nat n) k.
Proof.
  revert a; induction n as [|n IH]; intros a; cbn [RV.read_bytes Nat.add].
  - cbn. rewrite Z.add_0_r. lia.
  - rewrite IH, Nat2Z.inj_succ, Z.mul_succ_r, Z.pow_add_r by lia. change (2 ^ 8) with 256.
    replace (a + 1 + Z.of_nat n) with (a + Z.succ (Z.of_nat n)) by lia. ring.
Qed.
Lemma read_piece M ad c w (n : N) : Z.of_N n = 8 * Z.of_nat w -> 0 <= c -> c + Z.of_nat w <= 8 ->
  Z_to_bv n (RV.read_bytes M (ad + c) w) = Z_to_bv n (RV.read_bytes M ad 8 / 2 ^ (8 * c)).
Proof.
  intros Hn Hc Hw. apply BVD.bv_eq. rewrite !BVD.Z_to_bv_unsigned. unfold BVD.bv_wrap, BVD.bv_modulus. rewrite Hn.
  replace 8%nat with (Z.to_nat c + (w + (8 - Z.to_nat c - w)))%nat by lia.
  rewrite read_bytes_add, Z2Nat.id by lia.
  pose proof (read_bytes_range M ad (Z.to_nat c)) as R. rewrite Z2Nat.id in R by lia.
  rewrite (Z.mul_comm (2 ^ (8 * c))), Z.div_add by (apply Z.pow_nonzero; lia).
  rewrite Z.div_small, Z.add_0_l by lia.
  rewrite read_bytes_add, (Z.mul_comm (2 ^ (8 * Z.of_nat w))), Z.mod_add by (apply Z.pow_nonzero; lia).
  rewrite Z.mod_small; [reflexivity|]. pose proof (read_bytes_range M (ad + c) w). lia.
Qed.

(** [add_vec_int A k] on the load/store address, with [bv_unsigned V = ad] in RAM. *)
Ltac xaddr V ad := repeat match goal with |- context [Ops.add_vec_int ?A ?k] =>
  lazymatch A with context [V] => idtac end;
  let k' := eval vm_compute in k in
  let EA := fresh "EA" in
  assert (EA : Ops.add_vec_int A k = Z_to_bv 64 (ad + k'));
  [ apply stdpp.bitvector.definitions.bv_eq; rewrite stdpp.bitvector.definitions.Z_to_bv_unsigned;
    unfold stdpp.bitvector.definitions.bv_wrap, stdpp.bitvector.definitions.bv_modulus; xgen; xdec_pre; xz
  | rewrite EA; clear EA ] end.

(** Each read of the access: address [ad + k] and width [n] made explicit, then expressed as a
    slice of the doubleword at [ad]. *)
Ltac xpieces M ad := repeat match goal with |- context [RV.read_bytes M ?A ?n] =>
    lazymatch A with context [Z_to_bv 64 (ad + ?k)] =>
      let n' := eval vm_compute in n in
      replace (RV.read_bytes M A n) with (RV.read_bytes M (bv_unsigned (Z_to_bv 64 (ad + k))) n') by reflexivity;
      rewrite BVD.Z_to_bv_unsigned; unfold BVD.bv_wrap, BVD.bv_modulus;
      rewrite (Z.mod_small (ad + k)) by (cbn [Z.of_N]; lia) end end;
  repeat match goal with |- context [Z_to_bv ?n (RV.read_bytes M (ad + ?k) ?w)] =>
    rewrite (read_piece M ad k w n) by (reflexivity || lia) end;
  generalize (RV.read_bytes M ad 8); intros ?X.
(** The loaded value is the doubleword [X]: fold the byte and slice updates. *)
Ltac xvalue :=
  cbv -[Z_to_bv BVD.bv_extract MW.update_slice BVD.bv_zero_extend BVD.bv_sign_extend BVD.bv_0 Z.div Z.modulo Z.pow Riscv.rv64d.from_bytes_le Riscv.rv64d_types.Defs.bytes_of_bv];
  repeat first [ rewrite from_bytes_le_1 | rewrite from_bytes_le_2 | rewrite from_bytes_le_4 | rewrite from_bytes_le_8 ];
  repeat rewrite upd_full;
  match goal with |- _ = Z_to_bv 64 ?X =>
    try (replace (BVD.bv_0 64) with (Z_to_bv 64 (X mod 2 ^ 0))
           by (apply BVD.bv_eq; rewrite BVD.Z_to_bv_unsigned, Z.pow_0_r, Z.mod_1_r; reflexivity));
    repeat (rewrite upd_piece by (reflexivity || lia)) end;
  rewrite sext64; apply BVD.bv_eq; rewrite !BVD.Z_to_bv_unsigned; unfold BVD.bv_wrap, BVD.bv_modulus;
  repeat match goal with |- context [2 ^ ?e] => let v := eval vm_compute in e in
    tryif constr_eq e v then fail else change e with v end;
  rewrite ?Z.pow_0_r, ?Z.div_1_r; first [reflexivity | apply Zmod_mod].

Ltac ld_tac :=
  intros; match goal with |- context [unsigned (add ?x (repr ?off))] =>
    let ad := fresh "ad" in let HV := fresh "HV" in let M := fresh "M" in
    set (ad := unsigned (add x (repr off))) in *;
    assert (HV : bv_unsigned (to_bv (add x (repr off))) = ad) by apply to_bv_unsigned;
    clearbody ad; cbn [ast_of msz_bytes]; change (Z.of_nat 8) with 8; xrun_split;
    do 2 f_equal; set (M := RV.s_mem _); clearbody M;
    match goal with V := to_bv _ |- _ => xaddr V ad end;
    xpieces M ad; xvalue end.

Lemma ld_a1 u mv rd a off x : (rd < 32)%N -> (a < 32)%N -> -2048 <= off < 2048 ->
  0x80000000 <= unsigned (add x (repr off)) -> unsigned (add x (repr off)) + 8 <= 2 ^ 32 ->
  good (ovl u mv) -> xval a (ovl u mv) = to_bv x -> unsigned (add x (repr off)) mod 8 = 0 ->
  xexec (Riscv.rv64d.execute (ast_of (LOAD B8 rd a off))) (ovl u mv) =
    XDone Riscv.rv64d.RETIRE_SUCCESS (wx rd (Z_to_bv 64 (RV.read_bytes (RV.s_mem (ovl u mv)) (unsigned (add x (repr off))) 8)) (ovl u mv)).
Proof. Time ld_tac. Time Qed.

Lemma ld_a2 u mv rd a off x : (rd < 32)%N -> (a < 32)%N -> -2048 <= off < 2048 ->
  0x80000000 <= unsigned (add x (repr off)) -> unsigned (add x (repr off)) + 8 <= 2 ^ 32 ->
  good (ovl u mv) -> xval a (ovl u mv) = to_bv x -> unsigned (add x (repr off)) mod 8 <> 0 -> unsigned (add x (repr off)) mod 16 < 8 ->
  xexec (Riscv.rv64d.execute (ast_of (LOAD B8 rd a off))) (ovl u mv) =
    XDone Riscv.rv64d.RETIRE_SUCCESS (wx rd (Z_to_bv 64 (RV.read_bytes (RV.s_mem (ovl u mv)) (unsigned (add x (repr off))) 8)) (ovl u mv)).
Proof. Time ld_tac. Time Qed.

Lemma ld_b1 u mv rd a off x : (rd < 32)%N -> (a < 32)%N -> -2048 <= off < 2048 ->
  0x80000000 <= unsigned (add x (repr off)) -> unsigned (add x (repr off)) + 8 <= 2 ^ 32 ->
  good (ovl u mv) -> xval a (ovl u mv) = to_bv x -> unsigned (add x (repr off)) mod 2 = 1 -> 8 < unsigned (add x (repr off)) mod 16 ->
  xexec (Riscv.rv64d.execute (ast_of (LOAD B8 rd a off))) (ovl u mv) =
    XDone Riscv.rv64d.RETIRE_SUCCESS (wx rd (Z_to_bv 64 (RV.read_bytes (RV.s_mem (ovl u mv)) (unsigned (add x (repr off))) 8)) (ovl u mv)).
Proof. Time ld_tac. Time Qed.

Lemma ld_b2 u mv rd a off x : (rd < 32)%N -> (a < 32)%N -> -2048 <= off < 2048 ->
  0x80000000 <= unsigned (add x (repr off)) -> unsigned (add x (repr off)) + 8 <= 2 ^ 32 ->
  good (ovl u mv) -> xval a (ovl u mv) = to_bv x -> unsigned (add x (repr off)) mod 4 = 2 -> 8 < unsigned (add x (repr off)) mod 16 ->
  xexec (Riscv.rv64d.execute (ast_of (LOAD B8 rd a off))) (ovl u mv) =
    XDone Riscv.rv64d.RETIRE_SUCCESS (wx rd (Z_to_bv 64 (RV.read_bytes (RV.s_mem (ovl u mv)) (unsigned (add x (repr off))) 8)) (ovl u mv)).
Proof. Time ld_tac. Time Qed.

Lemma ld_b3 u mv rd a off x : (rd < 32)%N -> (a < 32)%N -> -2048 <= off < 2048 ->
  0x80000000 <= unsigned (add x (repr off)) -> unsigned (add x (repr off)) + 8 <= 2 ^ 32 ->
  good (ovl u mv) -> xval a (ovl u mv) = to_bv x -> unsigned (add x (repr off)) mod 16 = 12 ->
  xexec (Riscv.rv64d.execute (ast_of (LOAD B8 rd a off))) (ovl u mv) =
    XDone Riscv.rv64d.RETIRE_SUCCESS (wx rd (Z_to_bv 64 (RV.read_bytes (RV.s_mem (ovl u mv)) (unsigned (add x (repr off))) 8)) (ovl u mv)).
Proof. Time ld_tac. Time Qed.




Lemma exec_LD u mv rd a off x : good (ovl u mv) -> (rd < 32)%N -> (a < 32)%N -> -2048 <= off < 2048 ->
  xval a (ovl u mv) = to_bv x ->
  0x80000000 <= unsigned (add x (repr off)) -> unsigned (add x (repr off)) + 8 <= 2 ^ 32 ->
  xexec (Riscv.rv64d.execute (ast_of (LOAD B8 rd a off))) (ovl u mv) =
    XDone Riscv.rv64d.RETIRE_SUCCESS
      (wx rd (Z_to_bv 64 (RV.read_bytes (RV.s_mem (ovl u mv)) (unsigned (add x (repr off))) 8)) (ovl u mv)).
Proof.
  intros Hg Hrd Ha Ho Hx Hl Hh.
  set (ad := unsigned (add x (repr off))) in *.
  assert (H8 : ad mod 16 = ad mod 8 \/ ad mod 16 = 8 + ad mod 8) by (Z.to_euclidean_division_equations; lia).
  destruct (Z.eq_dec (ad mod 8) 0) as [E0|E0]; [now apply ld_a1|].
  destruct (Z_lt_dec (ad mod 16) 8) as [L|L]; [now apply ld_a2|].
  assert (8 < ad mod 16) by lia.
  destruct (Z.eq_dec (ad mod 2) 1) as [O|O]; [now apply ld_b1|].
  destruct (Z.eq_dec (ad mod 4) 2) as [T|T]; [now apply ld_b2|].
  apply ld_b3; auto; Z.to_euclidean_division_equations; lia.
Qed.

(** ** [sd] *)
Lemma wb_spec m a n x z : RV.write_bytes m a n x z =
  if (a <=? z) && (z <? a + Z.of_nat n) then Z_to_bv 8 (x / 2 ^ (8 * (z - a))) else m z.
Proof.
  revert a x; induction n as [|n IH]; intros a x; cbn [RV.write_bytes].
  - destruct (Z.leb_spec a z), (Z.ltb_spec z (a + Z.of_nat 0)); cbn; try reflexivity; lia.
  - destruct (Z.eqb_spec z a) as [->|N].
    + rewrite Z.leb_refl, Z.sub_diag. destruct (Z.ltb_spec a (a + Z.of_nat (S n))); [|lia]. cbn. now rewrite Z.div_1_r.
    + rewrite IH. destruct (Z.leb_spec (a + 1) z), (Z.leb_spec a z), (Z.ltb_spec z (a + 1 + Z.of_nat n)), (Z.ltb_spec z (a + Z.of_nat (S n)));
        cbn; try reflexivity; try lia.
      rewrite Z.div_div by (try lia; apply Z.pow_pos_nonneg; lia). f_equal. f_equal.
      replace (8 * (z - a)) with (8 + 8 * (z - (a + 1))) by lia. rewrite Z.pow_add_r by lia. reflexivity.
Qed.
Lemma slice_byte Y c w j : 0 <= c -> 0 <= j < w ->
  Z_to_bv 8 ((Y / 2 ^ (8 * c)) mod 2 ^ (8 * w) / 2 ^ (8 * j)) = Z_to_bv 8 (Y / 2 ^ (8 * (c + j))).
Proof.
  intros Hc Hj. apply BVD.bv_eq. rewrite !BVD.Z_to_bv_unsigned. unfold BVD.bv_wrap, BVD.bv_modulus. cbn [Z.of_N].
  apply Z.bits_inj'; intros i Hi.
  rewrite !testbit_mod_pow2 by lia. rewrite !Z.div_pow2_bits by lia.
  rewrite testbit_mod_pow2 by lia. rewrite Z.div_pow2_bits by lia.
  destruct (Z.ltb_spec i 8); cbn; [|reflexivity].
  destruct (Z.ltb_spec (i + 8 * j) (8 * w)); [|lia]. cbn. f_equal. lia.
Qed.
Ltac tb_dec := repeat match goal with |- context [?a <? ?c] =>
    first [ rewrite (proj2 (Z.ltb_lt a c)) by lia | rewrite (proj2 (Z.ltb_ge a c)) by lia ] end.
Ltac tb_tac := intros;
  match goal with |- _ = bv_unsigned ?b => rewrite <- (BVD.bv_wrap_bv_unsigned _ b) end;
  cbv -[BVD.bv_extract BVD.bv_concat MW.update_slice bv_unsigned Z_to_bv BVD.bv_0 BVD.bv_wrap Z.modulo Z.pow];
  rewrite ?BVD.bv_concat_unsigned by lia; rewrite ?BVD.bv_extract_unsigned;
  match goal with |- context [bv_unsigned (BVD.bv_0 0)] => change (bv_unsigned (BVD.bv_0 0)) with 0 end;
  unfold BVD.bv_wrap, BVD.bv_modulus;
  apply Z.bits_inj'; intros j Hj;
  assert (j < 8 \/ 8 <= j < 16 \/ 16 <= j < 24 \/ 24 <= j < 32 \/ 32 <= j < 40 \/ 40 <= j < 48 \/ 48 <= j < 56 \/ 56 <= j < 64 \/ 64 <= j) as HJ by lia;
  repeat destruct HJ as [HJ|HJ];
  repeat first [ rewrite Z.lor_spec | rewrite testbit_mod_pow2 by lia | rewrite Z.shiftr_spec by lia
    | rewrite Z.shiftl_spec_low by lia | rewrite Z.shiftl_spec by lia ];
  rewrite ?Z.bits_0; tb_dec;
  cbn [andb orb]; rewrite ?andb_false_r, ?orb_false_r, ?andb_true_r, ?orb_false_l;
  try (f_equal; lia).
Lemma tb1 (b : SailStdpp.Values.mword 8) : bv_unsigned (Riscv.rv64d_types.Defs.bv_of_bytes (n := 1) (Riscv.rv64d.to_bytes_le 1 b)) = bv_unsigned b.
Proof. tb_tac. Qed.
Lemma tb2 (b : SailStdpp.Values.mword 16) : bv_unsigned (Riscv.rv64d_types.Defs.bv_of_bytes (n := 2) (Riscv.rv64d.to_bytes_le 2 b)) = bv_unsigned b.
Proof. tb_tac. Qed.
Lemma tb4 (b : SailStdpp.Values.mword 32) : bv_unsigned (Riscv.rv64d_types.Defs.bv_of_bytes (n := 4) (Riscv.rv64d.to_bytes_le 4 b)) = bv_unsigned b.
Proof. tb_tac. Qed.
Lemma tb8 (b : SailStdpp.Values.mword 64) : bv_unsigned (Riscv.rv64d_types.Defs.bv_of_bytes (n := 8) (Riscv.rv64d.to_bytes_le 8 b)) = bv_unsigned b.
Proof. tb_tac. Qed.

Ltac xwaddr M ad := repeat match goal with |- context [RV.write_bytes ?M' ?A ?n ?v] =>
    lazymatch A with context [Z_to_bv 64 (ad + ?k)] =>
      let n' := eval vm_compute in n in
      replace (RV.write_bytes M' A n v) with (RV.write_bytes M' (bv_unsigned (Z_to_bv 64 (ad + k))) n' v) by reflexivity;
      rewrite BVD.Z_to_bv_unsigned; unfold BVD.bv_wrap, BVD.bv_modulus;
      rewrite (Z.mod_small (ad + k)) by (cbn [Z.of_N]; lia) end end.

Lemma slice_byte' Y P Q c w j : 0 <= c -> 0 <= j < w -> P = 2 ^ (8 * c) -> Q = 2 ^ (8 * w) ->
  Z_to_bv 8 ((Y / P) mod Q / 2 ^ (8 * j)) = Z_to_bv 8 (Y / 2 ^ (8 * (c + j))).
Proof. intros ? ? -> ->. now apply slice_byte. Qed.
Ltac sd_close z ad Y :=
  rewrite ?Z.add_0_r; try reflexivity;
  try match goal with |- context [Y mod ?Q / 2 ^ _] => replace (Y mod Q) with ((Y / 1) mod Q) by now rewrite Z.div_1_r end;
  lazymatch goal with |- Z_to_bv 8 ((Y / ?P) mod ?Q / 2 ^ (8 * (z - ?b))) = _ =>
    let c := lazymatch b with ad + ?c => c | ad => constr:(0) end in
    let w := lazymatch Q with 256 => constr:(1) | 65536 => constr:(2) | 4294967296 => constr:(4) | _ => constr:(8) end in
    rewrite (slice_byte' Y P Q c w (z - b)) by (try lia; reflexivity);
    replace (c + (z - b)) with (z - ad) by lia; reflexivity end.
Ltac sd_tac :=
  intros; lazymatch goal with |- context [unsigned (add ?x (repr ?off))] =>
    let ad := fresh "ad" in set (ad := unsigned (add x (repr off))) in *;
    assert (bv_unsigned (to_bv (add x (repr off))) = ad) by apply to_bv_unsigned;
    clearbody ad; cbn [ast_of msz_bytes]; change (Z.of_nat 8) with 8;
    eexists; split; [ xrun_split; cbn [RV.s_regs RV.s_mem]; reflexivity |];
    let V := fresh "V" in set (V := to_bv (add x (repr off))) in *;
    let M := fresh "M" in match goal with |- context [RV.s_mem ?t] => set (M := RV.s_mem t) in * end; clearbody M;
    xaddr V ad; xwaddr M ad;
    unfold Riscv.rv64d.__id; repeat first [rewrite tb1 | rewrite tb2 | rewrite tb4 | rewrite tb8];
    xdec_atoms; rewrite ?to_bv_unsigned;
    lazymatch goal with |- context [unsigned ?y] =>
      let Ry := fresh in pose proof (unsigned_range y) as Ry; rewrite modulus64 in Ry;
      let Y := fresh "Y" in set (Y := unsigned y) in *; clearbody Y;
      rewrite ?Z.div_1_r, ?(Z.mod_small Y) by lia;
      let z := fresh "z" in intro z; rewrite !wb_spec; change (Z.of_nat 1) with 1; change (Z.of_nat 2) with 2;
      change (Z.of_nat 4) with 4; change (Z.of_nat 8) with 8;
      repeat match goal with |- context [if (?p <=? ?q) && (?r <? ?t) then _ else _] =>
        let E := fresh in destruct ((p <=? q) && (r <? t)) eqn:E;
        [apply andb_prop in E as [E1 E2]; apply Z.leb_le in E1; apply Z.ltb_lt in E2|] end;
      repeat match goal with E : (_ <=? _) && (_ <? _) = false |- _ =>
        apply andb_false_iff in E as [E|E]; [apply Z.leb_gt in E|apply Z.ltb_ge in E] end;
      try (match goal with |- context [if (?p <=? ?q) && (?r <? ?t) then _ else _] =>
        rewrite (proj2 (andb_false_iff (p <=? q) (r <? t))) by (first [left; apply Z.leb_gt; lia | right; apply Z.ltb_ge; lia]) end; reflexivity);
      try (exfalso; lia); try reflexivity;
      try (rewrite andb_true_intro by (split; [apply Z.leb_le|apply Z.ltb_lt]; lia));
      sd_close z ad Y end end.
Lemma sd_a1 u mv b a off x y : (b < 32)%N -> (a < 32)%N -> -2048 <= off < 2048 ->
  0x80000000 <= unsigned (add x (repr off)) -> unsigned (add x (repr off)) + 8 <= 2 ^ 32 ->
  good (ovl u mv) -> xval a (ovl u mv) = to_bv x -> xval b (ovl u mv) = to_bv y -> unsigned (add x (repr off)) mod 8 = 0 ->
  exists m', xexec (Riscv.rv64d.execute (ast_of (STORE B8 b a off))) (ovl u mv) = XDone Riscv.rv64d.RETIRE_SUCCESS (RV.mkS (RV.s_regs (ovl u mv)) m') /\
    forall z, m' z = RV.write_bytes (RV.s_mem (ovl u mv)) (unsigned (add x (repr off))) 8 (unsigned y) z.
Proof. Time sd_tac. Time Qed.

Lemma sd_a2 u mv b a off x y : (b < 32)%N -> (a < 32)%N -> -2048 <= off < 2048 ->
  0x80000000 <= unsigned (add x (repr off)) -> unsigned (add x (repr off)) + 8 <= 2 ^ 32 ->
  good (ovl u mv) -> xval a (ovl u mv) = to_bv x -> xval b (ovl u mv) = to_bv y -> unsigned (add x (repr off)) mod 8 <> 0 -> unsigned (add x (repr off)) mod 16 < 8 ->
  exists m', xexec (Riscv.rv64d.execute (ast_of (STORE B8 b a off))) (ovl u mv) = XDone Riscv.rv64d.RETIRE_SUCCESS (RV.mkS (RV.s_regs (ovl u mv)) m') /\
    forall z, m' z = RV.write_bytes (RV.s_mem (ovl u mv)) (unsigned (add x (repr off))) 8 (unsigned y) z.
Proof. Time sd_tac. Time Qed.

Lemma sd_b1 u mv b a off x y : (b < 32)%N -> (a < 32)%N -> -2048 <= off < 2048 ->
  0x80000000 <= unsigned (add x (repr off)) -> unsigned (add x (repr off)) + 8 <= 2 ^ 32 ->
  good (ovl u mv) -> xval a (ovl u mv) = to_bv x -> xval b (ovl u mv) = to_bv y -> unsigned (add x (repr off)) mod 2 = 1 -> 8 < unsigned (add x (repr off)) mod 16 ->
  exists m', xexec (Riscv.rv64d.execute (ast_of (STORE B8 b a off))) (ovl u mv) = XDone Riscv.rv64d.RETIRE_SUCCESS (RV.mkS (RV.s_regs (ovl u mv)) m') /\
    forall z, m' z = RV.write_bytes (RV.s_mem (ovl u mv)) (unsigned (add x (repr off))) 8 (unsigned y) z.
Proof. Time sd_tac. Time Qed.

Lemma sd_b2 u mv b a off x y : (b < 32)%N -> (a < 32)%N -> -2048 <= off < 2048 ->
  0x80000000 <= unsigned (add x (repr off)) -> unsigned (add x (repr off)) + 8 <= 2 ^ 32 ->
  good (ovl u mv) -> xval a (ovl u mv) = to_bv x -> xval b (ovl u mv) = to_bv y -> unsigned (add x (repr off)) mod 4 = 2 -> 8 < unsigned (add x (repr off)) mod 16 ->
  exists m', xexec (Riscv.rv64d.execute (ast_of (STORE B8 b a off))) (ovl u mv) = XDone Riscv.rv64d.RETIRE_SUCCESS (RV.mkS (RV.s_regs (ovl u mv)) m') /\
    forall z, m' z = RV.write_bytes (RV.s_mem (ovl u mv)) (unsigned (add x (repr off))) 8 (unsigned y) z.
Proof. Time sd_tac. Time Qed.

Lemma sd_b3 u mv b a off x y : (b < 32)%N -> (a < 32)%N -> -2048 <= off < 2048 ->
  0x80000000 <= unsigned (add x (repr off)) -> unsigned (add x (repr off)) + 8 <= 2 ^ 32 ->
  good (ovl u mv) -> xval a (ovl u mv) = to_bv x -> xval b (ovl u mv) = to_bv y -> unsigned (add x (repr off)) mod 16 = 12 ->
  exists m', xexec (Riscv.rv64d.execute (ast_of (STORE B8 b a off))) (ovl u mv) = XDone Riscv.rv64d.RETIRE_SUCCESS (RV.mkS (RV.s_regs (ovl u mv)) m') /\
    forall z, m' z = RV.write_bytes (RV.s_mem (ovl u mv)) (unsigned (add x (repr off))) 8 (unsigned y) z.
Proof. Time sd_tac. Time Qed.

Lemma exec_SD u mv b a off x y : good (ovl u mv) -> (b < 32)%N -> (a < 32)%N -> -2048 <= off < 2048 ->
  xval a (ovl u mv) = to_bv x -> xval b (ovl u mv) = to_bv y ->
  0x80000000 <= unsigned (add x (repr off)) -> unsigned (add x (repr off)) + 8 <= 2 ^ 32 ->
  exists m', xexec (Riscv.rv64d.execute (ast_of (STORE B8 b a off))) (ovl u mv) =
      XDone Riscv.rv64d.RETIRE_SUCCESS (RV.mkS (RV.s_regs (ovl u mv)) m') /\
    forall z, m' z = RV.write_bytes (RV.s_mem (ovl u mv)) (unsigned (add x (repr off))) 8 (unsigned y) z.
Proof.
  intros Hg Hb Ha Ho Hx Hy Hl Hh.
  set (ad := unsigned (add x (repr off))) in *.
  assert (H8 : ad mod 16 = ad mod 8 \/ ad mod 16 = 8 + ad mod 8) by (Z.to_euclidean_division_equations; lia).
  destruct (Z.eq_dec (ad mod 8) 0) as [E0|E0]; [now apply sd_a1|].
  destruct (Z_lt_dec (ad mod 16) 8) as [L|L]; [now apply sd_a2|].
  assert (8 < ad mod 16) by lia.
  destruct (Z.eq_dec (ad mod 2) 1) as [O|O]; [now apply sd_b1|].
  destruct (Z.eq_dec (ad mod 4) 2) as [T|T]; [now apply sd_b2|].
  apply sd_b3; auto; Z.to_euclidean_division_equations; lia.
Qed.

(** ** Narrow accesses: [lbu], [lhu], [lwu], [sb], [sh], [sw]. Sail splits a misaligned
    access that leaves its 16-byte granule into aligned pieces as for [ld]/[sd]; the page split
    and PMA lookup are now taken at the access width. *)

Lemma page_split_ex (addr : SailStdpp.Values.mword 64) w : 1 <= w <= 8 ->
  exists r : Z * Z, forall s, xexec (Riscv.rv64d.split_on_page_boundary addr w) s = XDone (fst r, snd r) s.
Proof.
  intros Hw. unfold Riscv.rv64d.split_on_page_boundary. lazy zeta.
  destruct (Ops.eq_vec _ _) eqn:E.
  - eexists (_, _). intros s. reflexivity.
  - match goal with |- context [Riscv.rv64d_types.Defs.assert_exp' ?b _] => assert (Hb : b = true) end.
    { revert E. xand. xgen. xdec_pre. intros E. apply Z.eqb_neq in E. apply Z.ltb_lt.
      rewrite ?Z.div_1_r. match goal with |- context [Z.modulo ?t 8] => set (a := t); try change t with a in E end.
      try match goal with |- context [@bv_unsigned ?n addr] => change (@bv_unsigned n addr) with a end.
      pose proof (bv_unsigned_range addr) as R. change (Z.of_N _) with 64 in R. change (bv_unsigned addr) with a in R.
      rewrite (Z.mod_small w) in * by lia.
      destruct (Z_lt_ge_dec (8 - a mod 8) w) as [?|Hge]; [assumption|exfalso; apply E].
      rewrite Zminus_mod_idemp_l, Z.mod_small by (Z.to_euclidean_division_equations; lia).
      f_equal. Z.to_euclidean_division_equations; lia. }
    rewrite Hb. eexists (_, _). intros s. reflexivity.
Qed.

Lemma pma_ram' L P w : L = pma_regs -> w = 1 \/ w = 2 \/ w = 4 \/ w = 8 -> 0x80000000 <= bv_unsigned (Riscv.rv64d.bits_of_physaddr P) -> bv_unsigned (Riscv.rv64d.bits_of_physaddr P) + w <= 2 ^ 32 ->
  Riscv.rv64d.matching_pma_region L P w = nth_error pma_regs 2.
Proof.
  intros -> Hw H1 H2. destruct Hw as [->|[->|[->| ->]]].
  all: destruct P as [p]; cbn in H1, H2; unfold Riscv.rv64d.matching_pma_region; cbn [Riscv.rv64d.bits_of_physaddr].
  all: unfold pma_regs, Riscv.rv64d.matching_pma_region_bits_range, Riscv.rv64d.range_subset, Riscv.rv64d.zopz0zIzJ_u.
  all: cbn -[bv_unsigned Z.leb Ops.add_vec Ops.sub_vec Ops.uint Riscv.rv64d.zero_extend' Riscv.rv64d.to_bits].
  all: repeat (match goal with |- context [if ?c then _ else _] => xcase_bool c; cbn iota end).
  all: reflexivity.
Qed.

Local Ltac xspec ::= first [ match goal with |- context [xexec (Riscv.rv64d.split_on_page_boundary ?addr ?w) ?s] =>
      let r := fresh "r" in let Hr := fresh "Hr" in destruct (page_split_ex addr w ltac:(lia)) as [r Hr]; rewrite Hr; clear Hr end
  | match goal with |- context [andb false ?b] => change (andb false b) with false end | match goal with |- context [Riscv.rv64d.within_mmio_readable ?P ?w] => rewrite (xexec_mmio_r _ P w) by first [assumption | xside] end | rewrite xexec_rX by lia | rewrite xexec_wX by lia | rewrite xexec_pmpCheck by assumption | match goal with |- context [Riscv.rv64d.matching_pma_region ?L ?P ?w] => rewrite (pma_ram' L P w eq_refl ltac:(lia)) by xside end | match goal with |- context [Ops.count_trailing_zeros ?x] => progress xctz end | progress xclosed | match goal with |- context [xexec (Riscv.rv64d_types.Defs.assert_exp' ?b ?msg) ?s] => rewrite (xexec_assert' b msg s ltac:(xdecide)) end ].

Lemma read_piece' M ad c w W (n : N) : Z.of_N n = 8 * Z.of_nat w -> 0 <= c -> c + Z.of_nat w <= Z.of_nat W ->
  Z_to_bv n (RV.read_bytes M (ad + c) w) = Z_to_bv n (RV.read_bytes M ad W / 2 ^ (8 * c)).
Proof.
  intros Hn Hc Hw. apply BVD.bv_eq. rewrite !BVD.Z_to_bv_unsigned. unfold BVD.bv_wrap, BVD.bv_modulus. rewrite Hn.
  replace W with (Z.to_nat c + (w + (W - Z.to_nat c - w)))%nat by lia.
  rewrite read_bytes_add, Z2Nat.id by lia.
  pose proof (read_bytes_range M ad (Z.to_nat c)) as R. rewrite Z2Nat.id in R by lia.
  rewrite (Z.mul_comm (2 ^ (8 * c))), Z.div_add by (apply Z.pow_nonzero; lia).
  rewrite Z.div_small, Z.add_0_l by lia.
  rewrite read_bytes_add, (Z.mul_comm (2 ^ (8 * Z.of_nat w))), Z.mod_add by (apply Z.pow_nonzero; lia).
  rewrite Z.mod_small; [reflexivity|]. pose proof (read_bytes_range M (ad + c) w). lia.
Qed.

Ltac xpieces' M ad W := repeat match goal with |- context [RV.read_bytes M ?A ?n] =>
    lazymatch A with context [Z_to_bv 64 (ad + ?k)] =>
      let n' := eval vm_compute in n in
      replace (RV.read_bytes M A n) with (RV.read_bytes M (bv_unsigned (Z_to_bv 64 (ad + k))) n') by reflexivity;
      rewrite BVD.Z_to_bv_unsigned; unfold BVD.bv_wrap, BVD.bv_modulus;
      rewrite (Z.mod_small (ad + k)) by (cbn [Z.of_N]; lia) end end;
  repeat match goal with |- context [Z_to_bv ?n (RV.read_bytes M (ad + ?k) ?w)] =>
    rewrite (read_piece' M ad k w W n) by (reflexivity || lia) end;
  let R := fresh "R" in pose proof (read_bytes_range M ad W) as R;
  let X := fresh "X" in set (X := RV.read_bytes M ad W) in *; clearbody X.

Ltac xvalue_z :=
  cbv -[Z_to_bv BVD.bv_extract MW.update_slice BVD.bv_zero_extend BVD.bv_sign_extend BVD.bv_0 Z.div Z.modulo Z.pow Riscv.rv64d.from_bytes_le Riscv.rv64d_types.Defs.bytes_of_bv];
  repeat first [ rewrite from_bytes_le_1 | rewrite from_bytes_le_2 | rewrite from_bytes_le_4 | rewrite from_bytes_le_8 ];
  repeat rewrite upd_full;
  match goal with |- _ = Z_to_bv 64 ?X =>
    repeat match goal with |- context [BVD.bv_0 ?n] => replace (BVD.bv_0 n) with (Z_to_bv n (X mod 2 ^ 0))
           by (apply BVD.bv_eq; rewrite BVD.Z_to_bv_unsigned, Z.pow_0_r, Z.mod_1_r; reflexivity) end;
    repeat (rewrite upd_piece by (reflexivity || lia)) end;
  apply BVD.bv_eq; rewrite ?BVD.bv_zero_extend_unsigned', !BVD.Z_to_bv_unsigned; unfold BVD.bv_wrap, BVD.bv_modulus;
  repeat match goal with |- context [2 ^ ?e] => let v := eval vm_compute in e in
    tryif constr_eq e v then fail else change e with v end;
  repeat match goal with H : context [2 ^ ?e] |- _ => let v := eval vm_compute in e in
    tryif constr_eq e v then fail else change e with v in H end;
  rewrite ?Z.pow_0_r, ?Z.div_1_r;
  match goal with R : 0 <= ?X < _ |- _ => rewrite ?Zmod_mod, !(Z.mod_small X) by lia end; reflexivity.

Ltac ldn_tac W :=
  intros; match goal with |- context [unsigned (add ?x (repr ?off))] =>
    let ad := fresh "ad" in let HV := fresh "HV" in let M := fresh "M" in
    set (ad := unsigned (add x (repr off))) in *;
    assert (HV : bv_unsigned (to_bv (add x (repr off))) = ad) by apply to_bv_unsigned;
    clearbody ad; xrun_split;
    do 2 f_equal; set (M := RV.s_mem _); clearbody M;
    match goal with V := to_bv _ |- _ => xaddr V ad end; xpieces' M ad W; xvalue_z end.

Lemma lb_a u mv rd a off x : (rd < 32)%N -> (a < 32)%N -> -2048 <= off < 2048 ->
  0x80000000 <= unsigned (add x (repr off)) -> unsigned (add x (repr off)) + 1 <= 2 ^ 32 ->
  good (ovl u mv) -> xval a (ovl u mv) = to_bv x ->
  xexec (Riscv.rv64d.execute (T.LOAD (Z_to_bv 12 off, ridx a, ridx rd, true, 1))) (ovl u mv) =
    XDone Riscv.rv64d.RETIRE_SUCCESS (wx rd (Z_to_bv 64 (RV.read_bytes (RV.s_mem (ovl u mv)) (unsigned (add x (repr off))) 1)) (ovl u mv)).
Proof. ldn_tac 1%nat. Qed.


Lemma lh_a1 u mv rd a off x : (rd < 32)%N -> (a < 32)%N -> -2048 <= off < 2048 ->
  0x80000000 <= unsigned (add x (repr off)) -> unsigned (add x (repr off)) + 2 <= 2 ^ 32 ->
  good (ovl u mv) -> xval a (ovl u mv) = to_bv x -> unsigned (add x (repr off)) mod 2 = 0 ->
  xexec (Riscv.rv64d.execute (T.LOAD (Z_to_bv 12 off, ridx a, ridx rd, true, 2))) (ovl u mv) =
    XDone Riscv.rv64d.RETIRE_SUCCESS (wx rd (Z_to_bv 64 (RV.read_bytes (RV.s_mem (ovl u mv)) (unsigned (add x (repr off))) 2)) (ovl u mv)).
Proof. ldn_tac 2%nat. Qed.

Lemma lh_a2 u mv rd a off x : (rd < 32)%N -> (a < 32)%N -> -2048 <= off < 2048 ->
  0x80000000 <= unsigned (add x (repr off)) -> unsigned (add x (repr off)) + 2 <= 2 ^ 32 ->
  good (ovl u mv) -> xval a (ovl u mv) = to_bv x -> unsigned (add x (repr off)) mod 2 = 1 -> unsigned (add x (repr off)) mod 16 < 15 ->
  xexec (Riscv.rv64d.execute (T.LOAD (Z_to_bv 12 off, ridx a, ridx rd, true, 2))) (ovl u mv) =
    XDone Riscv.rv64d.RETIRE_SUCCESS (wx rd (Z_to_bv 64 (RV.read_bytes (RV.s_mem (ovl u mv)) (unsigned (add x (repr off))) 2)) (ovl u mv)).
Proof. ldn_tac 2%nat. Qed.

Lemma lh_b1 u mv rd a off x : (rd < 32)%N -> (a < 32)%N -> -2048 <= off < 2048 ->
  0x80000000 <= unsigned (add x (repr off)) -> unsigned (add x (repr off)) + 2 <= 2 ^ 32 ->
  good (ovl u mv) -> xval a (ovl u mv) = to_bv x -> unsigned (add x (repr off)) mod 16 = 15 ->
  xexec (Riscv.rv64d.execute (T.LOAD (Z_to_bv 12 off, ridx a, ridx rd, true, 2))) (ovl u mv) =
    XDone Riscv.rv64d.RETIRE_SUCCESS (wx rd (Z_to_bv 64 (RV.read_bytes (RV.s_mem (ovl u mv)) (unsigned (add x (repr off))) 2)) (ovl u mv)).
Proof. ldn_tac 2%nat. Qed.

Lemma lw_a1 u mv rd a off x : (rd < 32)%N -> (a < 32)%N -> -2048 <= off < 2048 ->
  0x80000000 <= unsigned (add x (repr off)) -> unsigned (add x (repr off)) + 4 <= 2 ^ 32 ->
  good (ovl u mv) -> xval a (ovl u mv) = to_bv x -> unsigned (add x (repr off)) mod 4 = 0 ->
  xexec (Riscv.rv64d.execute (T.LOAD (Z_to_bv 12 off, ridx a, ridx rd, true, 4))) (ovl u mv) =
    XDone Riscv.rv64d.RETIRE_SUCCESS (wx rd (Z_to_bv 64 (RV.read_bytes (RV.s_mem (ovl u mv)) (unsigned (add x (repr off))) 4)) (ovl u mv)).
Proof. ldn_tac 4%nat. Qed.

Lemma lw_a2 u mv rd a off x : (rd < 32)%N -> (a < 32)%N -> -2048 <= off < 2048 ->
  0x80000000 <= unsigned (add x (repr off)) -> unsigned (add x (repr off)) + 4 <= 2 ^ 32 ->
  good (ovl u mv) -> xval a (ovl u mv) = to_bv x -> unsigned (add x (repr off)) mod 4 <> 0 -> unsigned (add x (repr off)) mod 16 <= 12 ->
  xexec (Riscv.rv64d.execute (T.LOAD (Z_to_bv 12 off, ridx a, ridx rd, true, 4))) (ovl u mv) =
    XDone Riscv.rv64d.RETIRE_SUCCESS (wx rd (Z_to_bv 64 (RV.read_bytes (RV.s_mem (ovl u mv)) (unsigned (add x (repr off))) 4)) (ovl u mv)).
Proof. ldn_tac 4%nat. Qed.

Lemma lw_b1 u mv rd a off x : (rd < 32)%N -> (a < 32)%N -> -2048 <= off < 2048 ->
  0x80000000 <= unsigned (add x (repr off)) -> unsigned (add x (repr off)) + 4 <= 2 ^ 32 ->
  good (ovl u mv) -> xval a (ovl u mv) = to_bv x -> unsigned (add x (repr off)) mod 2 = 1 -> 12 < unsigned (add x (repr off)) mod 16 ->
  xexec (Riscv.rv64d.execute (T.LOAD (Z_to_bv 12 off, ridx a, ridx rd, true, 4))) (ovl u mv) =
    XDone Riscv.rv64d.RETIRE_SUCCESS (wx rd (Z_to_bv 64 (RV.read_bytes (RV.s_mem (ovl u mv)) (unsigned (add x (repr off))) 4)) (ovl u mv)).
Proof. ldn_tac 4%nat. Qed.

Lemma lw_b2 u mv rd a off x : (rd < 32)%N -> (a < 32)%N -> -2048 <= off < 2048 ->
  0x80000000 <= unsigned (add x (repr off)) -> unsigned (add x (repr off)) + 4 <= 2 ^ 32 ->
  good (ovl u mv) -> xval a (ovl u mv) = to_bv x -> unsigned (add x (repr off)) mod 16 = 14 ->
  xexec (Riscv.rv64d.execute (T.LOAD (Z_to_bv 12 off, ridx a, ridx rd, true, 4))) (ovl u mv) =
    XDone Riscv.rv64d.RETIRE_SUCCESS (wx rd (Z_to_bv 64 (RV.read_bytes (RV.s_mem (ovl u mv)) (unsigned (add x (repr off))) 4)) (ovl u mv)).
Proof. ldn_tac 4%nat. Qed.

Lemma slice_low Y Q W j : Q = 2 ^ (8 * W) -> 0 <= j < W ->
  Z_to_bv 8 (Y / 2 ^ (8 * j)) = Z_to_bv 8 ((Y mod Q) / 2 ^ (8 * j)).
Proof.
  intros -> Hj. apply BVD.bv_eq. rewrite !BVD.Z_to_bv_unsigned. unfold BVD.bv_wrap, BVD.bv_modulus. cbn [Z.of_N].
  apply Z.bits_inj'; intros i Hi.
  rewrite !testbit_mod_pow2 by lia. destruct (Z.ltb_spec i 8); cbn; [|reflexivity].
  rewrite !Z.div_pow2_bits by lia. rewrite testbit_mod_pow2 by lia.
  destruct (Z.ltb_spec (i + 8 * j) (8 * W)); [reflexivity|lia].
Qed.
Ltac sd_close' z ad Y :=
  first [ sd_close z ad Y
        | lazymatch goal with |- context [Y mod ?Q] =>
            let W := lazymatch Q with 256 => constr:(1) | 65536 => constr:(2) | 4294967296 => constr:(4) end in
            rewrite (slice_low Y Q W (z - ad)) by (reflexivity || lia);
            let Y' := fresh "Y'" in set (Y' := Y mod Q); sd_close z ad Y' end ].
Ltac sdn_tac :=
  intros; lazymatch goal with |- context [unsigned (add ?x (repr ?off))] =>
    let ad := fresh "ad" in set (ad := unsigned (add x (repr off))) in *;
    assert (bv_unsigned (to_bv (add x (repr off))) = ad) by apply to_bv_unsigned;
    clearbody ad; cbn [ast_of];
    eexists; split; [ xrun_split; cbn [RV.s_regs RV.s_mem]; reflexivity |];
    let V := fresh "V" in set (V := to_bv (add x (repr off))) in *;
    let M := fresh "M" in match goal with |- context [RV.s_mem ?t] => set (M := RV.s_mem t) in * end; clearbody M;
    xaddr V ad; xwaddr M ad;
    unfold Riscv.rv64d.__id; repeat first [rewrite tb1 | rewrite tb2 | rewrite tb4 | rewrite tb8];
    xdec_atoms; rewrite ?to_bv_unsigned;
    lazymatch goal with |- context [unsigned ?y] =>
      let Ry := fresh in pose proof (unsigned_range y) as Ry; rewrite modulus64 in Ry;
      let Y := fresh "Y" in set (Y := unsigned y) in *; clearbody Y;
      rewrite ?Z.div_1_r, ?(Z.mod_small Y) by lia;
      let z := fresh "z" in intro z; rewrite !wb_spec; change (Z.of_nat 1) with 1; change (Z.of_nat 2) with 2;
      change (Z.of_nat 4) with 4; change (Z.of_nat 8) with 8;
      repeat match goal with |- context [if (?p <=? ?q) && (?r <? ?t) then _ else _] =>
        let E := fresh in destruct ((p <=? q) && (r <? t)) eqn:E;
        [apply andb_prop in E as [E1 E2]; apply Z.leb_le in E1; apply Z.ltb_lt in E2|] end;
      repeat match goal with E : (_ <=? _) && (_ <? _) = false |- _ =>
        apply andb_false_iff in E as [E|E]; [apply Z.leb_gt in E|apply Z.ltb_ge in E] end;
      try (match goal with |- context [if (?p <=? ?q) && (?r <? ?t) then _ else _] =>
        rewrite (proj2 (andb_false_iff (p <=? q) (r <? t))) by (first [left; apply Z.leb_gt; lia | right; apply Z.ltb_ge; lia]) end; reflexivity);
      try (exfalso; lia); try reflexivity;
      try (rewrite andb_true_intro by (split; [apply Z.leb_le|apply Z.ltb_lt]; lia));
      rewrite ?Zmod_mod; sd_close' z ad Y end end.
Lemma sb_a u mv b a off x y : (b < 32)%N -> (a < 32)%N -> -2048 <= off < 2048 ->
  0x80000000 <= unsigned (add x (repr off)) -> unsigned (add x (repr off)) + 1 <= 2 ^ 32 ->
  good (ovl u mv) -> xval a (ovl u mv) = to_bv x -> xval b (ovl u mv) = to_bv y ->
  exists m', xexec (Riscv.rv64d.execute (T.STORE (Z_to_bv 12 off, ridx b, ridx a, 1))) (ovl u mv) = XDone Riscv.rv64d.RETIRE_SUCCESS (RV.mkS (RV.s_regs (ovl u mv)) m') /\
    forall z, m' z = RV.write_bytes (RV.s_mem (ovl u mv)) (unsigned (add x (repr off))) 1 (unsigned y) z.
Proof. sdn_tac. Qed.

Lemma sh_a1 u mv b a off x y : (b < 32)%N -> (a < 32)%N -> -2048 <= off < 2048 ->
  0x80000000 <= unsigned (add x (repr off)) -> unsigned (add x (repr off)) + 2 <= 2 ^ 32 ->
  good (ovl u mv) -> xval a (ovl u mv) = to_bv x -> xval b (ovl u mv) = to_bv y -> unsigned (add x (repr off)) mod 2 = 0 ->
  exists m', xexec (Riscv.rv64d.execute (T.STORE (Z_to_bv 12 off, ridx b, ridx a, 2))) (ovl u mv) = XDone Riscv.rv64d.RETIRE_SUCCESS (RV.mkS (RV.s_regs (ovl u mv)) m') /\
    forall z, m' z = RV.write_bytes (RV.s_mem (ovl u mv)) (unsigned (add x (repr off))) 2 (unsigned y) z.
Proof. sdn_tac. Qed.

Lemma sh_a2 u mv b a off x y : (b < 32)%N -> (a < 32)%N -> -2048 <= off < 2048 ->
  0x80000000 <= unsigned (add x (repr off)) -> unsigned (add x (repr off)) + 2 <= 2 ^ 32 ->
  good (ovl u mv) -> xval a (ovl u mv) = to_bv x -> xval b (ovl u mv) = to_bv y -> unsigned (add x (repr off)) mod 2 = 1 -> unsigned (add x (repr off)) mod 16 < 15 ->
  exists m', xexec (Riscv.rv64d.execute (T.STORE (Z_to_bv 12 off, ridx b, ridx a, 2))) (ovl u mv) = XDone Riscv.rv64d.RETIRE_SUCCESS (RV.mkS (RV.s_regs (ovl u mv)) m') /\
    forall z, m' z = RV.write_bytes (RV.s_mem (ovl u mv)) (unsigned (add x (repr off))) 2 (unsigned y) z.
Proof. sdn_tac. Qed.

Lemma sh_b1 u mv b a off x y : (b < 32)%N -> (a < 32)%N -> -2048 <= off < 2048 ->
  0x80000000 <= unsigned (add x (repr off)) -> unsigned (add x (repr off)) + 2 <= 2 ^ 32 ->
  good (ovl u mv) -> xval a (ovl u mv) = to_bv x -> xval b (ovl u mv) = to_bv y -> unsigned (add x (repr off)) mod 16 = 15 ->
  exists m', xexec (Riscv.rv64d.execute (T.STORE (Z_to_bv 12 off, ridx b, ridx a, 2))) (ovl u mv) = XDone Riscv.rv64d.RETIRE_SUCCESS (RV.mkS (RV.s_regs (ovl u mv)) m') /\
    forall z, m' z = RV.write_bytes (RV.s_mem (ovl u mv)) (unsigned (add x (repr off))) 2 (unsigned y) z.
Proof. sdn_tac. Qed.

Lemma sw_a1 u mv b a off x y : (b < 32)%N -> (a < 32)%N -> -2048 <= off < 2048 ->
  0x80000000 <= unsigned (add x (repr off)) -> unsigned (add x (repr off)) + 4 <= 2 ^ 32 ->
  good (ovl u mv) -> xval a (ovl u mv) = to_bv x -> xval b (ovl u mv) = to_bv y -> unsigned (add x (repr off)) mod 4 = 0 ->
  exists m', xexec (Riscv.rv64d.execute (T.STORE (Z_to_bv 12 off, ridx b, ridx a, 4))) (ovl u mv) = XDone Riscv.rv64d.RETIRE_SUCCESS (RV.mkS (RV.s_regs (ovl u mv)) m') /\
    forall z, m' z = RV.write_bytes (RV.s_mem (ovl u mv)) (unsigned (add x (repr off))) 4 (unsigned y) z.
Proof. sdn_tac. Qed.

Lemma sw_a2 u mv b a off x y : (b < 32)%N -> (a < 32)%N -> -2048 <= off < 2048 ->
  0x80000000 <= unsigned (add x (repr off)) -> unsigned (add x (repr off)) + 4 <= 2 ^ 32 ->
  good (ovl u mv) -> xval a (ovl u mv) = to_bv x -> xval b (ovl u mv) = to_bv y -> unsigned (add x (repr off)) mod 4 <> 0 -> unsigned (add x (repr off)) mod 16 <= 12 ->
  exists m', xexec (Riscv.rv64d.execute (T.STORE (Z_to_bv 12 off, ridx b, ridx a, 4))) (ovl u mv) = XDone Riscv.rv64d.RETIRE_SUCCESS (RV.mkS (RV.s_regs (ovl u mv)) m') /\
    forall z, m' z = RV.write_bytes (RV.s_mem (ovl u mv)) (unsigned (add x (repr off))) 4 (unsigned y) z.
Proof. sdn_tac. Qed.

Lemma sw_b1 u mv b a off x y : (b < 32)%N -> (a < 32)%N -> -2048 <= off < 2048 ->
  0x80000000 <= unsigned (add x (repr off)) -> unsigned (add x (repr off)) + 4 <= 2 ^ 32 ->
  good (ovl u mv) -> xval a (ovl u mv) = to_bv x -> xval b (ovl u mv) = to_bv y -> unsigned (add x (repr off)) mod 2 = 1 -> 12 < unsigned (add x (repr off)) mod 16 ->
  exists m', xexec (Riscv.rv64d.execute (T.STORE (Z_to_bv 12 off, ridx b, ridx a, 4))) (ovl u mv) = XDone Riscv.rv64d.RETIRE_SUCCESS (RV.mkS (RV.s_regs (ovl u mv)) m') /\
    forall z, m' z = RV.write_bytes (RV.s_mem (ovl u mv)) (unsigned (add x (repr off))) 4 (unsigned y) z.
Proof. sdn_tac. Qed.

Lemma sw_b2 u mv b a off x y : (b < 32)%N -> (a < 32)%N -> -2048 <= off < 2048 ->
  0x80000000 <= unsigned (add x (repr off)) -> unsigned (add x (repr off)) + 4 <= 2 ^ 32 ->
  good (ovl u mv) -> xval a (ovl u mv) = to_bv x -> xval b (ovl u mv) = to_bv y -> unsigned (add x (repr off)) mod 16 = 14 ->
  exists m', xexec (Riscv.rv64d.execute (T.STORE (Z_to_bv 12 off, ridx b, ridx a, 4))) (ovl u mv) = XDone Riscv.rv64d.RETIRE_SUCCESS (RV.mkS (RV.s_regs (ovl u mv)) m') /\
    forall z, m' z = RV.write_bytes (RV.s_mem (ovl u mv)) (unsigned (add x (repr off))) 4 (unsigned y) z.
Proof. sdn_tac. Qed.


Ltac case_fin := auto; try (Z.to_euclidean_division_equations; lia).

Lemma exec_LOAD u mv m rd a off x : good (ovl u mv) -> (rd < 32)%N -> (a < 32)%N -> -2048 <= off < 2048 ->
  xval a (ovl u mv) = to_bv x ->
  0x80000000 <= unsigned (add x (repr off)) -> unsigned (add x (repr off)) + Z.of_nat (msz_bytes m) <= 2 ^ 32 ->
  xexec (Riscv.rv64d.execute (ast_of (LOAD m rd a off))) (ovl u mv) =
    XDone Riscv.rv64d.RETIRE_SUCCESS
      (wx rd (Z_to_bv 64 (RV.read_bytes (RV.s_mem (ovl u mv)) (unsigned (add x (repr off))) (msz_bytes m))) (ovl u mv)).
Proof.
  intros Hg Hrd Ha Ho Hx Hl Hh. destruct m; [| | |now apply exec_LD]; cbn [ast_of msz_bytes] in *.
  all: set (ad := unsigned (add x (repr off))) in *.
  - now apply lb_a.
  - destruct (Z.eq_dec (ad mod 2) 0); [apply lh_a1; case_fin|].
    destruct (Z_lt_dec (ad mod 16) 15); [apply lh_a2; case_fin|]. apply lh_b1; case_fin.
  - destruct (Z.eq_dec (ad mod 4) 0); [apply lw_a1; case_fin|].
    destruct (Z_le_dec (ad mod 16) 12); [apply lw_a2; case_fin|].
    destruct (Z.eq_dec (ad mod 2) 1); [apply lw_b1; case_fin|]. apply lw_b2; case_fin.
Qed.

Lemma exec_STORE u mv m b a off x y : good (ovl u mv) -> (b < 32)%N -> (a < 32)%N -> -2048 <= off < 2048 ->
  xval a (ovl u mv) = to_bv x -> xval b (ovl u mv) = to_bv y ->
  0x80000000 <= unsigned (add x (repr off)) -> unsigned (add x (repr off)) + Z.of_nat (msz_bytes m) <= 2 ^ 32 ->
  exists m', xexec (Riscv.rv64d.execute (ast_of (STORE m b a off))) (ovl u mv) =
      XDone Riscv.rv64d.RETIRE_SUCCESS (RV.mkS (RV.s_regs (ovl u mv)) m') /\
    forall z, m' z = RV.write_bytes (RV.s_mem (ovl u mv)) (unsigned (add x (repr off))) (msz_bytes m) (unsigned y) z.
Proof.
  intros Hg Hb Ha Ho Hx Hy Hl Hh. destruct m; [| | |now apply exec_SD]; cbn [ast_of msz_bytes] in *.
  all: set (ad := unsigned (add x (repr off))) in *.
  - now apply sb_a.
  - destruct (Z.eq_dec (ad mod 2) 0); [apply sh_a1; case_fin|].
    destruct (Z_lt_dec (ad mod 16) 15); [apply sh_a2; case_fin|]. apply sh_b1; case_fin.
  - destruct (Z.eq_dec (ad mod 4) 0); [apply sw_a1; case_fin|].
    destruct (Z_le_dec (ad mod 16) 12); [apply sw_a2; case_fin|].
    destruct (Z.eq_dec (ad mod 2) 1); [apply sw_b1; case_fin|]. apply sw_b2; case_fin.
Qed.
