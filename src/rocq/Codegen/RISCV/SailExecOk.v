(** * The RVM against Sail RV64, execution: one Sail step around an abstract instruction
    ([step_frame]), and the effect of [execute] for every instruction class of [rv_instr].

    The step is run symbolically on [ovl s mv] (control registers concrete). [update_mip],
    which reads only control registers and [mip], is evaluated once on a concrete reference
    state and transferred by non-interference ([xexec_w_sound]). Everything is stated up to
    [sequiv] ([xequiv] on results). *)

From Stdlib Require Import ZArith NArith List String Bool Lia.
From stdpp Require bitvector.definitions.
Require SailStdpp.Base.
Require Riscv.rv64d_types Riscv.rv64d.
From Vellvm Require Import Numeric.Integers.
From Vellvm.Codegen Require Import Sem.Word RISCV.Target RISCV.Instr RISCV.Machine RISCV.SailInst
  RISCV.SailBridge RISCV.SailExec RISCV.SailRegs.
Import ListNotations.
Open Scope Z_scope.

Module Ops := SailStdpp.Operators_mwords.
Module MW := SailStdpp.MachineWord.MachineWord.

(** ** Sail values of RVM operations *)

Lemma v_add (x y : i64) : @Ops.add_vec 64 (to_bv x) (to_bv y) = to_bv (add x y).
Proof. symmetry; apply to_bv_add. Qed.
Lemma v_sub (x y : i64) : @Ops.sub_vec 64 (to_bv x) (to_bv y) = to_bv (sub x y).
Proof. symmetry; apply to_bv_sub. Qed.
Lemma v_and (x y : i64) : @Ops.and_vec 64 (to_bv x) (to_bv y) = to_bv (and x y).
Proof. symmetry; apply to_bv_and. Qed.
Lemma v_or (x y : i64) : @Ops.or_vec 64 (to_bv x) (to_bv y) = to_bv (or x y).
Proof. symmetry; apply to_bv_or. Qed.
Lemma v_xor (x y : i64) : @Ops.xor_vec 64 (to_bv x) (to_bv y) = to_bv (xor x y).
Proof. symmetry; apply to_bv_xor. Qed.

(** The shift amount: the low 6 bits, as a 64-bit word. *)
Lemma v_shamt {k} (n : SailStdpp.Values.mword k) :
  MW.N_to_word (MW.Z_idx 64) (MW.Z_idx (SailStdpp.Values.int_of_mword false n)) = Z_to_bv 64 (bv_unsigned n).
Proof.
  unfold MW.N_to_word, SailStdpp.Values.int_of_mword, MW.word_to_N, MW.Z_idx.
  rewrite N2Z.id, Z2N.id; [reflexivity|]. apply BV.bv_unsigned_in_range.
Qed.

Lemma sub6 (v : SailStdpp.Values.mword 64) : bv_unsigned (@Ops.subrange_vec_dec 64 v (Riscv.rv64d.log2_xlen - 1) 0) = bv_unsigned v mod 64.
Proof. transitivity (Z.modulo (Z.shiftr (bv_unsigned v) 0) (2 ^ 6)); [reflexivity|]. now rewrite Z.shiftr_0_r. Qed.

Lemma v_sll (x : i64) (n : SailStdpp.Values.mword 6) : @riscv_extras.shift_bits_left 64 6 (to_bv x) n = BV.bv_shiftl (to_bv x) (Z_to_bv 64 (bv_unsigned n)).
Proof. unfold riscv_extras.shift_bits_left, Ops.shiftl, MW.logical_shift_left. now rewrite v_shamt. Qed.
Lemma v_sll_r (x y : i64) : @riscv_extras.shift_bits_left 64 6 (to_bv x) (@Ops.subrange_vec_dec 64 (to_bv y) (Riscv.rv64d.log2_xlen - 1) 0)
  = to_bv (shl x (and y (repr 63))).
Proof.
  rewrite v_sll, to_bv_shl. f_equal. apply BV.bv_eq.
  rewrite to_bv_unsigned, and63, BV.Z_to_bv_unsigned, sub6, to_bv_unsigned.
  unfold BV.bv_wrap, BV.bv_modulus. apply Z.mod_small. pose proof (Z.mod_pos_bound (unsigned y) 64). cbn. lia.
Qed.

Lemma v_srl (x : i64) (n : SailStdpp.Values.mword 6) : @riscv_extras.shift_bits_right 64 6 (to_bv x) n = BV.bv_shiftr (to_bv x) (Z_to_bv 64 (bv_unsigned n)).
Proof. unfold riscv_extras.shift_bits_right, Ops.shiftr, MW.logical_shift_right. now rewrite v_shamt. Qed.

Lemma v_sra (x : i64) (n : SailStdpp.Values.mword 6) : @Riscv.rv64d.shift_bits_right_arith 6 64 (to_bv x) n = BV.bv_ashiftr (to_bv x) (Z_to_bv 64 (bv_unsigned n)).
Proof.
  unfold Riscv.rv64d.shift_bits_right_arith, Ops.arith_shiftr, MW.arith_shift_right. f_equal.
  unfold MW.N_to_word, MW.Z_idx, Ops.uint, MW.word_to_N. rewrite N2Z.id, Z2N.id; [reflexivity|]; apply BV.bv_unsigned_in_range.
Qed.

Lemma shamt_r (y : i64) : Z_to_bv 64 (bv_unsigned (@Ops.subrange_vec_dec 64 (to_bv y) (Riscv.rv64d.log2_xlen - 1) 0)) = to_bv (and y (repr 63)).
Proof.
  apply BV.bv_eq. rewrite to_bv_unsigned, and63, BV.Z_to_bv_unsigned, sub6, to_bv_unsigned.
  unfold BV.bv_wrap, BV.bv_modulus. apply Z.mod_small. pose proof (Z.mod_pos_bound (unsigned y) 64). cbn. lia.
Qed.

Lemma shamt_i (i : Z) : 0 <= i < 64 -> Z_to_bv 64 (bv_unsigned (@Ops.subrange_vec_dec 6 (Z_to_bv 6 i) (Riscv.rv64d.log2_xlen - 1) 0)) = to_bv (repr i).
Proof.
  intros H. rewrite to_bv_repr. apply BV.bv_eq. rewrite !BV.Z_to_bv_unsigned.
  transitivity (BV.bv_wrap 64 (Z.modulo (Z.shiftr (BV.bv_wrap 6 i) 0) (2 ^ 6))); [reflexivity|].
  rewrite Z.shiftr_0_r. unfold BV.bv_wrap, BV.bv_modulus. cbn [Z.of_N]. rewrite !(Z.mod_small i); lia.
Qed.

Lemma v_srl_r (x y : i64) : @riscv_extras.shift_bits_right 64 6 (to_bv x) (@Ops.subrange_vec_dec 64 (to_bv y) (Riscv.rv64d.log2_xlen - 1) 0)
  = to_bv (shru x (and y (repr 63))).
Proof. now rewrite v_srl, to_bv_shru, shamt_r. Qed.
Lemma v_sra_r (x y : i64) : @Riscv.rv64d.shift_bits_right_arith 6 64 (to_bv x) (@Ops.subrange_vec_dec 64 (to_bv y) (Riscv.rv64d.log2_xlen - 1) 0)
  = to_bv (shr x (and y (repr 63))).
Proof. now rewrite v_sra, to_bv_shr, shamt_r. Qed.

Lemma v_sll_i (x : i64) i : 0 <= i < 64 -> @riscv_extras.shift_bits_left 64 6 (to_bv x) (@Ops.subrange_vec_dec 6 (Z_to_bv 6 i) (Riscv.rv64d.log2_xlen - 1) 0)
  = to_bv (shl x (repr i)).
Proof. intros H. now rewrite v_sll, to_bv_shl, shamt_i. Qed.
Lemma v_srl_i (x : i64) i : 0 <= i < 64 -> @riscv_extras.shift_bits_right 64 6 (to_bv x) (@Ops.subrange_vec_dec 6 (Z_to_bv 6 i) (Riscv.rv64d.log2_xlen - 1) 0)
  = to_bv (shru x (repr i)).
Proof. intros H. now rewrite v_srl, to_bv_shru, shamt_i. Qed.
Lemma v_sra_i (x : i64) i : 0 <= i < 64 -> @Riscv.rv64d.shift_bits_right_arith 6 64 (to_bv x) (@Ops.subrange_vec_dec 6 (Z_to_bv 6 i) (Riscv.rv64d.log2_xlen - 1) 0)
  = to_bv (shr x (repr i)).
Proof. intros H. now rewrite v_sra, to_bv_shr, shamt_i. Qed.

Lemma v_b64 b : @Riscv.rv64d.zero_extend' 1 64 (Riscv.rv64d.bool_to_bit b) = to_bv (b64 b).
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma v_slt (x y : i64) : @Riscv.rv64d.zopz0zI_s 64 (to_bv x) (to_bv y) = lt x y.
Proof. rewrite lt_bv. reflexivity. Qed.
Lemma v_sltu (x y : i64) : @Riscv.rv64d.zopz0zI_u 64 (to_bv x) (to_bv y) = ltu x y.
Proof.
  rewrite ltu_bv. unfold Riscv.rv64d.zopz0zI_u, Ops.uint, MW.word_to_N.
  rewrite !Z2N.id; [reflexivity| |]; apply BV.bv_unsigned_in_range.
Qed.

Lemma v_imm i : -2048 <= i < 2048 -> @Riscv.rv64d.sign_extend' 12 64 (Z_to_bv 12 i) = to_bv (repr i).
Proof. intros H. apply (to_bv_imm 12 i); [lia | cbn; lia]. Qed.

Lemma slice_low P : bv_unsigned (@TypeCasts.autocast SailStdpp.Values.mword (Riscv.rv64d.xlen - 1 - 0 + 1) Riscv.rv64d.xlen _
    (@Ops.subrange_vec_dec (2 * Riscv.rv64d.xlen) (Ops.get_slice_int (2 * Riscv.rv64d.xlen) P 0) (Riscv.rv64d.xlen - 1) 0))
  = P mod 2 ^ 64.
Proof.
  rewrite Ops.get_slice_int_eta.
  transitivity (Z.modulo (Z.shiftr (Z.modulo (Z.shiftr (P mod 2 ^ 128) 0) (2 ^ 128)) 0) (2 ^ 64)); [reflexivity|].
  rewrite !Z.shiftr_0_r, Z.mod_mod by lia.
  apply Z.mod_mod_divide. exists (2 ^ 64). reflexivity.
Qed.

Lemma v_mul (x y : i64) : Riscv.rv64d.mult_to_bits_half Riscv.rv64d.xlen T.Signed T.Signed (to_bv x) (to_bv y) T.Low = to_bv (mul x y).
Proof.
  apply BV.bv_eq. rewrite to_bv_unsigned. unfold mul. rewrite unsigned_repr_eq, modulus64.
  cbv [Riscv.rv64d.mult_to_bits_half Riscv.rv64d.to_bits_truncate]. rewrite slice_low.
  unfold Ops.sint, MW.word_to_Z. rewrite !to_bv_signed.
  rewrite <- modulus64, <- !unsigned_repr_eq. f_equal.
  apply eqm_samerepr, eqm_mult; apply eqm_signed_unsigned.
Qed.

(** Division and remainder: Sail computes on [Z] and truncates to 64 bits. *)
Lemma trunc64 P : bv_unsigned (Riscv.rv64d.to_bits_truncate 64 P) = P mod 2 ^ 64.
Proof.
  unfold Riscv.rv64d.to_bits_truncate. rewrite Ops.get_slice_int_eta.
  transitivity (Z.modulo (Z.shiftr (P mod 2 ^ 64) 0) (2 ^ 64)); [reflexivity|]. rewrite Z.shiftr_0_r. apply Z.mod_mod. lia.
Qed.
Lemma sint_bv (x : i64) : @Ops.sint 64 (to_bv x) = signed x.
Proof. unfold Ops.sint, MW.word_to_Z. apply to_bv_signed. Qed.
Lemma uint_bv (x : i64) : @Ops.uint 64 (to_bv x) = unsigned x.
Proof. unfold Ops.uint, MW.word_to_N. rewrite Z2N.id by apply BV.bv_unsigned_in_range. apply to_bv_unsigned. Qed.
Lemma eq_zero (y : i64) : eq y zero = (unsigned y =? 0).
Proof. unfold eq. change (unsigned (zero : i64)) with 0. destruct (Rocqlib.zeq _ _), (Z.eqb_spec (unsigned y) 0); congruence. Qed.

Lemma v_div (x y : i64) :
  Riscv.rv64d.to_bits_truncate 64
    (if Riscv.rv64d.not false &&
        ((if @Ops.sint 64 (to_bv y) =? 0 then - (1)
          else Riscv.rv64d.quot_round_zero (@Ops.sint 64 (to_bv x)) (@Ops.sint 64 (to_bv y)))
         >=? SailStdpp.Values.pow2 (Riscv.rv64d.xlen - 1))
     then - SailStdpp.Values.pow2 (Riscv.rv64d.xlen - 1)
     else if @Ops.sint 64 (to_bv y) =? 0 then - (1)
          else Riscv.rv64d.quot_round_zero (@Ops.sint 64 (to_bv x)) (@Ops.sint 64 (to_bv y)))
  = to_bv (rv_div x y).
Proof.
  apply BV.bv_eq. rewrite trunc64, to_bv_unsigned, !sint_bv. unfold rv_div, divs, Riscv.rv64d.quot_round_zero.
  change (SailStdpp.Values.pow2 (Riscv.rv64d.xlen - 1)) with (2 ^ 63). cbn [Riscv.rv64d.not andb].
  rewrite eq_zero, signed_zero. destruct (unsigned y =? 0) eqn:Ey; [reflexivity|].
  rewrite unsigned_repr_eq, modulus64.
  pose proof (signed_range x) as Rx. pose proof (signed_range y) as Ry.
  unfold min_signed, max_signed in *. rewrite half_modulus64 in *.
  assert (Hy : signed y <> 0) by (rewrite <- Z.eqb_neq, signed_zero; exact Ey).
  (* the quotient reaches [2^63] only for [-2^63 / -1], where Sail clamps to [-2^63] *)
  assert (Hq : Z.abs (Z.quot (signed x) (signed y)) <= Z.abs (signed x)).
  { rewrite <- Z.quot_abs by exact Hy. rewrite Z.quot_div_nonneg by lia.
    apply Z.div_le_upper_bound; nia. }
  destruct (Z.geb_spec (Z.quot (signed x) (signed y)) (2 ^ 63)); [|reflexivity].
  replace (Z.quot (signed x) (signed y)) with (2 ^ 63) by lia. reflexivity.
Qed.

Lemma v_divu (x y : i64) :
  Riscv.rv64d.to_bits_truncate 64
    (if Riscv.rv64d.not true &&
        ((if @Ops.uint 64 (to_bv y) =? 0 then - (1)
          else Riscv.rv64d.quot_round_zero (@Ops.uint 64 (to_bv x)) (@Ops.uint 64 (to_bv y)))
         >=? SailStdpp.Values.pow2 (Riscv.rv64d.xlen - 1))
     then - SailStdpp.Values.pow2 (Riscv.rv64d.xlen - 1)
     else if @Ops.uint 64 (to_bv y) =? 0 then - (1)
          else Riscv.rv64d.quot_round_zero (@Ops.uint 64 (to_bv x)) (@Ops.uint 64 (to_bv y)))
  = to_bv (rv_divu x y).
Proof.
  apply BV.bv_eq. rewrite trunc64, to_bv_unsigned, !uint_bv. unfold rv_divu, divu, Riscv.rv64d.quot_round_zero.
  cbn [Riscv.rv64d.not andb]. rewrite eq_zero.
  destruct (unsigned y =? 0) eqn:Ey; rewrite unsigned_repr_eq, modulus64; [reflexivity|].
  pose proof (unsigned_range x). pose proof (unsigned_range y). rewrite modulus64 in *.
  rewrite Z.quot_div_nonneg by lia. reflexivity.
Qed.

Lemma v_rem (x y : i64) :
  Riscv.rv64d.to_bits_truncate 64
    (if @Ops.sint 64 (to_bv y) =? 0 then @Ops.sint 64 (to_bv x)
     else Riscv.rv64d.rem_round_zero (@Ops.sint 64 (to_bv x)) (@Ops.sint 64 (to_bv y)))
  = to_bv (rv_rem x y).
Proof.
  apply BV.bv_eq. rewrite trunc64, to_bv_unsigned, !sint_bv. unfold rv_rem, mods, Riscv.rv64d.rem_round_zero.
  rewrite eq_zero, signed_zero. destruct (unsigned y =? 0); [|now rewrite unsigned_repr_eq, modulus64].
  rewrite <- modulus64, <- unsigned_repr_eq, repr_signed. reflexivity.
Qed.

Lemma v_remu (x y : i64) :
  Riscv.rv64d.to_bits_truncate 64
    (if @Ops.uint 64 (to_bv y) =? 0 then @Ops.uint 64 (to_bv x)
     else Riscv.rv64d.rem_round_zero (@Ops.uint 64 (to_bv x)) (@Ops.uint 64 (to_bv y)))
  = to_bv (rv_remu x y).
Proof.
  apply BV.bv_eq. rewrite trunc64, to_bv_unsigned, !uint_bv. unfold rv_remu, modu, Riscv.rv64d.rem_round_zero.
  rewrite eq_zero. pose proof (unsigned_range x). pose proof (unsigned_range y). rewrite modulus64 in *.
  destruct (unsigned y =? 0) eqn:Ey; [now apply Z.mod_small|].
  apply Z.eqb_neq in Ey. rewrite Z.rem_mod_nonneg by lia. rewrite unsigned_repr_eq, modulus64. reflexivity.
Qed.

(** ** [update_mip]: the timer interrupt becomes pending *)

Definition is_mip (r : T.register) : bool :=
  if T.Decidable_eq_register r (R64 T.mip) then true else false.
Definition Dmip (r : T.register) : bool := is_data r && negb (is_mip r).

Definition ref_mip (mv : bv 64) : RV.sstate :=
  RV.mkS (RVRegs.reg_set (R64 T.mip) mv rs_boot) (fun _ => Z_to_bv 8 0).

(** A boolean test on the final state of a run; [xcheck_sound] reads it back without the
    kernel re-running the computation (it is checked once, by [vm_compute]). *)
Definition xcheck {E R} (P : RV.sstate -> bool) (r : @xres E R) : bool :=
  match r with XDone _ s => P s | _ => false end.

Lemma xcheck_sound {E R} P (r : @xres E R) : xcheck P r = true -> exists x s, r = XDone x s /\ P s = true.
Proof. destruct r; cbn; try discriminate. eauto. Qed.

(** An abbreviation, not a definition: the kernel must never unfold [xcheck] to compare. *)
Abbreviation mip_check mv :=
  (xcheck (fun s' => bv_unsigned (get (R64 T.mip) s') =? 128)
    (xexec_w Dmip is_mip (E := T.exception) (Riscv.rv64d.update_mip tt) (ref_mip mv))).

Lemma mip_check_0 : mip_check (Z_to_bv 64 0) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mip_check_128 : mip_check (Z_to_bv 64 128) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma xexec_update_mip s : good s ->
  xequiv (xexec (Riscv.rv64d.update_mip tt) s) (XDone tt (setr (R64 T.mip) (Z_to_bv 64 128) s)).
Proof.
  intros Hg. pose proof Hg as [Hc Hm].
  assert (Hk : mip_check (get (R64 T.mip) s) = true)
    by (destruct Hm as [Hm | Hm]; rewrite Hm; [exact mip_check_0 | exact mip_check_128]).
  destruct (xcheck_sound _ _ Hk) as (x & s1' & E & Hk'). apply Z.eqb_eq in Hk'.
  destruct (xexec_w_sound _ _ _ _ s _ _ E) as (s2' & H1 & H2 & H3 & H4).
  { intros r Hr. unfold Dmip, is_mip in Hr. cbn [ref_mip RV.s_regs].
    destruct (T.Decidable_eq_register r (R64 T.mip)) as [->|N].
    - now rewrite RVRegs.get_set_same.
    - rewrite andb_true_r in Hr. rewrite RVRegs.get_set_other by exact N.
      symmetry. now apply Hc. }
  rewrite H1. cbn [xequiv]. destruct x. split; [reflexivity|]. split; [|exact H4].
  intros r. cbn [RV.s_regs]. destruct (T.Decidable_eq_register r (R64 T.mip)) as [->|N].
  - rewrite RVRegs.get_set_same, <- H2 by reflexivity.
    apply stdpp.bitvector.definitions.bv_eq. rewrite Hk'. reflexivity.
  - rewrite RVRegs.get_set_other by exact N. apply H3. unfold is_mip.
    now destruct (T.Decidable_eq_register r (R64 T.mip)).
Qed.

(** ** The step frame: states before and after [execute] *)

Lemma good_sequiv s1 s2 : sequiv s1 s2 -> good s2 -> good s1.
Proof.
  intros [Hr _] [Hc Hm]. split.
  - intros r E. rewrite Hr. now apply Hc.
  - now rewrite Hr.
Qed.

(** The state [fetch] and [ext_decode] see: [mip] updated, [minstret_increment] rewritten. *)
Definition pre (s : RV.sstate) : RV.sstate :=
  setr (T.R_bool T.minstret_increment) true (setr (R64 T.mip) (Z_to_bv 64 128) s).

(** The state [execute] starts from: [nextPC] is the fall-through address. *)
Definition pre_x (s : RV.sstate) : RV.sstate :=
  setr (R64 T.nextPC) (Ops.add_vec_int (get (R64 T.PC) s) 4) (pre s).

(** The state after the step: [PC := nextPC], [minstret] incremented. *)
Definition post (s : RV.sstate) : RV.sstate :=
  setr (R64 T.minstret) (Ops.add_vec_int (get (R64 T.minstret) s) 1)
    (setr (R64 T.PC) (get (R64 T.nextPC) s) s).

Ltac seqv := repeat (apply sequiv_set2; [|reflexivity]); apply ovl_sequiv; [assumption | reflexivity].

(** ** [execute] per instruction class *)

Ltac xgo := repeat (progress (xrun; xpop)).
Ltac xcase := lazymatch goal with |- context [xexec (if ?b then _ else _) _] => destruct b end.

Lemma exec_RR t f rd a b x y : (0 < rd < 32)%N -> (a < 32)%N -> (b < 32)%N ->
  xval a t = to_bv x -> xval b t = to_bv y ->
  xexec (Riscv.rv64d.execute (ast_of (RR f rd a b))) t =
    XDone Riscv.rv64d.RETIRE_SUCCESS (wx rd (to_bv (rr_sem f x y)) t).
Proof.
  intros Hrd Ha Hb Hx Hy. destruct f; cbn [ast_of]; xgo; rewrite Hx, Hy; do 2 f_equal; cbn [rr_sem].
  all: first [ apply v_add | apply v_sub | apply v_sll_r | apply v_srl_r | apply v_sra_r | apply v_xor | apply v_or | apply v_and
             | apply v_mul | rewrite v_slt; apply v_b64 | rewrite v_sltu; apply v_b64
             | apply v_div | apply v_divu | apply v_rem | apply v_remu ].
Qed.

Lemma exec_RI t f rd a x imm : (0 < rd < 32)%N -> (a < 32)%N -> imm12 f imm <> None ->
  xval a t = to_bv x ->
  xexec (Riscv.rv64d.execute (ast_of (RI f rd a imm))) t =
    XDone Riscv.rv64d.RETIRE_SUCCESS (wx rd (to_bv (ri_sem f x imm)) t).
Proof.
  intros Hrd Ha Hi Hx. destruct f; cbn [ast_of]; xgo; rewrite Hx; do 2 f_equal; cbn [ri_sem].
  all: unfold imm12, in_range in Hi; destruct (_ && _) eqn:R in Hi; [|congruence]; apply andb_true_iff in R as [R1 R2];
       apply Z.leb_le in R1; apply Z.leb_le in R2.
  all: first [ rewrite v_imm by lia; first [ apply v_add | apply v_xor | apply v_or | apply v_and
                                            | rewrite v_slt; apply v_b64 | rewrite v_sltu; apply v_b64 ]
             | apply v_sll_i; lia | apply v_srl_i; lia | apply v_sra_i; lia ].
Qed.

Lemma bit0_clear (v : SailStdpp.Values.mword 64) (z : SailStdpp.Values.mword 1) : bv_unsigned z = 0 -> bv_unsigned v mod 2 = 0 ->
  Ops.eq_vec (Ops.access_vec_dec v 0) z = true.
Proof.
  intros Hz Hv. rewrite eq_vec_Z, Hz. apply Z.eqb_eq.
  transitivity (Z.modulo (Z.shiftr (bv_unsigned v) 0) (2 ^ 1)); [reflexivity|]. now rewrite Z.shiftr_0_r.
Qed.

Local Ltac xdecide ::= first [ reflexivity | apply bit0_clear; [reflexivity | assumption] ].

Lemma xexec_jump_to u mv (target : SailStdpp.Values.mword 64) : bv_unsigned target mod 2 = 0 ->
  xexec (Riscv.rv64d.jump_to target) (ovl u mv) = XDone Riscv.rv64d.RETIRE_SUCCESS (setr (R64 T.nextPC) target (ovl u mv)).
Proof. intros H. unfold Riscv.rv64d.jump_to. xgo. xcase; xgo; reflexivity. Qed.

Lemma v_target (P : SailStdpp.Values.mword 64) p k off : (0 < k)%N -> - 2 ^ (Z.of_N k - 1) <= off < 2 ^ (Z.of_N k - 1) ->
  bv_unsigned P = p -> @Ops.add_vec 64 P (BV.bv_sign_extend 64 (Z_to_bv k off)) = to_bv (repr (p + off)).
Proof.
  intros Hk Ho Hp. rewrite (to_bv_imm k off Hk Ho).
  assert (P = to_bv (repr p)) as -> by (subst; symmetry; apply to_bv_of_bv).
  rewrite v_add. apply BV.bv_eq. rewrite !to_bv_unsigned. unfold add. rewrite !unsigned_repr_eq, modulus64.
  now rewrite <- Zplus_mod.
Qed.

Lemma even_target p off : p mod 2 = 0 -> Z.even off = true -> bv_unsigned (to_bv (repr (p + off))) mod 2 = 0.
Proof.
  intros Hp Ho. rewrite to_bv_unsigned, unsigned_repr_eq, modulus64.
  apply Z.even_spec in Ho as [k ->].
  rewrite Z.mod_mod_divide by (exists (2 ^ 63); reflexivity). Z.to_euclidean_division_equations; lia.
Qed.

Lemma v_clear0 (v : SailStdpp.Values.mword 64) (z : SailStdpp.Values.mword 1) : bv_unsigned z = 0 ->
  @Ops.update_vec_dec 64 v 0 z = Z_to_bv 64 (Z.land (bv_unsigned v) (-2)).
Proof.
  intros Hz. apply BV.bv_eq. rewrite BV.Z_to_bv_unsigned.
  unfold Ops.update_vec_dec, SailStdpp.Values.update_mword_dec, MW.update_slice, MW.slice.
  rewrite !BV.bv_concat_unsigned', !BV.bv_extract_unsigned, Hz.
  pose proof (BV.bv_unsigned_in_range _ v) as Hv. set (V := bv_unsigned v) in *.
  unfold BV.bv_wrap, BV.bv_modulus, MW.Z_idx in *. cbn [Z.to_N N.add N.sub Z.of_N] in *.
  rewrite Z.shiftl_0_l, Z.shiftr_0_r, Z.mod_1_r, Z.lor_0_l, Zmod_0_l, Z.lor_0_r.
  change (-2) with (Z.lnot (Z.ones 1)). rewrite <- Z.ldiff_land, Z.ldiff_ones_r by lia.
  f_equal. f_equal. apply Z.mod_small. rewrite Z.shiftr_div_pow2 by lia. split.
  - apply Z.div_pos; lia.
  - apply Z.div_lt_upper_bound; [lia|]. exact (proj2 Hv).
Qed.

Lemma v_jalr (x : i64) off (z : SailStdpp.Values.mword 1) : bv_unsigned z = 0 -> -2048 <= off < 2048 ->
  @Ops.update_vec_dec 64 (@Ops.add_vec 64 (to_bv x) (@Riscv.rv64d.sign_extend' 12 64 (Z_to_bv 12 off))) 0 z
  = to_bv (repr (Z.land (unsigned (add x (repr off))) (-2))).
Proof. intros Hz Ho. rewrite v_imm, v_add, v_clear0, to_bv_unsigned, to_bv_repr by assumption. reflexivity. Qed.

Lemma clear0_even (v : SailStdpp.Values.mword 64) (z : SailStdpp.Values.mword 1) : bv_unsigned z = 0 ->
  bv_unsigned (@Ops.update_vec_dec 64 v 0 z) mod 2 = 0.
Proof.
  intros Hz. rewrite v_clear0, BV.Z_to_bv_unsigned by exact Hz. pose proof (BV.bv_unsigned_in_range _ v).
  change (-2) with (Z.lnot (Z.ones 1)). rewrite <- Z.ldiff_land, Z.ldiff_ones_r by lia.
  unfold BV.bv_wrap, BV.bv_modulus. cbn [Z.of_N]. rewrite Z.shiftl_mul_pow2 by lia.
  rewrite Z.mod_mod_divide by (exists (2 ^ 63); reflexivity). apply Z.mod_mul. lia.
Qed.


Lemma jtarget_even (P : SailStdpp.Values.mword 64) p k off : (0 < k)%N -> - 2 ^ (Z.of_N k - 1) <= off < 2 ^ (Z.of_N k - 1) ->
  bv_unsigned P = p -> p mod 2 = 0 -> Z.even off = true ->
  bv_unsigned (@Ops.add_vec 64 P (BV.bv_sign_extend 64 (Z_to_bv k off))) mod 2 = 0.
Proof. intros Hk Ho Hp H2 He. rewrite (v_target P p k off Hk Ho Hp). now apply even_target. Qed.

Ltac jside := first [ eapply jtarget_even; [lia | cbn; lia | eassumption | assumption | assumption]
                    | apply clear0_even; reflexivity ].
#[local] Ltac2 Set XRun.stops := fun () => [reference:(Riscv.rv64d.rX_bits); reference:(Riscv.rv64d.wX_bits); reference:(Riscv.rv64d.jump_to)].
Local Ltac xspec ::= first [ rewrite xexec_rX by lia | rewrite xexec_wX by lia | rewrite xexec_jump_to by jside ].

Lemma exec_JAL u mv rd off p : (rd < 32)%N -> - 2 ^ 20 <= off < 2 ^ 20 -> Z.even off = true ->
  bv_unsigned (get (R64 T.PC) (ovl u mv)) = p -> p mod 2 = 0 ->
  xexec (Riscv.rv64d.execute (ast_of (JAL rd off))) (ovl u mv) = XDone Riscv.rv64d.RETIRE_SUCCESS
    (wx rd (get (R64 T.nextPC) (ovl u mv)) (setr (R64 T.nextPC) (to_bv (repr (p + off))) (ovl u mv))).
Proof.
  intros Hrd Ho He Hp Hp2. cbn [ast_of]. Time xgo. rewrite <- (v_target (get (R64 T.PC) (ovl u mv)) p 21 off) by (first [lia | cbn; lia | assumption]). reflexivity.
Qed.

Lemma c_eq (x y : i64) : @Ops.eq_vec 64 (to_bv x) (to_bv y) = eq x y.
Proof. now rewrite eq_vec_Z, eq_bv. Qed.
Lemma c_ne (x y : i64) : @Ops.neq_vec 64 (to_bv x) (to_bv y) = negb (eq x y).
Proof. unfold Ops.neq_vec. now rewrite c_eq. Qed.
Lemma c_ge (x y : i64) : @Riscv.rv64d.zopz0zKzJ_s 64 (to_bv x) (to_bv y) = negb (lt x y).
Proof. rewrite <- v_slt. unfold Riscv.rv64d.zopz0zKzJ_s, Riscv.rv64d.zopz0zI_s. rewrite Z.geb_leb, Z.leb_antisym. reflexivity. Qed.
Lemma c_geu (x y : i64) : @Riscv.rv64d.zopz0zKzJ_u 64 (to_bv x) (to_bv y) = negb (ltu x y).
Proof. rewrite <- v_sltu. unfold Riscv.rv64d.zopz0zKzJ_u, Riscv.rv64d.zopz0zI_u. rewrite Z.geb_leb, Z.leb_antisym. reflexivity. Qed.

Lemma exec_BR u mv f a b off x y p : (a < 32)%N -> (b < 32)%N -> - 2 ^ 12 <= off < 2 ^ 12 -> Z.even off = true ->
  bv_unsigned (get (R64 T.PC) (ovl u mv)) = p -> p mod 2 = 0 ->
  xval a (ovl u mv) = to_bv x -> xval b (ovl u mv) = to_bv y ->
  xexec (Riscv.rv64d.execute (ast_of (BR f a b off))) (ovl u mv) = XDone Riscv.rv64d.RETIRE_SUCCESS
    (if br_sem f x y then setr (R64 T.nextPC) (to_bv (repr (p + off))) (ovl u mv) else ovl u mv).
Proof.
  intros Ha Hb Ho He Hp Hp2 Hx Hy.
  destruct f; cbn [ast_of br_sem]; xgo; rewrite Hx, Hy;
    rewrite ?c_eq, ?c_ne, ?v_slt, ?c_ge, ?v_sltu, ?c_geu;
    xcase; cbn [negb]; xgo;
    try reflexivity;
    rewrite <- (v_target (get (R64 T.PC) (ovl u mv)) p 13 off) by (first [lia | cbn; lia | assumption]); reflexivity.
Qed.

Lemma exec_JALR u mv rd a off x : (rd < 32)%N -> (a < 32)%N -> -2048 <= off < 2048 ->
  xval a (ovl u mv) = to_bv x ->
  xexec (Riscv.rv64d.execute (ast_of (JALR rd a off))) (ovl u mv) = XDone Riscv.rv64d.RETIRE_SUCCESS
    (wx rd (get (R64 T.nextPC) (ovl u mv))
       (setr (R64 T.nextPC) (to_bv (repr (Z.land (unsigned (add x (repr off))) (-2)))) (ovl u mv))).
Proof.
  intros Hrd Ha Ho Hx. cbn [ast_of]. xgo. rewrite Hx, v_jalr by (first [reflexivity | lia]). reflexivity.
Qed.

(** ** One Sail step around an abstract instruction *)

#[local] Ltac2 Set XRun.stops := fun () => [reference:(Riscv.rv64d.update_mip);
  reference:(Riscv.rv64d.fetch); reference:(Riscv.rv64d.ext_decode); reference:(Riscv.rv64d.execute)].
Local Ltac xspec ::= match goal with H : forall t, sequiv t _ -> xexec _ t = _ |- _ => rewrite H by (unfold pre; seqv) end.

Lemma step_frame s w ins s2 :
  good s ->
  (forall t, sequiv t (pre s) -> xexec (Riscv.rv64d.fetch tt) t = XDone (T.F_Base w) t) ->
  (forall t, sequiv t (pre s) -> xexec (Riscv.rv64d.ext_decode w) t = XDone ins t) ->
  xequiv (xexec (Riscv.rv64d.execute ins) (pre_x s)) (XDone Riscv.rv64d.RETIRE_SUCCESS s2) ->
  good s2 -> get (R64 T.mip) s2 = Z_to_bv 64 128 ->
  xequiv (xexec rv_step s) (XDone tt (post s2)).
Proof.
  intros Hg Hf Hd Hx Hg2 Hm2.
  eapply xequiv_trans; [apply xexec_sequiv, sequiv_sym, (ovl_sequiv s _ Hg eq_refl)|].
  unfold rv_step, Boot.step.
  xrun.
  eapply xequiv_trans;
    [xequiv_ctx; apply xexec_update_mip; eapply good_sequiv; [apply (ovl_sequiv s _ Hg eq_refl) | exact Hg] |].
  xpop.
  (repeat (progress (xrun; xpop))).
  eapply xequiv_trans;
    [xequiv_ctx; eapply xequiv_trans; [apply xexec_sequiv with (s2 := pre_x s); unfold pre_x, pre; seqv | exact Hx] |].
  xpop.
  eapply xequiv_trans;
    [xequiv_ctx; apply xexec_sequiv with (s2 := ovl s2 (Z_to_bv 64 128)); apply sequiv_sym, ovl_sequiv; assumption |].
  (repeat (progress (xrun; xpop))).
  cbn [xequiv]. split; [reflexivity|]. unfold post.
  repeat (apply sequiv_set2; [|reflexivity]). apply ovl_sequiv; assumption.
Qed.
