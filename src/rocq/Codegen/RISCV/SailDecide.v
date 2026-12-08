(** * Deciding the boolean tests [xrun] meets on symbolic data.

    A test is a boolean built from [eq_vec] on slices of symbolic bitvectors, [Z.eqb],
    [Z.leb], [Z.ltb] and the boolean connectives. [xdec] turns slices into [Z] division and
    modulo of [bv_unsigned], evaluates closed literals, then decides atom by atom with
    [Z.div_mod_to_equations; lia] over the hypotheses (splitting on an atom the context does
    not determine). [xrun_split] is [xrun] that, when stuck on an [if] whose [eq_vec] atom is
    undetermined, case-splits on it and runs both branches. *)

From Stdlib Require Import ZArith Lia.
From Ltac2 Require Ltac2.
From stdpp Require bitvector.definitions.
Require SailStdpp.Base.
Require Riscv.rv64d_types Riscv.rv64d.
From Vellvm.Codegen Require Import Sail.Run RISCV.SailInst RISCV.SailExec.
Open Scope Z_scope.

Module Ops := SailStdpp.Operators_mwords.
Module MW := SailStdpp.MachineWord.MachineWord.

Lemma eq_vec_Z {n} (x y : SailStdpp.Values.mword n) : Ops.eq_vec x y = Z.eqb (bv_unsigned x) (bv_unsigned y).
Proof.
  unfold Ops.eq_vec, MW.eqb.
  destruct (Z.eqb_spec (bv_unsigned x) (bv_unsigned y)) as [E|E].
  - apply stdpp.decidable.bool_decide_eq_true. now apply stdpp.bitvector.definitions.bv_eq.
  - apply stdpp.decidable.bool_decide_eq_false. intros ->. now apply E.
Qed.

Lemma shiftr_mod (x lo n : Z) : 0 <= lo ->
  Z.modulo (Z.shiftr x lo) (Z.pow 2 n) = Z.modulo (Z.div x (Z.pow 2 lo)) (Z.pow 2 n).
Proof. intros; now rewrite Z.shiftr_div_pow2. Qed.

Lemma lor_shiftl_add (x y n : Z) : 0 <= n -> 0 <= y < 2 ^ n ->
  Z.lor (Z.shiftl x n) y = x * 2 ^ n + y.
Proof.
  intros Hn Hy. rewrite Z.shiftl_mul_pow2 by lia.
  assert (L : Z.land (x * 2 ^ n) y = 0).
  { apply Z.bits_inj'; intros i Hi. rewrite Z.land_spec, Z.bits_0.
    destruct (Z.ltb_spec i n).
    - rewrite Z.mul_pow2_bits_low by lia. reflexivity.
    - destruct (Z.eq_dec y 0) as [->|]; [now rewrite Z.bits_0, Bool.andb_false_r|].
      rewrite (Z.bits_above_log2 y i); [now rewrite Bool.andb_false_r|lia|].
      apply Z.lt_le_trans with n; [|lia]. apply Z.log2_lt_pow2; lia. }
  rewrite <- (Z.lxor_lor _ _ L). symmetry. now apply Z.add_nocarry_lxor.
Qed.

Lemma bv_unsigned_range {n} (x : bv n) : 0 <= bv_unsigned x < 2 ^ Z.of_N n.
Proof.
  pose proof (stdpp.bitvector.definitions.bv_unsigned_in_range n x) as H.
  unfold stdpp.bitvector.definitions.bv_modulus in H. lia.
Qed.

Lemma uint_unsigned {n} (x : SailStdpp.Values.mword n) : Ops.uint x = bv_unsigned x.
Proof.
  unfold Ops.uint, MW.word_to_N. apply Z2N.id.
  pose proof (stdpp.bitvector.definitions.bv_unsigned_in_range _ x). lia.
Qed.

(** [bv_unsigned] of slices, bits, casts and concatenations (all at concrete widths) as
    [Z] arithmetic; closed literals to numerals. Works on the goal. *)
Ltac xdec_atoms :=
  repeat match goal with
  | |- context [@bv_unsigned ?n (@Ops.subrange_vec_dec ?m ?v ?hi ?lo)] =>
      let k1 := eval vm_compute in (Z.pow 2 lo) in
      let k2 := eval vm_compute in (Z.pow 2 (hi - lo + 1)) in
      let H := fresh in
      assert (H : @bv_unsigned n (@Ops.subrange_vec_dec m v hi lo) = Z.modulo (Z.div (bv_unsigned v) k1) k2)
        by (etransitivity; [reflexivity|apply (shiftr_mod _ lo (hi - lo + 1)); discriminate]);
      rewrite H; clear H
  | |- context [@bv_unsigned ?n (@Ops.access_vec_dec ?m ?v ?i)] =>
      let k1 := eval vm_compute in (Z.pow 2 i) in
      let H := fresh in
      assert (H : @bv_unsigned n (@Ops.access_vec_dec m v i) = Z.modulo (Z.div (bv_unsigned v) k1) 2)
        by (etransitivity; [reflexivity|apply (shiftr_mod _ i 1); discriminate]);
      rewrite H; clear H
  | |- context [@bv_unsigned ?n (@SailStdpp.TypeCasts.autocast _ ?a ?b ?I ?x)] =>
      let H := fresh in
      assert (H : @bv_unsigned n (@SailStdpp.TypeCasts.autocast _ a b I x) = bv_unsigned x) by reflexivity;
      rewrite H; clear H
  | |- context [@bv_unsigned ?n (@Ops.concat_vec ?a ?b ?x ?y)] =>
      let bb := eval vm_compute in b in
      let k := eval vm_compute in (Z.pow 2 b) in
      let M := eval vm_compute in (Z.pow 2 (a + b)) in
      let H := fresh in
      assert (H : @bv_unsigned n (@Ops.concat_vec a b x y) = Z.modulo (bv_unsigned x * k + bv_unsigned y) M)
        by (transitivity (Z.modulo (Z.lor (Z.shiftl (bv_unsigned x) bb) (bv_unsigned y)) M);
            [reflexivity
            | rewrite (lor_shiftl_add _ _ bb) by (try discriminate; apply (bv_unsigned_range y));
              reflexivity]);
      rewrite H; clear H
  | |- context [@Ops.uint ?n ?x] => rewrite (@uint_unsigned n x)
  | |- context [@bv_unsigned ?n (@Ops.add_vec_int ?m ?x ?r)] =>
      let M := eval vm_compute in (Z.pow 2 m) in
      let H := fresh in
      assert (H : @bv_unsigned n (@Ops.add_vec_int m x r) = Z.modulo (bv_unsigned x + Z.modulo r M) M)
        by reflexivity;
      rewrite H; clear H
  | |- context [@bv_unsigned ?n (@Ops.add_vec ?m ?x ?y)] =>
      let M := eval vm_compute in (Z.pow 2 m) in
      let H := fresh in
      assert (H : @bv_unsigned n (@Ops.add_vec m x y) = Z.modulo (bv_unsigned x + bv_unsigned y) M)
        by reflexivity;
      rewrite H; clear H
  | |- context [@bv_unsigned ?n (@Ops.sub_vec ?m ?x ?y)] =>
      let M := eval vm_compute in (Z.pow 2 m) in
      let H := fresh in
      assert (H : @bv_unsigned n (@Ops.sub_vec m x y) = Z.modulo (bv_unsigned x - bv_unsigned y) M)
        by reflexivity;
      rewrite H; clear H
  | |- context [@bv_unsigned ?n (@Riscv.rv64d.zero_extend' ?a ?m ?x)] =>
      let M := eval vm_compute in (Z.pow 2 m) in
      let H := fresh in
      assert (H : @bv_unsigned n (@Riscv.rv64d.zero_extend' a m x) = Z.modulo (bv_unsigned x) M)
        by reflexivity;
      rewrite H; clear H
  | |- context [@bv_unsigned ?n ?t] =>
      tryif (match t with context [?x] => is_var x end) then fail else
      let z := eval vm_compute in (@bv_unsigned n t) in
      change (@bv_unsigned n t) with z
  | |- context [@bv_unsigned ?n (MW.N_to_word ?a ?b)] =>
      let z := eval vm_compute in (@bv_unsigned n (MW.N_to_word a b)) in
      change (@bv_unsigned n (MW.N_to_word a b)) with z
  | |- context [@bv_unsigned ?n (Z_to_bv ?m ?z)] =>
      let k := eval vm_compute in (Z.pow 2 (Z.of_N m)) in
      let H := fresh in
      assert (H : @bv_unsigned n (Z_to_bv m z) = Z.modulo z k) by reflexivity;
      rewrite H; clear H
  end.

(** Widths of [bv_unsigned] in normal form ([lia] compares atoms syntactically). *)
Ltac xnorm_goal := repeat match goal with
  | |- context [@bv_unsigned ?n ?x] =>
      let n' := eval vm_compute in n in
      tryif constr_eq n n' then fail else change (@bv_unsigned n x) with (@bv_unsigned n' x)
  end.
Ltac xnorm_hyps := repeat match goal with
  | H : context [@bv_unsigned ?n ?x] |- _ =>
      let n' := eval vm_compute in n in
      tryif constr_eq n n' then fail else change (@bv_unsigned n x) with (@bv_unsigned n' x) in H
  end.

Ltac xz := Z.to_euclidean_division_equations; lia.
Ltac xred := cbn -[Z.eqb Z.leb Z.ltb Z.modulo Z.div Z.rem Z.quot bv_unsigned RVRegs.reg_get].

(** Decide atom by atom, left to right; an atom the context does not determine is split. *)
Ltac xdec_eval :=
  lazymatch goal with
  | |- context [Z.eqb ?a ?b] =>
      first [ let H := fresh in assert (H : a = b) by xz; rewrite (proj2 (Z.eqb_eq a b) H); clear H
            | let H := fresh in assert (H : a <> b) by xz; rewrite (proj2 (Z.eqb_neq a b) H); clear H
            | destruct (Z.eqb_spec a b) ];
      xred; xdec_eval
  | |- context [Z.leb ?a ?b] =>
      first [ let H := fresh in assert (H : a <= b) by xz; rewrite (proj2 (Z.leb_le a b) H); clear H
            | let H := fresh in assert (H : b < a) by xz; rewrite (proj2 (Z.leb_gt a b) H); clear H
            | destruct (Z.leb_spec0 a b) ];
      xred; xdec_eval
  | |- context [Z.ltb ?a ?b] =>
      first [ let H := fresh in assert (H : a < b) by xz; rewrite (proj2 (Z.ltb_lt a b) H); clear H
            | let H := fresh in assert (H : b <= a) by xz; rewrite (proj2 (Z.ltb_ge a b) H); clear H
            | destruct (Z.ltb_spec0 a b) ];
      xred; xdec_eval
  | |- _ => first [ reflexivity | exfalso; xz
                  | lazymatch goal with |- context [if ?c then _ else _] => destruct c end;
                    xred; xdec_eval ]
  end.

(** The decoder's field-pattern tests ([cbn] alone does not unfold them). *)
Ltac xunfold_matches := unfold Riscv.rv64d.width_enc_backwards, Riscv.rv64d.bool_bit_backwards,
    Riscv.rv64d.bool_bit_backwards_matches, Riscv.rv64d.encdec_amoop_backwards_matches, Riscv.rv64d.encdec_biop_backwards_matches,
    Riscv.rv64d.encdec_bop_backwards_matches, Riscv.rv64d.encdec_cbop_backwards_matches, Riscv.rv64d.encdec_cbop_zicbop_backwards_matches,
    Riscv.rv64d.encdec_csrop_backwards_matches, Riscv.rv64d.encdec_freg_backwards_matches, Riscv.rv64d.encdec_fvffunct6_backwards_matches,
    Riscv.rv64d.encdec_fvfmafunct6_backwards_matches, Riscv.rv64d.encdec_fvfmfunct6_backwards_matches, Riscv.rv64d.encdec_fvvfunct6_backwards_matches,
    Riscv.rv64d.encdec_fvvmafunct6_backwards_matches, Riscv.rv64d.encdec_fvvmfunct6_backwards_matches, Riscv.rv64d.encdec_fwffunct6_backwards_matches,
    Riscv.rv64d.encdec_fwvffunct6_backwards_matches, Riscv.rv64d.encdec_fwvfmafunct6_backwards_matches, Riscv.rv64d.encdec_fwvfunct6_backwards_matches,
    Riscv.rv64d.encdec_fwvvfunct6_backwards_matches, Riscv.rv64d.encdec_fwvvmafunct6_backwards_matches, Riscv.rv64d.encdec_indexed_mop_backwards_matches,
    Riscv.rv64d.encdec_iop_backwards_matches, Riscv.rv64d.encdec_lsop_backwards_matches, Riscv.rv64d.encdec_mmfunct6_backwards_matches,
    Riscv.rv64d.encdec_mul_op_backwards_matches, Riscv.rv64d.encdec_mvvfunct6_backwards_matches, Riscv.rv64d.encdec_mvvmafunct6_backwards_matches,
    Riscv.rv64d.encdec_mvxfunct6_backwards_matches, Riscv.rv64d.encdec_mvxmafunct6_backwards_matches, Riscv.rv64d.encdec_nifunct6_backwards_matches,
    Riscv.rv64d.encdec_nisfunct6_backwards_matches, Riscv.rv64d.encdec_ntl_backwards_matches, Riscv.rv64d.encdec_nvfunct6_backwards_matches,
    Riscv.rv64d.encdec_nvsfunct6_backwards_matches, Riscv.rv64d.encdec_nxfunct6_backwards_matches, Riscv.rv64d.encdec_nxsfunct6_backwards_matches,
    Riscv.rv64d.encdec_reg_backwards_matches, Riscv.rv64d.encdec_rfvvfunct6_backwards_matches, Riscv.rv64d.encdec_rfwvvfunct6_backwards_matches,
    Riscv.rv64d.encdec_rivvfunct6_backwards_matches, Riscv.rv64d.encdec_rmvvfunct6_backwards_matches, Riscv.rv64d.encdec_rounding_mode_backwards_matches,
    Riscv.rv64d.encdec_uop_backwards_matches, Riscv.rv64d.encdec_vaesdf_backwards_matches, Riscv.rv64d.encdec_vaesdm_backwards_matches,
    Riscv.rv64d.encdec_vaesef_backwards_matches, Riscv.rv64d.encdec_vaesem_backwards_matches, Riscv.rv64d.encdec_vfnunary0_vs1_backwards_matches,
    Riscv.rv64d.encdec_vfunary0_vs1_backwards_matches, Riscv.rv64d.encdec_vfunary1_vs1_backwards_matches, Riscv.rv64d.encdec_vfwunary0_vs1_backwards_matches,
    Riscv.rv64d.encdec_vicmpfunct6_backwards_matches, Riscv.rv64d.encdec_vifunct6_backwards_matches, Riscv.rv64d.encdec_vimcfunct6_backwards_matches,
    Riscv.rv64d.encdec_vimfunct6_backwards_matches, Riscv.rv64d.encdec_vimsfunct6_backwards_matches, Riscv.rv64d.encdec_visgfunct6_backwards_matches,
    Riscv.rv64d.encdec_vlewidth_backwards_matches, Riscv.rv64d.encdec_vreg_backwards_matches, Riscv.rv64d.encdec_vsha2_backwards_matches,
    Riscv.rv64d.encdec_vvcmpfunct6_backwards_matches, Riscv.rv64d.encdec_vvfunct6_backwards_matches, Riscv.rv64d.encdec_vvmcfunct6_backwards_matches,
    Riscv.rv64d.encdec_vvmfunct6_backwards_matches, Riscv.rv64d.encdec_vvmsfunct6_backwards_matches, Riscv.rv64d.encdec_vxcmpfunct6_backwards_matches,
    Riscv.rv64d.encdec_vxfunct6_backwards_matches, Riscv.rv64d.encdec_vxmcfunct6_backwards_matches, Riscv.rv64d.encdec_vxmfunct6_backwards_matches,
    Riscv.rv64d.encdec_vxmsfunct6_backwards_matches, Riscv.rv64d.encdec_vxsgfunct6_backwards_matches, Riscv.rv64d.encdec_wmvvfunct6_backwards_matches,
    Riscv.rv64d.encdec_wmvxfunct6_backwards_matches, Riscv.rv64d.encdec_wrsop_backwards_matches, Riscv.rv64d.encdec_wvfunct6_backwards_matches,
    Riscv.rv64d.encdec_wvvfunct6_backwards_matches, Riscv.rv64d.encdec_wvxfunct6_backwards_matches, Riscv.rv64d.encdec_wxfunct6_backwards_matches,
    Riscv.rv64d.encdec_zicondop_backwards_matches, Riscv.rv64d.encdec_zilx_mode_backwards_matches, Riscv.rv64d.encdec_zvabd_vabd_func6_backwards_matches,
    Riscv.rv64d.encdec_zvabd_vwabda_func6_backwards_matches, Riscv.rv64d.vext_vs1_backwards_matches, Riscv.rv64d.width_enc_backwards_matches,
    Riscv.rv64d.width_enc_wide_backwards_matches.

Ltac xdec_pre :=
  xunfold_matches;
  unfold Riscv.rv64d.xlen, Riscv.rv64d.xlen_bytes, Riscv.rv64d.log2_xlen, Riscv.rv64d.flen, Riscv.rv64d.__id;
  cbn -[Ops.eq_vec Ops.subrange_vec_dec Ops.access_vec_dec Ops.concat_vec bv_unsigned MW.N_to_word
        Z.eqb Z.leb Z.ltb Z.modulo Z.div Z.rem Z.quot Ops.uint Ops.add_vec_int Ops.add_vec Ops.sub_vec
        Riscv.rv64d.zero_extend' RVRegs.reg_get];
  unfold Riscv.rv64d.rem_positive_round_zero, Riscv.rv64d.rem_round_zero, Riscv.rv64d.zopz0zI_u,
    Riscv.rv64d.zopz0zK_u, Riscv.rv64d.zopz0zIzJ_u, Riscv.rv64d.zopz0zKzJ_u;
  rewrite ?eq_vec_Z, ?Z.gtb_ltb, ?Z.geb_leb; xdec_atoms; xnorm_goal; xnorm_hyps; xred.

Ltac xdec := xdec_pre; xdec_eval.

(** Case split on the first [eq_vec] atom of [b] that the context does not determine. *)
Ltac xsplit_bool b :=
  match b with
  | context [Ops.eq_vec ?x ?y] =>
      let e := constr:(Ops.eq_vec x y) in
      assert_fails (assert (e = true) by xdec);
      assert_fails (assert (e = false) by xdec);
      let E := fresh "E" in
      destruct e eqn:E;
      revert E; rewrite eq_vec_Z; xdec_atoms; intro E;
      [apply Z.eqb_eq in E | apply Z.eqb_neq in E]
  end.

(** A stuck boolean [b] in the goal: rewrite it to its value, else split. *)
Ltac xcase_bool b :=
  first [ let H := fresh in assert (H : b = true) by xdec; rewrite H; clear H
        | let H := fresh in assert (H : b = false) by xdec; rewrite H; clear H
        | xsplit_bool b ].

Module XS.
  Import Ltac2.Ltac2.
  (** [t] (a [match]) with its innermost stuck scrutinee exposed: returns a term convertible
      to [t] and that scrutinee, which is a boolean. *)
  Ltac2 rec dig (t : constr) : constr * constr :=
    match Constr.Unsafe.kind t with
    | Constr.Unsafe.Case ci ret iv sc br =>
        if Constr.equal (Constr.type sc) 'bool then (t, sc) else
        let sc1 := XRun.whd_full sc in
        let sc2 := match Constr.Unsafe.kind sc1 with
                   | Constr.Unsafe.Case _ _ _ _ _ => sc1 | _ => XRun.whd sc end in
        let (sc', b) := dig sc2 in
        (Constr.Unsafe.make (Constr.Unsafe.Case ci ret iv sc' br), b)
    | _ => Control.zero Not_found
    end.
  Ltac2 split () :=
    lazy_match! goal with
    | [ |- context c [ xexec ?m ?s ] ] =>
        let m' := let m1 := XRun.whd_full m in
          lazy_match! m1 with I.Ret _ => m1 | I.Next _ _ => m1 | _ => XRun.whd m end in
        let (m'', b) := dig m' in
        let x := constr:(xexec $m $s) in
        XRun.use c x x (fun p => constr:(xu_unf $p $m $m'' $s eq_refl)) constr:(xexec $m'' $s);
        ltac1:(b |- xcase_bool b) (Ltac1.of_constr b)
    end.
End XS.

(** Functions kept folded while stepping, so that tests reach [xdecide] small. *)
Ltac2 Set XRun.stops := fun () =>
  [reference:(Ops.eq_vec); reference:(Ops.subrange_vec_dec); reference:(Ops.access_vec_dec);
   reference:(Ops.concat_vec); reference:(Z.eqb); reference:(Z.leb); reference:(Z.ltb);
   reference:(RVRegs.reg_get)].

Ltac xdecide ::= first [ reflexivity | xdec ].
Ltac xsplit := ltac2:(Control.enter XS.split).
Ltac xrun1 := ltac2:(Control.enter XRun.run).
(** [xrun]; when stuck, try the hook [xhook] (e.g. rewriting a register read; it must make
    progress or fail), else split on a stuck [if]; continue in every branch. *)
Ltac xhook := fail.
Ltac xrun_split := xrun1; try (first [progress xpop | xhook | xsplit]; xrun_split).

(** ** Decoders: a chain of blocks [bind T (fun w => match w with Some r => ret r | None => R)].
    [xblocks] runs one block [T] at a time (on a small goal), so the rest [R] of the chain
    never sits inside a goal that [xrun] steps. *)
Lemma xblock {E A} (T : I.iMon (fun _ => E) (option A)) (R : I.iMon (fun _ => E) A) s o s' :
  xexec T s = XDone o s' ->
  xexec (I.iMon_bind T (fun w => match w with Some r => I.Ret r | None => R end)) s =
  match o with Some r => XDone r s' | None => xexec R s' end.
Proof. intros H. rewrite xexec_bind, H. now destruct o. Qed.

(** A block's result may itself be a test ([if c then Some _ else None]). *)
Ltac xblock_if :=
  lazymatch goal with
  | |- match (if ?c then _ else _) with _ => _ end = _ => xcase_bool c; lazy beta iota
  end.

Ltac xblocks :=
  eapply eq_trans;
  [ eapply xblock; xrun_split; reflexivity
  | lazy beta iota; repeat xblock_if; first [ xblocks | idtac ] ].
