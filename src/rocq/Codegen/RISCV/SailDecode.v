(** * The RVM against Sail RV64, fetch and decode.
    - [fetch_bytes]: the four bytes at an RVM fetch address hold [rv_encode i].
    - [xexec_pmpCheck]: Sail's PMP check passes in machine mode on a [good] state.
    - [decode_ok]: Sail's decoder maps the word [enc_bits i] to [ast_of i].
    The decoder is a chain of blocks, one per encoding pattern; [xblocks] (SailDecide.v)
    runs it block by block, deciding every pattern test from the field equations [xenc]
    extracts out of [rv_encode]. *)

From Stdlib Require Import ZArith NArith List String Bool Lia.
From Ltac2 Require Ltac2.
From stdpp Require bitvector.definitions.
Require Riscv.rv64d_types Riscv.rv64d.
From Vellvm Require Import Numeric.Integers.
From Vellvm.Codegen Require Import Sem.Word RISCV.Instr RISCV.Machine RISCV.Image Sail.Run
  RISCV.SailInst RISCV.SailExec RISCV.SailRegs RISCV.SailDecide.
Import ListNotations.
Open Scope Z_scope.
(** ** Field equations of an encoded instruction *)

Ltac xpow := repeat match goal with |- context [Z.pow 2 ?n] =>
  let k := eval vm_compute in (Z.pow 2 n) in change (Z.pow 2 n) with k end.

(** [E : rv_encode i = Some w] (constructor and function of [i] concrete) becomes the
    hypotheses: register fields below 32, immediate ranges, and [w] as a sum of fields. *)
Ltac xenc E :=
  cbn [rv_encode imm12 enc_i rfun_code ifun_f3 bfun_f3 fst snd] in E;
  repeat match type of E with
  | context [if ?c then _ else _] =>
      let C := fresh "C" in destruct c eqn:C; cbn [option_map] in E; [|discriminate E]
  end;
  injection E as E;
  unfold enc_i, reg_ok, in_range, sh, rz, bits in *;
  repeat match goal with
  | C : (_ && _)%bool = true |- _ => apply andb_prop in C; destruct C
  | C : (_ <? _)%N = true |- _ => apply N.ltb_lt in C
  | C : (_ <=? _) = true |- _ => apply Z.leb_le in C
  | C : Z.even _ = true |- _ => apply Z.even_spec in C; destruct C
  end;
  rewrite ?Z.land_ones, ?Z.shiftr_div_pow2, ?Z.shiftl_mul_pow2 in E by lia;
  revert E; xpow; intro E.

Lemma Z_to_bv_32 w : 0 <= w < 4294967296 -> bv_unsigned (Z_to_bv 32 w) = w.
Proof. intros; now apply stdpp.bitvector.definitions.Z_to_bv_small. Qed.

(** Equality of decoded and expected ASTs: componentwise, bitvectors through [Z]. *)
Ltac xeq :=
  first [ reflexivity
        | apply stdpp.bitvector.definitions.bv_eq; xdec_atoms; xnorm_goal; xz
        | progress f_equal; xeq
        | xdec ].

Ltac xdecode :=
  lazymatch goal with
  | E : rv_encode ?i = Some ?w, Hh : hint_free ?i = true |- _ =>
  cbn [hint_free] in Hh; rewrite ?Bool.negb_true_iff, ?N.eqb_neq in Hh;
  let E' := fresh "E'" in pose proof E as E';
  unfold enc_bits; rewrite E; xenc E';
  let Hv := fresh "Hv" in
  assert (Hv : bv_unsigned (Z_to_bv 32 w) = w) by (apply Z_to_bv_32; lia);
  revert Hv; generalize (Z_to_bv 32 w); intros ? Hv;
  cbn [ast_of]; unfold ridx;
  unfold Riscv.rv64d.ext_decode, Riscv.rv64d.encdec_backwards;
  xblocks; xeq end.


Ltac xread := match goal with
  | Hg : good ?s |- context [RVRegs.reg_get ?r (RV.s_regs ?s)] =>
      rewrite (good_ctrl s r Hg eq_refl);
      let x := eval vm_compute in (RVRegs.reg_get r rs_boot) in
      change (RVRegs.reg_get r rs_boot) with x
  end.
Ltac xhook ::= xread.


Lemma rv_encode_range i w : rv_encode i = Some w -> 0 <= w < 2 ^ 32.
Proof.
  destruct i; [destruct f|destruct f|destruct m|destruct m|destruct f| |]; intros E; xenc E;
    Z.to_euclidean_division_equations; lia.
Qed.

(** ** Fetch: the image's bytes at an instruction address *)

Lemma read_bytes_decode (m : Z -> bv 8) (a : Z) (bs : list i8) :
  (forall j, (j < List.length bs)%nat -> m (a + Z.of_nat j)%Z = Z_to_bv 8 (unsigned (nth j bs zero))) ->
  RV.read_bytes m a (List.length bs) = decode_le bs.
Proof.
  revert a; induction bs as [|b bs IH]; intros a H; [reflexivity|].
  cbn [List.length RV.read_bytes decode_le].
  rewrite IH.
  - specialize (H 0%nat ltac:(cbn; lia)). rewrite Z.add_0_r in H. rewrite H.
    rewrite stdpp.bitvector.definitions.Z_to_bv_small; [reflexivity|].
    pose proof (unsigned_range b) as R. cbn [nth].
    change (@modulus 8) with 256 in R. change (definitions.bv_modulus 8) with 256. lia.
  - intros j Hj. replace (a + 1 + Z.of_nat j) with (a + Z.of_nat (S j)) by lia.
    apply (H (S j)). cbn; lia.
Qed.

Lemma nth_flat_map_4 (f : rv_instr -> list i8) (l : list rv_instr) q x j d :
  Forall (fun y => List.length (f y) = 4%nat) l -> nth_error l q = Some x -> (j < 4)%nat ->
  nth (4 * q + j) (flat_map f l) d = nth j (f x) d.
Proof.
  intros HF; revert q; induction HF as [|y l Hy HF IH]; intros q Hq Hj; [destruct q; discriminate|].
  cbn [flat_map]. destruct q as [|q]; cbn in Hq.
  - injection Hq as ->. rewrite app_nth1 by lia. now rewrite Nat.mul_0_r.
  - rewrite app_nth2 by lia. rewrite Hy. replace (4 * S q + j - 4)%nat with (4 * q + j)%nat by lia.
    now apply IH.
Qed.

Lemma length_flat_map_4 (f : rv_instr -> list i8) (l : list rv_instr) :
  Forall (fun y => List.length (f y) = 4%nat) l -> List.length (flat_map f l) = (4 * List.length l)%nat.
Proof. induction 1; cbn [flat_map List.length]; [lia|]. rewrite length_app; lia. Qed.

Lemma img_ok_words img : img_ok img = true ->
  Forall (fun i => exists w, rv_encode i = Some w /\ hint_free i = true) (img_code img).
Proof.
  unfold img_ok; cbv zeta; intros H. apply andb_prop in H as [_ H]. rewrite forallb_forall in H.
  apply Forall_forall. intros i Hi. specialize (H _ Hi). destruct (rv_encode i); [eauto|discriminate].
Qed.


Lemma fetch_bytes img ms s i : Rst img ms s -> fetch img (pc ms) = Some i ->
  exists w, rv_encode i = Some w /\ hint_free i = true /\
    RV.read_bytes (RV.s_mem s) (pc ms) 4 = w /\
    pc ms mod 4 = 0 /\ 0x80000000 <= pc ms /\ pc ms + 4 <= 2 ^ 32.
Proof.
  intros HR Hf. pose proof (rst_img _ _ _ HR) as Hok.
  pose proof (img_ok_words _ Hok) as HW.
  set (p := pc ms) in *. unfold fetch in Hf.
  set (k := p - img_base img) in *.
  destruct ((0 <=? k) && (k mod 4 =? 0))%bool eqn:Ck; [|discriminate].
  apply andb_prop in Ck as [Ck1 Ck2]. apply Z.leb_le in Ck1. apply Z.eqb_eq in Ck2.
  set (q := Z.to_nat (k / 4)) in *.
  pose proof (proj1 (Forall_forall _ _) HW i (nth_error_In _ _ Hf)) as (w & Ew & Hh).
  assert (Hq : (q < List.length (img_code img))%nat) by (apply nth_error_Some; congruence).
  assert (Hlen : Forall (fun y => List.length (word_bytes y) = 4%nat) (img_code img)).
  { eapply Forall_impl; [|exact HW]. intros y (v & Ev & _). unfold word_bytes. rewrite Ev.
    apply encode_le_length. }
  unfold img_ok in Hok; cbv zeta in Hok.
  repeat match type of Hok with (_ && _)%bool = true => apply andb_prop in Hok as [Hok ?] end.
  repeat match goal with
    | C : (_ <=? _) = true |- _ => apply Z.leb_le in C
    | C : (_ <? _) = true |- _ => apply Z.ltb_lt in C
    | C : (_ =? _) = true |- _ => apply Z.eqb_eq in C
    end.
  assert (Hk : k = 4 * Z.of_nat q) by (unfold q; rewrite Z2Nat.id by (apply Z.div_pos; lia);
    pose proof (Z.div_mod k 4); lia).
  exists w. split; [exact Ew|]. split; [exact Hh|]. split.
  2: { Z.to_euclidean_division_equations; lia. }
  pose proof (rv_encode_range _ _ Ew) as Rw.
  rewrite <- (Z.mod_small w (2 ^ (8 * Z.of_nat 4))) by (cbn; lia).
  rewrite <- decode_encode_le. rewrite <- (encode_le_length 4 w) at 1.
  apply read_bytes_decode. rewrite encode_le_length. intros j Hj.
  rewrite (rst_code _ _ _ HR) by (unfold in_code; lia).
  unfold mem_of_image. rewrite length_map.
  unfold img_bytes. rewrite (length_flat_map_4 _ _ Hlen).
  replace (p + Z.of_nat j - img_base img) with (Z.of_nat (4 * q + j)) by lia.
  rewrite Nat2Z.id.
  replace ((0 <=? Z.of_nat (4 * q + j)) && (Z.of_nat (4 * q + j) <? Z.of_nat (4 * List.length (img_code img))))%bool
    with true by (symmetry; apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
  change 0 with (unsigned (zero : i8)). rewrite map_nth.
  rewrite (nth_flat_map_4 _ _ _ _ _ _ Hlen Hf Hj).
  unfold word_bytes. now rewrite Ew.
Qed.

(** ** PMP: all entries are off at boot, so the check never looks at the address. *)

Lemma xexec_ro {E R} D (m : I.iMon (fun _ => E) R) s1 s2 x s1' :
  xexec_w D (fun _ => false) m s1 = XDone x s1' -> agree D s1 s2 -> xexec m s2 = XDone x s2.
Proof.
  revert s1 s2. induction m as [y | U o k IH]; intros s1 s2 H HA.
  - cbn in H. now injection H as <- <-.
  - cbn in H |- *. destruct (wtouch D (fun _ => false) o) eqn:Et; [discriminate|].
    destruct o; cbn in Et, H |- *; try discriminate; try (eapply IH; eassumption).
    + rewrite (HA _ Et) in H. eapply IH; eassumption.
    + now rewrite orb_true_r in Et.
Qed.

Definition ref0 : RV.sstate := RV.mkS rs_boot (fun _ => Z_to_bv 8 0).

Lemma agree_good s : good s -> agree is_data ref0 s.
Proof. intros Hg r Hr. symmetry. now apply good_ctrl. Qed.

Definition xcheckv {E R} (P : R -> bool) (r : @xres E R) : bool :=
  match r with XDone x _ => P x | _ => false end.
Lemma xcheckv_sound {E R} P (r : @xres E R) : xcheckv P r = true -> exists x s, r = XDone x s /\ P x = true.
Proof. destruct r; cbn; try discriminate. eauto. Qed.

Abbreviation pmp_check a w acc :=
  (xcheckv (fun o => match o with None => true | Some _ => false end)
     (xexec_w is_data (fun _ => false) (E := T.exception)
        (Riscv.rv64d.pmpCheck (T.Physaddr a) w acc T.Machine) ref0)).

Lemma pmp_check_ok a w acc : pmp_check a w acc = true.
Proof. Time vm_compute. reflexivity. Qed.

Lemma xexec_pmpCheck t a w acc : good t ->
  xexec (Riscv.rv64d.pmpCheck (T.Physaddr a) w acc T.Machine) t = XDone None t.
Proof.
  intros Hg. destruct (xcheckv_sound _ _ (pmp_check_ok a w acc)) as (x & s1 & E & Hx).
  destruct x; [discriminate|]. exact (xexec_ro _ _ _ _ _ _ E (agree_good _ Hg)).
Qed.


(** ** Decoding, one lemma per mnemonic *)

Lemma decode_ADD rd a b s w : good s -> rv_encode (RR FADD rd a b) = Some w -> hint_free (RR FADD rd a b) = true ->
  xexec (Riscv.rv64d.ext_decode (enc_bits (RR FADD rd a b))) s = XDone (ast_of (RR FADD rd a b)) s.
Proof. intros Hg E Hh. xdecode. Qed.

Lemma decode_SUB rd a b s w : good s -> rv_encode (RR FSUB rd a b) = Some w -> hint_free (RR FSUB rd a b) = true ->
  xexec (Riscv.rv64d.ext_decode (enc_bits (RR FSUB rd a b))) s = XDone (ast_of (RR FSUB rd a b)) s.
Proof. intros Hg E Hh. xdecode. Qed.

Lemma decode_SLL rd a b s w : good s -> rv_encode (RR FSLL rd a b) = Some w -> hint_free (RR FSLL rd a b) = true ->
  xexec (Riscv.rv64d.ext_decode (enc_bits (RR FSLL rd a b))) s = XDone (ast_of (RR FSLL rd a b)) s.
Proof. intros Hg E Hh. xdecode. Qed.

Lemma decode_SLT rd a b s w : good s -> rv_encode (RR FSLT rd a b) = Some w -> hint_free (RR FSLT rd a b) = true ->
  xexec (Riscv.rv64d.ext_decode (enc_bits (RR FSLT rd a b))) s = XDone (ast_of (RR FSLT rd a b)) s.
Proof. intros Hg E Hh. xdecode. Qed.

Lemma decode_SLTU rd a b s w : good s -> rv_encode (RR FSLTU rd a b) = Some w -> hint_free (RR FSLTU rd a b) = true ->
  xexec (Riscv.rv64d.ext_decode (enc_bits (RR FSLTU rd a b))) s = XDone (ast_of (RR FSLTU rd a b)) s.
Proof. intros Hg E Hh. xdecode. Qed.

Lemma decode_XOR rd a b s w : good s -> rv_encode (RR FXOR rd a b) = Some w -> hint_free (RR FXOR rd a b) = true ->
  xexec (Riscv.rv64d.ext_decode (enc_bits (RR FXOR rd a b))) s = XDone (ast_of (RR FXOR rd a b)) s.
Proof. intros Hg E Hh. xdecode. Qed.

Lemma decode_SRL rd a b s w : good s -> rv_encode (RR FSRL rd a b) = Some w -> hint_free (RR FSRL rd a b) = true ->
  xexec (Riscv.rv64d.ext_decode (enc_bits (RR FSRL rd a b))) s = XDone (ast_of (RR FSRL rd a b)) s.
Proof. intros Hg E Hh. xdecode. Qed.

Lemma decode_SRA rd a b s w : good s -> rv_encode (RR FSRA rd a b) = Some w -> hint_free (RR FSRA rd a b) = true ->
  xexec (Riscv.rv64d.ext_decode (enc_bits (RR FSRA rd a b))) s = XDone (ast_of (RR FSRA rd a b)) s.
Proof. intros Hg E Hh. xdecode. Qed.

Lemma decode_OR rd a b s w : good s -> rv_encode (RR FOR rd a b) = Some w -> hint_free (RR FOR rd a b) = true ->
  xexec (Riscv.rv64d.ext_decode (enc_bits (RR FOR rd a b))) s = XDone (ast_of (RR FOR rd a b)) s.
Proof. intros Hg E Hh. xdecode. Qed.

Lemma decode_AND rd a b s w : good s -> rv_encode (RR FAND rd a b) = Some w -> hint_free (RR FAND rd a b) = true ->
  xexec (Riscv.rv64d.ext_decode (enc_bits (RR FAND rd a b))) s = XDone (ast_of (RR FAND rd a b)) s.
Proof. intros Hg E Hh. xdecode. Qed.

Lemma decode_MUL rd a b s w : good s -> rv_encode (RR FMUL rd a b) = Some w -> hint_free (RR FMUL rd a b) = true ->
  xexec (Riscv.rv64d.ext_decode (enc_bits (RR FMUL rd a b))) s = XDone (ast_of (RR FMUL rd a b)) s.
Proof. intros Hg E Hh. xdecode. Qed.

Lemma decode_DIV rd a b s w : good s -> rv_encode (RR FDIV rd a b) = Some w -> hint_free (RR FDIV rd a b) = true ->
  xexec (Riscv.rv64d.ext_decode (enc_bits (RR FDIV rd a b))) s = XDone (ast_of (RR FDIV rd a b)) s.
Proof. intros Hg E Hh. xdecode. Qed.

Lemma decode_DIVU rd a b s w : good s -> rv_encode (RR FDIVU rd a b) = Some w -> hint_free (RR FDIVU rd a b) = true ->
  xexec (Riscv.rv64d.ext_decode (enc_bits (RR FDIVU rd a b))) s = XDone (ast_of (RR FDIVU rd a b)) s.
Proof. intros Hg E Hh. xdecode. Qed.

Lemma decode_REM rd a b s w : good s -> rv_encode (RR FREM rd a b) = Some w -> hint_free (RR FREM rd a b) = true ->
  xexec (Riscv.rv64d.ext_decode (enc_bits (RR FREM rd a b))) s = XDone (ast_of (RR FREM rd a b)) s.
Proof. intros Hg E Hh. xdecode. Qed.

Lemma decode_REMU rd a b s w : good s -> rv_encode (RR FREMU rd a b) = Some w -> hint_free (RR FREMU rd a b) = true ->
  xexec (Riscv.rv64d.ext_decode (enc_bits (RR FREMU rd a b))) s = XDone (ast_of (RR FREMU rd a b)) s.
Proof. intros Hg E Hh. xdecode. Qed.

Lemma decode_ADDI rd a k s w : good s -> rv_encode (RI FADDI rd a k) = Some w -> hint_free (RI FADDI rd a k) = true ->
  xexec (Riscv.rv64d.ext_decode (enc_bits (RI FADDI rd a k))) s = XDone (ast_of (RI FADDI rd a k)) s.
Proof. intros Hg E Hh. xdecode. Qed.

Lemma decode_SLTI rd a k s w : good s -> rv_encode (RI FSLTI rd a k) = Some w -> hint_free (RI FSLTI rd a k) = true ->
  xexec (Riscv.rv64d.ext_decode (enc_bits (RI FSLTI rd a k))) s = XDone (ast_of (RI FSLTI rd a k)) s.
Proof. intros Hg E Hh. xdecode. Qed.

Lemma decode_SLTIU rd a k s w : good s -> rv_encode (RI FSLTIU rd a k) = Some w -> hint_free (RI FSLTIU rd a k) = true ->
  xexec (Riscv.rv64d.ext_decode (enc_bits (RI FSLTIU rd a k))) s = XDone (ast_of (RI FSLTIU rd a k)) s.
Proof. intros Hg E Hh. xdecode. Qed.

Lemma decode_XORI rd a k s w : good s -> rv_encode (RI FXORI rd a k) = Some w -> hint_free (RI FXORI rd a k) = true ->
  xexec (Riscv.rv64d.ext_decode (enc_bits (RI FXORI rd a k))) s = XDone (ast_of (RI FXORI rd a k)) s.
Proof. intros Hg E Hh. xdecode. Qed.

Lemma decode_ORI rd a k s w : good s -> rv_encode (RI FORI rd a k) = Some w -> hint_free (RI FORI rd a k) = true ->
  xexec (Riscv.rv64d.ext_decode (enc_bits (RI FORI rd a k))) s = XDone (ast_of (RI FORI rd a k)) s.
Proof. intros Hg E Hh. xdecode. Qed.

Lemma decode_ANDI rd a k s w : good s -> rv_encode (RI FANDI rd a k) = Some w -> hint_free (RI FANDI rd a k) = true ->
  xexec (Riscv.rv64d.ext_decode (enc_bits (RI FANDI rd a k))) s = XDone (ast_of (RI FANDI rd a k)) s.
Proof. intros Hg E Hh. xdecode. Qed.

Lemma decode_SLLI rd a k s w : good s -> rv_encode (RI FSLLI rd a k) = Some w -> hint_free (RI FSLLI rd a k) = true ->
  xexec (Riscv.rv64d.ext_decode (enc_bits (RI FSLLI rd a k))) s = XDone (ast_of (RI FSLLI rd a k)) s.
Proof. intros Hg E Hh. xdecode. Qed.

Lemma decode_SRLI rd a k s w : good s -> rv_encode (RI FSRLI rd a k) = Some w -> hint_free (RI FSRLI rd a k) = true ->
  xexec (Riscv.rv64d.ext_decode (enc_bits (RI FSRLI rd a k))) s = XDone (ast_of (RI FSRLI rd a k)) s.
Proof. intros Hg E Hh. xdecode. Qed.

Lemma decode_SRAI rd a k s w : good s -> rv_encode (RI FSRAI rd a k) = Some w -> hint_free (RI FSRAI rd a k) = true ->
  xexec (Riscv.rv64d.ext_decode (enc_bits (RI FSRAI rd a k))) s = XDone (ast_of (RI FSRAI rd a k)) s.
Proof. intros Hg E Hh. xdecode. Qed.

Lemma decode_LBU rd a k s w : good s -> rv_encode (LOAD B1 rd a k) = Some w -> hint_free (LOAD B1 rd a k) = true ->
  xexec (Riscv.rv64d.ext_decode (enc_bits (LOAD B1 rd a k))) s = XDone (ast_of (LOAD B1 rd a k)) s.
Proof. intros Hg E Hh. xdecode. Qed.

Lemma decode_LHU rd a k s w : good s -> rv_encode (LOAD B2 rd a k) = Some w -> hint_free (LOAD B2 rd a k) = true ->
  xexec (Riscv.rv64d.ext_decode (enc_bits (LOAD B2 rd a k))) s = XDone (ast_of (LOAD B2 rd a k)) s.
Proof. intros Hg E Hh. xdecode. Qed.

Lemma decode_LWU rd a k s w : good s -> rv_encode (LOAD B4 rd a k) = Some w -> hint_free (LOAD B4 rd a k) = true ->
  xexec (Riscv.rv64d.ext_decode (enc_bits (LOAD B4 rd a k))) s = XDone (ast_of (LOAD B4 rd a k)) s.
Proof. intros Hg E Hh. xdecode. Qed.

Lemma decode_LD rd a k s w : good s -> rv_encode (LOAD B8 rd a k) = Some w -> hint_free (LOAD B8 rd a k) = true ->
  xexec (Riscv.rv64d.ext_decode (enc_bits (LOAD B8 rd a k))) s = XDone (ast_of (LOAD B8 rd a k)) s.
Proof. intros Hg E Hh. xdecode. Qed.

Lemma decode_SB b a k s w : good s -> rv_encode (STORE B1 b a k) = Some w -> hint_free (STORE B1 b a k) = true ->
  xexec (Riscv.rv64d.ext_decode (enc_bits (STORE B1 b a k))) s = XDone (ast_of (STORE B1 b a k)) s.
Proof. intros Hg E Hh. xdecode. Qed.

Lemma decode_SH b a k s w : good s -> rv_encode (STORE B2 b a k) = Some w -> hint_free (STORE B2 b a k) = true ->
  xexec (Riscv.rv64d.ext_decode (enc_bits (STORE B2 b a k))) s = XDone (ast_of (STORE B2 b a k)) s.
Proof. intros Hg E Hh. xdecode. Qed.

Lemma decode_SW b a k s w : good s -> rv_encode (STORE B4 b a k) = Some w -> hint_free (STORE B4 b a k) = true ->
  xexec (Riscv.rv64d.ext_decode (enc_bits (STORE B4 b a k))) s = XDone (ast_of (STORE B4 b a k)) s.
Proof. intros Hg E Hh. xdecode. Qed.

Lemma decode_SD b a k s w : good s -> rv_encode (STORE B8 b a k) = Some w -> hint_free (STORE B8 b a k) = true ->
  xexec (Riscv.rv64d.ext_decode (enc_bits (STORE B8 b a k))) s = XDone (ast_of (STORE B8 b a k)) s.
Proof. intros Hg E Hh. xdecode. Qed.

Lemma decode_BEQ a b k s w : good s -> rv_encode (BR FBEQ a b k) = Some w -> hint_free (BR FBEQ a b k) = true ->
  xexec (Riscv.rv64d.ext_decode (enc_bits (BR FBEQ a b k))) s = XDone (ast_of (BR FBEQ a b k)) s.
Proof. intros Hg E Hh. xdecode. Qed.

Lemma decode_BNE a b k s w : good s -> rv_encode (BR FBNE a b k) = Some w -> hint_free (BR FBNE a b k) = true ->
  xexec (Riscv.rv64d.ext_decode (enc_bits (BR FBNE a b k))) s = XDone (ast_of (BR FBNE a b k)) s.
Proof. intros Hg E Hh. xdecode. Qed.

Lemma decode_BLT a b k s w : good s -> rv_encode (BR FBLT a b k) = Some w -> hint_free (BR FBLT a b k) = true ->
  xexec (Riscv.rv64d.ext_decode (enc_bits (BR FBLT a b k))) s = XDone (ast_of (BR FBLT a b k)) s.
Proof. intros Hg E Hh. xdecode. Qed.

Lemma decode_BGE a b k s w : good s -> rv_encode (BR FBGE a b k) = Some w -> hint_free (BR FBGE a b k) = true ->
  xexec (Riscv.rv64d.ext_decode (enc_bits (BR FBGE a b k))) s = XDone (ast_of (BR FBGE a b k)) s.
Proof. intros Hg E Hh. xdecode. Qed.

Lemma decode_BLTU a b k s w : good s -> rv_encode (BR FBLTU a b k) = Some w -> hint_free (BR FBLTU a b k) = true ->
  xexec (Riscv.rv64d.ext_decode (enc_bits (BR FBLTU a b k))) s = XDone (ast_of (BR FBLTU a b k)) s.
Proof. intros Hg E Hh. xdecode. Qed.

Lemma decode_BGEU a b k s w : good s -> rv_encode (BR FBGEU a b k) = Some w -> hint_free (BR FBGEU a b k) = true ->
  xexec (Riscv.rv64d.ext_decode (enc_bits (BR FBGEU a b k))) s = XDone (ast_of (BR FBGEU a b k)) s.
Proof. intros Hg E Hh. xdecode. Qed.

Lemma decode_JAL rd k s w : good s -> rv_encode (JAL rd k) = Some w -> hint_free (JAL rd k) = true ->
  xexec (Riscv.rv64d.ext_decode (enc_bits (JAL rd k))) s = XDone (ast_of (JAL rd k)) s.
Proof. intros Hg E Hh. xdecode. Qed.

Lemma decode_JALR rd a k s w : good s -> rv_encode (JALR rd a k) = Some w -> hint_free (JALR rd a k) = true ->
  xexec (Riscv.rv64d.ext_decode (enc_bits (JALR rd a k))) s = XDone (ast_of (JALR rd a k)) s.
Proof. intros Hg E Hh. xdecode. Qed.

Lemma decode_ok i s : good s -> rv_encode i <> None -> hint_free i = true ->
  xexec (Riscv.rv64d.ext_decode (enc_bits i)) s = XDone (ast_of i) s.
Proof.
  intros Hg E Hh. destruct (rv_encode i) as [w|] eqn:Ew; [|congruence].
  destruct i as [f| f| m| m|f| |]; [destruct f|destruct f|destruct m|destruct m|destruct f| |].
  - exact (decode_ADD _ _ _ _ _ Hg Ew Hh).
  - exact (decode_SUB _ _ _ _ _ Hg Ew Hh).
  - exact (decode_SLL _ _ _ _ _ Hg Ew Hh).
  - exact (decode_SLT _ _ _ _ _ Hg Ew Hh).
  - exact (decode_SLTU _ _ _ _ _ Hg Ew Hh).
  - exact (decode_XOR _ _ _ _ _ Hg Ew Hh).
  - exact (decode_SRL _ _ _ _ _ Hg Ew Hh).
  - exact (decode_SRA _ _ _ _ _ Hg Ew Hh).
  - exact (decode_OR _ _ _ _ _ Hg Ew Hh).
  - exact (decode_AND _ _ _ _ _ Hg Ew Hh).
  - exact (decode_MUL _ _ _ _ _ Hg Ew Hh).
  - exact (decode_DIV _ _ _ _ _ Hg Ew Hh).
  - exact (decode_DIVU _ _ _ _ _ Hg Ew Hh).
  - exact (decode_REM _ _ _ _ _ Hg Ew Hh).
  - exact (decode_REMU _ _ _ _ _ Hg Ew Hh).
  - exact (decode_ADDI _ _ _ _ _ Hg Ew Hh).
  - exact (decode_SLTI _ _ _ _ _ Hg Ew Hh).
  - exact (decode_SLTIU _ _ _ _ _ Hg Ew Hh).
  - exact (decode_XORI _ _ _ _ _ Hg Ew Hh).
  - exact (decode_ORI _ _ _ _ _ Hg Ew Hh).
  - exact (decode_ANDI _ _ _ _ _ Hg Ew Hh).
  - exact (decode_SLLI _ _ _ _ _ Hg Ew Hh).
  - exact (decode_SRLI _ _ _ _ _ Hg Ew Hh).
  - exact (decode_SRAI _ _ _ _ _ Hg Ew Hh).
  - exact (decode_LBU _ _ _ _ _ Hg Ew Hh).
  - exact (decode_LHU _ _ _ _ _ Hg Ew Hh).
  - exact (decode_LWU _ _ _ _ _ Hg Ew Hh).
  - exact (decode_LD _ _ _ _ _ Hg Ew Hh).
  - exact (decode_SB _ _ _ _ _ Hg Ew Hh).
  - exact (decode_SH _ _ _ _ _ Hg Ew Hh).
  - exact (decode_SW _ _ _ _ _ Hg Ew Hh).
  - exact (decode_SD _ _ _ _ _ Hg Ew Hh).
  - exact (decode_BEQ _ _ _ _ _ Hg Ew Hh).
  - exact (decode_BNE _ _ _ _ _ Hg Ew Hh).
  - exact (decode_BLT _ _ _ _ _ Hg Ew Hh).
  - exact (decode_BGE _ _ _ _ _ Hg Ew Hh).
  - exact (decode_BLTU _ _ _ _ _ Hg Ew Hh).
  - exact (decode_BGEU _ _ _ _ _ Hg Ew Hh).
  - exact (decode_JAL _ _ _ _ Hg Ew Hh).
  - exact (decode_JALR _ _ _ _ _ Hg Ew Hh).
Qed.
