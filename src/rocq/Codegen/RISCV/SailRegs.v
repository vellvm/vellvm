(** * The relation between RVM states and Sail RV64 states.

    [good s]: every register outside the data registers ([is_data]) holds the value it has in
    the booted state [rs_boot], and [mip] is 0 or 128 (the timer bit becomes pending at the
    first step). [Rst img ms s]: [s] is [good], its PC and [x1..x31] are those of [ms], its
    bytes agree with [ms] on the stack and with the image on the code. [ast_of]: the Sail
    instruction each RVM instruction decodes to. *)

From Stdlib Require Import ZArith NArith List String Bool Lia.
From stdpp Require bitvector.definitions.
Require SailStdpp.Base.
Require Riscv.rv64d_types Riscv.rv64d.
From Vellvm Require Import Numeric.Integers.
From Vellvm.Codegen Require Import Sem.CMem RISCV.Instr RISCV.Machine RISCV.Image RISCV.SailInst
  RISCV.SailBridge RISCV.SailExec.
(* [SailExec] last: it makes the stdpp bitvector operations transparent again. *)
Import ListNotations.
Open Scope Z_scope.

Module T := Riscv.rv64d_types.

(** ** Registers *)

(** The Sail register of [x_r]; only meaningful for [0 < r < 32]. *)
Definition xreg (r : N) : T.register_bitvector_64 :=
  nth (N.to_nat r)
    [T.x1; T.x1; T.x2; T.x3; T.x4; T.x5; T.x6; T.x7; T.x8; T.x9; T.x10; T.x11; T.x12; T.x13;
     T.x14; T.x15; T.x16; T.x17; T.x18; T.x19; T.x20; T.x21; T.x22; T.x23; T.x24; T.x25;
     T.x26; T.x27; T.x28; T.x29; T.x30; T.x31] T.x1.

Abbreviation R64 r := (T.R_bitvector_64 r).
Abbreviation get r s := (RVRegs.reg_get r (RV.s_regs s)).
Abbreviation setr r v s := (RV.mkS (RVRegs.reg_set r v (RV.s_regs s)) (RV.s_mem s)).

(** The value Sail reads for [x_r] (constant 0 for [x0]). *)
Definition xval (r : N) (s : RV.sstate) : bv 64 :=
  if (r =? 0)%N then Riscv.rv64d.zero_reg else get (R64 (xreg r)) s.

(** The state after Sail writes [v] to [x_r] (no change for [x0]). *)
Definition wx (r : N) (v : bv 64) (s : RV.sstate) : RV.sstate :=
  if (r =? 0)%N then s else RV.mkS (RVRegs.reg_set (R64 (xreg r)) v (RV.s_regs s)) (RV.s_mem s).

(** Registers an RVM step may change, plus [pc_reset_address] (written by the boot only).
    [minstret_increment] is rewritten by every step, always to its boot value [true]. *)
Definition is_data (r : T.register) : bool :=
  match r with
  | T.R_bitvector_64 r =>
      match r with
      | T.PC | T.nextPC | T.minstret | T.mip | T.pc_reset_address
      | T.x1 | T.x2 | T.x3 | T.x4 | T.x5 | T.x6 | T.x7 | T.x8 | T.x9 | T.x10 | T.x11 | T.x12
      | T.x13 | T.x14 | T.x15 | T.x16 | T.x17 | T.x18 | T.x19 | T.x20 | T.x21 | T.x22 | T.x23
      | T.x24 | T.x25 | T.x26 | T.x27 | T.x28 | T.x29 | T.x30 | T.x31 => true
      | _ => false
      end
  | _ => false
  end.

(** The control registers of a booted hart (they do not depend on the image or arguments). *)
Definition rs_boot : T.regstate := Eval vm_compute in RV.s_regs (rv_init smoke_img []).

Definition good (s : RV.sstate) : Prop :=
  (forall r, is_data r = false -> RVRegs.reg_get r (RV.s_regs s) = RVRegs.reg_get r rs_boot) /\
  (get (R64 T.mip) s = Z_to_bv 64 0 \/ get (R64 T.mip) s = Z_to_bv 64 128).

(** ** Images *)

(** An ALU instruction writing [x0] decodes to a Sail hint ([NTL], [ZICBOP]). *)
Definition hint_free (i : rv_instr) : bool :=
  match i with RR _ rd _ _ | RI _ rd _ _ => negb (rd =? 0)%N | _ => true end.

(** Layout facts the relation needs: aligned code in RAM below the stack, the stack in RAM,
    every instruction encodable and not a hint, the stop addresses representable. RAM is the
    boot PMA region [0x80000000, 0x100000000). *)
Definition img_ok (img : image) : bool :=
  let code_end := img_base img + 4 * Z.of_nat (List.length (img_code img)) in
  (img_base img mod 4 =? 0) && (0x80000000 <=? img_base img) && (code_end <=? img_stk_limit img) &&
  (img_stk_limit img <=? img_stk_top img) && (img_stk_top img <=? 0x100000000) &&
  (0 <=? img_halt img) && (img_halt img <? 2 ^ 64) && (0 <=? img_oom img) && (img_oom img <? 2 ^ 64) &&
  forallb (fun i => match rv_encode i with Some _ => hint_free i | None => false end) (img_code img).

Definition in_code (img : image) (a : Z) : Prop :=
  img_base img <= a < img_base img + 4 * Z.of_nat (List.length (img_code img)).

(** ** The relation *)

Record Rst (img : image) (ms : rvm_state) (s : RV.sstate) : Prop := {
  rst_img : img_ok img = true;
  rst_good : good s;
  rst_pc : bv_unsigned (get (R64 T.PC) s) = pc ms;
  rst_x0 : rget ms 0 = zero;
  rst_x : forall r, (0 < r < 32)%N -> get (R64 (xreg r)) s = to_bv (rget ms r);
  rst_stack : forall a, img_stk_limit img <= a < img_stk_top img ->
    RV.s_mem s a = Z_to_bv 8 (unsigned (byte_at (bytes ms) a));
  rst_code : forall a, in_code img a -> RV.s_mem s a = mem_of_image img a }.

(** ** Instructions *)

Definition ridx (r : N) : T.regidx := T.Regidx (Z_to_bv 5 (Z.of_N r)).

Definition ast_of (i : rv_instr) : T.instruction :=
  match i with
  | RR FMUL rd a b =>
      T.MUL (ridx b, ridx a, ridx rd,
             {| T.mul_op_result_part := T.Low; T.mul_op_signed_rs1 := T.Signed;
                T.mul_op_signed_rs2 := T.Signed |})
  | RR FDIV rd a b => T.DIV (ridx b, ridx a, ridx rd, false)
  | RR FDIVU rd a b => T.DIV (ridx b, ridx a, ridx rd, true)
  | RR FREM rd a b => T.REM (ridx b, ridx a, ridx rd, false)
  | RR FREMU rd a b => T.REM (ridx b, ridx a, ridx rd, true)
  | RR f rd a b =>
      let op := match f with
                | FADD => T.ADD | FSUB => T.SUB | FSLL => T.SLL | FSLT => T.SLT | FSLTU => T.SLTU
                | FXOR => T.XOR | FSRL => T.SRL | FSRA => T.SRA | FOR => T.OR | _ => T.AND
                end in
      T.RTYPE (ridx b, ridx a, ridx rd, op)
  | RI FSLLI rd a sh => T.SHIFTIOP (Z_to_bv 6 sh, ridx a, ridx rd, T.SLLI)
  | RI FSRLI rd a sh => T.SHIFTIOP (Z_to_bv 6 sh, ridx a, ridx rd, T.SRLI)
  | RI FSRAI rd a sh => T.SHIFTIOP (Z_to_bv 6 sh, ridx a, ridx rd, T.SRAI)
  | RI f rd a imm =>
      let op := match f with
                | FADDI => T.ADDI | FSLTI => T.SLTI | FSLTIU => T.SLTIU | FXORI => T.XORI
                | FORI => T.ORI | _ => T.ANDI
                end in
      T.ITYPE (Z_to_bv 12 imm, ridx a, ridx rd, op)
  | LOAD m rd a off =>
      (* Sail accepts a full-width load only as the signed one *)
      T.LOAD (Z_to_bv 12 off, ridx a, ridx rd, match m with B8 => false | _ => true end, Z.of_nat (msz_bytes m))
  | STORE m s a off => T.STORE (Z_to_bv 12 off, ridx s, ridx a, Z.of_nat (msz_bytes m))
  | BR f a b off =>
      let op := match f with
                | FBEQ => T.BEQ | FBNE => T.BNE | FBLT => T.BLT | FBGE => T.BGE
                | FBLTU => T.BLTU | FBGEU => T.BGEU
                end in
      T.BTYPE (Z_to_bv 13 off, ridx b, ridx a, op)
  | JAL rd off => T.JAL (Z_to_bv 21 off, ridx rd)
  | JALR rd a off => T.JALR (Z_to_bv 12 off, ridx a, ridx rd)
  end.

(** The 32-bit word of an encodable instruction. *)
Definition enc_bits (i : rv_instr) : bv 32 :=
  Z_to_bv 32 (match rv_encode i with Some w => w | None => 0 end).

(** ** Basic facts *)

Lemma good_ctrl s r : good s -> is_data r = false -> RVRegs.reg_get r (RV.s_regs s) = RVRegs.reg_get r rs_boot.
Proof. intros [H _] E. exact (H r E). Qed.

(** ** State equivalence: same register values, same memory *)

Definition sequiv (s1 s2 : RV.sstate) : Prop :=
  (forall r, RVRegs.reg_get r (RV.s_regs s1) = RVRegs.reg_get r (RV.s_regs s2)) /\
  RV.s_mem s1 = RV.s_mem s2.

Lemma sequiv_refl s : sequiv s s.
Proof. split; reflexivity. Qed.
Lemma sequiv_sym s1 s2 : sequiv s1 s2 -> sequiv s2 s1.
Proof. intros [H1 H2]; split; auto. Qed.
Lemma sequiv_trans s1 s2 s3 : sequiv s1 s2 -> sequiv s2 s3 -> sequiv s1 s3.
Proof. intros [H1 H2] [H3 H4]; split; [intros; rewrite H1; auto | congruence]. Qed.

Lemma sequiv_set s1 s2 r v : sequiv s1 s2 ->
  sequiv (RV.mkS (RVRegs.reg_set r v (RV.s_regs s1)) (RV.s_mem s1))
         (RV.mkS (RVRegs.reg_set r v (RV.s_regs s2)) (RV.s_mem s2)).
Proof.
  intros [H1 H2]; split; cbn; [|exact H2]. intros r'.
  destruct (T.Decidable_eq_register r' r) as [->|n].
  - now rewrite !RVRegs.get_set_same.
  - rewrite !RVRegs.get_set_other by exact n. apply H1.
Qed.

Lemma sequiv_set2 s1 s2 r v1 v2 : sequiv s1 s2 -> v1 = v2 ->
  sequiv (RV.mkS (RVRegs.reg_set r v1 (RV.s_regs s1)) (RV.s_mem s1))
         (RV.mkS (RVRegs.reg_set r v2 (RV.s_regs s2)) (RV.s_mem s2)).
Proof. intros H ->. now apply sequiv_set. Qed.

Lemma sequiv_mem s1 s2 m : sequiv s1 s2 -> sequiv (RV.mkS (RV.s_regs s1) m) (RV.mkS (RV.s_regs s2) m).
Proof. intros [H1 _]; split; [exact H1 | reflexivity]. Qed.

Section XEquiv.
  Context {E : Type}.

  Definition xequiv {R} (r1 r2 : @xres E R) : Prop :=
    match r1, r2 with
    | XDone x s, XDone y t => x = y /\ sequiv s t
    | XExc e s, XExc f t => e = f /\ sequiv s t
    | XErr m, XErr n => m = n
    | _, _ => False
    end.

  Lemma xequiv_refl {R} (r : @xres E R) : xequiv r r.
  Proof. destruct r; cbn; auto using sequiv_refl. Qed.

  Lemma xequiv_trans {R} (r1 r2 r3 : @xres E R) : xequiv r1 r2 -> xequiv r2 r3 -> xequiv r1 r3.
  Proof.
    destruct r1, r2, r3; cbn; try tauto; try congruence;
      intros [-> H1] [-> H2]; eauto using sequiv_trans.
  Qed.

  Lemma xexec_sequiv {R} (m : I.iMon (fun _ => E) R) s1 s2 :
    sequiv s1 s2 -> xequiv (xexec m s1) (xexec m s2).
  Proof.
    revert s1 s2. induction m as [x | U o k IH]; intros s1 s2 HS.
    - cbn. auto.
    - pose proof HS as [Hr Hm].
      destruct o; cbn; try (apply IH; assumption); try reflexivity.
      + rewrite Hr. apply IH; assumption.
      + apply IH. now apply sequiv_set.
      + rewrite Hm. apply IH; assumption.
      + rewrite Hm. apply IH. now apply sequiv_mem.
      + auto.
  Qed.

  Lemma xbind_equiv {R U} (r1 r2 : @xres E R) (f : R -> I.iMon (fun _ => E) U) :
    xequiv r1 r2 -> xequiv (xbind r1 f) (xbind r2 f).
  Proof.
    destruct r1, r2; cbn; try tauto; try (intros ->; reflexivity); intros [-> H]; auto using xexec_sequiv.
  Qed.
End XEquiv.

Lemma xcatch_equiv {E1 E2 R} (r1 r2 : @xres E1 R) (h : E1 -> I.iMon (fun _ => E2) R) :
  xequiv r1 r2 -> xequiv (xcatch r1 h) (xcatch r2 h).
Proof.
  destruct r1, r2; cbn; try tauto; try (intros ->; reflexivity); intros [-> H]; auto using xexec_sequiv.
Qed.

(** Descend [xbind]/[xcatch] contexts on the left of an [xequiv] goal. *)
Ltac xequiv_ctx :=
  repeat lazymatch goal with
  | |- xequiv (xbind _ _) _ => apply xbind_equiv
  | |- xequiv (xcatch _ _) _ => apply xcatch_equiv
  end.

(** ** The overlay: the data registers of [rs] on top of [rs_boot], [mip] fixed to [mv] *)

Definition overlay (rs : T.regstate) (mv : bv 64) : T.regstate := {|
  T.HartState_s := T.HartState_s rs_boot;
  T.Privilege_s := T.Privilege_s rs_boot;
  T.bitvector_1_s := T.bitvector_1_s rs_boot;
  T.bitvector_128_s := T.bitvector_128_s rs_boot;
  T.bitvector_192_s := T.bitvector_192_s rs_boot;
  T.bitvector_3_s := T.bitvector_3_s rs_boot;
  T.bitvector_32_s := T.bitvector_32_s rs_boot;
  T.bitvector_320_s := T.bitvector_320_s rs_boot;
  T.bitvector_4_s := T.bitvector_4_s rs_boot;
  T.bitvector_5_s := T.bitvector_5_s rs_boot;
  T.bitvector_64_s := fun r =>
    if is_data (R64 r) then (if T.register_bitvector_64_beq r T.mip then mv else T.bitvector_64_s rs r)
    else T.bitvector_64_s rs_boot r;
  T.bitvector_704_s := T.bitvector_704_s rs_boot;
  T.bitvector_exp_8_s := T.bitvector_exp_8_s rs_boot;
  T.bool_s := T.bool_s rs_boot;
  T.list_PMA_Region_s := T.list_PMA_Region_s rs_boot;
  T.option_bitvector_64_s := T.option_bitvector_64_s rs_boot;
  T.vector_32_bitvector_64_s := T.vector_32_bitvector_64_s rs_boot;
  T.vector_64_bitvector_64_s := T.vector_64_bitvector_64_s rs_boot;
  T.vector_64_bitvector_8_s := T.vector_64_bitvector_8_s rs_boot;
  T.vector_64_option_TLB_Entry_s := T.vector_64_option_TLB_Entry_s rs_boot |}.

Definition ovl (s : RV.sstate) (mv : bv 64) : RV.sstate := RV.mkS (overlay (RV.s_regs s) mv) (RV.s_mem s).

Lemma overlay_ctrl rs mv r : is_data r = false -> RVRegs.reg_get r (overlay rs mv) = RVRegs.reg_get r rs_boot.
Proof.
  destruct r as [r|r|r|r|r|r|r|r|r|r|r|r|r|r|r|r|r|r|r|r]; intros E; try reflexivity.
  change (RVRegs.reg_get (R64 r) (overlay rs mv)) with
    (if is_data (R64 r) then (if T.register_bitvector_64_beq r T.mip then mv else T.bitvector_64_s rs r)
     else T.bitvector_64_s rs_boot r).
  now rewrite E.
Qed.

Lemma overlay_data rs mv r : is_data r = true -> r <> R64 T.mip ->
  RVRegs.reg_get r (overlay rs mv) = RVRegs.reg_get r rs.
Proof.
  destruct r as [r|r|r|r|r|r|r|r|r|r|r|r|r|r|r|r|r|r|r|r]; intros E N; try discriminate.
  change (RVRegs.reg_get (R64 r) (overlay rs mv)) with
    (if is_data (R64 r) then (if T.register_bitvector_64_beq r T.mip then mv else T.bitvector_64_s rs r)
     else T.bitvector_64_s rs_boot r).
  rewrite E. destruct (T.register_bitvector_64_beq r T.mip) eqn:B; [|reflexivity].
  destruct r; try discriminate. now contradiction N.
Qed.

Lemma ovl_sequiv s mv : good s -> get (R64 T.mip) s = mv -> sequiv (ovl s mv) s.
Proof.
  intros [Hg _] Hm. split; [|reflexivity]. intros r. cbn [ovl RV.s_regs].
  destruct (is_data r) eqn:E.
  - destruct (T.Decidable_eq_register r (R64 T.mip)) as [->|N].
    + rewrite <- Hm. reflexivity.
    + now apply overlay_data.
  - rewrite overlay_ctrl by exact E. symmetry. now apply Hg.
Qed.

(** ** Register file accesses on a symbolic index *)

Lemma N_lt_32_cases (r : N) : (r < 32)%N ->
  r = 0%N \/ r = 1%N \/ r = 2%N \/ r = 3%N \/ r = 4%N \/ r = 5%N \/ r = 6%N \/ r = 7%N \/
  r = 8%N \/ r = 9%N \/ r = 10%N \/ r = 11%N \/ r = 12%N \/ r = 13%N \/ r = 14%N \/ r = 15%N \/
  r = 16%N \/ r = 17%N \/ r = 18%N \/ r = 19%N \/ r = 20%N \/ r = 21%N \/ r = 22%N \/ r = 23%N \/
  r = 24%N \/ r = 25%N \/ r = 26%N \/ r = 27%N \/ r = 28%N \/ r = 29%N \/ r = 30%N \/ r = 31%N.
Proof. intros H. lia. Qed.

Ltac case32 r H :=
  destruct (N_lt_32_cases r H) as [->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|
    [->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].

Lemma xexec_rX r s : (r < 32)%N -> xexec (Riscv.rv64d.rX_bits (ridx r)) s = XDone (xval r s) s.
Proof. intros H. case32 r H; lazy - [RVRegs.reg_get]; reflexivity. Qed.

Lemma xexec_wX r v s : (r < 32)%N -> xexec (Riscv.rv64d.wX_bits (ridx r) v) s = XDone tt (wx r v s).
Proof. intros H. case32 r H; lazy - [RVRegs.reg_get RVRegs.reg_set]; reflexivity. Qed.

Lemma xreg_data r : (0 < r < 32)%N -> is_data (R64 (xreg r)) = true.
Proof. intros H. assert (r < 32)%N as H' by lia. case32 r H'; try lia; reflexivity. Qed.

Lemma xreg_not_mip r : (0 < r < 32)%N -> R64 (xreg r) <> R64 T.mip.
Proof. intros H. assert (r < 32)%N as H' by lia. case32 r H'; try lia; discriminate. Qed.

Lemma xreg_inj r r' : (0 < r < 32)%N -> (0 < r' < 32)%N -> xreg r = xreg r' -> r = r'.
Proof.
  intros H H'. assert (r < 32)%N as G by lia. assert (r' < 32)%N as G' by lia.
  case32 r G; try lia; case32 r' G'; try lia; first [reflexivity | discriminate].
Qed.

(** [rX_bits]/[wX_bits] on a symbolic index: rewrite hooks of [xrun]. *)
Ltac2 Set XRun.stops := fun () => [reference:(Riscv.rv64d.rX_bits); reference:(Riscv.rv64d.wX_bits)].
Ltac xspec ::= first [ rewrite xexec_rX by lia | rewrite xexec_wX by lia ].

(** ** Non-interference with a write set *)

Section NIW.
  Context {E : Type} (D W : T.register -> bool).
  Local Abbreviation M R := (I.iMon (fun _ => E) R).

  (** Forbidden: reading or writing a [D] register, writing outside [W], memory. *)
  Definition wtouch {U} (o : I.outcome (fun _ => E) U) : bool :=
    match o with
    | I.RegRead r _ => D r
    | I.RegWrite r _ _ => D r || negb (W r)
    | I.MemRead _ | I.MemWrite _ _ _ => true
    | _ => false
    end.

  Fixpoint xexec_w {R} (m : M R) (s : RV.sstate) : xres R :=
    match m with
    | I.Ret x => XDone x s
    | I.Next o k =>
        if wtouch o then XErr "data access" else
        match o in I.outcome _ U return (U -> M R) -> xres R with
        | I.ExtraOutcome e => fun _ => XExc e s
        | o => fun k => match RV.h_out o s with RV.SDone x s' => xexec_w (k x) s' | RV.SErr m => XErr m end
        end k
    end.

  Definition agree (s1 s2 : RV.sstate) : Prop :=
    forall r, D r = false -> RVRegs.reg_get r (RV.s_regs s1) = RVRegs.reg_get r (RV.s_regs s2).

  Lemma xexec_w_sound {R} (m : M R) s1 s2 x s1' :
    xexec_w m s1 = XDone x s1' -> agree s1 s2 ->
    exists s2', xexec m s2 = XDone x s2' /\ agree s1' s2' /\
      (forall r, W r = false -> RVRegs.reg_get r (RV.s_regs s2') = RVRegs.reg_get r (RV.s_regs s2)) /\
      RV.s_mem s2' = RV.s_mem s2.
  Proof.
    revert s1 s2. induction m as [y | U o k IH]; intros s1 s2 H HA.
    - cbn in H. injection H as <- <-. exists s2. auto.
    - cbn in H |- *. destruct (wtouch o) eqn:Et; [discriminate|].
      destruct o; cbn in Et, H |- *; try discriminate;
        try (destruct (IH _ _ _ H HA) as (s2' & H1 & H2 & H3 & H4); eauto; fail).
      + (* RegRead *) rewrite (HA _ Et) in H.
        destruct (IH _ _ _ H HA) as (s2' & H1 & H2 & H3 & H4). eauto.
      + (* RegWrite *)
        apply orb_false_iff in Et as [Ed Ew]. apply negb_false_iff in Ew.
        edestruct (IH _ _ (RV.mkS (RVRegs.reg_set reg regval (RV.s_regs s2)) (RV.s_mem s2)) H)
          as (s2' & H1 & H2 & H3 & H4).
        { intros r Hr. cbn. destruct (T.Decidable_eq_register r reg) as [->|N].
          - now rewrite !RVRegs.get_set_same.
          - rewrite !RVRegs.get_set_other by exact N. now apply HA. }
        exists s2'. repeat split; auto.
        intros r Hr. rewrite H3 by exact Hr. cbn. apply RVRegs.get_set_other. congruence.
  Qed.
End NIW.

