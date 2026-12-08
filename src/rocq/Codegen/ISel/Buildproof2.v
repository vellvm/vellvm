(** * P2, continued: the activation invariant, instruction and block simulations.

    [Buildproof.v]'s [inv] is extended by [xinv]: facts about the memories that every
    instruction preserves, about the stack objects still to be allocated, and about the
    VeLLVM frame of the activation.  [j] maps the address of each live VeLLVM stack
    allocation (8 bytes, since only [i64] and [ptr] are allocated) to its frame address;
    [mrel8] relates the 8 bytes of each such block. *)

From Stdlib Require Import ZArith List String Bool PArith Lia.
From Stdlib Require Import FSets.FMapPositive.
From ITree Require Import ITree Eq HeterogeneousRelations.
From ExtLib Require Import Structures.Maps Core.RelDec.
From Vellvm Require Import
  Utils Syntax Params EOU VellvmIntegers Operations
  Semantics.LLVMEvents Semantics.DynamicValues Semantics.Attributes Semantics.MemoryBytes
  Semantics.Denotation Semantics.InterpretationStack
  Interfaces.Memory Implementations.Memory Handlers.
From Vellvm Require Import Numeric.Integers Utils.rutt_cutoff.
From Vellvm.Codegen Require Import Lib.Res Lib.Refine Sem.Events Sem.Word Sem.CMem Sem.FunSem
  IR.SDag IR.SDagSem Target.Desc Source.Supported Source.LMach ISel.Build ISel.Buildproof.
Import ListNotations ITreeNotations.
Import ITree.Eq.Eqit.
Local Open Scope itree_scope.
Local Open Scope Z_scope.

Section Mem.
  Context {Pa : Params}.
  Existing Instance MemoryModelPrimitivesV.

  Definition mem_of (m : state) : memory := Memory_stack_memory (state_memory_stack m).
  Definition fs_of (m : state) : Framestack := Memory_stack_frame_stack (state_memory_stack m).

  (** Blocks of [j] are 8 bytes wide and pairwise disjoint on both sides. *)
  Definition jdisj (j : Z -> option Z) : Prop :=
    forall a a' b b', j a = Some b -> j a' = Some b' -> a <> a' ->
      (a + 8 <= a' \/ a' + 8 <= a) /\ (b + 8 <= b' \/ b' + 8 <= b).

  (** Memory bits without pointers: only [i64]s are stored. *)
  Definition bit_rel0 (mb : memory_bit) (b : bool) : Prop :=
    match mb with
    | Bit_bit x => Z.odd (unsigned x) = b
    | Bit_psn => True
    | Bit_ptr _ _ => False
    end.

  Definition byte_rel0 (m : state) (cm : cmem) (a b : Z) : Prop :=
    accessible cm b = true /\
    exists mb aid, read_byte_raw_mem (mem_of m) a = Some (mb, aid) /\
      Forall2 bit_rel0 (memory_byte_to_memory_bits mb) (byte_bits (byte_at cm b)).

  Definition mrel8 (j : Z -> option Z) (m : state) (cm : cmem) : Prop :=
    forall a b i, j a = Some b -> 0 <= i < 8 -> byte_rel0 m cm (a + i) (b + i).

  Lemma bit_rel0_rel j mb b : bit_rel0 mb b -> bit_rel j mb b.
  Proof. destruct mb; cbn; tauto. Qed.

  Lemma mrel8_mrel j m cm : mrel8 j m cm -> mrel j m cm.
  Proof.
    intros H a b Hj. destruct (H a b 0 Hj ltac:(lia)) as [Ha (mb & aid & Hr & Hb)].
    rewrite !Z.add_0_r in Ha, Hr, Hb. split; auto. exists mb, aid. split; auto.
    eapply Forall2_impl; [|exact Hb]. apply bit_rel0_rel.
  Qed.

  Lemma jdisj_inj j : jdisj j -> jinj j.
  Proof.
    intros H a1 a2 b H1 H2. destruct (Z.eq_dec a1 a2); auto.
    destruct (H _ _ _ _ H1 H2 n) as [_ [?|?]]; lia.
  Qed.

  Definition objaddr (objs : list fobj) (sp : Z) (k : nat) : Z := sp - fo_off objs k.

  (** Objects [k] with [fr k] are not allocated yet: they lie in the frame, away from [j].
      Only the entry block allocates. *)
  Definition frs (objs : list fobj) (entry : bool) (nobj : nat) : nat -> Prop :=
    fun k => entry = true /\ (nobj <= k)%nat /\ (k < List.length objs)%nat.

  (** The activation: frame top [sp], callee frame top [spc], caller's [j0], frame stack
      [fs0] and target memory [cm1] at entry (after the objects were marked). *)
  Record xinv (objs : list fobj) (sp spc : Z) (j0 : Z -> option Z) (fs0 : Framestack) (cm1 : cmem)
    (fr : nat -> Prop) (j : Z -> option Z) (s : lstate) (cm : cmem) : Prop := {
    x_disj : jdisj j;
    x_rng : forall a b, j a = Some b -> 0 <= b /\ b + 8 <= 2 ^ 64;
    x_incl : jincl j0 j;
    x_j0 : forall a b, j0 a = Some b -> sp <= b;
    x_mem : mrel8 j (l_mem s) cm;
    x_zero : read_byte_raw_mem (mem_of (l_mem s)) 0 = None;
    x_acc : forall b, accessible cm b = accessible cm1 b;
    x_accge : forall b, accessible cm1 b = true -> spc <= b;
    x_objs : forall k, (k < List.length objs)%nat ->
      fo_off objs k = 8 * Z.of_nat (S k) /\
      0 <= objaddr objs sp k /\ objaddr objs sp k + 8 <= 2 ^ 64 /\
      forall i, 0 <= i < 8 -> accessible cm1 (objaddr objs sp k + i) = true;
    x_fresh : forall k, fr k ->
      forall a b, j a = Some b -> objaddr objs sp k + 8 <= b \/ b + 8 <= objaddr objs sp k;
    x_frame : exists f, fs_of (l_mem s) = Snoc fs0 f /\
      forall p, In p f -> forall a b i, j0 a = Some b -> 0 <= i < 8 -> ptr_to_int p <> a + i }.

  Lemma xinv_mem objs sp spc j0 fs0 cm1 fr j s s' cm :
    l_mem s' = l_mem s -> xinv objs sp spc j0 fs0 cm1 fr j s cm -> xinv objs sp spc j0 fs0 cm1 fr j s' cm.
  Proof. intros E [? ? ? ? ? ? ? ? ? ? ?]. rewrite <- E in *. constructor; auto. Qed.

  Lemma xinv_fr objs sp spc j0 fs0 cm1 fr fr' j s cm :
    (forall k, fr' k -> fr k) -> xinv objs sp spc j0 fs0 cm1 fr j s cm -> xinv objs sp spc j0 fs0 cm1 fr' j s cm.
  Proof. intros F [? ? ? ? ? ? ? ? ? Hf ?]. constructor; auto. intros k Hk. apply Hf, F, Hk. Qed.
End Mem.

Definition is_alloca (i : instr_id * instr dtyp * list (metadata dtyp)) : bool :=
  match i with (_, INSTR_Alloca _ _, _) => true | _ => false end.

Definition count_al (c : code dtyp) : nat := List.length (filter is_alloca c).

Lemma count_al_cons i c : count_al (i :: c) = ((if is_alloca i then 1 else 0) + count_al c)%nat.
Proof. unfold count_al; cbn. now destruct (is_alloca i). Qed.

Lemma build_instr_nobj {opc} funs vr (bs : @bst opc) nobj i bs' nobj' :
  build_instr funs vr bs nobj i = OK (bs', nobj') ->
  nobj' = if is_alloca i then S nobj else nobj.
Proof.
  intros H. destruct i as [[[x|x] ins] md]; destruct ins;
    repeat match goal with p : (_ * _)%type |- _ => destruct p | p : texp _ |- _ => destruct p end;
    cbn -[emit def_local operands operand] in H |- *; try discriminate;
    repeat first
      [ progress (apply ok_inj in H; injection H as _ <-; reflexivity)
      | match type of H with
        | context [match ?x with _ => _ end] => destruct x; try discriminate
        | res_bind _ _ = OK _ => apply res_bind_ok in H as ([? ?] & _ & H)
        | res_bind _ _ = OK _ => apply res_bind_ok in H as (? & _ & H)
        end
      | progress cbn -[emit def_local operands operand] in H ].
Qed.

(** ** Instructions against the extended invariant. *)
Section Sim2.
  Context {Pa : Params}.
  Existing Instance MemoryModelPrimitivesV.
  Context (RC : prerel CallL CallC) (RC' : postrel CallL CallC).
  Context (T : TargetData) (e : env) (fc : fname) (objs : list fobj) (sp : Z) (D : sdag (opc T)).
  Context (g : global_env) (lty : list (raw_id * dtyp)) (vr : list (raw_id * vreg)).
  Abbreviation R2 := ((bid * SDagSem.sstate) + (i64 * cmem))%type.
  Context {R1 : Type} (RR : R1 -> R2 -> Prop).
  Hypothesis vr_inj : forall x y r, lookup_raw x vr = Some r -> lookup_raw y vr = Some r -> x = y.
  Context (funs : list (raw_id * fname)).
  Context (spc : Z) (j0 : Z -> option Z) (fs0 : Framestack) (cm1 : cmem) (entry : bool).

  Abbreviation BR := (brefines RC RC' RR).
  Abbreviation TG := (TGT T e fc objs sp D).
  Abbreviation INV := (inv T D lty vr).
  Abbreviation X := (xinv objs sp spc j0 fs0 cm1).
  Abbreviation FR := (frs objs entry).
  Abbreviation POS := (pos T D).
  Abbreviation REACH := (reach T D).
  Abbreviation SUB := (sub T D).

  Definition isim2 (i : instr_id * instr dtyp * list (metadata dtyp)) : Prop :=
    forall j s ne st bs bs' nobj nobj' rem (K1 : lstate -> itree (CallL +' CgE) R1),
      build_instr funs vr bs nobj i = OK (bs', nobj') ->
      (is_alloca i = true -> (nobj < List.length objs)%nat) ->
      INV j s ne st bs -> X (FR nobj) j s (s_mem st) -> POS bs rem -> REACH bs' -> SUB bs' ->
      (forall j' s' ne' st' rem', jincl j j' -> POS bs' rem' -> INV j' s' ne' st' bs' ->
         X (FR nobj') j' s' (s_mem st') -> BR (K1 s') (TG rem' ne' st')) ->
      BR (ITree.bind (lm_instr g i s) K1) (TG rem ne st).

  (** [def_local_sim] with the target state after the copy made explicit. *)
  Lemma def_local_sim2 j s ne st bs bs' x n v z rem (K1 : itree (CallL +' CgE) R1) :
    def_local vr bs x n = OK bs' -> INV j s ne st bs -> POS bs rem -> REACH bs' -> SUB bs' ->
    PositiveMap.find n ne = Some z -> vrel j v z -> (n < b_next bs)%positive ->
    (node_ty T D n = I64 \/ find_ty lty x = Some i1t) ->
    (forall t, find_ty lty x = Some t -> vtyped t v) ->
    (forall r ne' rem', lookup_raw x vr = Some r -> POS bs' rem' ->
       INV j (lm_lwrite x v s) ne' (mkSt (PositiveMap.add r z (s_regs st)) (s_mem st)) bs' ->
       BR K1 (TG rem' ne' (mkSt (PositiveMap.add r z (s_regs st)) (s_mem st)))) ->
    BR K1 (TG rem ne st).
  Proof.
    intros Hdl I Hp Hr Hs Hz Hv Hlt Hnt Hty K.
    apply def_local_shape in Hdl as (r & Hr0 & ->).
    destruct (emit_step (s := define bs x n) Hp Hr) as (rem' & -> & Hp').
    destruct (sub_emit (s := define bs x n) (i_wf I) Hs) as [_ Hf].
    unfold brefines, TGT. rewrite (@eval_copyto T e fc objs sp D _ rem' _ _ _ _ _ Hf Hz).
    apply K; auto.
    destruct I as [IR IT ID IW IM]. constructor; cbn [s_regs s_mem].
    - eapply regs_ok_write; eauto.
    - now apply typed_ok_write.
    - intros y m Hy. cbn [b_defs b_next fst emit define] in Hy |- *. rewrite lookup_raw_cons in Hy. destruct (raw_eqb y x) eqn:E.
      + apply raw_eqb_eq in E; subst y. injection Hy as <-. split; [lia|].
        exists v, z. rewrite lwrite_eq, PositiveMap.gso by lia. auto.
      + apply raw_eqb_neq in E. destruct (ID y m Hy) as [Hm (v' & z' & Hl & Hz' & Hv' & Hn')].
        split; [lia|]. exists v', z'. rewrite lwrite_neq, PositiveMap.gso by (auto; lia). auto.
    - now apply (emit_wf (s := define bs x n)).
    - exact IM.
  Qed.

  Lemma binop_sim2 x op t e1 e2 md en defs :
    sup_instr defs lty en ((IId x, INSTR_Op (OP_IBinop op t e1 e2)), md) = true ->
    defs_typed lty ((IId x, INSTR_Op (OP_IBinop op t e1 e2)), md) ->
    isim2 ((IId x, INSTR_Op (OP_IBinop op t e1 e2)), md).
  Proof.
    intros Hsup Hdt j s ne st bs bs' nobj nobj' rem K1 Hbi _ I HX Hp Hr Hs K.
    cbn in Hsup. rewrite !andb_true_iff in Hsup. destruct Hsup as [[[_ Ht] Hop1] Hop2].
    apply is_i64_eq in Ht; subst t.
    cbn -[emit operands def_local] in Hbi. destruct (binop_of op) as [o|] eqn:Ho; [|discriminate].
    apply res_bind_ok in Hbi as ([bs1 ns] & Hops & Hbi).
    apply operands2 in Hops as (bsa & na & nb & H1 & H2 & ->).
    destruct (emit bs1 _) as [bs2 n] eqn:He. apply emit_eq in He as [-> ->].
    apply res_bind_ok in Hbi as (bs3 & Hdl & Hbi). apply ok_inj in Hbi. injection Hbi as <- <-.
    pose proof (i_wf I) as W.
    pose proof (@operand_grows T vr bs bsa e1 na W H1) as Ga. pose proof (proj2 (proj2 (proj2 Ga)) W) as Wa.
    pose proof (@operand_grows T vr bsa bs1 e2 nb Wa H2) as G1. pose proof (proj2 (proj2 (proj2 G1)) Wa) as W1.
    pose proof (grows_emit T (mkNode (SBin o) [na; nb] I64) W1) as G2.
    pose proof (emit_wf (mkNode (SBin o) [na; nb] I64) W1) as W2.
    pose proof (@def_local_grows T vr _ x _ _ W2 Hdl) as G3.
    cbn [lm_instr lm_exp]. unfold brefines. rewrite !bind_bind.
    eapply operand_sim; eauto.
    { eapply grows_reach; [eapply grows_trans; [exact G1|eapply grows_trans; eauto]|]; eauto. }
    { eapply grows_sub; [eapply grows_trans; [exact G1|eapply grows_trans; eauto]|]; eauto. }
    intros v1 z1 ne1 rem1 Hp1 Hz1 Hv1 Ht1 Hlt1 _ Hk1 I1.
    unfold brefines; cbv beta. rewrite !bind_bind.
    eapply operand_sim; eauto.
    { eapply grows_reach; [eapply grows_trans; eauto|]; eauto. }
    { eapply grows_sub; [eapply grows_trans; eauto|]; eauto. }
    intros v2 z2 ne2 rem2 Hp2 Hz2 Hv2 Ht2 Hlt2 _ Hk2 I2.
    apply br_lift_l. intros uv Huv.
    edestruct binop_correct as [Huv1 Huv2]; [exact Ho|exact Ht1|exact Ht2|exact Hv1|exact Hv2|exact Huv|].
    unfold brefines; cbv beta. rewrite bind_ret_l.
    destruct (emit_step Hp2 (grows_reach G3 Hr)) as (rem3 & -> & Hp3).
    destruct (sub_emit W1 (grows_sub G3 Hs)) as [_ Hf].
    assert (Hz1' : PositiveMap.find na ne2 = Some z1) by (rewrite Hk2; auto).
    unfold TGT at 1. rewrite (@eval_binnode T e fc objs sp D _ rem3 _ _ _ _ _ _ _ Hf Hz1' Hz2).
    fold (TGT T e fc objs sp D rem3 (PositiveMap.add (b_next bs1) (eval_bin o 64 z1 z2) ne2) st).
    eapply def_local_sim2; eauto using inv_emit.
    - apply PositiveMap.gss.
    - cbn; lia.
    - left. unfold node_ty. now rewrite Hf.
    - intros t Hx. rewrite (Hdt x (DTYPE_Base (DTYPE_I 64))) in Hx by (cbn; auto).
      injection Hx as <-. exact Huv1.
    - intros r ne' rem' _ Hp' I'. apply (K j); auto using jincl_refl. eapply xinv_mem; [|exact HX]; reflexivity.
  Qed.

  Lemma icmp_sim2 x ss c t e1 e2 md en defs :
    sup_instr defs lty en ((IId x, INSTR_Op (OP_ICmp ss c t e1 e2)), md) = true ->
    defs_typed lty ((IId x, INSTR_Op (OP_ICmp ss c t e1 e2)), md) ->
    isim2 ((IId x, INSTR_Op (OP_ICmp ss c t e1 e2)), md).
  Proof.
    intros Hsup Hdt j s ne st bs bs' nobj nobj' rem K1 Hbi _ I HX Hp Hr Hs K.
    cbn in Hsup. rewrite !andb_true_iff in Hsup. destruct Hsup as [[Ht Hop1] Hop2].
    apply is_i64_eq in Ht; subst t.
    cbn -[emit operands def_local] in Hbi.
    apply res_bind_ok in Hbi as ([bs1 ns] & Hops & Hbi).
    apply operands2 in Hops as (bsa & na & nb & H1 & H2 & ->).
    destruct (emit bs1 _) as [bs2 n] eqn:He. apply emit_eq in He as [-> ->].
    apply res_bind_ok in Hbi as (bs3 & Hdl & Hbi). apply ok_inj in Hbi. injection Hbi as <- <-.
    pose proof (i_wf I) as W.
    pose proof (@operand_grows T vr bs bsa e1 na W H1) as Ga. pose proof (proj2 (proj2 (proj2 Ga)) W) as Wa.
    pose proof (@operand_grows T vr bsa bs1 e2 nb Wa H2) as G1. pose proof (proj2 (proj2 (proj2 G1)) Wa) as W1.
    pose proof (grows_emit T (mkNode (SSetcc (cmp_of c)) [na; nb] I1) W1) as G2.
    pose proof (emit_wf (mkNode (SSetcc (cmp_of c)) [na; nb] I1) W1) as W2.
    pose proof (@def_local_grows T vr _ x _ _ W2 Hdl) as G3.
    cbn [lm_instr lm_exp]. unfold brefines. rewrite !bind_bind.
    eapply operand_sim; eauto.
    { eapply grows_reach; [eapply grows_trans; [exact G1|eapply grows_trans; eauto]|]; eauto. }
    { eapply grows_sub; [eapply grows_trans; [exact G1|eapply grows_trans; eauto]|]; eauto. }
    intros v1 z1 ne1 rem1 Hp1 Hz1 Hv1 Ht1 Hlt1 Hnt1 Hk1 I1.
    unfold brefines; cbv beta. rewrite !bind_bind.
    eapply operand_sim; eauto.
    { eapply grows_reach; [eapply grows_trans; eauto|]; eauto. }
    { eapply grows_sub; [eapply grows_trans; eauto|]; eauto. }
    intros v2 z2 ne2 rem2 Hp2 Hz2 Hv2 Ht2 Hlt2 _ Hk2 I2.
    apply br_lift_l. intros uv Huv.
    edestruct icmp_correct as [Huv1 Huv2]; [exact Ht1|exact Ht2|exact Hv1|exact Hv2|exact Huv|].
    unfold brefines; cbv beta. rewrite bind_ret_l.
    destruct (emit_step Hp2 (grows_reach G3 Hr)) as (rem3 & -> & Hp3).
    destruct (sub_emit W1 (grows_sub G3 Hs)) as [_ Hf].
    assert (Hz1' : PositiveMap.find na ne2 = Some z1) by (rewrite Hk2; auto).
    assert (Hna : node_ty T D na = I64) by (destruct Hnt1 as [?|H]; [auto|discriminate]).
    unfold TGT at 1. rewrite (@eval_setccnode T e fc objs sp D _ rem3 _ _ _ _ _ _ _ Hf Hna Hz1' Hz2).
    fold (TGT T e fc objs sp D rem3 (PositiveMap.add (b_next bs1) (b2z (eval_cond (cmp_of c) 64 z1 z2)) ne2) st).
    eapply def_local_sim2; eauto using inv_emit.
    - apply PositiveMap.gss.
    - cbn; lia.
    - right. apply Hdt. cbn; auto.
    - intros t Hx. rewrite (Hdt x i1t) in Hx by (cbn; auto).
      injection Hx as <-. exact Huv1.
    - intros r ne' rem' _ Hp' I'. apply (K j); auto using jincl_refl. eapply xinv_mem; [|exact HX]; reflexivity.
  Qed.

  Lemma comment_sim2 x c md : isim2 ((IVoid x, INSTR_Comment c), md).
  Proof.
    intros j s ne st bs bs' nobj nobj' rem K1 Hbi _ I HX Hp Hr Hs K.
    cbn in Hbi. apply ok_inj in Hbi. injection Hbi as <- <-.
    cbn [lm_instr]. unfold brefines. rewrite bind_ret_l. apply (K j); auto using jincl_refl.
  Qed.

  Lemma code_sim2 c : Forall isim2 c ->
    forall j s ne st bs bs' nobj nobj' rem (K1 : lstate -> itree (CallL +' CgE) R1),
      build_code funs vr bs nobj c = OK (bs', nobj') ->
      ((nobj + count_al c <= List.length objs)%nat \/ count_al c = O) ->
      INV j s ne st bs -> X (FR nobj) j s (s_mem st) -> POS bs rem -> REACH bs' -> SUB bs' ->
      (forall j' s' ne' st' rem', jincl j j' -> POS bs' rem' -> INV j' s' ne' st' bs' ->
         X (FR nobj') j' s' (s_mem st') -> BR (K1 s') (TG rem' ne' st')) ->
      BR (ITree.bind (lm_code g c s) K1) (TG rem ne st).
  Proof.
    induction 1 as [|i c Hi Hc IH]; intros j s ne st bs bs' nobj nobj' rem K1 Hb Hn I HX Hp Hr Hs K;
      cbn -[build_instr] in Hb.
    - apply ok_inj in Hb. injection Hb as <- <-. cbn [lm_code]. unfold brefines. rewrite bind_ret_l.
      apply (K j); auto using jincl_refl.
    - apply res_bind_ok in Hb as ([b1 n1] & H1 & H).
      pose proof H1 as G0. eapply build_instr_grows in G0; [|exact (i_wf I)].
      pose proof H as G. eapply build_code_grows in G; [|exact (proj2 (proj2 (proj2 G0)) (i_wf I))].
      pose proof H1 as En. apply build_instr_nobj in En.
      cbn [lm_code]. unfold brefines. rewrite bind_bind.
      rewrite count_al_cons in Hn.
      eapply Hi; eauto using grows_reach, grows_sub.
      { intros Ha. rewrite Ha in Hn. lia. }
      intros j1 s1 ne1 st1 rem1 J1 Hp1 I1 X1.
      eapply IH; eauto.
      { subst n1. destruct (is_alloca i); lia. }
      intros j2 s2 ne2 st2 rem2 J2 Hp2 I2 X2. apply (K j2); auto.
      unfold jincl in *; auto.
  Qed.
End Sim2.

(** ** One block: φs, code, constant copies, terminator. *)
Lemma build_term_grows {Pa : Params} T vr blks (bs : @bst (opc T)) t bs' tt : bwf bs ->
  build_term vr blks bs t = OK (bs', tt) -> grows T bs bs'.
Proof.
  intros W H. destruct t; cbn -[operand] in H; try discriminate.
  - destruct v as [? ex]. apply res_bind_ok in H as ([b1 n] & Hop & H). cbn in H.
    apply ok_inj in H. injection H as <- _. eapply operand_grows; eauto.
  - destruct v as [? ex]. apply res_bind_ok in H as ([b1 n] & Hop & H). cbn in H.
    apply res_bind_ok in H as (x1 & _ & H). apply res_bind_ok in H as (x2 & _ & H).
    apply ok_inj in H. injection H as <- _. eapply operand_grows; eauto.
  - apply res_bind_ok in H as (x & _ & H). apply ok_inj in H. injection H as <- _. apply grows_refl.
Qed.

Definition s0 {opc} : @bst opc :=
  {| b_nodes := PositiveMap.empty _; b_rorder := []; b_next := 1%positive; b_defs := [] |}.

Lemma bwf_s0 {opc} : bwf (@s0 opc).
Proof. intros k H. cbn in H. now rewrite PositiveMap.gempty in H. Qed.

Section Blk.
  Context {Pa : Params}.
  Existing Instance MemoryModelPrimitivesV.
  Context (RC : prerel CallL CallC) (RC' : postrel CallL CallC).
  Context (T : TargetData) (e : env) (fc : fname) (f : sfun (opc T)) (sp : Z).
  Context (g : global_env) (lty : list (raw_id * dtyp)) (vr : list (raw_id * vreg)) (blks : list (raw_id * bid)).
  Context {R1 : Type} (RR : R1 -> ((bid * SDagSem.sstate) + (i64 * cmem))%type -> Prop).
  Hypothesis vr_inj : forall x y r, lookup_raw x vr = Some r -> lookup_raw y vr = Some r -> x = y.
  Hypothesis bid_inj : forall a b x, bid_of blks a = OK x -> bid_of blks b = OK x -> a = b.
  Context (funs : list (raw_id * fname)) (spc : Z) (j0 : Z -> option Z) (fs0 : Framestack) (cm1 : cmem).
  Context (consts : list (bid * vreg * Z)).
  Hypothesis consts_nd : NoDup (map cvr consts).
  Hypothesis consts_fresh : forall p r c, In (p, r, c) consts -> forall x, lookup_raw x vr <> Some r.

  Abbreviation BR := (brefines RC RC' RR).
  Abbreviation objs := (sf_objs f).

  Definition cregs (pred : bid) (regs : PositiveMap.tree Z) : Prop :=
    forall p r c, In (p, r, c) consts -> p = pred -> PositiveMap.find r regs = Some (norm 64 c).

  Lemma phis_ind' j s regs from pred phis ps (k : list (local_id * dvalue) -> itree (CallL +' CgE) R1) tt :
    Forall2 (phi_match lty vr blks consts) phis ps -> bid_of blks from = OK pred ->
    regs_ok vr j (l_env s) regs -> typed_ok lty (l_env s) -> (phis = [] \/ cregs pred regs) ->
    (forall dvs vs, Forall2 (prel lty vr j) dvs vs -> opt_all (map (phi_sel pred regs) ps) = Some vs -> BR (k dvs) tt) ->
    BR (ITree.bind (map_monad (lm_phi g s from) phis) k) tt.
  Proof.
    intros Hm Hb IR IT [->|Hc] K.
    - inversion Hm; subst. unfold brefines. cbn. rewrite bind_ret_l. apply K with (vs := []); [constructor|reflexivity].
    - eapply phis_ind; eauto.
  Qed.

  Lemma block_sim2 (entry : bool) b sb nobj nobj' phis j s st from pred cur
      (K : lstate * (block_id + dvalue) -> itree (CallL +' CgE) R1) :
    build_block funs vr blks consts phis nobj b = OK (sb, nobj') ->
    bid_of blks (blk_id b) = OK cur ->
    PositiveMap.find cur (sf_blocks f) = Some sb ->
    Forall2 (phi_match lty vr blks consts) (blk_phis b) phis ->
    bid_of blks from = OK pred ->
    regs_ok vr j (l_env s) (s_regs st) -> typed_ok lty (l_env s) ->
    (blk_phis b = [] \/ cregs pred (s_regs st)) ->
    xinv objs sp spc j0 fs0 cm1 (frs objs entry nobj) j s (s_mem st) ->
    ((nobj + count_al (blk_code b) <= List.length objs)%nat \/ count_al (blk_code b) = O) ->
    sup_term lty (map fst blks) (snd (fst (blk_term b))) = true ->
    Forall (isim2 RC RC' T e fc objs sp (sb_dag sb) g lty vr RR funs spc j0 fs0 cm1 entry) (blk_code b) ->
    (forall j' s' st' r o, jincl j j' ->
       xinv objs sp spc j0 fs0 cm1 (frs objs entry nobj') j' s' (s_mem st') ->
       regs_ok vr j' (l_env s') (s_regs st') -> typed_ok lty (l_env s') -> cregs cur (s_regs st') ->
       term_rel objs sp blks j' st' r o -> BR (K (s', r)) (Ret o)) ->
    BR (ITree.bind (lm_block g b from s) K) (sd_block T e fc f sp pred cur st).
  Proof.
    intros Hb Hcur Hf Hph Hpred IR IT Hc X Hn Hsup Hcode Kc.
    unfold build_block in Hb. rewrite Hcur in Hb.
    apply res_bind_ok in Hb as (me & Hme & Hb). apply ok_inj in Hme. subst me.
    apply res_bind_ok in Hb as ([bs1 n1] & Hcd & Hb).
    destruct (blk_term b) as [[tid tm] md] eqn:Ht. cbn [snd fst] in Hsup.
    apply res_bind_ok in Hb as ([bs3 t] & Htm & Hb). apply ok_inj in Hb. injection Hb as <- <-.
    set (D := mkDag (b_nodes bs3) (rev (b_rorder bs3)) t (b_next bs3)) in *.
    change {| b_nodes := _; b_rorder := []; b_next := 1%positive; b_defs := [] |} with (@s0 (opc T)) in Hcd.
    pose proof Hcd as G1. eapply build_code_grows in G1; [|exact bwf_s0].
    pose proof (proj2 (proj2 (proj2 G1)) bwf_s0) as W1.
    pose proof (consts_grows T consts cur W1) as G2.
    pose proof (proj2 (proj2 (proj2 G2)) W1) as W2.
    pose proof Htm as G3. eapply build_term_grows in G3; [|exact W2].
    assert (Hp3 : pos T D bs3 []) by (unfold pos; cbn; now rewrite app_nil_r).
    assert (Hs3 : sub T D bs3) by (unfold sub, nodes_le; cbn; auto).
    rewrite sd_block_eq, Hf. unfold brefines. cbn [of_opt]. rewrite bind_ret_l.
    unfold lm_block, lm_phis. rewrite !bind_bind.
    eapply phis_ind'; eauto.
    intros dvs vs Hd Ho. rewrite phi_assign_eq. cbn [sb_phis sb_dag]. rewrite Ho. cbn [of_opt]. unfold brefines. rewrite bind_ret_l, bind_ret_l.
    destruct (phis_fold vr_inj Hd s IR IT) as (IR' & IT' & Hm').
    set (s' := fold_left (fun (s : lstate) '(id, dv) => lm_lwrite id dv s) dvs s) in *.
    set (regs' := fold_left (fun (rs : PositiveMap.t Z) '(x, v) => PositiveMap.add x v rs) vs (s_regs st)) in *.
    fold (TGT T e fc objs sp D (d_order D) (PositiveMap.empty Z) (mkSt regs' (s_mem st))).
    rewrite bind_bind.
    cbn [sb_dag] in Hcode.
    assert (Hp0 : pos T D s0 (d_order D)) by reflexivity.
    assert (Hr1 : reach T D bs1) by (eapply grows_reach; [exact (grows_trans G2 G3)|]; exists []; exact Hp3).
    assert (Hs1 : sub T D bs1) by (eapply grows_sub; [exact (grows_trans G2 G3)|exact Hs3]).
    assert (I0 : inv T D lty vr j s' (PositiveMap.empty Z) (mkSt regs' (s_mem st)) s0).
    { constructor; cbn [s_regs s_mem]; auto.
      + intros x n Hx. discriminate.
      + exact bwf_s0.
      + rewrite Hm'. apply mrel8_mrel, (x_mem X). }
    assert (X0 : xinv objs sp spc j0 fs0 cm1 (frs objs entry nobj) j s' (s_mem (mkSt regs' (s_mem st))))
      by (eapply xinv_mem; [exact Hm'|exact X]).
    eapply (code_sim2 Hcode _ Hcd Hn I0 X0 Hp0 Hr1 Hs1).
    intros j1 s1 ne1 st1 rem1 J1 Hp1 I1 X1.
      unfold brefines. rewrite bind_bind.
      eapply (consts_sim e fc objs sp consts (me := cur)); eauto.
      + eapply grows_reach; [exact G3|]. exists []. exact Hp3.
      + eapply grows_sub; [exact G3|exact Hs3].
      + intros ne2 st2 rem2 Hp2 I2 Hc2 Hfr Hm2.
        rewrite Ht. eapply (term_sim e fc g tid tm md); eauto.
        intros r o Hr. unfold brefines. rewrite bind_ret_l.
        apply (Kc j1 s1 st2 r o); [exact J1|rewrite Hm2; exact X1|exact (i_regs I2)
          |exact (i_typed I2)|exact Hc2|exact Hr].
  Qed.
End Blk.
