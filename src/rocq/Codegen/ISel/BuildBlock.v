(** * Correctness of [build]: the activation invariant, instruction and block simulations.

    [BuildOperand.v]'s [inv] is extended by [xinv]: facts about the memories that every
    instruction preserves, about the stack objects still to be allocated, and about the
    VeLLVM frame of the activation.  [j] maps the address of each live VeLLVM stack
    allocation (at most 8 bytes) to its 8-byte frame slot; [mrelb] relates the bytes of each
    such block, which [aids_ok] tells apart by their allocation ids. *)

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
From Vellvm.Codegen Require Import Lib.Res Sem.Events Sem.Word Sem.CMem Sem.FunSem IR.SDag
  IR.SDagSem Target.Desc Source.Supported Source.LMach ISel.Build ISel.BuildOperand.
Import ListNotations ITreeNotations.
Import ITree.Eq.Eqit.
Local Open Scope itree_scope.
Local Open Scope Z_scope.

Section Mem.
  Context {Pa : Params}.
  Existing Instance MemoryModelPrimitivesV.

  Definition mem_of (m : state) : memory := Memory_stack_memory (state_memory_stack m).
  Definition fs_of (m : state) : Framestack := Memory_stack_frame_stack (state_memory_stack m).

  (** Every allocated byte carries the id of an allocation made so far. *)
  Definition aids_ok (m : state) : Prop :=
    forall k mb aid, read_byte_raw_mem (mem_of m) k = Some (mb, aid) ->
      exists pr, aid = provenance_to_allocation_id pr /\
        (pr = state_provenance m \/ provenance_lt pr (state_provenance m)).

  (** The slots of [j] are 8 bytes wide and pairwise disjoint. *)
  Definition jdisj (j : Z -> option Z) : Prop :=
    forall a a' b b', j a = Some b -> j a' = Some b' -> a <> a' -> b + 8 <= b' \/ b' + 8 <= b.

  (** Memory bits without pointers: only integers are stored. *)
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

  (** Block [a]: its first byte is allocated; every byte of the same allocation lies within 8
      bytes of [a] and is related to the slot byte at the same offset; no other block of [j]
      starts in it. *)
  Definition mrelb (j : Z -> option Z) (m : state) (cm : cmem) : Prop :=
    forall a b, j a = Some b -> exists mb0 aid0,
      read_byte_raw_mem (mem_of m) a = Some (mb0, aid0) /\
      (forall k mb, read_byte_raw_mem (mem_of m) k = Some (mb, aid0) ->
         a <= k < a + 8 /\ byte_rel0 m cm k (b + (k - a))) /\
      (forall a' b' mb, j a' = Some b' -> read_byte_raw_mem (mem_of m) a' = Some (mb, aid0) -> a' = a).

  Lemma bit_rel0_rel j mb b : bit_rel0 mb b -> bit_rel j mb b.
  Proof. destruct mb; cbn; tauto. Qed.

  Lemma mrelb_mrel j m cm : mrelb j m cm -> mrel j m cm.
  Proof.
    intros H a b Hj. destruct (H a b Hj) as (mb0 & aid0 & Hr & Hk & _).
    destruct (Hk a mb0 Hr) as [_ [Ha (mb & aid & Hr' & Hb)]].
    rewrite Z.sub_diag, Z.add_0_r in Ha, Hb. split; auto. exists mb, aid. split; auto.
    eapply Forall2_impl; [|exact Hb]. apply bit_rel0_rel.
  Qed.

  Lemma mrelb_incl j j' m cm : jincl j j' -> mrelb j' m cm -> mrelb j m cm.
  Proof.
    intros J H a b Hj. destruct (H a b (J _ _ Hj)) as (mb0 & aid0 & Hr & Hk & Ho).
    exists mb0, aid0. split; [exact Hr|]. split; [exact Hk|]. intros a' b' mb Ha'. apply (Ho a' b' mb (J _ _ Ha')).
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
    x_mem : mrelb j (l_mem s) cm;
    x_aids : aids_ok (l_mem s);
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
      forall p, In p f -> forall a b, j0 a = Some b -> ptr_to_int p <> a }.

  Lemma xinv_mem objs sp spc j0 fs0 cm1 fr j s s' cm :
    l_mem s' = l_mem s -> xinv objs sp spc j0 fs0 cm1 fr j s cm -> xinv objs sp spc j0 fs0 cm1 fr j s' cm.
  Proof. intros E [? ? ? ? ? ? ? ? ? ? ? ?]. rewrite <- E in *. constructor; auto. Qed.

  Lemma xinv_fr objs sp spc j0 fs0 cm1 fr fr' j s cm :
    (forall k, fr' k -> fr k) -> xinv objs sp spc j0 fs0 cm1 fr j s cm -> xinv objs sp spc j0 fs0 cm1 fr' j s cm.
  Proof. intros F [? ? ? ? ? ? ? ? ? ? Hf ?]. constructor; auto. intros k Hk. apply Hf, F, Hk. Qed.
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

  Local Ltac cb H := cbn -[emit operands operand def_local binop_of bin_ext ext_if ext_in emit_bin wbits
                            cond_signed cmp_of] in H.

  (** Two operands of type [t], each sign-extended if its flag says so. *)
  Lemma ops2_sim j s ne st bs t w e1 e2 s1 s2 bsa na bsb nb bsc a bsd b bs' rem
    (f : dvalue -> dvalue -> itree (CallL +' CgE) dvalue) (K : dvalue -> itree (CallL +' CgE) R1) :
    int_bits t = Some (Zpos w) -> op_is lty t e1 = true -> op_is lty t e2 = true ->
    operand vr bs (wbits t) e1 = OK (bsa, na) -> operand vr bsa (wbits t) e2 = OK (bsb, nb) ->
    ext_if s1 SSra bsb (wbits t) na = (bsc, a) -> ext_if s2 SSra bsc (wbits t) nb = (bsd, b) ->
    INV j s ne st bs -> POS bs rem -> grows T bsd bs' -> REACH bs' -> SUB bs' ->
    (forall v1 v2 z1 z2 ne' rem', intv w v1 -> intv w v2 -> vrel j v1 z1 -> vrel j v2 z2 -> POS bsd rem' ->
       PositiveMap.find a ne' = Some (if s1 then ext_z SSra (Zpos w) z1 else z1) ->
       PositiveMap.find b ne' = Some (if s2 then ext_z SSra (Zpos w) z2 else z2) ->
       node_ty T D a = I64 -> (a < b_next bsd)%positive -> (b < b_next bsd)%positive ->
       INV j s ne' st bsd -> BR (ITree.bind (f v1 v2) K) (TG rem' ne' st)) ->
    BR (ITree.bind (ITree.bind (lm_exp g s (Some t) e1) (fun v1 => ITree.bind (lm_exp g s (Some t) e2) (f v1))) K)
      (TG rem ne st).
  Proof.
    intros Hti Hop1 Hop2 H1 H2 Ea Eb I Hp G Hr Hs K'.
    assert (Hwb : wbits t = Zpos w) by (unfold wbits; now rewrite Hti).
    pose proof (i_wf I) as W.
    pose proof H1 as Ga. eapply operand_grows in Ga; [|exact W]. pose proof (proj2 (proj2 (proj2 Ga)) W) as Wa.
    pose proof H2 as Gb. eapply operand_grows in Gb; [|exact Wa]. pose proof (proj2 (proj2 (proj2 Gb)) Wa) as Wb.
    pose proof Ea as Gc. eapply ext_if_grows in Gc; [|exact Wb]. pose proof (proj2 (proj2 (proj2 Gc)) Wb) as Wc.
    pose proof Eb as Gd. eapply ext_if_grows in Gd; [|exact Wc].
    assert (Gd' : grows T bsc bs') by (eapply grows_trans; [exact Gd|exact G]).
    assert (Gc' : grows T bsb bs') by (eapply grows_trans; [exact Gc|exact Gd']).
    assert (Gb' : grows T bsa bs') by (eapply grows_trans; [exact Gb|exact Gc']).
    unfold brefines. rewrite bind_bind.
    eapply operand_sim; [exact H1|exact Hop1|exact I|exact Hp|exact (grows_reach Gb' Hr)|exact (grows_sub Gb' Hs)|].
    intros v1 z1 ne1 rem1 Hp1 Hz1 Hv1 Ht1 Hlt1 Hnt1 Hk1 I1.
    unfold brefines; cbv beta. rewrite bind_bind.
    eapply operand_sim; [exact H2|exact Hop2|exact I1|exact Hp1|exact (grows_reach Gc' Hr)|exact (grows_sub Gc' Hs)|].
    intros v2 z2 ne2 rem2 Hp2 Hz2 Hv2 Ht2 Hlt2 Hnt2 Hk2 I2.
    unfold brefines; cbv beta.
    assert (Iv1 : intv w v1) by (eapply vtyped_int; eauto).
    assert (Iv2 : intv w v2) by (eapply vtyped_int; eauto).
    assert (Hna : node_ty T D na = I64)
      by (destruct Hnt1 as [?|H]; [auto|erewrite int_not_i1 in H by eassumption; discriminate]).
    assert (Hnb : node_ty T D nb = I64)
      by (destruct Hnt2 as [?|H]; [auto|erewrite int_not_i1 in H by eassumption; discriminate]).
    rewrite Hwb in Ea, Eb.
    pose proof (proj1 (proj2 (proj2 Gb))) as Lb. pose proof (proj1 (proj2 (proj2 Gc))) as Lc.
    pose proof (proj1 (proj2 (proj2 Gd))) as Ld.
    eapply ext_if_sim with (j := j) (s := s); [exact Ea|exact I2|exact Hp2|exact (grows_reach Gd' Hr)|
      exact (grows_sub Gd' Hs)|rewrite Hk2 by exact Hlt1; exact Hz1|lia|exact Hna|].
    intros ne3 rem3 Hp3 Hz3 Hlt3 Hnt3 Hk3 I3.
    eapply ext_if_sim with (j := j) (s := s); [exact Eb|exact I3|exact Hp3|exact (grows_reach G Hr)|
      exact (grows_sub G Hs)|rewrite Hk3 by exact Hlt2; exact Hz2|lia|exact Hnb|].
    intros ne4 rem4 Hp4 Hz4 Hlt4 Hnt4 Hk4 I4.
    eapply K'; [exact Iv1|exact Iv2|exact Hv1|exact Hv2|exact Hp4|rewrite Hk4 by exact Hlt3; exact Hz3|exact Hz4|
      exact Hnt3|lia|exact Hlt4|exact I4].
  Qed.

  Lemma binop_sim2 x op t e1 e2 md en defs rets :
    sup_instr defs rets lty en ((IId x, INSTR_Op (OP_IBinop op t e1 e2)), md) = true ->
    defs_typed lty ((IId x, INSTR_Op (OP_IBinop op t e1 e2)), md) ->
    isim2 ((IId x, INSTR_Op (OP_IBinop op t e1 e2)), md).
  Proof.
    intros Hsup Hdt j s ne st bs bs' nobj nobj' rem K1 Hbi _ I HX Hp Hr Hs K.
    cbn in Hsup. rewrite !andb_true_iff in Hsup. destruct Hsup as [[Ht Hop1] Hop2].
    unfold is_int in Ht. destruct (int_bits t) as [z0|] eqn:Hti; [|discriminate].
    pose proof Hti as Hb0. apply int_bits_eq in Hb0 as (w & Htw & -> & Hw).
    assert (Hwb : wbits t = Zpos w) by (unfold wbits; now rewrite Hti).
    cb Hbi. destruct (bin_ext (binop_of op)) as [s1 s2] eqn:Hbe.
    apply res_bind_ok in Hbi as ([bsa na] & H1 & Hbi). cb Hbi.
    apply res_bind_ok in Hbi as ([bsb nb] & H2 & Hbi). cb Hbi.
    destruct (ext_if s1 SSra bsb (wbits t) na) as [bsc a] eqn:Ea. cb Hbi.
    destruct (ext_if s2 SSra bsc (wbits t) nb) as [bsd b] eqn:Eb. cb Hbi.
    destruct (emit_bin bsd (binop_of op) a b) as [bse n0] eqn:En. cb Hbi.
    destruct (ext_in SSrl bse (wbits t) n0) as [bsf n1] eqn:Ef. cb Hbi.
    apply res_bind_ok in Hbi as (bs3 & Hdl & Hbi). apply ok_inj in Hbi. injection Hbi as <- <-.
    pose proof En as En'. unfold emit_bin in En'. apply emit_eq in En' as [Ebse En0].
    assert (Wd : bwf bsd).
    { pose proof (i_wf I) as W.
      pose proof H1 as Ga. eapply operand_grows in Ga; [|exact W]. pose proof (proj2 (proj2 (proj2 Ga)) W) as Wa.
      pose proof H2 as Gb. eapply operand_grows in Gb; [|exact Wa]. pose proof (proj2 (proj2 (proj2 Gb)) Wa) as Wb.
      pose proof Ea as Gc. eapply ext_if_grows in Gc; [|exact Wb]. pose proof (proj2 (proj2 (proj2 Gc)) Wb) as Wc.
      pose proof Eb as Gd. eapply ext_if_grows in Gd; [|exact Wc]. exact (proj2 (proj2 (proj2 Gd)) Wc). }
    pose proof En as Ge1. eapply emit_bin_grows in Ge1; [|exact Wd]. pose proof (proj2 (proj2 (proj2 Ge1)) Wd) as We.
    pose proof Ef as Gf. eapply ext_in_grows in Gf; [|exact We]. pose proof (proj2 (proj2 (proj2 Gf)) We) as Wf.
    pose proof Hdl as Gg. eapply def_local_grows in Gg; [|exact Wf].
    assert (Gef : grows T bse bs3) by (eapply grows_trans; [exact Gf|exact Gg]).
    assert (Gd' : grows T bsd bs3) by (eapply grows_trans; [exact Ge1|exact Gef]).
    cbn [lm_instr]. unfold brefines. rewrite bind_bind. cbn [lm_exp].
    eapply ops2_sim; [exact Hti|exact Hop1|exact Hop2|exact H1|exact H2|exact Ea|exact Eb|exact I|exact Hp|
      exact Gd'|exact Hr|exact Hs|].
    intros v1 v2 z1 z2 ne4 rem4 Iv1 Iv2 Hv1 Hv2 Hp4 Hza Hzb Hna Hla Hlb I4.
    apply br_lift_l. intros uv Huv.
    rewrite Htw in Huv.
    edestruct binop_correct as [Huv1 Huv2]; [exact Hw|exact Iv1|exact Iv2|exact Hv1|exact Hv2|exact Huv|].
    unfold brefines; cbv beta. rewrite bind_ret_l.
    eapply emit_bin_sim with (j := j) (s := s) (o := binop_of op) (a := a) (b := b);
      [exact I4|exact Hp4|rewrite En; exact (grows_reach Gef Hr)|rewrite En; exact (grows_sub Gef Hs)|
       exact Hza|exact Hzb|].
    intros ne5 rem5 Hp5 Hz5 Hnt5 Hk5 I5. rewrite En in Hp5, I5. cbn [fst] in Hp5, I5.
    eapply ext_sim with (j := j) (s := s); [exact Ef|exact I5|exact Hp5|exact (grows_reach Gg Hr)|
      exact (grows_sub Gg Hs)|rewrite En0; exact Hz5|rewrite En0, Ebse; cbn; lia|rewrite En0; exact Hnt5|].
    intros ne6 rem6 Hp6 Hz6 Hlt6 Hnt6 Hk6 I6.
    eapply def_local_sim2; [exact Hdl|exact I6|exact Hp6|exact Hr|exact Hs|exact Hz6| |exact Hlt6|left; exact Hnt6| |].
    - rewrite Hwb. unfold bin_z in Huv2. rewrite Hbe in Huv2. exact Huv2.
    - intros t' Hx. rewrite (Hdt x t) in Hx by (cbn; auto). injection Hx as <-. eapply vtyped_int; eauto.
    - intros r ne' rem' _ Hp' I'. apply (K j); auto using jincl_refl. eapply xinv_mem; [|exact HX]; reflexivity.
  Qed.

  Lemma icmp_sim2 x ss c t e1 e2 md en defs rets :
    sup_instr defs rets lty en ((IId x, INSTR_Op (OP_ICmp ss c t e1 e2)), md) = true ->
    defs_typed lty ((IId x, INSTR_Op (OP_ICmp ss c t e1 e2)), md) ->
    isim2 ((IId x, INSTR_Op (OP_ICmp ss c t e1 e2)), md).
  Proof.
    intros Hsup Hdt j s ne st bs bs' nobj nobj' rem K1 Hbi _ I HX Hp Hr Hs K.
    cbn in Hsup. rewrite !andb_true_iff in Hsup. destruct Hsup as [[Ht Hop1] Hop2].
    unfold is_int in Ht. destruct (int_bits t) as [z0|] eqn:Hti; [|discriminate].
    pose proof Hti as Hb0. apply int_bits_eq in Hb0 as (w & Htw & -> & Hw).
    cb Hbi.
    apply res_bind_ok in Hbi as ([bsa na] & H1 & Hbi). cb Hbi.
    apply res_bind_ok in Hbi as ([bsb nb] & H2 & Hbi). cb Hbi.
    destruct (ext_if (cond_signed (cmp_of c)) SSra bsb (wbits t) na) as [bsc a] eqn:Ea. cb Hbi.
    destruct (ext_if (cond_signed (cmp_of c)) SSra bsc (wbits t) nb) as [bsd b] eqn:Eb. cb Hbi.
    destruct (emit bsd _) as [bse n0] eqn:He. apply emit_eq in He as [-> ->].
    apply res_bind_ok in Hbi as (bs3 & Hdl & Hbi). apply ok_inj in Hbi. injection Hbi as <- <-.
    assert (Wd : bwf bsd).
    { pose proof (i_wf I) as W.
      pose proof H1 as Ga. eapply operand_grows in Ga; [|exact W]. pose proof (proj2 (proj2 (proj2 Ga)) W) as Wa.
      pose proof H2 as Gb. eapply operand_grows in Gb; [|exact Wa]. pose proof (proj2 (proj2 (proj2 Gb)) Wa) as Wb.
      pose proof Ea as Gc. eapply ext_if_grows in Gc; [|exact Wb]. pose proof (proj2 (proj2 (proj2 Gc)) Wb) as Wc.
      pose proof Eb as Gd. eapply ext_if_grows in Gd; [|exact Wc]. exact (proj2 (proj2 (proj2 Gd)) Wc). }
    pose proof (grows_emit T (mkNode (SSetcc (cmp_of c)) [a; b] I1) Wd) as G2.
    pose proof (emit_wf (mkNode (SSetcc (cmp_of c)) [a; b] I1) Wd) as W2.
    pose proof Hdl as G3. eapply def_local_grows in G3; [|exact W2].
    assert (Gd' : grows T bsd bs3) by (eapply grows_trans; [exact G2|exact G3]).
    cbn [lm_instr]. unfold brefines. rewrite bind_bind. cbn [lm_exp].
    eapply ops2_sim; [exact Hti|exact Hop1|exact Hop2|exact H1|exact H2|exact Ea|exact Eb|exact I|exact Hp|
      exact Gd'|exact Hr|exact Hs|].
    intros v1 v2 z1 z2 ne4 rem4 Iv1 Iv2 Hv1 Hv2 Hp4 Hza Hzb Hna Hla Hlb I4.
    apply br_lift_l. intros uv Huv.
    rewrite Htw in Huv.
    edestruct icmp_correct as [Huv1 Huv2]; [exact Hw|exact Iv1|exact Iv2|exact Hv1|exact Hv2|exact Huv|].
    unfold brefines; cbv beta. rewrite bind_ret_l.
    destruct (emit_step Hp4 (grows_reach G3 Hr)) as (rem5 & -> & Hp5).
    destruct (sub_emit Wd (grows_sub G3 Hs)) as [_ Hf].
    unfold TGT at 1. rewrite (@eval_setccnode T e fc objs sp D _ rem5 _ _ _ _ _ _ _ Hf Hna Hza Hzb).
    fold (TGT T e fc objs sp D rem5 (PositiveMap.add (b_next bsd)
      (b2z (eval_cond (cmp_of c) 64 (if cond_signed (cmp_of c) then ext_z SSra (Zpos w) z1 else z1)
                                    (if cond_signed (cmp_of c) then ext_z SSra (Zpos w) z2 else z2))) ne4) st).
    eapply def_local_sim2; [exact Hdl|apply inv_emit; exact I4|exact Hp5|exact Hr|exact Hs|apply PositiveMap.gss|
      exact Huv2|cbn; lia|right; apply Hdt; cbn; auto| |].
    - intros t' Hx. rewrite (Hdt x i1t) in Hx by (cbn; auto).
      injection Hx as <-. exact Huv1.
    - intros r ne' rem' _ Hp' I'. apply (K j); auto using jincl_refl. eapply xinv_mem; [|exact HX]; reflexivity.
  Qed.

  Lemma conv_sim2 x c t1 e1 t2 md en defs rets :
    sup_instr defs rets lty en ((IId x, INSTR_Op (OP_Conversion (CONV_Pure c) t1 e1 t2)), md) = true ->
    defs_typed lty ((IId x, INSTR_Op (OP_Conversion (CONV_Pure c) t1 e1 t2)), md) ->
    isim2 ((IId x, INSTR_Op (OP_Conversion (CONV_Pure c) t1 e1 t2)), md).
  Proof.
    intros Hsup Hdt j s ne st bs bs' nobj nobj' rem K1 Hbi _ I HX Hp Hr Hs K.
    cbn in Hsup. apply andb_true_iff in Hsup as [Hsc Hop1].
    unfold sup_conv in Hsc. destruct (int_bits t1) as [a1|] eqn:H1t; [|discriminate].
    destruct (int_bits t2) as [a2|] eqn:H2t; [|discriminate].
    pose proof H1t as Hb1. apply int_bits_eq in Hb1 as (w1 & Htw1 & -> & Hw1).
    pose proof H2t as Hb2. apply int_bits_eq in Hb2 as (w2 & Htw2 & -> & Hw2).
    assert (Hwb1 : wbits t1 = Zpos w1) by (unfold wbits; now rewrite H1t).
    assert (Hwb2 : wbits t2 = Zpos w2) by (unfold wbits; now rewrite H2t).
    assert (Hc : match c with Trunc _ _ => Zpos w2 < Zpos w1 | Zext _ | Sext => Zpos w1 < Zpos w2 | _ => False end)
      by (destruct c; try discriminate; now apply Z.ltb_lt).
    assert (Hty : forall t', find_ty lty x = Some t' -> forall v, intv w2 v -> vtyped t' v).
    { intros t' Hx v Hv. rewrite (Hdt x t2) in Hx by (cbn; auto). injection Hx as <-. eapply vtyped_int; eauto. }
    cb Hbi. apply res_bind_ok in Hbi as ([bsa na] & H1 & Hbi). cb Hbi.
    pose proof (i_wf I) as W.
    pose proof H1 as Ga. eapply operand_grows in Ga; [|exact W]. pose proof (proj2 (proj2 (proj2 Ga)) W) as Wa.
    cbn [lm_instr]. unfold brefines. rewrite bind_bind. cbn [lm_exp]. rewrite bind_bind.
    (* the target value: the operand's, extended as [build] says *)
    destruct (match c with
        | Sext => let '(s, n) := ext_in SSra bsa (wbits t1) na in ext_in SSrl s (wbits t2) n
        | Trunc _ _ => ext_in SSrl bsa (wbits t2) na
        | _ => (bsa, na) end) as [bsb nb] eqn:Ec.
    cb Hbi.
    assert (Hmain : grows T bsa bsb /\ forall v z ne1 rem1 (Kc : dvalue -> itree (CallL +' CgE) R1),
        intv w1 v -> vrel j v z -> PositiveMap.find na ne1 = Some z -> (na < b_next bsa)%positive ->
        node_ty T D na = I64 -> INV j s ne1 st bsa -> POS bsa rem1 ->
        (forall ne' rem', PositiveMap.find nb ne' = Some (conv_z c (Zpos w1) (Zpos w2) z) ->
           (nb < b_next bsb)%positive -> node_ty T D nb = I64 -> POS bsb rem' -> INV j s ne' st bsb ->
           BR (Kc v) (TG rem' ne' st)) ->
        BR (Kc v) (TG rem1 ne1 st)).
    { pose proof Ec as E. pose proof Hbi as Hd. rewrite Hwb1, Hwb2 in E.
      pose proof Hd as Gd. apply res_bind_ok in Gd as (bs3 & Hdl & Gd). apply ok_inj in Gd. injection Gd as <- _.
      destruct c; try contradiction; cbn iota in E.
      - (* trunc *)
        pose proof E as G. eapply ext_in_grows in G; [|exact Wa]. pose proof (proj2 (proj2 (proj2 G)) Wa) as Wb.
        pose proof Hdl as G3. eapply def_local_grows in G3; [|exact Wb].
        split; [exact G|]. intros v z ne1 rem1 Kc Iv Hv Hz Hlt Hnt I1 Hp1 Kc'.
        eapply ext_sim with (j := j) (s := s); [exact E|exact I1|exact Hp1|exact (grows_reach G3 Hr)|
          exact (grows_sub G3 Hs)|exact Hz|exact Hlt|exact Hnt|].
        intros ne' rem' Hp' Hz' Hlt' Hnt' _ I'. apply Kc'; auto.
      - (* zext *)
        injection E as <- <-. split; [apply grows_refl|].
        intros v z ne1 rem1 Kc Iv Hv Hz Hlt Hnt I1 Hp1 Kc'. apply Kc'; auto.
      - (* sext *)
        destruct (ext_in SSra bsa (Zpos w1) na) as [bsm nm] eqn:E1. cbn iota in E.
        pose proof E1 as G1. eapply ext_in_grows in G1; [|exact Wa]. pose proof (proj2 (proj2 (proj2 G1)) Wa) as Wm.
        pose proof E as G2. eapply ext_in_grows in G2; [|exact Wm]. pose proof (proj2 (proj2 (proj2 G2)) Wm) as Wb.
        pose proof Hdl as G3. eapply def_local_grows in G3; [|exact Wb].
        assert (G23 : grows T bsm bs3) by (eapply grows_trans; [exact G2|exact G3]).
        split; [eapply grows_trans; [exact G1|exact G2]|].
        intros v z ne1 rem1 Kc Iv Hv Hz Hlt Hnt I1 Hp1 Kc'.
        eapply ext_sim with (j := j) (s := s); [exact E1|exact I1|exact Hp1|exact (grows_reach G23 Hr)|
          exact (grows_sub G23 Hs)|exact Hz|exact Hlt|exact Hnt|].
        intros ne2 rem2 Hp2 Hz2 Hlt2 Hnt2 _ I2.
        eapply ext_sim with (j := j) (s := s); [exact E|exact I2|exact Hp2|exact (grows_reach G3 Hr)|
          exact (grows_sub G3 Hs)|exact Hz2|exact Hlt2|exact Hnt2|].
        intros ne' rem' Hp' Hz' Hlt' Hnt' _ I'. apply Kc'; auto. }
    destruct Hmain as [Gb Sim].
    apply res_bind_ok in Hbi as (bs3 & Hdl & Hbi). apply ok_inj in Hbi. injection Hbi as <- <-.
    pose proof Hdl as G3. eapply def_local_grows in G3; [|exact (proj2 (proj2 (proj2 Gb)) Wa)].
    assert (Gab : grows T bsa bs3) by (eapply grows_trans; [exact Gb|exact G3]).
    eapply operand_sim; [exact H1|exact Hop1|exact I|exact Hp|exact (grows_reach Gab Hr)|exact (grows_sub Gab Hs)|].
    intros v z ne1 rem1 Hp1 Hz Hv Ht Hlt Hnt Hk1 I1.
    assert (Iv : intv w1 v) by (eapply vtyped_int; eauto).
    assert (Hna : node_ty T D na = I64)
      by (destruct Hnt as [?|H]; [auto|erewrite int_not_i1 in H by eassumption; discriminate]).
    match goal with |- context [ITree.bind (EOU_to_itree (convert_pure c t1 v t2)) ?k] =>
      eapply (Sim v z ne1 rem1 (fun v => ITree.bind (EOU_to_itree (convert_pure c t1 v t2)) k)) end;
      [exact Iv|exact Hv|exact Hz|exact Hlt|exact Hna|exact I1|exact Hp1|].
    intros ne' rem' Hz' Hlt' Hnt' Hp' I'.
    unfold brefines; cbv beta. apply br_lift_l. intros uv Huv.
    rewrite Htw1, Htw2 in Huv.
    edestruct conv_correct as [Huv1 Huv2]; [exact Hc|exact Hw1|exact Hw2|exact Iv|exact Hv|exact Huv|].
    unfold brefines; cbv beta. rewrite bind_ret_l.
    eapply def_local_sim2; [exact Hdl|exact I'|exact Hp'|exact Hr|exact Hs|exact Hz'|exact Huv2|exact Hlt'|
      left; exact Hnt'| |].
    - intros t' Hx. exact (Hty t' Hx uv Huv1).
    - intros r ne'' rem'' _ Hp'' I''. apply (K j); auto using jincl_refl. eapply xinv_mem; [|exact HX]; reflexivity.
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

  Lemma block_sim2 (entry : bool) rt b sb nobj nobj' phis j s st from pred cur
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
    sup_term rt lty (map fst blks) (snd (fst (blk_term b))) = true ->
    Forall (isim2 RC RC' T e fc objs sp (sb_dag sb) g lty vr RR funs spc j0 fs0 cm1 entry) (blk_code b) ->
    (forall j' s' st' r o, jincl j j' ->
       xinv objs sp spc j0 fs0 cm1 (frs objs entry nobj') j' s' (s_mem st') ->
       regs_ok vr j' (l_env s') (s_regs st') -> typed_ok lty (l_env s') -> cregs cur (s_regs st') ->
       term_rel objs sp blks rt j' st' r o -> BR (K (s', r)) (Ret o)) ->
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
      + rewrite Hm'. apply mrelb_mrel, (x_mem X). }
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
