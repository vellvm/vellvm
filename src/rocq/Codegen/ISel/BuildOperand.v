(** * Correctness of SelectionDAG construction: [lm_fun] against [sd_fun] on [build p]. *)

From Stdlib Require Import ZArith List String Bool PArith Lia.
From Stdlib Require Import FSets.FMapPositive.
From ITree Require Import ITree Eq HeterogeneousRelations.
From ExtLib Require Import Structures.Maps Core.RelDec.
From Vellvm Require Import
  Utils Syntax Params EOU VellvmIntegers Operations
  Semantics.LLVMEvents Semantics.DynamicValues Semantics.Attributes
  Semantics.Denotation Semantics.InterpretationStack
  Interfaces.Memory Implementations.Memory Handlers.
From Vellvm Require Import Numeric.Integers Utils.rutt_cutoff.
From Vellvm.Codegen Require Import Lib.Res Lib.Refine Sem.Events Sem.Word Sem.CMem Sem.FunSem
  IR.SDag IR.SDagSem Target.Desc Source.Supported Source.LMach ISel.Build.
Import ListNotations ITreeNotations.
Import ITree.Eq.Eqit.
Local Open Scope itree_scope.
Local Open Scope Z_scope.

(** ** Refinement for this pass.
    [frefines] (Lib/Refine.v) cuts only source UB and failure.  Here the source is VeLLVM's
    finite memory, whose [alloca] can run out of addresses where the target frame does not
    (e.g. with [fsz e f = 0] for a recursive [f]); so source OOM is cut as well.  This is
    sound for the chain because [lmach_adequate] cuts VeLLVM's [OOME] on its left. *)
Definition brefines {D1 D2 R1 R2} (RCall : prerel D1 D2) (RCall' : postrel D1 D2)
  (RR : R1 -> R2 -> Prop) (src : itree (D1 +' CgE) R1) (tgt : itree (D2 +' CgE) R2) : Prop :=
  ruttc (sum_pred1 FF1 TT1) (sum_pred1 FF1 cut_oom)
    (sum_prerel RCall FF4) (sum_postrel RCall' FF6) RR src tgt.

(** ** What [build] computes on 64-bit words. *)
Lemma eval_bin_range o a b : 0 <= eval_bin o 64 a b < 2 ^ 64.
Proof. apply norm_range. lia. Qed.

Lemma norm64_mod (x : Z) : norm 64 (x mod 2 ^ 64) = norm 64 x.
Proof. unfold norm. apply Z.mod_mod. lia. Qed.

(** [ext_in o w]: the low [w] bits extended to 64, by [SSrl] (zero) or [SSra] (sign). *)
Definition ext_z (o : sbinop) (w z : Z) : Z :=
  if w =? 64 then z else eval_bin o 64 (eval_bin SShl 64 z (norm 64 (64 - w))) (norm 64 (64 - w)).

Lemma ext_srl w r : 0 < w <= 64 -> 0 <= r < 2 ^ 64 -> ext_z SSrl w r = norm w r.
Proof.
  intros Hw Hr. unfold ext_z. destruct (Z.eqb_spec w 64) as [->|Hne].
  - unfold norm. now rewrite Z.mod_small.
  - destruct (pow_split w Hw) as (E & _ & _ & _ & P).
    assert (Hk : norm 64 (64 - w) = 64 - w) by (unfold norm; apply Z.mod_small; lia).
    rewrite Hk. unfold eval_bin, norm. rewrite (Z.mod_small (64 - w) 64) by lia.
    rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia.
    rewrite E, Z.mul_mod_distr_r by (try apply Z.pow_pos_nonneg; lia).
    rewrite Z.div_mul by lia. apply Z.mod_small.
    pose proof (Z.mod_pos_bound r (2 ^ w) ltac:(apply Z.pow_pos_nonneg; lia)). nia.
Qed.

Lemma ext_sra w z : 0 < w <= 64 -> 0 <= z < 2 ^ w -> ext_z SSra w z = norm 64 (sgn w z).
Proof.
  intros Hw Hz. unfold ext_z. destruct (Z.eqb_spec w 64) as [->|Hne].
  - unfold norm, sgn. destruct (Z.ltb_spec z (2 ^ (64 - 1))).
    + now rewrite Z.mod_small.
    + rewrite <- Zminus_mod_idemp_r, Z_mod_same_full, Z.sub_0_r. now rewrite Z.mod_small.
  - destruct (pow_split w Hw) as (E & E63 & Ew & P1 & P).
    assert (Hk : norm 64 (64 - w) = 64 - w) by (unfold norm; apply Z.mod_small; lia).
    rewrite Hk. unfold eval_bin. unfold norm at 2. rewrite (Z.mod_small (64 - w) 64) by lia.
    rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia.
    rewrite (Z.mod_small (z * 2 ^ (64 - w))) by nia.
    f_equal. unfold sgn. change (64 - 1) with 63. rewrite E63.
    destruct (Z.ltb_spec (z * 2 ^ (64 - w)) (2 ^ (w - 1) * 2 ^ (64 - w)));
      destruct (Z.ltb_spec z (2 ^ (w - 1))); try nia.
    + now rewrite Z.div_mul by lia.
    + rewrite E. replace (z * 2 ^ (64 - w) - 2 ^ w * 2 ^ (64 - w)) with ((z - 2 ^ w) * 2 ^ (64 - w)) by ring.
      now rewrite Z.div_mul by lia.
Qed.

Lemma sgn64_ext w z : 0 < w <= 64 -> 0 <= z < 2 ^ w -> sgn 64 (norm 64 (sgn w z)) = sgn w z.
Proof.
  intros Hw Hz. destruct (pow_split w Hw) as (E & E63 & Ew & P1 & P).
  assert (2 ^ (w - 1) <= 2 ^ 63) by (apply Z.pow_le_mono_r; lia).
  change (2 ^ 64) with (2 * 2 ^ 63) in E.
  unfold sgn at 2 3. destruct (Z.ltb_spec z (2 ^ (w - 1))).
  - unfold norm. rewrite Z.mod_small by lia. unfold sgn. change (64 - 1) with 63.
    destruct (Z.ltb_spec z (2 ^ 63)); lia.
  - unfold norm. rewrite <- (Z_mod_plus_full _ 1). rewrite Z.mod_small by lia.
    unfold sgn. change (64 - 1) with 63. destruct (Z.ltb_spec (z - 2 ^ w + 1 * 2 ^ 64) (2 ^ 63)); lia.
Qed.

Lemma norm_sgn_zero w z : 0 < w <= 64 -> 0 <= z < 2 ^ w -> (norm 64 (sgn w z) =? 0) = (sgn w z =? 0).
Proof.
  intros Hw Hz. pose proof (@sgn64_ext w z Hw Hz) as E.
  destruct (Z.eqb_spec (norm 64 (sgn w z)) 0) as [H|H]; destruct (Z.eqb_spec (sgn w z) 0) as [H'|H']; auto.
  - rewrite H in E. change (sgn 64 0) with 0 in E. congruence.
  - rewrite H' in H. change (norm 64 0) with 0 in H. congruence.
Qed.

(** A [w]-bit binary operation, comparison and conversion as [build] emits them. *)
Definition bin_z (o : sbinop) (w a b : Z) : Z :=
  let '(s1, s2) := bin_ext o in
  ext_z SSrl w (eval_bin o 64 (if s1 then ext_z SSra w a else a) (if s2 then ext_z SSra w b else b)).

Definition cond_z (c : scond) (w a b : Z) : Z :=
  let sg := cond_signed c in
  b2z (eval_cond c 64 (if sg then ext_z SSra w a else a) (if sg then ext_z SSra w b else b)).

Definition conv_z (c : pure_conversion) (w1 w2 z : Z) : Z :=
  match c with
  | Sext => ext_z SSrl w2 (ext_z SSra w1 z)
  | Trunc _ _ => ext_z SSrl w2 z
  | _ => z
  end.

Section Rel.
  Context {Pa : Params}.
  Existing Instance MemoryModelPrimitivesV.

  (** *** Values.  [j] maps the address of each live VeLLVM stack allocation to its frame
      address. *)
  Definition jincl (j j' : Z -> option Z) : Prop := forall a b, j a = Some b -> j' a = Some b.

  Definition pimg (j : Z -> option Z) (p : ptr) : option Z :=
    if ptr_to_int p =? 0 then Some 0 else j (ptr_to_int p).

  Definition vrel (j : Z -> option Z) (v : dvalue) (z : Z) : Prop :=
    match v with
    | DVALUE_Base (DVALUE_I _ x) => z = unsigned x
    | DVALUE_Base (DVALUE_Pointer p) => pimg j p = Some z
    | DVALUE_Base DVALUE_Poison => True
    | _ => False
    end.

  (** *** Memory.  Each byte of a [j]-mapped VeLLVM address is accessible at its image and
      agrees with it bit by bit: integer bits equal, pointer bits those of the [j]-image,
      poison bits anything. *)
  Definition bit_rel (j : Z -> option Z) (mb : memory_bit) (b : bool) : Prop :=
    match mb with
    | Bit_bit x => Z.odd (unsigned x) = b
    | Bit_psn => True
    | Bit_ptr p i => exists z, pimg j p = Some z /\ Z.testbit z (Z.of_N i) = b
    end.

  Definition byte_bits (x : i8) : list bool :=
    map (fun i => Z.testbit (unsigned x) (Z.of_nat i)) (seq 0 8).

  Definition mrel (j : Z -> option Z) (m : state) (cm : cmem) : Prop :=
    forall a b, j a = Some b ->
      accessible cm b = true /\
      exists mb aid, read_byte_raw_mem (Memory_stack_memory (state_memory_stack m)) a = Some (mb, aid) /\
        Forall2 (bit_rel j) (memory_byte_to_memory_bits mb) (byte_bits (byte_at cm b)).

  Lemma vrel_mono j j' v z : jincl j j' -> vrel j v z -> vrel j' v z.
  Proof.
    intros J. destruct v as [[p| | | | | | |] | |]; cbn; auto.
    unfold pimg. destruct (_ =? 0); auto.
  Qed.

  (** Values of an integer local of [w] bits: an [iw] or poison. *)
  Definition intv (w : positive) (v : dvalue) : Prop :=
    match v with
    | DVALUE_Base (DVALUE_I sz _) => sz = w
    | DVALUE_Base DVALUE_Poison => True
    | _ => False
    end.

  (** *** Integer constants: [SConst c] holds [c] modulo [2^w]. *)
  Lemma int_const_correct (w : positive) (n : int_syntax) v :
    denote_int_syntax_as_int (DTYPE_I w) n = raise_ret v ->
    intv w v /\ vrel (fun _ => None) v (norm (Zpos w) (denote_int_syntax n)).
  Proof.
    cbn. intros H; inversion H; subst; cbn. split; auto.
    exact (Logic.eq_sym (unsigned_repr_w _)).
  Qed.

  (** *** Binary operations. *)
  Lemma binop_correct j op (w : positive) v1 v2 z1 z2 v : Zpos w <= 64 ->
    intv w v1 -> intv w v2 -> vrel j v1 z1 -> vrel j v2 z2 ->
    eval_iop op (DTYPE_I w) v1 v2 = raise_ret v -> intv w v /\ vrel j v (bin_z (binop_of op) (Zpos w) z1 z2).
  Proof.
    intros Hw H1 H2 R1 R2. assert (Hw' : 0 < Zpos w <= 64) by lia.
    destruct v1 as [[p|sz1 x1| | | | | |] | |]; cbn in H1; try contradiction;
    destruct v2 as [[q|sz2 x2| | | | | |] | |]; cbn in H2; try contradiction;
    try subst sz1; try subst sz2.
    2-4: destruct op; cbn; intros H; repeat match type of H with
                       | context [if ?b then _ else _] => destruct b eqn:?
                       end; inversion H; subst; cbn; auto.
    cbn. destruct (Pos.eq_dec w w) as [E|]; [|congruence].
    rewrite (Eqdep_dec.UIP_dec Pos.eq_dec E eq_refl). cbn. cbn in R1, R2; subst z1 z2.
    pose proof (unsigned_range_w x1) as Hx1. pose proof (unsigned_range_w x2) as Hx2.
    destruct op; cbn; intros H; repeat match type of H with
                       | context [if ?b then _ else _] => destruct b eqn:?
                       end; inversion H; subst; cbn; split; auto.
    all: unfold bin_z; cbn [bin_ext binop_of].
    all: rewrite ?ext_sra by assumption.
    all: rewrite ext_srl by (try apply eval_bin_range; assumption).
    all: unfold add, sub, mul, and, or, xor, shl, shru, shr, divu, modu, divs, mods.
    all: try rewrite unsigned_repr_w; unfold eval_bin; try rewrite norm_norm64 by assumption.
    all: rewrite ?signed_sgn_w in *.
    all: rewrite ?sgn64_ext by assumption.
    all: rewrite ?norm_sgn_zero by assumption.
    all: rewrite Z_mod_modulus_eq, modulus_w; unfold norm.
    all: try reflexivity.
    all: try (match goal with H : (?a =? 0) = false |- context [?a =? 0] => rewrite H end; reflexivity).
    all: rewrite ?andb_true_r in *.
    (* shifts: the amount is below [w] *)
    all: match goal with H : Z.geb _ _ = false |- _ =>
           rewrite Z.geb_leb, Z.leb_gt in H; rewrite (Z.mod_small (unsigned x2) 64) by lia end; reflexivity.
  Qed.

  (** *** Integer comparisons: [SSetcc] yields [0]/[1], VeLLVM an [i1] (or poison). *)
  Lemma icmp_correct j ss c (w : positive) v1 v2 z1 z2 v : Zpos w <= 64 ->
    intv w v1 -> intv w v2 -> vrel j v1 z1 -> vrel j v2 z2 ->
    eval_icmp ss c (DTYPE_I w) v1 v2 = raise_ret v -> intv 1 v /\ vrel j v (cond_z (cmp_of c) (Zpos w) z1 z2).
  Proof.
    intros Hw H1 H2 R1 R2. assert (Hw' : 0 < Zpos w <= 64) by lia.
    destruct v1 as [[p|sz1 x1| | | | | |] | |]; cbn in H1; try contradiction;
    destruct v2 as [[q|sz2 x2| | | | | |] | |]; cbn in H2; try contradiction;
    try subst sz1; try subst sz2; destruct c; cbn;
    try (destruct (Pos.eq_dec w w) as [E|]; [|congruence];
         rewrite (Eqdep_dec.UIP_dec Pos.eq_dec E eq_refl); cbn);
    intros H; inversion H; subst; cbn; try (split; exact I);
    cbn in R1, R2; subst;
    (destruct (ss && _); [split; exact I|]);
    (split; [repeat match goal with |- context [if ?b then _ else _] => destruct b end;
            exact (@Logic.eq_refl positive 1%positive)|]);
    pose proof (unsigned_range_w x1); pose proof (unsigned_range_w x2);
    unfold cond_z, cond_signed, eval_cond, cmp_of, cmpu, cmp, eq, lt, ltu;
      rewrite ?signed_sgn_w, ?ext_sra, ?sgn64_ext by assumption;
      repeat match goal with
             | |- context [Rocqlib.zeq ?a ?b] => destruct (Rocqlib.zeq a b)
             | |- context [Rocqlib.zlt ?a ?b] => destruct (Rocqlib.zlt a b)
             end; cbn;
      repeat match goal with
             | |- context [?a =? ?b] => destruct (Z.eqb_spec a b)
             | |- context [?a <? ?b] => destruct (Z.ltb_spec a b)
             | |- context [?a <=? ?b] => destruct (Z.leb_spec a b)
             end; cbn; try reflexivity; lia.
  Qed.

  (** *** Conversions between integer widths. *)
  Lemma conv_correct j c (w1 w2 : positive) v z v' :
    match c with Trunc _ _ => Zpos w2 < Zpos w1 | Zext _ | Sext => Zpos w1 < Zpos w2 | _ => False end ->
    Zpos w1 <= 64 -> Zpos w2 <= 64 -> intv w1 v -> vrel j v z ->
    convert_pure c (DTYPE_I w1) v (DTYPE_I w2) = raise_ret v' ->
    intv w2 v' /\ vrel j v' (conv_z c (Zpos w1) (Zpos w2) z).
  Proof.
    intros Hc H1 H2 Hv R. assert (P1 : 0 < Zpos w1 <= 64) by lia. assert (P2 : 0 < Zpos w2 <= 64) by lia.
    destruct v as [[p|sz x| | | | | |] | |]; cbn in Hv; try contradiction; [subst sz|];
      destruct c; try contradiction; cbn; rewrite ?Pos.eqb_refl; cbn.
    all: try (intros H; inversion H; subst; cbn; split; exact I).
    all: rewrite ?(proj2 (Pos.ltb_lt _ _) ltac:(lia)); cbn.
    all: intros H; repeat match type of H with context [if ?b then _ else _] => destruct b end;
         inversion H; subst; cbn; split; auto.
    all: cbn in R; subst z; pose proof (unsigned_range_w x) as Hx; unfold conv_z.
    all: assert (2 ^ Zpos w1 <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia).
    all: rewrite Z_mod_modulus_eq, modulus_w.
    - rewrite ext_srl by lia. reflexivity.
    - symmetry. apply Z.mod_small. assert (2 ^ Zpos w1 <= 2 ^ Zpos w2) by (apply Z.pow_le_mono_r; lia). lia.
    - rewrite signed_sgn_w, ext_sra, ext_srl, norm_norm64 by (try apply norm_range; lia). reflexivity.
  Qed.
End Rel.

(** ** Source aborts are cuts. *)
Section Cuts.
  Context {Pa : Params} {D1 D2 : Type -> Type} (RC : prerel D1 D2) (RC' : postrel D1 D2).

  Lemma br_cut_l {R1 R2} (RR : R1 -> R2 -> Prop) (e : CgE void) (k : void -> itree (D1 +' CgE) R1)
    (t : itree (D2 +' CgE) R2) :
    brefines RC RC' RR (ITree.bind (trigger (@inr1 D1 CgE _ e)) k) t.
  Proof. apply ruttc_trigger_cutl. constructor. exact I. Qed.

  Lemma br_raise_l {R1 R2 A} (RR : R1 -> R2 -> Prop) msg (k : A -> itree (D1 +' CgE) R1) t :
    brefines RC RC' RR (ITree.bind (raise msg) k) t.
  Proof.
    unfold raise, trigger_cast'. unfold brefines; rewrite bind_bind. apply br_cut_l.
  Qed.

  Lemma br_raiseUB_l {R1 R2 A} (RR : R1 -> R2 -> Prop) msg (k : A -> itree (D1 +' CgE) R1) t :
    brefines RC RC' RR (ITree.bind (raiseUB msg) k) t.
  Proof.
    unfold raiseUB, trigger_cast'. unfold brefines; rewrite bind_bind. apply br_cut_l.
  Qed.

  Lemma br_raiseOOM_l {R1 R2 A} (RR : R1 -> R2 -> Prop) msg (k : A -> itree (D1 +' CgE) R1) t :
    brefines RC RC' RR (ITree.bind (raiseOOM msg) k) t.
  Proof.
    unfold raiseOOM, trigger_cast'. unfold brefines; rewrite bind_bind. apply br_cut_l.
  Qed.

  Lemma br_lift_l {R1 R2 A} (RR : R1 -> R2 -> Prop) (x : EOU A) (k : A -> itree (D1 +' CgE) R1) t :
    (forall a, x = raise_ret a -> brefines RC RC' RR (k a) t) ->
    brefines RC RC' RR (ITree.bind (EOU_to_itree x) k) t.
  Proof.
    intros H. destruct x; cbn.
    - apply br_raise_l.
    - apply br_raiseOOM_l.
    - apply br_raiseUB_l.
    - unfold brefines; rewrite bind_ret_l. now apply H.
  Qed.
End Cuts.

(** ** Names and environments. *)
Lemma raw_eqb_neq a b : raw_eqb a b = false <-> a <> b.
Proof. rewrite <- raw_eqb_eq. destruct (raw_eqb a b); split; congruence. Qed.

Lemma lookup_raw_cons {A} y x (n : A) l :
  lookup_raw y ((x, n) :: l) = if raw_eqb y x then Some n else lookup_raw y l.
Proof. unfold lookup_raw; cbn. now destruct (raw_eqb y x). Qed.

Lemma rm_lookup_add_eq {V} x (v : V) m : Maps.lookup x (Maps.add x v m) = Some v.
Proof. cbn. now apply RMF.F.add_eq_o. Qed.

Lemma rm_lookup_add_neq {V} x y (v : V) m : x <> y -> Maps.lookup y (Maps.add x v m) = Maps.lookup y m.
Proof. cbn. now apply RMF.F.add_neq_o. Qed.

(** ** The DAG under construction. *)
Section Struct.
  Context {opc : Type}.

  Definition nodes_le (a b : PositiveMap.tree (snode opc)) : Prop :=
    forall k n, PositiveMap.find k a = Some n -> PositiveMap.find k b = Some n.

  (** Node ids are allocated from [b_next]. *)
  Definition bwf (s : @bst opc) : Prop :=
    forall k, PositiveMap.find k (b_nodes s) <> None -> (k < b_next s)%positive.

  Lemma emit_wf (s : @bst opc) n : bwf s -> bwf (fst (emit s n)).
  Proof.
    unfold bwf; cbn. intros H k Hk. destruct (Pos.eq_dec k (b_next s)) as [->|Hne]; [lia|].
    rewrite PositiveMap.gso in Hk by auto. specialize (H k Hk). lia.
  Qed.

  Lemma emit_le (s : @bst opc) n : bwf s -> nodes_le (b_nodes s) (b_nodes (fst (emit s n))).
  Proof.
    unfold bwf, nodes_le; cbn. intros H k m Hk. rewrite PositiveMap.gso; auto.
    intros ->. specialize (H (b_next s)). rewrite Hk in H. specialize (H ltac:(discriminate)). lia.
  Qed.

  Lemma nodes_le_trans a b c : nodes_le a b -> nodes_le b c -> nodes_le a c.
  Proof. unfold nodes_le; auto. Qed.
End Struct.

(** ** Target: evaluating single nodes. *)
Section Eval.
  Context (T : TargetData) (e : env) (fc : fname) (objs : list fobj) (sp : Z) (d : sdag (opc T)).
  Abbreviation EN := (eval_nodes T e fc objs sp d).

  Lemma eval_nodes_cons k l ne st nd :
    PositiveMap.find k (d_nodes d) = Some nd ->
    EN (k :: l) ne st ≅ ITree.bind (eval_node T e fc objs sp d ne st nd)
                          (fun '(v, st') => EN l (PositiveMap.add k v ne) st').
  Proof. intros H. cbn [eval_nodes]. rewrite H; cbn. now rewrite bind_ret_l. Qed.

  Ltac ev :=
    match goal with H : PositiveMap.find _ (d_nodes _) = Some _ |- _ =>
      rewrite eval_nodes_cons by exact H end;
    unfold eval_node; cbn [n_op n_args n_ty map];
    repeat match goal with H : PositiveMap.find _ _ = Some _ |- _ => rewrite H end;
    repeat match goal with H : node_ty _ _ _ = _ |- _ => rewrite H end;
    unfold sd_pure;
    repeat (first [rewrite bind_ret_l | rewrite bind_bind
                  | progress cbn [of_opt opt_all Datatypes.option_map n_op n_args n_ty bits]]);
    reflexivity.

  Lemma eval_const k l ne st c :
    PositiveMap.find k (d_nodes d) = Some (mkNode (SConst c) [] I64) ->
    EN (k :: l) ne st ≅ EN l (PositiveMap.add k (norm 64 c) ne) st.
  Proof.
    intros; ev.
  Qed.

  Lemma eval_copyfrom k l ne st r z :
    PositiveMap.find k (d_nodes d) = Some (mkNode (SCopyFromReg r) [] I64) ->
    PositiveMap.find r (s_regs st) = Some z ->
    EN (k :: l) ne st ≅ EN l (PositiveMap.add k z ne) st.
  Proof.
    intros; ev.
  Qed.

  Lemma eval_binnode k l ne st o a b za zb :
    PositiveMap.find k (d_nodes d) = Some (mkNode (SBin o) [a; b] I64) ->
    PositiveMap.find a ne = Some za -> PositiveMap.find b ne = Some zb ->
    EN (k :: l) ne st ≅ EN l (PositiveMap.add k (eval_bin o 64 za zb) ne) st.
  Proof.
    intros; ev.
  Qed.

  Lemma eval_setccnode k l ne st c a b za zb :
    PositiveMap.find k (d_nodes d) = Some (mkNode (SSetcc c) [a; b] I1) ->
    node_ty T d a = I64 ->
    PositiveMap.find a ne = Some za -> PositiveMap.find b ne = Some zb ->
    EN (k :: l) ne st ≅ EN l (PositiveMap.add k (b2z (eval_cond c 64 za zb)) ne) st.
  Proof.
    intros; ev.
  Qed.

  Lemma eval_copyto k l ne st r a za :
    PositiveMap.find k (d_nodes d) = Some (mkNode (SCopyToReg r) [a] I64) ->
    PositiveMap.find a ne = Some za ->
    EN (k :: l) ne st ≅
      EN l (PositiveMap.add k 0 ne) (mkSt (PositiveMap.add r za (s_regs st)) (s_mem st)).
  Proof.
    intros; ev.
  Qed.
End Eval.

(** ** Types of locals. *)
Lemma is_i64_eq t : is_i64 t = true -> t = DTYPE_Base (DTYPE_I 64).
Proof.
  destruct t as [b| |]; try discriminate; destruct b; try discriminate; cbn; intros H;
    repeat match type of H with context [match ?p with _ => _ end] => destruct p; try discriminate end;
    reflexivity.
Qed.

Lemma is_i1_eq t : is_i1 t = true -> t = DTYPE_Base (DTYPE_I 1).
Proof.
  destruct t as [b| |]; try discriminate; destruct b; try discriminate; cbn; intros H;
    repeat match type of H with context [match ?p with _ => _ end] => destruct p; try discriminate end;
    reflexivity.
Qed.

Lemma is_ptr_eq t : is_ptr t = true -> t = DTYPE_Base DTYPE_Pointer.
Proof. destruct t as [b| |]; try discriminate; destruct b; try discriminate; reflexivity. Qed.

Lemma int_bits_eq t z : int_bits t = Some z ->
  exists w, t = DTYPE_Base (DTYPE_I w) /\ z = Zpos w /\ Zpos w <= 64.
Proof.
  destruct t as [b| |]; try discriminate; destruct b; try discriminate; cbn; intros H;
    repeat match type of H with context [match ?p with _ => _ end] => destruct p; try discriminate end;
    injection H as <-; eexists; repeat split; lia.
Qed.

Lemma int_not_i1 t z : int_bits t = Some z -> is_i1 t = false.
Proof.
  destruct t as [b| |]; try discriminate; destruct b; try discriminate; cbn; intros H;
    repeat match type of H with context [match ?p with _ => _ end] => destruct p; try discriminate end;
    reflexivity.
Qed.

Lemma same_ty_cls t t' : same_ty t t' = true ->
  int_bits t = int_bits t' /\ is_i1 t = is_i1 t' /\ is_ptr t = is_ptr t'.
Proof.
  unfold same_ty. destruct (int_bits t) as [z|] eqn:E1, (int_bits t') as [z'|] eqn:E2; try discriminate.
  - intros H. apply Z.eqb_eq in H; subst z'.
    apply int_bits_eq in E1 as (w & -> & -> & _). apply int_bits_eq in E2 as (w' & -> & E & _).
    injection E as ->. auto.
  - intros H. repeat rewrite Bool.orb_true_iff, ?Bool.andb_true_iff in H.
    destruct H as [[H1 H2]|[H1 H2]]; [apply is_i1_eq in H1, H2|apply is_ptr_eq in H1, H2]; subst; auto.
Qed.

Section Typed.
  Context {Pa : Params}.

  (** Values of a [ptr] local: pointers, poison, or (entry arguments only) integers of a supported width. *)
  Definition pv (v : dvalue) : Prop :=
    match v with
    | DVALUE_Base (DVALUE_Pointer _) | DVALUE_Base DVALUE_Poison => True
    | DVALUE_Base (DVALUE_I sz _) => In sz [8; 16; 32; 64]%positive
    | _ => False
    end.

  Definition vtyped (t : dtyp) (v : dvalue) : Prop :=
    match int_bits t with
    | Some w => intv (Z.to_pos w) v
    | None => if is_i1 t then intv 1 v else if is_ptr t then pv v else True
    end.

  Lemma vtyped_same t t' v : same_ty t t' = true -> vtyped t' v -> vtyped t v.
  Proof. intros H. apply same_ty_cls in H as (H1 & H2 & H3). unfold vtyped. now rewrite H1, H2, H3. Qed.

  Lemma vtyped_same_r t t' v : same_ty t t' = true -> vtyped t v -> vtyped t' v.
  Proof. intros H. apply same_ty_cls in H as (H1 & H2 & H3). unfold vtyped. now rewrite H1, H2, H3. Qed.

  Lemma vtyped_int t w v : int_bits t = Some (Zpos w) -> vtyped t v <-> intv w v.
  Proof. unfold vtyped. intros ->. reflexivity. Qed.
End Typed.

(** ** Source: reading locals. *)
Section Source.
  Context {Pa : Params} {D2 : Type -> Type} (RC : prerel CallL D2) (RC' : postrel CallL D2).
  Existing Instance MemoryModelPrimitivesV.

  Lemma lm_lread_some x (l : local_env) v :
    Maps.lookup x l = Some v -> lm_lread (E := CallL +' CgE) x l ≅ Ret v.
  Proof.
    intros H. unfold lm_lread, handle_local. rewrite H. unfold ITree.map. now rewrite bind_ret_l.
  Qed.

  Lemma br_lread_none {R1 R2} (RR : R1 -> R2 -> Prop) x (l : local_env) k t :
    Maps.lookup x l = None -> brefines RC RC' RR (ITree.bind (lm_lread (E := CallL +' CgE) x l) k) t.
  Proof.
    intros H. unfold lm_lread, handle_local. rewrite H. unfold ITree.map.
    unfold brefines. rewrite bind_bind. apply br_raise_l.
  Qed.
End Source.

Lemma ok_inj {A} (a b : A) : @OK A a = OK b -> a = b.
Proof. intros H. injection H. auto. Qed.

Lemma emit_eq {opc} (s : @bst opc) nd s' n : emit s nd = (s', n) -> s' = fst (emit s nd) /\ n = b_next s.
Proof. unfold emit. intros H. inversion H. split; reflexivity. Qed.

(** ** The target block after its nodes: [sd_block] is phis, nodes, then [sd_tail]. *)
Definition sd_tail (T : TargetData) (objs : list fobj) (sp : Z) (d : sdag (opc T))
  : PositiveMap.tree Z * SDagSem.sstate -> itree (CallC +' CgE) ((bid * SDagSem.sstate) + (i64 * cmem)) :=
  fun '(ne, st) =>
    match d_term d with
    | STRet v => x <- get ne v;; Ret (inr (u64 x, unmark_objs objs sp (s_mem st)))
    | STBr b => Ret (inl (b, st))
    | STBrCond c bt bf => x <- get ne c;; Ret (inl (if x =? 0 then bf else bt, st))
    | STBrCC c a b' bt bf =>
        x <- get ne a;; y <- get ne b';;
        Ret (inl (if eval_cond c (bits (node_ty T d a)) x y then bt else bf, st))
    | STMach o args bt bf =>
        xs <- of_opt "missing operand" (opt_all (map (fun a => PositiveMap.find a ne) args));;
        c <- of_opt "br_sem" (br_sem T o (map u64 xs));;
        Ret (inl (if c then bt else bf, st))
    end.

Lemma sd_block_eq T e fc f sp pred cur st :
  sd_block T e fc f sp pred cur st =
  (b <- of_opt "missing block" (PositiveMap.find cur (sf_blocks f));;
   regs <- of_opt "phi" (phi_assign pred (sb_phis b) (s_regs st));;
   ITree.bind (eval_nodes T e fc (sf_objs f) sp (sb_dag b) (d_order (sb_dag b)) (PositiveMap.empty _)
                 (mkSt regs (s_mem st)))
     (sd_tail T (sf_objs f) sp (sb_dag b))).
Proof. reflexivity. Qed.

(** ** Simulation inside one block.
    The target block is the DAG [D]; the builder state [bs] marks a position in its order:
    [pos bs rem] says the nodes still to run are [rem].  [TGT rem ne st] is the rest of the
    target block, with [K2] the terminator part. *)
Section Sim.
  Context {Pa : Params}.
  Existing Instance MemoryModelPrimitivesV.
  Context (RC : prerel CallL CallC) (RC' : postrel CallL CallC).
  Context (T : TargetData) (e : env) (fc : fname) (objs : list fobj) (sp : Z) (D : sdag (opc T)).
  Context (g : global_env) (lty : list (raw_id * dtyp)) (vr : list (raw_id * vreg)).
  Abbreviation R2 := ((bid * SDagSem.sstate) + (i64 * cmem))%type.
  Context {R1 : Type} (RR : R1 -> R2 -> Prop).
  Hypothesis vr_inj : forall x y r, lookup_raw x vr = Some r -> lookup_raw y vr = Some r -> x = y.

  Abbreviation BR := (brefines RC RC' RR).
  Definition TGT rem ne st := ITree.bind (eval_nodes T e fc objs sp D rem ne st) (sd_tail T objs sp D).

  Definition pos (s : @bst (opc T)) rem := rev (b_rorder s) ++ rem = d_order D.
  Definition reach (s : @bst (opc T)) := exists rem, pos s rem.
  Definition sub (s : @bst (opc T)) := nodes_le (b_nodes s) (d_nodes D).

  Definition regs_ok j (l : local_env) (regs : PositiveMap.tree Z) :=
    forall x v r, Maps.lookup x l = Some v -> lookup_raw x vr = Some r ->
      exists z, PositiveMap.find r regs = Some z /\ vrel j v z.
  Definition typed_ok (l : local_env) :=
    forall x v t, Maps.lookup x l = Some v -> find_ty lty x = Some t -> vtyped t v.
  Definition i1t : dtyp := DTYPE_Base (DTYPE_I 1).
  Definition defs_ok j (l : local_env) ne (s : @bst (opc T)) :=
    forall x n, lookup_raw x (b_defs s) = Some n ->
      (n < b_next s)%positive /\
      exists v z, Maps.lookup x l = Some v /\ PositiveMap.find n ne = Some z /\ vrel j v z /\
        (node_ty T D n = I64 \/ find_ty lty x = Some i1t).

  Record inv j (s : lstate) ne (st : SDagSem.sstate) (bs : @bst (opc T)) : Prop := {
    i_regs : regs_ok j (l_env s) (s_regs st);
    i_typed : typed_ok (l_env s);
    i_defs : defs_ok j (l_env s) ne bs;
    i_wf : bwf bs;
    i_mem : mrel j (l_mem s) (s_mem st) }.

  Lemma emit_step s nd rem : pos s rem -> reach (fst (emit s nd)) ->
    exists rem', rem = b_next s :: rem' /\ pos (fst (emit s nd)) rem'.
  Proof.
    intros Hp [rem' Hp']. exists rem'. split; [|exact Hp'].
    unfold pos in *; cbn in Hp'. rewrite <- Hp, <- app_assoc in Hp'. cbn in Hp'.
    symmetry. eapply app_inv_head; eauto.
  Qed.

  Lemma sub_emit s nd : bwf s -> sub (fst (emit s nd)) ->
    sub s /\ PositiveMap.find (b_next s) (d_nodes D) = Some nd.
  Proof.
    intros Hw Hs. split.
    - eapply nodes_le_trans; [apply emit_le; auto | exact Hs].
    - apply Hs. cbn. apply PositiveMap.gss.
  Qed.

  Lemma defs_ok_emit j l ne s nd z :
    defs_ok j l ne s -> defs_ok j l (PositiveMap.add (b_next s) z ne) (fst (emit s nd)).
  Proof.
    intros H x n Hx. cbn in Hx. destruct (H x n Hx) as [Hlt (v & z' & Hl & Hn & Hv & Ht)].
    cbn. split; [lia|]. exists v, z'. rewrite PositiveMap.gso by lia. auto.
  Qed.

  Lemma inv_emit j s ne st bs nd z :
    inv j s ne st bs -> inv j s (PositiveMap.add (b_next bs) z ne) st (fst (emit bs nd)).
  Proof.
    intros [? ? ? ? ?]. constructor; auto using defs_ok_emit, emit_wf.
  Qed.

  Lemma i1t_ty t : same_ty t i1t = true -> is_i1 t = true.
  Proof.
    unfold same_ty. cbn. destruct (int_bits t), (is_i1 t), (is_ptr t); cbn; congruence.
  Qed.

  (** *** Operands. *)
  Lemma operand_sim j s ne st bs bs' t ex n rem (k : dvalue -> itree (CallL +' CgE) R1) :
    operand vr bs (wbits t) ex = OK (bs', n) -> op_is lty t ex = true ->
    inv j s ne st bs -> pos bs rem -> reach bs' -> sub bs' ->
    (forall v z ne' rem', pos bs' rem' -> PositiveMap.find n ne' = Some z -> vrel j v z ->
       vtyped t v -> (n < b_next bs')%positive -> (node_ty T D n = I64 \/ is_i1 t = true) ->
       (forall k, (k < b_next bs)%positive -> PositiveMap.find k ne' = PositiveMap.find k ne) ->
       inv j s ne' st bs' -> BR (k v) (TGT rem' ne' st)) ->
    BR (ITree.bind (lm_exp g s (Some t) ex) k) (TGT rem ne st).
  Proof.
    intros Hop Hty I Hp Hr Hs K.
    destruct ex; cbn -[emit] in Hop; try discriminate.
    - destruct id as [y|y]; try discriminate.
      destruct (lookup_raw y (b_defs bs)) as [n0|] eqn:Hd.
      + inversion Hop; subst; clear Hop.
        pose proof (i_defs I) as HD. destruct (HD y n Hd) as [Hlt (v & z & Hl & Hn & Hv & Hty')].
        cbn [lm_exp]. unfold brefines. rewrite lm_lread_some by exact Hl; rewrite bind_ret_l.
        cbn in Hty. destruct (find_ty lty y) as [t'|] eqn:Hf; [|discriminate].
        apply K with (z := z); auto.
        * apply vtyped_same with t'; auto. eapply i_typed; eauto.
        * destruct Hty' as [?|Hf']; [now left|right]. injection Hf' as ->.
          now apply i1t_ty.
      + unfold vreg_of in Hop. destruct (lookup_raw y vr) as [r|] eqn:Hr0; cbn -[emit] in Hop; [|discriminate].
        apply ok_inj in Hop. apply emit_eq in Hop as [-> ->].
        destruct (emit_step Hp Hr) as (rem' & -> & Hp').
        destruct (sub_emit (i_wf I) Hs) as [_ Hf].
        cbn [lm_exp]. destruct (Maps.lookup y (l_env s)) as [v|] eqn:Hl.
        * pose proof (i_regs I) as HR. destruct (HR y v r Hl Hr0) as (z & Hz & Hv).
          unfold brefines. rewrite lm_lread_some by exact Hl; rewrite bind_ret_l.
          unfold TGT. rewrite (@eval_copyfrom T e fc objs sp D _ _ _ _ _ _ Hf Hz). fold (TGT rem' (PositiveMap.add (b_next bs) z ne) st).
          apply K with (z := z); auto.
          -- apply PositiveMap.gss.
          -- cbn in Hty. destruct (find_ty lty y) as [t'|] eqn:Hf'; [|discriminate].
             apply vtyped_same with t'; auto. eapply i_typed; eauto.
          -- cbn; lia.
          -- left; unfold node_ty; now rewrite Hf.
          -- intros k0 Hk0. apply PositiveMap.gso. lia.
          -- now apply inv_emit.
        * now apply br_lread_none.
    - apply ok_inj in Hop. apply emit_eq in Hop as [-> ->].
      destruct (emit_step Hp Hr) as (rem' & -> & Hp').
      destruct (sub_emit (i_wf I) Hs) as [_ Hf].
      cbn in Hty. unfold is_int in Hty. destruct (int_bits t) as [z0|] eqn:Ht0; [|discriminate].
      pose proof Ht0 as Hb. apply int_bits_eq in Hb as (w & -> & -> & Hw).
      cbn [lm_exp]. apply br_lift_l. intros a Ha.
      edestruct int_const_correct as [Ht Hv]; [exact Ha|].
      unfold brefines, TGT. rewrite (@eval_const T e fc objs sp D _ _ _ _ _ Hf).
      unfold wbits. rewrite Ht0. fold (norm (Zpos w) (denote_int_syntax x)).
      rewrite norm_w64 by lia.
      fold (TGT rem' (PositiveMap.add (b_next bs) (norm (Zpos w) (denote_int_syntax x)) ne) st).
      apply K with (z := norm (Zpos w) (denote_int_syntax x)); auto.
      + apply PositiveMap.gss.
      + eapply vrel_mono; [|exact Hv]. intros ? ? H; discriminate.
      + eapply vtyped_int; eauto.
      + cbn; lia.
      + left; unfold node_ty; now rewrite Hf.
      + intros k0 Hk0. apply PositiveMap.gso. lia.
      + now apply inv_emit.
  Qed.

  (** *** Builder steps only grow the state. *)
  Definition grows (a b : @bst (opc T)) :=
    (exists l, b_rorder b = l ++ b_rorder a) /\ nodes_le (b_nodes a) (b_nodes b) /\
    (b_next a <= b_next b)%positive /\ (bwf a -> bwf b).

  Lemma grows_refl a : grows a a.
  Proof. split; [exists []; reflexivity|]. split; [unfold nodes_le; auto|]. split; [lia|auto]. Qed.

  Lemma grows_trans a b c : grows a b -> grows b c -> grows a c.
  Proof.
    intros ([l1 H1] & N1 & L1 & W1) ([l2 H2] & N2 & L2 & W2). split.
    - exists (l2 ++ l1). now rewrite H2, H1, app_assoc.
    - split; [eapply nodes_le_trans; eauto|]. split; [lia|auto].
  Qed.

  Lemma grows_emit a nd : bwf a -> grows a (fst (emit a nd)).
  Proof.
    intros W. split; [exists [b_next a]; reflexivity|]. split; [now apply emit_le|].
    split; [cbn; lia|]. intros; now apply emit_wf.
  Qed.

  Lemma grows_define a x n : grows a (define a x n).
  Proof.
    split; [exists []; reflexivity|]. split; [unfold nodes_le; auto|].
    split; [cbn; lia|]. unfold bwf; cbn; auto.
  Qed.

  Lemma grows_reach a b : grows a b -> reach b -> reach a.
  Proof.
    intros ([l H] & _) [rem Hp]. exists (rev l ++ rem). unfold pos in *.
    rewrite H, rev_app_distr in Hp. now rewrite <- app_assoc in Hp.
  Qed.

  Lemma grows_sub a b : grows a b -> sub b -> sub a.
  Proof. intros (_ & N & _) S. eapply nodes_le_trans; eauto. Qed.

  Lemma operand_grows (bs : @bst (opc T)) bs' w ex n : bwf bs -> operand vr bs w ex = OK (bs', n) -> grows bs bs'.
  Proof.
    intros W H. destruct ex; cbn -[emit] in H; try discriminate.
    - destruct id as [y|y]; try discriminate.
      destruct (lookup_raw y (b_defs bs)); [injection H as <- _; apply grows_refl|].
      unfold vreg_of in H. destruct (lookup_raw y vr); cbn -[emit] in H; [|discriminate].
      apply ok_inj, emit_eq in H as [-> _]. now apply grows_emit.
    - apply ok_inj, emit_eq in H as [-> _]. now apply grows_emit.
  Qed.

  Lemma def_local_shape (bs : @bst (opc T)) x n bs' : def_local vr bs x n = OK bs' ->
    exists r, lookup_raw x vr = Some r /\
      bs' = fst (emit (define bs x n) (mkNode (SCopyToReg r) [n] I64)).
  Proof.
    unfold def_local, vreg_of. destruct (lookup_raw x vr) as [r|]; cbn -[emit define]; [|discriminate].
    intros H. exists r. split; auto.
    destruct (emit (define bs x n) _) as [s1 n1] eqn:He. apply ok_inj in H; subst.
    reflexivity.
  Qed.

  Lemma def_local_grows (bs : @bst (opc T)) x n bs' : bwf bs -> def_local vr bs x n = OK bs' -> grows bs bs'.
  Proof.
    intros W H. apply def_local_shape in H as (r & _ & ->).
    eapply grows_trans; [apply grows_define|]. now apply grows_emit.
  Qed.

  Lemma emit_bin_grows (bs : @bst (opc T)) o a b bs' n : bwf bs -> emit_bin bs o a b = (bs', n) -> grows bs bs'.
  Proof. intros W H. apply emit_eq in H as [-> _]. now apply grows_emit. Qed.

  Lemma ext_in_ne o (bs : @bst (opc T)) w n : (w =? 64) = false ->
    ext_in o bs w n =
    emit_bin (fst (emit_bin (fst (emit bs (mkNode (SConst (64 - w)) [] I64))) SShl n (b_next bs)))
      o (b_next (fst (emit bs (mkNode (SConst (64 - w)) [] I64)))) (b_next bs).
  Proof. intros E. unfold ext_in. rewrite E. reflexivity. Qed.

  Lemma ext_in_grows o (bs : @bst (opc T)) w n bs' n' : bwf bs -> ext_in o bs w n = (bs', n') -> grows bs bs'.
  Proof.
    intros W H. destruct (w =? 64) eqn:E.
    - unfold ext_in in H. rewrite E in H. injection H as <- _. apply grows_refl.
    - rewrite ext_in_ne in H by exact E. unfold emit_bin in H. apply emit_eq in H as [-> _].
      eapply grows_trans; [apply grows_emit; exact W|].
      eapply grows_trans; [apply grows_emit; apply emit_wf; exact W|].
      apply grows_emit; apply emit_wf; apply emit_wf; exact W.
  Qed.

  Lemma ext_if_grows c o (bs : @bst (opc T)) w n bs' n' : bwf bs -> ext_if c o bs w n = (bs', n') -> grows bs bs'.
  Proof.
    destruct c; cbn [ext_if]; [apply ext_in_grows|]. intros _ H. injection H as <- _. apply grows_refl.
  Qed.

  (** *** The nodes of an operation and of an extension. *)
  Lemma emit_bin_sim j s ne st bs o a b za zb rem (K : itree (CallL +' CgE) R1) :
    inv j s ne st bs -> pos bs rem -> reach (fst (emit_bin bs o a b)) -> sub (fst (emit_bin bs o a b)) ->
    PositiveMap.find a ne = Some za -> PositiveMap.find b ne = Some zb ->
    (forall ne' rem', pos (fst (emit_bin bs o a b)) rem' ->
       PositiveMap.find (b_next bs) ne' = Some (eval_bin o 64 za zb) -> node_ty T D (b_next bs) = I64 ->
       (forall k, (k < b_next bs)%positive -> PositiveMap.find k ne' = PositiveMap.find k ne) ->
       inv j s ne' st (fst (emit_bin bs o a b)) -> BR K (TGT rem' ne' st)) ->
    BR K (TGT rem ne st).
  Proof.
    unfold emit_bin. intros I Hp Hr Hs Ha Hb K'.
    destruct (emit_step Hp Hr) as (rem' & -> & Hp').
    destruct (sub_emit (i_wf I) Hs) as [_ Hf].
    unfold brefines, TGT at 1. rewrite (@eval_binnode T e fc objs sp D _ rem' _ _ _ _ _ _ _ Hf Ha Hb).
    fold (TGT rem' (PositiveMap.add (b_next bs) (eval_bin o 64 za zb) ne) st).
    apply K'; auto.
    - apply PositiveMap.gss.
    - unfold node_ty. now rewrite Hf.
    - intros k Hk. apply PositiveMap.gso. lia.
    - now apply inv_emit.
  Qed.

  Lemma ext_sim j s ne st bs bs' o w n n' z rem (K : itree (CallL +' CgE) R1) :
    ext_in o bs w n = (bs', n') -> inv j s ne st bs -> pos bs rem -> reach bs' -> sub bs' ->
    PositiveMap.find n ne = Some z -> (n < b_next bs)%positive -> node_ty T D n = I64 ->
    (forall ne' rem', pos bs' rem' -> PositiveMap.find n' ne' = Some (ext_z o w z) ->
       (n' < b_next bs')%positive -> node_ty T D n' = I64 ->
       (forall k, (k < b_next bs)%positive -> PositiveMap.find k ne' = PositiveMap.find k ne) ->
       inv j s ne' st bs' -> BR K (TGT rem' ne' st)) ->
    BR K (TGT rem ne st).
  Proof.
    intros E I Hp Hr Hs Hz Hlt Hnt K'. destruct (w =? 64) eqn:Ew.
    - unfold ext_in in E. rewrite Ew in E. injection E as <- <-.
      apply K'; auto. unfold ext_z. now rewrite Ew.
    - rewrite ext_in_ne in E by exact Ew. unfold emit_bin in E. apply emit_eq in E as [-> ->].
      set (nd1 := mkNode (SConst (64 - w)) [] I64 : snode (opc T)).
      set (bs1 := fst (emit bs nd1)).
      pose proof (i_wf I) as W. pose proof (emit_wf nd1 W) as W1.
      pose proof (grows_emit (mkNode (SBin SShl) [n; b_next bs] I64) W1) as G1.
      pose proof (grows_emit (mkNode (SBin o) [b_next bs1; b_next bs] I64)
        (emit_wf (mkNode (SBin SShl) [n; b_next bs] I64) W1)) as G2.
      destruct (emit_step (s := bs) (nd := nd1) Hp (grows_reach G1 (grows_reach G2 Hr))) as (rem1 & -> & Hp1).
      destruct (sub_emit W (grows_sub G1 (grows_sub G2 Hs))) as [_ Hf1].
      unfold brefines, TGT at 1. rewrite (@eval_const T e fc objs sp D _ _ _ _ _ Hf1).
      fold (TGT rem1 (PositiveMap.add (b_next bs) (norm 64 (64 - w)) ne) st).
      eapply emit_bin_sim with (j := j) (s := s) (bs := bs1) (o := SShl) (a := n) (b := b_next bs);
        [apply inv_emit; exact I|exact Hp1|
        exact (grows_reach G2 Hr)|exact (grows_sub G2 Hs)|rewrite PositiveMap.gso by lia; exact Hz|
        apply PositiveMap.gss|].
      intros ne2 rem2 Hp2 Hf2 _ Hk2 I2.
      eapply emit_bin_sim with (j := j) (s := s) (o := o) (a := b_next bs1) (b := b_next bs);
        [exact I2|exact Hp2|exact Hr|exact Hs|exact Hf2|
        rewrite Hk2 by (cbn; lia); apply PositiveMap.gss|].
      intros ne3 rem3 Hp3 Hf3 Hn3 Hk3 I3.
      apply K'; auto.
      + unfold ext_z. rewrite Ew. exact Hf3.
      + cbn; lia.
      + intros k Hk. rewrite Hk3, Hk2 by (cbn; lia). apply PositiveMap.gso. lia.
  Qed.

  Lemma ext_if_sim j s ne st bs bs' c o w n n' z rem (K : itree (CallL +' CgE) R1) :
    ext_if c o bs w n = (bs', n') -> inv j s ne st bs -> pos bs rem -> reach bs' -> sub bs' ->
    PositiveMap.find n ne = Some z -> (n < b_next bs)%positive -> node_ty T D n = I64 ->
    (forall ne' rem', pos bs' rem' -> PositiveMap.find n' ne' = Some (if c then ext_z o w z else z) ->
       (n' < b_next bs')%positive -> node_ty T D n' = I64 ->
       (forall k, (k < b_next bs)%positive -> PositiveMap.find k ne' = PositiveMap.find k ne) ->
       inv j s ne' st bs' -> BR K (TGT rem' ne' st)) ->
    BR K (TGT rem ne st).
  Proof.
    destruct c; cbn [ext_if]; [apply ext_sim|].
    intros E I Hp _ _ Hz Hlt Hnt K'. injection E as <- <-. apply K'; auto.
  Qed.

  Lemma lwrite_eq x v (s : lstate) : Maps.lookup x (l_env (lm_lwrite x v s)) = Some v.
  Proof. apply rm_lookup_add_eq. Qed.

  Lemma lwrite_neq x y v (s : lstate) : x <> y ->
    Maps.lookup y (l_env (lm_lwrite x v s)) = Maps.lookup y (l_env s).
  Proof. apply rm_lookup_add_neq. Qed.

  (** *** Instructions. *)
  Context (funs : list (raw_id * fname)).

  Definition defs_typed (i : instr_id * instr dtyp * list (metadata dtyp)) : Prop :=
    forall x t, In (x, t) (instr_def i) -> find_ty lty x = Some t.

  Lemma jincl_refl j : jincl j j.
  Proof. unfold jincl; auto. Qed.

  Lemma operands2 (bs : @bst (opc T)) w1 e1 w2 e2 bs1 ns : operands vr bs [(w1, e1); (w2, e2)] = OK (bs1, ns) ->
    exists bsa na nb, operand vr bs w1 e1 = OK (bsa, na) /\ operand vr bsa w2 e2 = OK (bs1, nb) /\ ns = [na; nb].
  Proof.
    cbn -[operand]. intros H.
    apply res_bind_ok in H as ([bsa na] & H1 & H). apply res_bind_ok in H as ([bsb nb] & H2 & H).
    cbn in H. apply ok_inj in H. injection H as <- <-.
    apply res_bind_ok in H2 as ([bsc nc] & H2 & H3). cbn in H3. apply ok_inj in H3.
    injection H3 as <- <-. eauto 7.
  Qed.

  (** *** Builder steps grow the state. *)
  Lemma operands_grows (bs : @bst (opc T)) es bs' ns : bwf bs -> operands vr bs es = OK (bs', ns) -> grows bs bs'.
  Proof.
    revert bs ns. induction es as [|[w a] es IH]; intros bs ns W H; cbn -[operand] in H.
    - apply ok_inj in H. injection H as <- _. apply grows_refl.
    - apply res_bind_ok in H as ([b1 n1] & H1 & H). apply res_bind_ok in H as ([b2 n2] & H2 & H).
      apply ok_inj in H. injection H as <- _.
      pose proof H1 as G. eapply operand_grows in G; [|exact W].
      eapply grows_trans; [exact G|]. eapply IH; [exact (proj2 (proj2 (proj2 G)) W)|exact H2].
  Qed.

  Lemma tail_dl (b1 : @bst (opc T)) x n (nobj : nat) bs' nobj' : bwf b1 ->
    res_bind (def_local vr b1 x n) (fun s => OK (s, nobj)) = OK (bs', nobj') -> grows b1 bs'.
  Proof.
    intros W H. apply res_bind_ok in H as (b3 & H3 & H). apply ok_inj in H. injection H as <- _.
    eapply def_local_grows; [exact W|exact H3].
  Qed.

  Lemma tail_def (b1 : @bst (opc T)) nd x (nobj : nat) bs' nobj' : bwf b1 ->
    (let '(s, n) := emit b1 nd in res_bind (def_local vr s x n) (fun s => OK (s, nobj))) = OK (bs', nobj') ->
    grows b1 bs'.
  Proof.
    intros W H. destruct (emit b1 nd) as [b2 n] eqn:He. apply emit_eq in He as [-> ->].
    apply res_bind_ok in H as (b3 & H3 & H). apply ok_inj in H. injection H as <- _.
    eapply grows_trans; [apply grows_emit; exact W|].
    eapply def_local_grows; [apply emit_wf; exact W|exact H3].
  Qed.

  Lemma tail_nodef (b1 : @bst (opc T)) nd (nobj : nat) bs' nobj' : bwf b1 ->
    (let '(s, _) := emit b1 nd in OK (s, nobj)) = OK (bs', nobj') -> grows b1 bs'.
  Proof.
    intros W H. destruct (emit b1 nd) as [b2 n] eqn:He. apply emit_eq in He as [-> ->].
    apply ok_inj in H. injection H as <- _. apply grows_emit; exact W.
  Qed.

  (** Each builder step grows the state: [gfin W H] closes [grows b bs'] from
      [H : <steps from b> = OK (bs', _)] and [W : bwf b]. *)
  Ltac gfin_step W H G :=
    eapply grows_trans; [exact G|];
    let W' := fresh "W" in pose proof (proj2 (proj2 (proj2 G)) W) as W';
    cbn -[emit def_local operands operand ext_if ext_in emit_bin] in H; gfin W' H
  with gfin W H :=
    first [ apply ok_inj in H; injection H as <- _; apply grows_refl
          | eapply tail_dl; [exact W|exact H]
          | eapply tail_def; [exact W|exact H]
          | eapply tail_nodef; [exact W|exact H]
          | lazymatch type of H with
            | context [bin_ext ?o] => destruct (bin_ext o); gfin W H
            | context [ext_if ?c ?o ?b ?w ?n] =>
                let E := fresh "E" in destruct (ext_if c o b w n) eqn:E;
                let G := fresh "G" in pose proof E as G; eapply ext_if_grows in G; [|exact W]; gfin_step W H G
            | context [ext_in ?o ?b ?w ?n] =>
                let E := fresh "E" in destruct (ext_in o b w n) eqn:E;
                let G := fresh "G" in pose proof E as G; eapply ext_in_grows in G; [|exact W]; gfin_step W H G
            | context [emit_bin ?b ?o ?x ?y] =>
                let E := fresh "E" in destruct (emit_bin b o x y) eqn:E;
                let G := fresh "G" in pose proof E as G; eapply emit_bin_grows in G; [|exact W]; gfin_step W H G
            end
          | let b1 := fresh "b" in let ns := fresh "ns" in let H1 := fresh "H" in
            apply res_bind_ok in H as ([b1 ns] & H1 & H);
            let G := fresh "G" in pose proof H1 as G;
            first [eapply operands_grows in G | eapply operand_grows in G]; [|exact W];
            gfin_step W H G ].

  Lemma build_instr_grows (bs : @bst (opc T)) nobj i bs' nobj' : bwf bs ->
    build_instr funs vr bs nobj i = OK (bs', nobj') -> grows bs bs'.
  Proof.
    intros W H. destruct i as [[[x|x] ins] md]; destruct ins;
      repeat match goal with p : (_ * _)%type |- _ => destruct p | p : texp _ |- _ => destruct p end;
      cbn -[emit def_local operands operand ext_if ext_in emit_bin] in H; try discriminate.
    - destruct op; cbn -[emit def_local operands operand ext_if ext_in emit_bin] in H; try discriminate;
        repeat match goal with c : conversion_type |- _ => destruct c | c : pure_conversion |- _ => destruct c end;
        cbn -[emit def_local operands operand ext_if ext_in emit_bin] in H; try discriminate; gfin W H.
    - destruct e0; try discriminate. destruct id; try discriminate.
      destruct (lookup_raw id funs); [|discriminate]. gfin W H.
    - gfin W H.
    - gfin W H.
    - apply ok_inj in H. injection H as <- _. apply grows_refl.
    - destruct e0; try discriminate. destruct id; try discriminate.
      destruct (lookup_raw id funs); [|discriminate]. gfin W H.
    - gfin W H.
  Qed.

  Lemma build_code_grows (bs : @bst (opc T)) nobj c bs' nobj' : bwf bs ->
    build_code funs vr bs nobj c = OK (bs', nobj') -> grows bs bs'.
  Proof.
    revert bs nobj. induction c as [|i c IH]; intros bs nobj W H; cbn -[build_instr] in H.
    - apply ok_inj in H. injection H as <- _. apply grows_refl.
    - apply res_bind_ok in H as ([b1 n1] & H1 & H).
      pose proof H1 as G. eapply build_instr_grows in G; [|exact W]. eapply grows_trans; [exact G|].
      eapply IH; [exact (proj2 (proj2 (proj2 G)) W)|exact H].
  Qed.

  (** *** Terminators. *)
  Context (blks : list (raw_id * bid)).

  Lemma pos_uniq s r1 r2 : pos s r1 -> pos s r2 -> r1 = r2.
  Proof. unfold pos. intros H1 H2. rewrite <- H2 in H1. eapply app_inv_head; eauto. Qed.

  Lemma TGT_nil ne st : TGT [] ne st ≅ sd_tail T objs sp D (ne, st).
  Proof. unfold TGT; cbn [eval_nodes]. now rewrite bind_ret_l. Qed.

  Lemma get_some ne n z : PositiveMap.find n ne = Some z -> get ne n ≅ Ret z.
  Proof. intros H. unfold get. rewrite H. reflexivity. Qed.

  Lemma tail_ret ne st n z : d_term D = STRet n -> PositiveMap.find n ne = Some z ->
    sd_tail T objs sp D (ne, st) ≅ Ret (inr (u64 z, unmark_objs objs sp (s_mem st))).
  Proof. intros Ht Hz. unfold sd_tail. rewrite Ht, (get_some _ _ Hz). now rewrite bind_ret_l. Qed.

  Lemma tail_br ne st b : d_term D = STBr b -> sd_tail T objs sp D (ne, st) ≅ Ret (inl (b, st)).
  Proof. intros Ht. unfold sd_tail. now rewrite Ht. Qed.

  Lemma tail_brcond ne st n z bt bf : d_term D = STBrCond n bt bf -> PositiveMap.find n ne = Some z ->
    sd_tail T objs sp D (ne, st) ≅ Ret (inl (if z =? 0 then bf else bt, st)).
  Proof. intros Ht Hz. unfold sd_tail. rewrite Ht, (get_some _ _ Hz). now rewrite bind_ret_l. Qed.

  Definition term_rel rt j (st : SDagSem.sstate) (r : block_id + dvalue) (o : R2) : Prop :=
    (exists dv x, r = inr dv /\ o = inr (u64 x, unmark_objs objs sp (s_mem st)) /\ vrel j dv x /\ vtyped rt dv) \/
    (exists b x, r = inl b /\ bid_of blks b = OK x /\ o = inl (x, st)).

  Lemma i1_branch {A} (b : @bit_int 1) (X Y : A) :
    (if Integers.eq b one then X else Y) = (if unsigned b =? 0 then Y else X).
  Proof.
    pose proof (unsigned_range b) as Hr. change (@modulus 1) with 2 in Hr.
    unfold Integers.eq. change (unsigned (one : @bit_int 1)) with 1.
    destruct (zeq (unsigned b) 1); destruct (Z.eqb_spec (unsigned b) 0); auto; lia.
  Qed.

  Lemma term_sim rt j s ne st bs bs' tid tm md tt rem (K1 : block_id + dvalue -> itree (CallL +' CgE) R1) :
    build_term vr blks bs tm = OK (bs', tt) -> d_term D = tt -> sup_term rt lty (map fst blks) tm = true ->
    inv j s ne st bs -> pos bs rem -> pos bs' [] -> sub bs' ->
    (forall r o, term_rel rt j st r o -> BR (K1 r) (Ret o)) ->
    BR (ITree.bind (lm_term g s (tid, tm, md)) K1) (TGT rem ne st).
  Proof.
    intros Hb Hdt Hsup I Hp Hp' Hs K.
    destruct tm; cbn -[operand] in Hb; try discriminate.
    - (* ret *)
      destruct v as [t ex]. apply res_bind_ok in Hb as ([b1 n] & Hop & Hb). cbn in Hb.
      apply ok_inj in Hb. injection Hb as <- <-.
      cbn in Hsup. rewrite !andb_true_iff in Hsup. destruct Hsup as [[Hrt _] Hop'].
      cbn [lm_term]. unfold brefines. rewrite bind_bind.
      eapply operand_sim; eauto. { exists []; exact Hp'. }
      intros v z ne' rem' Hp1 Hz Hv Hty _ _ _ _.
      unfold brefines; cbv beta. rewrite (pos_uniq Hp1 Hp'), TGT_nil, (tail_ret ne' st Hdt Hz), bind_ret_l.
      apply K. left. exists v, z. repeat split; auto.
      eapply vtyped_same_r; eauto.
    - (* br *)
      destruct v as [t ex]. apply res_bind_ok in Hb as ([b1 n] & Hop & Hb). cbn in Hb.
      apply res_bind_ok in Hb as (x1 & Hx1 & Hb). apply res_bind_ok in Hb as (x2 & Hx2 & Hb).
      apply ok_inj in Hb. injection Hb as <- <-.
      cbn in Hsup. rewrite !andb_true_iff in Hsup. destruct Hsup as [[[Ht Hop'] _] _].
      apply is_i1_eq in Ht; subst t.
      cbn [lm_term]. unfold brefines. rewrite bind_bind.
      eapply operand_sim with (t := DTYPE_Base (DTYPE_I 1)); eauto. { exists []; exact Hp'. }
      intros v z ne' rem' Hp1 Hz Hv Hty _ _ _ _.
      unfold brefines; cbv beta. rewrite (pos_uniq Hp1 Hp'), TGT_nil, (tail_brcond ne' st Hdt Hz).
      destruct v as [[|sz bit| | | | | |] | |]; cbn in Hty; try contradiction.
      + subst sz. cbn in Hv. subst z. cbv beta iota.
        change (equ bit VellvmIntegers.one) with (Integers.eq bit one).
        rewrite i1_branch. destruct (unsigned bit =? 0); rewrite bind_ret_l; apply K; right; eauto.
      + cbv beta iota. apply br_raiseUB_l.
    - (* br_1 *)
      apply res_bind_ok in Hb as (x & Hx & Hb). apply ok_inj in Hb. injection Hb as <- <-.
      rewrite (pos_uniq Hp Hp'). cbn [lm_term]. unfold brefines. rewrite bind_ret_l, TGT_nil, (tail_br ne st Hdt).
      apply K. right; eauto.
  Qed.

  (** *** Constant φ operands, materialised at the end of the predecessor. *)
  Definition cvr (q : bid * vreg * Z) : vreg := let '(_, r, _) := q in r.

  Lemma cc_step p r c cs me (bs : @bst (opc T)) :
    const_copies ((p, r, c) :: cs) me bs =
    const_copies cs me (if Pos.eqb p me then
      fst (emit (fst (emit bs (mkNode (SConst (c mod 2 ^ 64)) [] I64))) (mkNode (SCopyToReg r) [b_next bs] I64))
      else bs).
  Proof. unfold const_copies; cbn. now destruct (Pos.eqb p me). Qed.

  Lemma consts_grows cs me (bs : @bst (opc T)) : bwf bs -> grows bs (const_copies cs me bs).
  Proof.
    revert bs. induction cs as [|[[p r] c] cs IH]; intros bs W; [apply grows_refl|].
    rewrite cc_step. destruct (Pos.eqb p me); [|now apply IH].
    pose proof (emit_wf (mkNode (SConst (c mod 2 ^ 64)) [] I64) W) as W1.
    pose proof (emit_wf (mkNode (SCopyToReg r) [b_next bs] I64) W1) as W2.
    eapply grows_trans; [apply grows_emit, W|].
    eapply grows_trans; [apply grows_emit, W1|]. now apply IH.
  Qed.

  Lemma inv_setreg j s ne st bs r z : inv j s ne st bs -> (forall x, lookup_raw x vr <> Some r) ->
    inv j s ne (mkSt (PositiveMap.add r z (s_regs st)) (s_mem st)) bs.
  Proof.
    intros [IR IT ID IW IM] Hr. constructor; auto. intros x v r' Hl Hr'.
    destruct (IR x v r' Hl Hr') as (z' & Hz' & Hv). exists z'. split; auto. cbn.
    rewrite PositiveMap.gso; auto. intros ->. exact (Hr x Hr').
  Qed.

  Lemma consts_sim cs me (K : itree (CallL +' CgE) R1) : forall j s ne st bs rem,
    NoDup (map cvr cs) -> (forall p r c, In (p, r, c) cs -> forall x, lookup_raw x vr <> Some r) ->
    inv j s ne st bs -> pos bs rem -> reach (const_copies cs me bs) -> sub (const_copies cs me bs) ->
    (forall ne' st' rem', pos (const_copies cs me bs) rem' -> inv j s ne' st' (const_copies cs me bs) ->
       (forall p r c, In (p, r, c) cs -> p = me -> PositiveMap.find r (s_regs st') = Some (norm 64 c)) ->
       (forall r, (forall p c, ~ In (p, r, c) cs) ->
          PositiveMap.find r (s_regs st') = PositiveMap.find r (s_regs st)) ->
       s_mem st' = s_mem st ->
       BR K (TGT rem' ne' st')) ->
    BR K (TGT rem ne st).
  Proof.
    induction cs as [|[[p r] c] cs IH]; intros j s ne st bs rem Hnd Hcv I Hp Hr Hs K'.
    - apply K'; auto. intros ? ? ? [].
    - cbn [map cvr] in Hnd. inversion Hnd as [|? ? Hnin Hnd']; subst.
      rewrite cc_step in Hr, Hs, K'. destruct (Pos.eqb_spec p me) as [->|Hne].
      + set (nd1 := mkNode (SConst (c mod 2 ^ 64)) [] I64 : snode (opc T)).
        set (bs1 := fst (emit bs nd1)).
        set (nd2 := mkNode (SCopyToReg r) [b_next bs] I64 : snode (opc T)).
        pose proof (i_wf I) as W. pose proof (emit_wf nd1 W) as W1.
        pose proof (consts_grows cs me (emit_wf nd2 W1)) as G.
        destruct (emit_step (s := bs) (nd := nd1) Hp
          (grows_reach (grows_emit nd2 W1) (grows_reach G Hr))) as (rem1 & -> & Hp1).
        destruct (sub_emit W (grows_sub (grows_emit nd2 W1) (grows_sub G Hs))) as [_ Hf1].
        destruct (emit_step (s := bs1) (nd := nd2) Hp1 (grows_reach G Hr)) as (rem2 & -> & Hp2).
        destruct (sub_emit W1 (grows_sub G Hs)) as [_ Hf2].
        subst bs1 nd1 nd2. unfold brefines, TGT at 1.
        rewrite (@eval_const T e fc objs sp D _ _ _ _ _ Hf1), norm64_mod.
        assert (Hz : PositiveMap.find (b_next bs) (PositiveMap.add (b_next bs) (norm 64 c) ne) = Some (norm 64 c))
          by apply PositiveMap.gss.
        rewrite (@eval_copyto T e fc objs sp D _ rem2 _ _ _ _ _ Hf2 Hz).
        fold (TGT rem2 (PositiveMap.add (b_next (fst (emit bs (mkNode (SConst (c mod 2 ^ 64)) [] I64)))) 0 (PositiveMap.add (b_next bs) (norm 64 c) ne))
                (mkSt (PositiveMap.add r (norm 64 c) (s_regs st)) (s_mem st))).
        eapply IH with (j := j) (s := s); eauto.
        { intros; eapply Hcv; right; eauto. }
        { apply inv_emit. apply inv_setreg; [now apply inv_emit|]. apply Hcv with me c. now left. }
        intros ne' st' rem' Hp' I' Hc Hfr Hm. apply K'; auto.
        * intros p0 r0 c0 [E|Hin] ->.
          -- injection E as <- <-. rewrite Hfr; [apply PositiveMap.gss|].
             intros p1 c1 Hin. apply Hnin. apply (in_map cvr) in Hin. exact Hin.
          -- now apply Hc with me.
        * intros r0 Hr0. rewrite Hfr; [cbn; rewrite PositiveMap.gso; auto|].
          -- intros <-. apply (Hr0 me c). now left.
          -- intros p1 c1 Hin. apply (Hr0 p1 c1). now right.
      + eapply IH; eauto.
        { intros; eapply Hcv; right; eauto. }
        intros ne' st' rem' Hp' I' Hc Hfr Hm. apply K'; auto.
        * intros p0 r0 c0 [E|Hin] Hp0.
          -- injection E as -> _ _. contradiction.
          -- now apply Hc with p0.
        * intros r0 Hr0. apply Hfr. intros p1 c1 Hin. apply (Hr0 p1 c1). now right.
  Qed.

  (** *** φ nodes: parallel assignment on block entry. *)
  Hypothesis bid_inj : forall a b x, bid_of blks a = OK x -> bid_of blks b = OK x -> a = b.

  Definition arg_match (consts : list (bid * vreg * Z)) (w : Z) (a : block_id * exp dtyp) (en : bid * vreg) : Prop :=
    let '(p, ex) := a in let '(pb, r) := en in
    bid_of blks p = OK pb /\
    ((exists y, ex = EXP_Ident (ID_Local y) /\ lookup_raw y vr = Some r) \/
     (exists n, ex = EXP_Integer n /\ In (pb, r, norm w (denote_int_syntax n)) consts)).

  Definition phi_match consts (ph : local_id * phi dtyp * list (metadata dtyp)) (pe : vreg * list (bid * vreg))
    : Prop :=
    let '(x, Phi _ t args, _) := ph in let '(r, ents) := pe in
    lookup_raw x vr = Some r /\ Forall2 (arg_match consts (wbits t)) args ents /\ find_ty lty x = Some t /\
    forallb (fun '(_, ex) => op_is lty t ex) args = true.

  Definition phi_sel (pred : bid) (regs : PositiveMap.tree Z) : vreg * list (bid * vreg) -> option (vreg * Z) :=
    fun '(x, args) =>
      match find (fun '(p, _) => Pos.eqb p pred) args with
      | Some (_, r) => option_map (fun v => (x, v)) (PositiveMap.find r regs)
      | None => None
      end.

  Lemma phi_assign_eq pred ps regs :
    phi_assign pred ps regs =
    match opt_all (map (phi_sel pred regs) ps) with
    | Some vs => Some (fold_left (fun rs '(x, v) => PositiveMap.add x v rs) vs regs)
    | None => None
    end.
  Proof. reflexivity. Qed.

  Lemma assoc_find consts w from pred args ents op :
    Forall2 (arg_match consts w) args ents -> bid_of blks from = OK pred -> assoc from args = Some op ->
    exists pb r, find (fun '(p, _) => Pos.eqb p pred) ents = Some (pb, r) /\
      arg_match consts w (from, op) (pb, r) /\ In (from, op) args.
  Proof.
    induction 1 as [|[p ex] [pb r] args ents Hm Hf IH]; intros Hb Ha; cbn in Ha; [discriminate|].
    change (rel_dec from p) with (if RawIDOrd.eq_dec from p then true else false) in Ha.
    destruct (RawIDOrd.eq_dec from p) as [E|E].
    - subst p. injection Ha as <-. cbn.
      destruct Hm as [Hpb Hm]. rewrite Hb in Hpb. apply ok_inj in Hpb; subst pb.
      rewrite Pos.eqb_refl. exists pred, r. split; [reflexivity|]. split; [|now left].
      split; auto.
    - destruct (IH Hb Ha) as (pb' & r' & H1 & H2 & H3). exists pb', r'. split; [|split; auto; now right].
      cbn. destruct (Pos.eqb_spec pb pred) as [->|]; auto.
      exfalso. destruct Hm as [Hpb _]. apply E. eapply bid_inj; eauto.
  Qed.

  Lemma phi_one consts j s regs from pred x fl t args md r ents (k : local_id * dvalue -> itree (CallL +' CgE) R1) tt :
    phi_match consts (x, Phi fl t args, md) (r, ents) -> bid_of blks from = OK pred ->
    regs_ok j (l_env s) regs -> typed_ok (l_env s) ->
    (forall p r c, In (p, r, c) consts -> p = pred -> PositiveMap.find r regs = Some (norm 64 c)) ->
    (forall v z, phi_sel pred regs (r, ents) = Some (r, z) -> vrel j v z -> vtyped t v -> BR (k (x, v)) tt) ->
    BR (ITree.bind (lm_phi g s from (x, Phi fl t args, md)) k) tt.
  Proof.
    intros (Hr & Hargs & Hty & Hops) Hb IR IT Hc K. cbn [lm_phi].
    destruct (@assoc block_id (exp dtyp) _ from args) as [op|] eqn:Ha.
    2:{ apply br_raise_l. }
    destruct (@assoc_find consts _ from pred args ents op Hargs Hb Ha) as (pb & r' & Hfind & [Hpb Hm] & Hin).
    rewrite Hb in Hpb. apply ok_inj in Hpb; subst pb.
    rewrite forallb_forall in Hops. specialize (Hops _ Hin). cbn in Hops.
    unfold brefines. rewrite bind_bind.
    destruct Hm as [(y & -> & Hy) | (n & -> & Hn)].
    - cbn [lm_exp]. destruct (Maps.lookup y (l_env s)) as [v|] eqn:Hl.
      + rewrite lm_lread_some by exact Hl. rewrite !bind_ret_l.
        destruct (IR y v r' Hl Hy) as (z & Hz & Hv). apply K with z; auto.
        * cbn. rewrite Hfind, Hz. reflexivity.
        * destruct (find_ty lty y) as [t'|] eqn:Hf; [|cbn in Hops; rewrite ?Hf in Hops; discriminate Hops].
          apply vtyped_same with t'; [cbn in Hops; rewrite ?Hf in Hops; exact Hops|eapply IT; eauto].
      + apply br_lread_none. exact Hl.
    - cbn [lm_exp]. apply br_lift_l. intros a Ha'. unfold brefines; cbv beta. rewrite bind_ret_l.
      cbn in Hops. unfold is_int in Hops. destruct (int_bits t) as [z0|] eqn:Ht0; [|discriminate].
      pose proof Ht0 as Hb'. apply int_bits_eq in Hb' as (w & -> & -> & Hw).
      edestruct int_const_correct as [Ht Hv]; [exact Ha'|].
      apply K with (norm (Zpos w) (denote_int_syntax n)); auto.
      + cbn. rewrite Hfind, (Hc _ _ _ Hn eq_refl). unfold wbits. rewrite Ht0, norm_w64 by lia. reflexivity.
      + eapply vrel_mono; [|exact Hv]. intros ? ? H; discriminate.
      + eapply vtyped_int; eauto.
  Qed.

  Definition prel j (xv : local_id * dvalue) (rz : vreg * Z) : Prop :=
    let '(x, v) := xv in let '(r, z) := rz in
    lookup_raw x vr = Some r /\ vrel j v z /\ (forall t, find_ty lty x = Some t -> vtyped t v).

  Lemma phis_ind consts j s regs from pred phis ps (k : list (local_id * dvalue) -> itree (CallL +' CgE) R1) tt :
    Forall2 (phi_match consts) phis ps -> bid_of blks from = OK pred ->
    regs_ok j (l_env s) regs -> typed_ok (l_env s) ->
    (forall p r c, In (p, r, c) consts -> p = pred -> PositiveMap.find r regs = Some (norm 64 c)) ->
    (forall dvs vs, Forall2 (prel j) dvs vs -> opt_all (map (phi_sel pred regs) ps) = Some vs -> BR (k dvs) tt) ->
    BR (ITree.bind (map_monad (lm_phi g s from) phis) k) tt.
  Proof.
    intros H. revert k. induction H as [|[[x [fl t args]] md] [r ents] phis ps Hm Hf IH];
      intros k Hb IR IT Hc K; cbn [map_monad].
    - unfold brefines. cbn. rewrite bind_ret_l. apply K with (vs := []); [constructor|reflexivity].
    - unfold brefines. cbn. rewrite bind_bind.
      eapply phi_one; eauto. intros v z Hsel Hv Ht.
      unfold brefines. cbv beta. rewrite bind_bind.
      eapply IH; eauto. intros dvs vs Hd Ho. unfold brefines. rewrite bind_ret_l.
      apply K with ((r, z) :: vs).
      + constructor; auto. cbn. destruct Hm as (Hr & _ & Hty & _). split; [|split]; auto.
        intros t' Ht'. rewrite Hty in Ht'. injection Ht' as <-. exact Ht.
      + cbn [map opt_all]. rewrite Hsel. cbn. rewrite Ho. reflexivity.
  Qed.

  Lemma regs_ok_write j (s : lstate) regs x v r z :
    regs_ok j (l_env s) regs -> lookup_raw x vr = Some r -> vrel j v z ->
    regs_ok j (l_env (lm_lwrite x v s)) (PositiveMap.add r z regs).
  Proof.
    intros IR Hr0 Hv y v' r' Hl Hr'. destruct (raw_eqb y x) eqn:E.
    - apply raw_eqb_eq in E; subst y. rewrite lwrite_eq in Hl. injection Hl as <-.
      rewrite Hr0 in Hr'. injection Hr' as <-. exists z. split; auto. apply PositiveMap.gss.
    - apply raw_eqb_neq in E. rewrite lwrite_neq in Hl by auto.
      destruct (IR y v' r' Hl Hr') as (z' & Hz' & Hv'). exists z'. split; auto.
      rewrite PositiveMap.gso; auto. intros <-. apply E. eapply vr_inj; eauto.
  Qed.

  Lemma typed_ok_write (s : lstate) x v :
    typed_ok (l_env s) -> (forall t, find_ty lty x = Some t -> vtyped t v) -> typed_ok (l_env (lm_lwrite x v s)).
  Proof.
    intros IT Hv y v' t Hl Ht. destruct (raw_eqb y x) eqn:E.
    - apply raw_eqb_eq in E; subst y. rewrite lwrite_eq in Hl. injection Hl as <-. auto.
    - apply raw_eqb_neq in E. rewrite lwrite_neq in Hl by auto. eapply IT; eauto.
  Qed.

  Lemma phis_fold j dvs vs : Forall2 (prel j) dvs vs -> forall (s : lstate) regs,
    regs_ok j (l_env s) regs -> typed_ok (l_env s) ->
    let s' := fold_left (fun s '(id, dv) => lm_lwrite id dv s) dvs s in
    regs_ok j (l_env s') (fold_left (fun rs '(x, v) => PositiveMap.add x v rs) vs regs) /\
    typed_ok (l_env s') /\ l_mem s' = l_mem s.
  Proof.
    induction 1 as [|[x v] [r z] dvs vs [Hr [Hv Ht]] _ IH]; intros s regs IR IT; cbn; auto.
    destruct (IH (lm_lwrite x v s) (PositiveMap.add r z regs)) as (A & B & C).
    - now apply regs_ok_write.
    - now apply typed_ok_write.
    - split; [|split]; auto.
  Qed.
End Sim.
