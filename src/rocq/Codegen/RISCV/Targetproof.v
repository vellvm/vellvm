(** * Soundness of the RV64 LegalizeOps and Select rules, and [TargetProofs T_rv]. *)

From Stdlib Require Import ZArith NArith List String Bool PArith Lia.
From Stdlib Require Import FSets.FMapPositive.
From ITree Require Import ITree Eq.
From Vellvm Require Import Numeric.Integers.
From Vellvm.Codegen Require Import Sem.Events Sem.Word Sem.CMem Sem.FunSem IR.SDag IR.SDagSem
  ISel.Rewrite Target.Desc Target.Proofs ISel.Rewriteproof ISel.Combineproof RISCV.Target
  RISCV.Lowering Lib.Res IR.MIR Machine.Expand.
Import ListNotations ITreeNotations.
Local Open Scope itree_scope.
Open Scope Z_scope.

(** ** 64-bit arithmetic *)

Lemma H64 : @half_modulus 64 = 2 ^ 63.
Proof. reflexivity. Qed.

Lemma sgn64 y : sgn 64 y = if y <? 2 ^ 63 then y else y - 2 ^ 64.
Proof. reflexivity. Qed.

Lemma norm64_range x : 0 <= norm 64 x < 2 ^ 64.
Proof. apply norm_range. lia. Qed.

Lemma sr x : signed (repr x : i64) = sgn 64 (norm 64 x).
Proof.
  unfold signed. rewrite unsigned_repr_norm, H64, mod64, sgn64.
  destruct (Z.ltb_spec (norm 64 x) (2 ^ 63));
    match goal with |- context [if ?c then _ else _] => destruct c end; lia.
Qed.

Lemma norm_norm64 x : norm 64 (norm 64 x) = norm 64 x.
Proof. apply norm_small, norm64_range. Qed.

Lemma b64_u b : unsigned (b64 b) = b2z b.
Proof. destruct b; reflexivity. Qed.

Lemma lt_spec (x y : i64) : lt x y = (signed x <? signed y).
Proof.
  unfold lt. destruct (Z.ltb_spec (signed x) (signed y));
    match goal with |- context [if ?c then _ else _] => destruct c end; auto; lia.
Qed.

Lemma ltu_spec (x y : i64) : ltu x y = (unsigned x <? unsigned y).
Proof.
  unfold ltu. destruct (Z.ltb_spec (unsigned x) (unsigned y));
    match goal with |- context [if ?c then _ else _] => destruct c end; auto; lia.
Qed.

Lemma eq_spec' (x y : i64) : Integers.eq x y = (unsigned x =? unsigned y).
Proof.
  unfold Integers.eq. destruct (Z.eqb_spec (unsigned x) (unsigned y));
    match goal with |- context [if ?c then _ else _] => destruct c end; auto; lia.
Qed.

Lemma ur_sgn v : 0 <= v < 2 ^ 64 -> unsigned (repr (sgn 64 v) : i64) = v.
Proof. intros. rewrite unsigned_repr_norm, norm_sgn by lia. now apply norm_small. Qed.

Lemma sr_small v : 0 <= v < 2 ^ 64 -> signed (repr v : i64) = sgn 64 v.
Proof. intros. now rewrite sr, norm_small. Qed.

Lemma sr_sgn v : 0 <= v < 2 ^ 64 -> signed (repr (sgn 64 v) : i64) = sgn 64 v.
Proof. intros. rewrite sr, norm_sgn by lia. now rewrite norm_small. Qed.

Lemma sgn_mod64 v : sgn 64 v mod 64 = v mod 64.
Proof.
  rewrite sgn64. destruct (v <? 2 ^ 63); [reflexivity|].
  rewrite Zminus_mod. change (2 ^ 64 mod 64) with 0. rewrite Z.sub_0_r. apply Z.mod_mod. lia.
Qed.

Lemma mod64_range v : 0 <= v mod 64 < 2 ^ 64.
Proof.
  pose proof (Z.mod_pos_bound v 64 ltac:(lia)). assert (64 < 2 ^ 64) by reflexivity. lia.
Qed.

Ltac arith_in va vb :=
  rewrite ?(unsigned_repr_small va), ?(unsigned_repr_small vb), ?(sr_small va), ?(sr_small vb) by assumption;
  rewrite ?unsigned_repr_norm.

Lemma sel_binop_ok o va vb : 0 <= va < 2 ^ 64 -> 0 <= vb < 2 ^ 64 ->
  option_map unsigned (rv_op_sem (sel_binop o) [repr va; repr vb]) = Some (eval_bin o 64 va vb).
Proof.
  intros Ha Hb. destruct o; cbn [sel_binop rv_op_sem option_map]; f_equal; unfold eval_bin.
  all: unfold shl, shru, shr; try (rewrite and63, (unsigned_repr_small vb) by assumption).
  all: try (unfold rv_div, rv_divu, rv_rem, rv_remu, divs, divu, mods, modu; rewrite eq_spec';
            change (unsigned (Integers.zero : i64)) with 0; rewrite (unsigned_repr_small vb) by assumption;
            destruct (vb =? 0); arith_in va vb; rewrite ?norm_sgn, ?norm_small by (assumption || lia);
            reflexivity).
  all: unfold add, sub, mul, and, or, xor.
  all: arith_in va vb; reflexivity.
Qed.

Lemma sel_imm_ok o k o' va vb : 0 <= va < 2 ^ 64 -> 0 <= vb < 2 ^ 64 -> k = sgn 64 vb ->
  sel_binop_imm o k = Some o' ->
  option_map unsigned (rv_op_sem o' [repr va]) = Some (eval_bin o 64 va vb).
Proof.
  intros Ha Hb -> H.
  destruct o; cbn [sel_binop_imm] in H; unfold opt_imm in H; try discriminate;
    try (destruct (simm12 _); [|discriminate]); inversion H; subst; clear H;
    cbn [rv_op_sem option_map]; f_equal; unfold eval_bin.
  all: unfold add, and, or, xor, shl, shru, shr.
  all: rewrite ?(ur_sgn vb) by assumption.
  all: rewrite ?(unsigned_repr_small (sgn 64 vb mod 64)) by apply mod64_range; rewrite ?sgn_mod64.
  all: arith_in va vb; try reflexivity.
  (* subtraction by a constant *)
  rewrite norm_sgn, norm_norm64 by lia. unfold norm.
  rewrite Z.add_mod_idemp_r by (apply Z.pow_nonzero; lia).
  rewrite sgn64. destruct (vb <? 2 ^ 63); [f_equal; lia|].
  replace (va + - (vb - 2 ^ 64)) with (va - vb + 1 * 2 ^ 64) by ring.
  apply Z.mod_add. apply Z.pow_nonzero; lia.
Qed.

Lemma br_ok c x y : 0 <= x < 2 ^ 64 -> 0 <= y < 2 ^ 64 ->
  In c [CEq; CNe; CSlt; CSge; CUlt; CUge] ->
  rv_br_sem (RBcc c) [repr x; repr y] = Some (eval_cond c 64 x y).
Proof.
  intros Hx Hy Hc. cbn in Hc.
  destruct Hc as [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]; cbn [rv_br_sem eval_cond]; f_equal;
    rewrite ?eq_spec', ?lt_spec, ?ltu_spec; arith_in x y; rewrite ?Z.leb_antisym; reflexivity.
Qed.

(** ** Node-level facts at [T_rv] *)

Abbreviation rdag := (sdag (opc T_rv)).
Abbreviation tnode := (snode (opc T_rv)).
Abbreviation PL := (P_legal T_rv).

Lemma legal_I64 (n : tnode) : PL n -> n_ty n = I64.
Proof. unfold P_legal. cbn. apply mvt_eqb_eq. Qed.

Lemma node_val objs sp (d : rdag) S ne regs j m :
  inv T_rv objs sp d S ne regs -> S j -> PositiveMap.find j (d_nodes d) = Some m ->
  exists v, PositiveMap.find j ne = Some v /\ 0 <= v < 2 ^ bits (n_ty m) /\
    (stable T_rv m = true -> sval T_rv objs sp d ne regs m = Some v).
Proof.
  intros Hinv HS Hf. destruct (Hinv j HS) as (nj & v & Hf' & Hv & Hr & Hs).
  rewrite Hf in Hf'. inversion Hf'; subst. eauto.
Qed.

Lemma A_val objs sp (d : rdag) S ne regs look (A : nid -> Prop) a :
  inv T_rv objs sp d S ne regs -> S a -> A a ->
  (forall j, A j -> PositiveMap.find j (d_nodes d) = look j) ->
  (forall j nj, A j -> look j = Some nj -> node_ok T_rv nj /\ PL nj) ->
  exists va m, look a = Some m /\ PositiveMap.find a ne = Some va /\ 0 <= va < 2 ^ 64 /\
    node_ty T_rv d a = I64 /\ n_ty m = I64 /\
    (stable T_rv m = true -> sval T_rv objs sp d ne regs m = Some va).
Proof.
  intros Hinv HS HA Hl Hok. destruct (Hinv a HS) as (nj & v & Hf & Hv & Hr & Hs).
  rewrite Hl in Hf by exact HA. destruct (Hok _ _ HA Hf) as [_ HP]. apply legal_I64 in HP.
  exists v, nj. unfold node_ty. rewrite Hl, Hf by exact HA. rewrite HP in Hr. cbn in Hr.
  repeat split; auto; lia.
Qed.

Section Eval.
  Context (e : env) (fcur : fname) (objs : list fobj) (sp : Z) (d : rdag)
    (ne : PositiveMap.tree Z) (st : sstate).

  Lemma eval_setcc_node c x y ty vx vy :
    PositiveMap.find x ne = Some vx -> PositiveMap.find y ne = Some vy ->
    eval_node T_rv e fcur objs sp d ne st (mkNode (SSetcc c) [x; y] ty)
    ≈ Ret (b2z (eval_cond c (bits (node_ty T_rv d x)) vx vy), st).
  Proof.
    intros Hx Hy. apply (eval_pure_node T_rv _ _ _ _ _ _ _ _ [vx; vy]); [now left| |reflexivity].
    cbn. now rewrite Hx, Hy.
  Qed.

  Lemma eval_mach_pure o args ty vs v :
    pure_mach T_rv o = true -> opt_all (map (fun a => PositiveMap.find a ne) args) = Some vs ->
    option_map unsigned (rv_op_sem o (map u64 vs)) = Some v ->
    eval_node T_rv e fcur objs sp d ne st (mkNode (SMach o) args ty) ≈ Ret (v, st).
  Proof.
    intros Hp Hvs Hv. apply eval_stable_ret; [exact Hp|].
    unfold sval. cbn [n_op n_args]. rewrite Hvs. exact Hv.
  Qed.

  Lemma eval_load_node m a ty va : PositiveMap.find a ne = Some va ->
    eval_node T_rv e fcur objs sp d ne st (mkNode (SLoad m) [a] ty)
    ≈ (v <- of_opt_ub "load" (load (s_mem st) va (mvt_bytes m));; Ret (v, st)).
  Proof.
    intros H. unfold eval_node. cbn [n_op n_args n_ty map opt_all]. rewrite H.
    cbn [option_map of_opt]. rewrite bind_ret_l. reflexivity.
  Qed.

  Lemma eval_rld_node b w k ty vb : PositiveMap.find b ne = Some vb ->
    eval_node T_rv e fcur objs sp d ne st (mkNode (SMach (RLD w k)) [b] ty)
    ≈ (v <- of_opt_ub "load" (load (s_mem st) (unsigned (add (repr vb) (repr k) : i64)) (Instr.msz_bytes w));; Ret (v, st)).
  Proof.
    intros H. unfold eval_node. cbn [n_op n_args n_ty map opt_all]. rewrite H.
    cbn [option_map of_opt]. rewrite bind_ret_l. unfold mach_eval. cbn [ld_spec T_rv rv_ld_spec].
    rewrite bind_bind. apply eutt_eq_bind. intros v. rewrite bind_ret_l, st_eta. reflexivity.
  Qed.

  Lemma eval_store_node m v a ty vv va :
    PositiveMap.find v ne = Some vv -> PositiveMap.find a ne = Some va ->
    eval_node T_rv e fcur objs sp d ne st (mkNode (SStore m) [v; a] ty)
    ≈ (m' <- of_opt_ub "store" (store (s_mem st) va (mvt_bytes m) vv);;
       Ret (0, mkSt (s_regs st) m')).
  Proof.
    intros Hv Ha. unfold eval_node. cbn [n_op n_args n_ty map opt_all]. rewrite Hv, Ha.
    cbn [option_map of_opt hd]. rewrite bind_ret_l. reflexivity.
  Qed.

  Lemma eval_rsd_node v b w k ty vv vb :
    PositiveMap.find v ne = Some vv -> PositiveMap.find b ne = Some vb ->
    eval_node T_rv e fcur objs sp d ne st (mkNode (SMach (RSD w k)) [v; b] ty)
    ≈ (m' <- of_opt_ub "store" (store (s_mem st) (unsigned (add (repr vb) (repr k) : i64)) (Instr.msz_bytes w) vv);;
       Ret (0, mkSt (s_regs st) m')).
  Proof.
    intros Hv Hb. unfold eval_node. cbn [n_op n_args n_ty map opt_all]. rewrite Hv, Hb.
    cbn [option_map of_opt]. rewrite bind_ret_l. unfold mach_eval.
    cbn [ld_spec st_spec T_rv rv_ld_spec rv_st_spec].
    rewrite bind_bind. apply eutt_eq_bind. intros m'. rewrite bind_ret_l. reflexivity.
  Qed.
End Eval.

Lemma sval_setcc objs sp (d : rdag) ne regs c x y ty vx vy :
  PositiveMap.find x ne = Some vx -> PositiveMap.find y ne = Some vy ->
  sval T_rv objs sp d ne regs (mkNode (SSetcc c) [x; y] ty)
  = Some (b2z (eval_cond c (bits (node_ty T_rv d x)) vx vy)).
Proof. intros Hx Hy. unfold sval. cbn [n_op n_args map opt_all]. now rewrite Hx, Hy. Qed.

Lemma sval_bin objs sp (d : rdag) ne regs o x y ty vx vy :
  PositiveMap.find x ne = Some vx -> PositiveMap.find y ne = Some vy ->
  sval T_rv objs sp d ne regs (mkNode (SBin o) [x; y] ty) = Some (eval_bin o (bits ty) vx vy).
Proof. intros Hx Hy. unfold sval. cbn [n_op n_args map opt_all]. now rewrite Hx, Hy. Qed.

Lemma xor_eq0 va vb : 0 <= va < 2 ^ 64 -> 0 <= vb < 2 ^ 64 ->
  (norm 64 (Z.lxor va vb) =? 0) = (va =? vb).
Proof.
  intros Ha Hb. pose proof (xor_is_zero (repr va : i64) (repr vb)) as H.
  rewrite !eq_spec' in H. unfold xor in H. rewrite (unsigned_repr_small va), (unsigned_repr_small vb), unsigned_repr_norm in H by assumption.
  exact H.
Qed.

Lemma xor1 x : norm 64 (Z.lxor (b2z x) 1) = b2z (negb x).
Proof. destruct x; reflexivity. Qed.

(** ** Shapes of rule results *)

Lemma sound0 look next (n n' : tnode) (A : nid -> Prop) :
  (forall a, In a (n_args n') -> A a) -> node_ok T_rv n' -> n_ty n' = n_ty n -> PL n ->
  (forall r, n_op n' <> SCopyFromReg r) -> (forall r, n_op n' <> SCopyToReg r) ->
  (forall e fcur objs sp (d : rdag) ne st,
     (forall j, A j -> PositiveMap.find j (d_nodes d) = look j) ->
     inv T_rv objs sp d (fun j => A j \/ False) ne (s_regs st) ->
     eval_node T_rv e fcur objs sp d ne st n' ≈ eval_node T_rv e fcur objs sp d ne st n) ->
  sound_at T_rv PL look next n [] n' A.
Proof.
  intros Ha Hok Hty HP Hr1 Hr2 Hev.
  split; [exact I|]. split; [intros a H; left; auto|]. split; [exact Hok|].
  split; [unfold P_legal in *; now rewrite Hty|]. split; [exact Hty|].
  split; [intros r H; exfalso; eapply Hr1; eauto|]. split; [intros r H; exfalso; eapply Hr2; eauto|].
  intros e fcur objs sp d ne st Hl _ Hinv. apply Hev; auto.
Qed.

Lemma sound2 look next (n m1 m2 n' : tnode) (A : nid -> Prop) :
  (forall a, In a (n_args m1) -> A a) -> (forall a, In a (n_args m2) -> A a) ->
  removable (pure_mach T_rv) m1 = true -> removable (pure_mach T_rv) m2 = true ->
  node_ok T_rv m1 -> node_ok T_rv m2 -> n_ty m1 = I64 -> n_ty m2 = I64 ->
  n_args n' = [next; Pos.succ next] -> node_ok T_rv n' -> n_ty n' = n_ty n -> PL n ->
  (forall r, n_op n' <> SCopyFromReg r) -> (forall r, n_op n' <> SCopyToReg r) ->
  (forall e fcur objs sp (d : rdag) ne st,
     (forall j, A j -> PositiveMap.find j (d_nodes d) = look j) ->
     PositiveMap.find next (d_nodes d) = Some m1 ->
     PositiveMap.find (Pos.succ next) (d_nodes d) = Some m2 ->
     inv T_rv objs sp d (fun j => A j \/ In j [next; Pos.succ next]) ne (s_regs st) ->
     eval_node T_rv e fcur objs sp d ne st n' ≈ eval_node T_rv e fcur objs sp d ne st n) ->
  sound_at T_rv PL look next n [m1; m2] n' A.
Proof.
  intros Ha1 Ha2 Hr1 Hr2 Hok1 Hok2 Ht1 Ht2 Ha' Hok Hty HP Hc1 Hc2 Hev.
  assert (HPI : forall m : tnode, n_ty m = I64 -> PL m) by (intros m Hm; unfold P_legal; now rewrite Hm).
  split; [|split; [|split; [exact Hok|split; [unfold P_legal in *; now rewrite Hty|split; [exact Hty|]]]]].
  - cbn. repeat split; auto.
  - intros a H. right. rewrite Ha' in H. exact H.
  - split; [intros r H; exfalso; eapply Hc1; eauto|]. split; [intros r H; exfalso; eapply Hc2; eauto|].
    intros e fcur objs sp d ne st Hl (H1 & H2 & _) Hinv. apply Hev; auto.
Qed.

(** ** LegalizeOps *)

Lemma r_setcc_sound : rule_sound T_rv PL r_setcc.
Proof.
  intros look next n aux n' A Hf Hc Hlt Hok Ha Hokn HPn.
  pose proof (legal_I64 _ HPn) as Hty. destruct n as [op args ty]. cbn [n_ty] in Hty. subst ty.
  cbn [r_fire r_setcc n_op n_args n_ty] in Hf, Ha, Hokn.
  destruct op; try discriminate. destruct args as [|a [|b [|]]]; try discriminate.
  assert (HAa : A a) by (apply Ha; now left).
  assert (HAb : A b) by (apply Ha; right; now left).
  assert (Hpow := pow_bits_ge2 I64).
  destruct c; try discriminate; inversion Hf; subst; clear Hf.
  (* the two swaps *)
  4, 7: apply sound0; [intros x [<-|[<-|[]]]; auto|reflexivity|reflexivity|exact HPn
                      |intros r; discriminate|intros r; discriminate|];
    intros e fcur objs sp d ne st Hl Hinv;
    destruct (A_val _ _ _ _ _ _ _ _ a Hinv (or_introl HAa) HAa Hl Hok) as (va & _ & _ & Hva & _ & Hta & _);
    destruct (A_val _ _ _ _ _ _ _ _ b Hinv (or_introl HAb) HAb Hl Hok) as (vb & _ & _ & Hvb & _ & Htb & _);
    rewrite (eval_setcc_node _ _ _ _ _ _ _ _ _ _ _ _ _ Hvb Hva),
            (eval_setcc_node _ _ _ _ _ _ _ _ _ _ _ _ _ Hva Hvb), Hta, Htb; reflexivity.
  all: apply sound2; try reflexivity; try exact HPn; try (intros r; discriminate);
    try (intros x Hx; cbn in Hx; intuition (subst; auto); fail);
    try (split; [reflexivity|cbn [n_ty]; lia]).
  all: intros e fcur objs sp d ne st Hl H1 H2 Hinv.
  all: destruct (A_val _ _ _ _ _ _ _ _ a Hinv (or_introl HAa) HAa Hl Hok) as (va & _ & _ & Hva & Hra & Hta & _).
  all: destruct (A_val _ _ _ _ _ _ _ _ b Hinv (or_introl HAb) HAb Hl Hok) as (vb & _ & _ & Hvb & Hrb & Htb & _).
  all: destruct (node_val _ _ _ _ _ _ _ _ Hinv (or_intror (or_introl eq_refl)) H1) as (v1 & Hv1 & _ & Hs1).
  all: destruct (node_val _ _ _ _ _ _ _ _ Hinv (or_intror (or_intror (or_introl eq_refl))) H2) as (v2 & Hv2 & _ & Hs2).
  all: specialize (Hs1 eq_refl); specialize (Hs2 eq_refl).
  all: rewrite ?(sval_setcc _ _ _ _ _ _ _ _ _ _ _ Hva Hvb), ?(sval_setcc _ _ _ _ _ _ _ _ _ _ _ Hvb Hva),
         ?(sval_bin _ _ _ _ _ _ _ _ _ _ _ Hva Hvb) in Hs1.
  all: rewrite ?(sval_bin _ _ _ _ _ _ _ _ _ _ _ Hva Hvb) in Hs2.
  all: cbn [sval n_op n_args map opt_all] in Hs1, Hs2.
  all: inversion Hs1; inversion Hs2; subst; clear Hs1 Hs2.
  all: rewrite ?Hta, ?Htb.
  all: rewrite ?(eval_bin_node T_rv _ _ _ _ _ _ _ _ _ _ _ _ _ Hv1 Hv2),
         ?(eval_setcc_node _ _ _ _ _ _ _ _ _ _ _ _ _ Hv1 Hv2),
         (eval_setcc_node _ _ _ _ _ _ _ _ _ _ _ _ _ Hva Hvb), Hta.
  all: apply eutt_Ret; f_equal; rewrite ?Htb; cbn [bits eval_cond eval_bin].
  all: unfold eval_bin; change (norm 64 1) with 1; try change (norm 64 0) with 0.
  1, 2: f_equal; rewrite <- (xor_eq0 va vb) by assumption;
    generalize (norm64_range (Z.lxor va vb)); generalize (norm 64 (Z.lxor va vb));
    intros z Hz.
  1, 2: destruct (Z.ltb_spec z 1), (Z.ltb_spec 0 z), (Z.eqb_spec z 0); auto; lia.
  all: rewrite xor1, Z.leb_antisym; reflexivity.
Qed.

Lemma t_brcond_cases (look : nid -> option tnode) next (t : sterm (opc T_rv)) aux t' :
  t_fire t_brcond look next t = Some (aux, t') ->
  exists c bt bf, t = STBrCond c bt bf /\
    ((exists cc a b ty, look c = Some (mkNode (SSetcc cc) [a; b] ty) /\ aux = [] /\
        t' = STBrCC (fst (fst (br_cond cc a b))) (snd (fst (br_cond cc a b))) (snd (br_cond cc a b))
               bt bf) \/
     (aux = [mkNode (SConst 0) [] I64] /\ t' = STBrCC CNe c next bt bf)).
Proof.
  destruct t; cbn; try discriminate. intros H. do 3 eexists. split; [reflexivity|].
  destruct (look c) as [[op args ty]|] eqn:Ec; [|inversion H; subst; right; auto].
  destruct op; try (inversion H; subst; right; auto; fail).
  destruct args as [|a [|b [|]]]; try (inversion H; subst; right; auto; fail).
  left. destruct (br_cond c0 a b) as [[cc' a'] b'] eqn:Ebr. inversion H; subst.
  exists c0, a, b, ty. rewrite Ebr. auto.
Qed.

Lemma t_brcond_sound : trule_sound T_rv PL (PT_legal T_rv) t_brcond.
Proof.
  intros look next t aux t' A Hf Hc Hlt Hok Ha HPT.
  destruct (t_brcond_cases _ _ _ _ _ Hf) as (c & bt & bf & -> & [(cc & a & b & ty & Ec & -> & ->)|(-> & ->)]);
    clear Hf; assert (HAc : A c) by (apply Ha; now left).
  - assert (HAa : A a) by (eapply Hc; [exact HAc|exact Ec|now left]).
    assert (HAb : A b) by (eapply Hc; [exact HAc|exact Ec|right; now left]).
    split; [exact I|]. split.
    { intros x Hx. left. destruct cc; cbn [br_cond fst snd term_args] in Hx;
        destruct Hx as [<-|[<-|[]]]; auto. }
    split.
    { intros c' a' b' bt' bf' Heq. destruct cc; inversion Heq; subst; reflexivity. }
    intros objs sp d ne st Hl _ Hinv.
    destruct (A_val _ _ _ _ _ _ _ _ c Hinv (or_introl HAc) HAc Hl Hok) as (vc & m & Hm & Hvc & _ & _ & _ & Hsc).
    rewrite Ec in Hm. inversion Hm; subst m. specialize (Hsc eq_refl).
    destruct (A_val _ _ _ _ _ _ _ _ a Hinv (or_introl HAa) HAa Hl Hok) as (va & _ & _ & Hva & _ & Hta & _).
    destruct (A_val _ _ _ _ _ _ _ _ b Hinv (or_introl HAb) HAb Hl Hok) as (vb & _ & _ & Hvb & _ & Htb & _).
    rewrite (sval_setcc _ _ _ _ _ _ _ _ _ _ _ Hva Hvb) in Hsc. inversion Hsc; subst vc.
    unfold eval_term, get. rewrite Hvc.
    destruct cc; cbn [br_cond fst snd]; rewrite ?Hva, ?Hvb; cbn [of_opt]; rewrite !bind_ret_l;
      rewrite ?Hta, ?Htb; cbn [eval_cond]; apply eutt_Ret;
      match goal with |- context [b2z ?x] => destruct x end; reflexivity.
  - split; [cbn; repeat split; try (intros ? []); cbn; lia|]. split.
    { intros x [<-|[<-|[]]]; [left; exact HAc|right; now left]. }
    split; [intros c' a' b' bt' bf' Heq; inversion Heq; subst; reflexivity|].
    intros objs sp d ne st Hl (H1 & _) Hinv.
    destruct (A_val _ _ _ _ _ _ _ _ c Hinv (or_introl HAc) HAc Hl Hok) as (vc & _ & _ & Hvc & _).
    destruct (node_val _ _ _ _ _ _ _ _ Hinv (or_intror (or_introl eq_refl)) H1) as (v0 & Hv0 & _ & Hs0).
    specialize (Hs0 eq_refl). cbn in Hs0. inversion Hs0; subst v0.
    unfold eval_term, get. rewrite Hvc, Hv0. cbn [of_opt]. rewrite !bind_ret_l.
    apply eutt_Ret. cbn [eval_cond]. change (0 mod 2 ^ bits I64) with 0.
    destruct (vc =? 0); reflexivity.
Qed.

Lemma t_select_sound : trule_sound T_rv PL (PT_legal T_rv) t_select.
Proof.
  intros look next t aux t' A Hf Hc Hlt Hok Ha HPT.
  destruct t; cbn in Hf; try discriminate. inversion Hf; subst; clear Hf.
  specialize (HPT _ _ _ _ _ eq_refl).
  assert (Hc6 : In c [CEq; CNe; CSlt; CSge; CUlt; CUge])
    by (destruct c; cbn in HPT; try discriminate; cbn; tauto).
  assert (HAa : A a) by (apply Ha; now left).
  assert (HAb : A b) by (apply Ha; right; now left).
  split; [exact I|]. split; [intros x Hx; left; apply Ha; exact Hx|].
  split; [intros ? ? ? ? ? Heq; discriminate|].
  intros objs sp d ne st Hl _ Hinv.
  destruct (A_val _ _ _ _ _ _ _ _ a Hinv (or_introl HAa) HAa Hl Hok) as (va & _ & _ & Hva & Hra & Hta & _).
  destruct (A_val _ _ _ _ _ _ _ _ b Hinv (or_introl HAb) HAb Hl Hok) as (vb & _ & _ & Hvb & Hrb & _).
  unfold eval_term, get. cbn [opt_all map]. rewrite Hva, Hvb. cbn [of_opt option_map map].
  rewrite !bind_ret_l. change (br_sem T_rv) with rv_br_sem. unfold u64. cbn [map]. rewrite (br_ok c va vb Hra Hrb Hc6).
  cbn [of_opt]. rewrite bind_ret_l, Hta. reflexivity.
Qed.

(** ** Select *)

Lemma mach_node_ok o args :
  (forall k sx off, rv_ld_spec o = Some (k, sx, off) -> (k <= 8)%nat) ->
  (pure_mach T_rv o = true -> forall xs, List.length xs = List.length args -> rv_op_sem o xs <> None) ->
  node_ok T_rv (mkNode (SMach o) args I64).
Proof. intros H1 H2. split; [reflexivity|split; assumption]. Qed.

Ltac mok :=
  apply mach_node_ok;
  [intros ? ? ? Hld; cbn in Hld; inversion Hld; subst;
     first [lia | match goal with |- context [Instr.msz_bytes ?m] => destruct m; cbn; lia end]
  |intros Hp; try discriminate Hp; intros xs Hxs; destruct xs as [|? [|? [|]]]; cbn in Hxs;
     try discriminate; cbn; discriminate].

Lemma imm_ok o k o' a : sel_binop_imm o k = Some o' ->
  pure_mach T_rv o' = true /\ node_ok T_rv (mkNode (SMach o') [a] I64).
Proof.
  destruct o; cbn [sel_binop_imm]; unfold opt_imm; try destruct (simm12 _); intros H;
    inversion H; subst; (split; [reflexivity|mok]).
Qed.

Lemma binop_ok o a b : pure_mach T_rv (sel_binop o) = true /\
  node_ok T_rv (mkNode (SMach (sel_binop o)) [a; b] I64).
Proof. destruct o; (split; [reflexivity|mok]). Qed.

Lemma sconst_val objs sp (d : rdag) S ne regs (look : nid -> option tnode) (A : nid -> Prop) b k :
  sconst look b = Some k -> inv T_rv objs sp d S ne regs -> S b -> A b ->
  (forall j, A j -> PositiveMap.find j (d_nodes d) = look j) ->
  (forall j nj, A j -> look j = Some nj -> node_ok T_rv nj /\ PL nj) ->
  exists vb, PositiveMap.find b ne = Some vb /\ 0 <= vb < 2 ^ 64 /\ k = sgn 64 vb.
Proof.
  intros Hk Hinv HS HA Hl Hok.
  destruct (A_val _ _ _ _ _ _ _ _ b Hinv HS HA Hl Hok) as (vb & m & Hm & Hvb & Hr & _ & Hmty & Hs).
  exists vb. split; [exact Hvb|split; [exact Hr|]].
  destruct (Hok b m HA Hm) as [Hokm _].
  unfold sconst in Hk. rewrite Hm in Hk.
  destruct m as [op margs mty]; cbn in Hmty; subst mty.
  destruct op as [c|i|r|o|c|kk| | |r|f|o]; try discriminate.
  - inversion Hk; subst; clear Hk. specialize (Hs eq_refl). destruct Hokm as [Hargs _].
    cbn in Hargs; subst margs. unfold sval in Hs. cbn in Hs. inversion Hs. reflexivity.
  - destruct o; try discriminate. inversion Hk; subst; clear Hk. specialize (Hs eq_refl).
    unfold sval in Hs. cbn [n_op n_args] in Hs. destruct (opt_all _) as [vs|]; [|discriminate].
    destruct vs; cbn in Hs; [|discriminate]. inversion Hs. now rewrite <- unsigned_repr_norm.
Qed.

Lemma addr_mode_spec (look : nid -> option tnode) a b k : addr_mode look a = (b, k) ->
  (exists ty, look a = Some (mkNode (SMach (RADDI k)) [b] ty)) \/ (b = a /\ k = 0).
Proof.
  unfold addr_mode. intros H. destruct (look a) as [[op args ty]|]; [|inversion H; auto].
  destruct op; try (inversion H; auto; fail). destruct o; try (inversion H; auto; fail).
  destruct args as [|x [|]]; inversion H; subst; eauto.
Qed.

Lemma addr_val objs sp (d : rdag) S ne regs (look : nid -> option tnode) (A : nid -> Prop) a b k va :
  addr_mode look a = (b, k) -> inv T_rv objs sp d S ne regs -> (forall j, A j -> S j) -> A a ->
  closed T_rv A look ->
  (forall j, A j -> PositiveMap.find j (d_nodes d) = look j) ->
  (forall j nj, A j -> look j = Some nj -> node_ok T_rv nj /\ PL nj) ->
  PositiveMap.find a ne = Some va ->
  exists vb, PositiveMap.find b ne = Some vb /\ unsigned (add (repr vb) (repr k) : i64) = va.
Proof.
  intros Ham Hinv HS HA Hc Hl Hok Hva.
  destruct (A_val _ _ _ _ _ _ _ _ a Hinv (HS a HA) HA Hl Hok) as (va' & m & Hm & Hva' & Hra & _ & _ & Hs).
  rewrite Hva in Hva'. inversion Hva'; subst va'.
  destruct (addr_mode_spec _ _ _ _ Ham) as [[ty Hm']|[-> ->]].
  - assert (HAb : A b) by (eapply Hc; [exact HA|exact Hm'|now left]).
    destruct (A_val _ _ _ _ _ _ _ _ b Hinv (HS b HAb) HAb Hl Hok) as (vb & _ & _ & Hvb & _).
    rewrite Hm' in Hm. inversion Hm; subst m.
    exists vb. split; [exact Hvb|]. specialize (Hs eq_refl).
    unfold sval in Hs. cbn [n_op n_args map opt_all] in Hs. rewrite Hvb in Hs.
    cbn [option_map] in Hs. change (op_sem T_rv) with rv_op_sem in Hs. cbn [rv_op_sem map] in Hs.
    inversion Hs. reflexivity.
  - exists va. split; [exact Hva|]. unfold add.
    rewrite (unsigned_repr_small va), (unsigned_repr_small 0) by first [assumption | split; [lia|reflexivity]].
    rewrite Z.add_0_r. now apply unsigned_repr_small.
Qed.

Lemma addr_A (look : nid -> option tnode) (A : nid -> Prop) a b k :
  addr_mode look a = (b, k) -> A a -> closed T_rv A look -> A b.
Proof.
  intros Ham HA Hc. destruct (addr_mode_spec _ _ _ _ Ham) as [[ty Hm]|[-> ->]]; [|exact HA].
  eapply Hc; [exact HA|exact Hm|now left].
Qed.

Lemma r_select_sound : rule_sound T_rv PL r_select.
Proof.
  intros look next n aux n' A Hf Hc Hlt Hok Ha Hokn HPn.
  pose proof (legal_I64 _ HPn) as Hty. destruct n as [op args ty]. cbn [n_ty] in Hty. subst ty.
  cbn [r_fire r_select n_op n_args n_ty] in Hf, Ha, Hokn.
  destruct op as [c|i|r|o|c|k| | |r|f|o]; try discriminate.
  - (* constant *)
    destruct args; [|discriminate]. inversion Hf; subst; clear Hf.
    apply sound0; [intros x []|mok|reflexivity|exact HPn|intros r; discriminate|intros r; discriminate|].
    intros e fcur objs sp d ne st Hl Hinv.
    rewrite (eval_mach_pure e fcur objs sp d ne st (RLI c) [] I64 [] (norm 64 c) eq_refl eq_refl)
      by (cbn [map rv_op_sem option_map]; f_equal; apply unsigned_repr_norm).
    rewrite (eval_const_node T_rv). reflexivity.
  - (* binary operation *)
    destruct args as [|a [|b [|]]]; try discriminate.
    assert (HAa : A a) by (apply Ha; now left).
    assert (HAb : A b) by (apply Ha; right; now left).
    assert (Hfb : sound_at T_rv PL look next (mkNode (SBin o) [a; b] I64) []
                    (mkNode (SMach (sel_binop o)) [a; b] I64) A).
    { destruct (binop_ok o a b) as [Hp Hnok].
      apply sound0; [intros x [<-|[<-|[]]]; auto|exact Hnok|reflexivity|exact HPn
                    |intros r; discriminate|intros r; discriminate|].
      intros e fcur objs sp d ne st Hl Hinv.
      destruct (A_val _ _ _ _ _ _ _ _ a Hinv (or_introl HAa) HAa Hl Hok) as (va & _ & _ & Hva & Hra & _).
      destruct (A_val _ _ _ _ _ _ _ _ b Hinv (or_introl HAb) HAb Hl Hok) as (vb & _ & _ & Hvb & Hrb & _).
      rewrite (eval_mach_pure e fcur objs sp d ne st _ [a; b] I64 [va; vb] (eval_bin o 64 va vb) Hp).
      - rewrite (eval_bin_node T_rv _ _ _ _ _ _ _ _ _ _ _ _ _ Hva Hvb). reflexivity.
      - cbn [opt_all map]. now rewrite Hva, Hvb.
      - now apply sel_binop_ok. }
    destruct (sconst look b) as [kk|] eqn:Ek; cbn [option_map] in Hf.
    + destruct (sel_binop_imm o kk) as [o'|] eqn:Eo; inversion Hf; subst; clear Hf; [|exact Hfb].
      destruct (imm_ok _ _ _ a Eo) as [Hp Hnok].
      apply sound0; [intros x [<-|[]]; auto|exact Hnok|reflexivity|exact HPn
                    |intros r; discriminate|intros r; discriminate|].
      intros e fcur objs sp d ne st Hl Hinv.
      destruct (A_val _ _ _ _ _ _ _ _ a Hinv (or_introl HAa) HAa Hl Hok) as (va & _ & _ & Hva & Hra & _).
      destruct (sconst_val _ _ _ _ _ _ _ _ _ _ Ek Hinv (or_introl HAb) HAb Hl Hok) as (vb & Hvb & Hrb & Hk).
      rewrite (eval_mach_pure e fcur objs sp d ne st _ [a] I64 [va] (eval_bin o 64 va vb) Hp).
      * rewrite (eval_bin_node T_rv _ _ _ _ _ _ _ _ _ _ _ _ _ Hva Hvb). reflexivity.
      * cbn [opt_all map]. now rewrite Hva.
      * eapply sel_imm_ok; eauto.
    + inversion Hf; subst; clear Hf. exact Hfb.
  - (* comparison *)
    destruct args as [|a [|b [|]]]; try discriminate.
    assert (HAa : A a) by (apply Ha; now left).
    assert (HAb : A b) by (apply Ha; right; now left).
    destruct c; try discriminate;
      destruct (sconst look b) as [kk|] eqn:Ek; try destruct (simm12 kk);
      inversion Hf; subst; clear Hf.
    all: apply sound0; [cbn; intuition (subst; auto)|mok|reflexivity|exact HPn
                       |intros r; discriminate|intros r; discriminate|].
    all: intros e fcur objs sp d ne st Hl Hinv.
    all: destruct (A_val _ _ _ _ _ _ _ _ a Hinv (or_introl HAa) HAa Hl Hok) as (va & _ & _ & Hva & Hra & Hta & _).
    all: destruct (A_val _ _ _ _ _ _ _ _ b Hinv (or_introl HAb) HAb Hl Hok) as (vb & _ & _ & Hvb & Hrb & _).
    all: try (destruct (sconst_val _ _ _ _ _ _ _ _ _ _ Ek Hinv (or_introl HAb) HAb Hl Hok)
                as (vb' & Hvb' & _ & Hk); rewrite Hvb in Hvb'; inversion Hvb'; subst vb' kk).
    all: rewrite (eval_setcc_node _ _ _ _ _ _ _ _ _ _ _ _ _ Hva Hvb), Hta.
    all: erewrite eval_mach_pure; [reflexivity|reflexivity|cbn [opt_all map]; rewrite ?Hva, ?Hvb; reflexivity|].
    all: cbn [map rv_op_sem option_map]; f_equal; unfold u64; rewrite b64_u.
    all: rewrite ?lt_spec, ?ltu_spec, ?(sr_sgn vb), ?(ur_sgn vb) by assumption; arith_in va vb; reflexivity.
  - (* load *)
    destruct args as [|a [|]]; try discriminate.
    assert (HAa : A a) by (apply Ha; now left).
    destruct (addr_mode look a) as [b kk] eqn:Eam. inversion Hf; subst; clear Hf.
    apply sound0; [intros x [<-|[]]; eapply addr_A; eauto|mok|reflexivity|exact HPn
                  |intros r; discriminate|intros r; discriminate|].
    intros e fcur objs sp d ne st Hl Hinv.
    destruct (A_val _ _ _ _ _ _ _ _ a Hinv (or_introl HAa) HAa Hl Hok) as (va & _ & _ & Hva & _).
    destruct (addr_val _ _ _ _ _ _ _ _ _ _ _ _ Eam Hinv (fun j Hj => or_introl Hj) HAa Hc Hl Hok Hva)
      as (vb & Hvb & Hadd).
    rewrite (eval_rld_node _ _ _ _ _ _ _ _ _ _ _ _ Hvb), (eval_load_node _ _ _ _ _ _ _ _ _ _ _ Hva), Hadd, msz_of_bytes.
    reflexivity.
  - (* store *)
    destruct args as [|v [|a [|]]]; try discriminate.
    assert (HAv : A v) by (apply Ha; now left).
    assert (HAa : A a) by (apply Ha; right; now left).
    destruct (addr_mode look a) as [b kk] eqn:Eam. inversion Hf; subst; clear Hf.
    apply sound0; [intros x [<-|[<-|[]]]; [auto|eapply addr_A; eauto]|mok|reflexivity|exact HPn
                  |intros r; discriminate|intros r; discriminate|].
    intros e fcur objs sp d ne st Hl Hinv.
    destruct (A_val _ _ _ _ _ _ _ _ v Hinv (or_introl HAv) HAv Hl Hok) as (vv & _ & _ & Hvv & _ & Htv & _).
    destruct (A_val _ _ _ _ _ _ _ _ a Hinv (or_introl HAa) HAa Hl Hok) as (va & _ & _ & Hva & _).
    destruct (addr_val _ _ _ _ _ _ _ _ _ _ _ _ Eam Hinv (fun j Hj => or_introl Hj) HAa Hc Hl Hok Hva)
      as (vb & Hvb & Hadd).
    rewrite (eval_rsd_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hvv Hvb),
            (eval_store_node _ _ _ _ _ _ _ _ _ _ _ _ _ Hvv Hva), Hadd, msz_of_bytes.
    reflexivity.
Qed.

(** ** The target obligations *)

Ltac xr_disj :=
  let r := fresh "r" in let n := fresh "n" in let m := fresh "m" in
  intros r Hr1 Hr2;
  apply in_map_iff in Hr1 as (n & <- & Hn); apply in_map_iff in Hr2 as (m & Hm & Hm');
  apply (f_equal rnum) in Hm; cbn in Hn, Hm';
  repeat destruct Hn as [<-|Hn]; try contradiction;
  repeat destruct Hm' as [<-|Hm']; try contradiction; cbn in Hm; discriminate.

Definition rv_target_proofs : TargetProofs T_rv.
Proof.
  split.
  - constructor; [exact r_setcc_sound|constructor].
  - constructor; [exact r_select_sound|constructor].
  - exact t_brcond_sound.
  - exact t_select_sound.
  - apply (NoDup_map_inv rnum). cbn. repeat constructor; cbn; intuition discriminate.
  - intros r Hr. exact Hr.
  - change (alloc_regs T_rv) with (map xr [8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%N).
    change (arg_regs T_rv) with (map xr [10; 11; 12; 13; 14; 15; 16; 17]%N). xr_disj.
  - change (callee_saved T_rv) with (map xr [8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%N).
    change (special_regs T_rv) with (map xr [2; 1; 0; 5; 6; 7]%N). xr_disj.
  - change (arg_regs T_rv) with (map xr [10; 11; 12; 13; 14; 15; 16; 17]%N).
    change (special_regs T_rv) with (map xr [2; 1; 0; 5; 6; 7]%N). xr_disj.
  - apply (NoDup_map_inv rnum). cbn. repeat constructor; cbn; intuition discriminate.
  - intros o c H. destruct o; cbn in H; inversion H; reflexivity.
  - reflexivity.
  - intros c o x H. cbn in H. unfold rv_mk_addi, opt_imm in H. destruct (simm12 c); inversion H. reflexivity.
  - reflexivity.
  - intros c o H. cbn in H. unfold rv_mk_ld, opt_imm in H. destruct (simm12 c); inversion H. reflexivity.
  - intros c o H. cbn in H. unfold rv_mk_sd, opt_imm in H. destruct (simm12 c); inversion H. reflexivity.
  - reflexivity.
  - apply (NoDup_map_inv rnum). cbn. repeat constructor; cbn; intuition discriminate.
  - intros H. apply (in_map rnum) in H. vm_compute in H. intuition discriminate.
  - intros H. apply (in_map rnum) in H. vm_compute in H. intuition discriminate.
  - intros o n sx off H. destruct o; cbn in H; try discriminate.
    injection H as <- <- _. split; [reflexivity|]. match goal with m : Instr.msz |- _ => destruct m end; cbn; lia.
  - intros o n off H. destruct o; cbn in H; try discriminate.
    injection H as <- _. match goal with m : Instr.msz |- _ => destruct m end; cbn; lia.
Qed.

(** ** [li_seq] succeeds on every signed 64-bit constant *)

Lemma li_seq_eq T fuel c d : li_seq T fuel c d =
  if (-2048 <=? c) && (c <? 2048) then (do i <- addi T c d (zero T); OK [i]) else
  match fuel with
  | O => Error "li: constant too large"
  | S fuel =>
      do hi <- li_seq T fuel (c / 2048) d;
      do lo <- addi T (c mod 2048) d d;
      OK (hi ++ [MOp (mk_slli T 11) d [d]; lo])
  end.
Proof. destruct fuel; reflexivity. Qed.

(** Fuel 7 suffices for every signed 64-bit constant (each step consumes 11 bits). *)
Lemma rv_li_seq_ok fuel : forall c d, -2048 * 2048 ^ Z.of_nat fuel <= c < 2048 * 2048 ^ Z.of_nat fuel ->
  exists l, li_seq T_rv fuel c d = OK l.
Proof.
  assert (Hadd : forall c d s, -2048 <= c < 2048 -> exists i, addi T_rv c d s = OK i).
  { intros c d s Hc. unfold addi. cbn. unfold rv_mk_addi, opt_imm, simm12.
    replace ((-2048 <=? c) && (c <=? 2047))%bool with true by (symmetry; apply andb_true_intro; split; apply Z.leb_le; lia).
    eauto. }
  induction fuel as [|fuel IH]; intros c d Hc; rewrite li_seq_eq;
    destruct ((-2048 <=? c) && (c <? 2048)) eqn:Ec.
  1, 3: rewrite andb_true_iff, Z.leb_le, Z.ltb_lt in Ec; destruct (Hadd c d (zero T_rv) Ec) as (i & ->); eauto.
  - exfalso. rewrite andb_false_iff, Z.leb_gt, Z.ltb_ge in Ec. cbn in Hc. lia.
  - destruct (IH (c / 2048) d) as (hi & ->).
    { rewrite Nat2Z.inj_succ, Z.pow_succ_r in Hc by lia. split.
      - apply Z.div_le_lower_bound; lia.
      - apply Z.div_lt_upper_bound; lia. }
    destruct (Hadd (c mod 2048) d d) as (lo & ->); [pose proof (Z.mod_pos_bound c 2048); lia|].
    cbn. eauto.
Qed.

Corollary rv_li_seq_7 c d : -2 ^ 63 <= c < 2 ^ 63 -> exists l, li_seq T_rv 7 c d = OK l.
Proof. intros H. apply rv_li_seq_ok. cbn. lia. Qed.
