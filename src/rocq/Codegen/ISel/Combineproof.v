(** * Soundness of the target-independent combines ([ISel/Combine.v]). *)

From Stdlib Require Import ZArith List String Bool PArith Lia.
From Stdlib Require Import FSets.FMapPositive.
From ITree Require Import ITree Eq.
From Vellvm Require Import Numeric.Integers.
From Vellvm.Codegen Require Import Sem.Events Sem.Word Sem.CMem Sem.FunSem IR.SDag IR.SDagSem
  ISel.Rewrite ISel.Combine Target.Desc Target.Proofs ISel.Rewriteproof.
Import ListNotations ITreeNotations.
Local Open Scope itree_scope.
Open Scope Z_scope.

(** ** Arithmetic *)

Lemma norm_small w x : 0 <= x < 2 ^ w -> norm w x = x.
Proof. intros. unfold norm. now apply Z.mod_small. Qed.

Lemma norm_sgn w x : 0 <= w -> norm w (sgn w x) = norm w x.
Proof.
  intros Hw. unfold norm, sgn. destruct (x <? 2 ^ (w - 1)); [reflexivity|].
  replace (x - 2 ^ w) with (x + (-1) * 2 ^ w) by ring. apply Z.mod_add.
  pose proof (Z.pow_pos_nonneg 2 w). lia.
Qed.

Lemma mvt_eqb_eq a b : mvt_eqb a b = true -> a = b.
Proof. destruct a, b; cbn; congruence. Qed.

Lemma pow_bits_pos t : 0 < 2 ^ bits t.
Proof. apply Z.pow_pos_nonneg; [lia|apply bits_nonneg]. Qed.

Section Combine.
  Context (T : TargetData) (P : snode (opc T) -> Prop)
    (P_ty : forall n m, n_ty m = n_ty n -> P n -> P m).
  Abbreviation node := (snode (opc T)).
  Abbreviation dag := (sdag (opc T)).

  (** The conclusion of [rule_sound]. *)
  Definition sound_at look next (n : node) aux (n' : node) (A : nid -> Prop) : Prop :=
    aux_ok T P A next aux /\
    (forall a, In a (n_args n') -> A a \/ In a (aux_ids next (List.length aux))) /\
    node_ok T n' /\ P n' /\ n_ty n' = n_ty n /\
    (forall r, n_op n' = SCopyFromReg r -> n' = n \/ exists j, A j /\ look j = Some n') /\
    (forall r, n_op n' = SCopyToReg r -> n' = n) /\
    (forall e fcur objs sp (d : dag) ne st,
       (forall j, A j -> PositiveMap.find j (d_nodes d) = look j) ->
       aux_at T (fun j => PositiveMap.find j (d_nodes d)) next aux ->
       inv T objs sp d (fun j => A j \/ In j (aux_ids next (List.length aux))) ne (s_regs st) ->
       eval_node T e fcur objs sp d ne st n' ≈ eval_node T e fcur objs sp d ne st n).

  (** ** Node values *)

  Lemma eval_pure_node e fcur objs sp (d : dag) ne st (n : node) vs v :
    is_pureop n = true \/ (exists c, n_op n = SConst c) ->
    opt_all (map (fun a => PositiveMap.find a ne) (n_args n)) = Some vs ->
    sd_pure (first_ty T d n) n vs = Some v ->
    eval_node T e fcur objs sp d ne st n ≈ Ret (v, st).
  Proof.
    intros Hp Hvs Hv. apply eval_stable_ret.
    - destruct Hp as [Hp|[c Hc]]; destruct n as [[] ? ?]; cbn in *; congruence.
    - unfold sval. rewrite Hvs, <- Hv.
      destruct Hp as [Hp|[c Hc]]; destruct n as [[] ? ?]; cbn in *; try congruence; reflexivity.
  Qed.

  Lemma eval_bin_node e fcur objs sp (d : dag) ne st o x y ty vx vy :
    PositiveMap.find x ne = Some vx -> PositiveMap.find y ne = Some vy ->
    eval_node T e fcur objs sp d ne st (mkNode (SBin o) [x; y] ty)
    ≈ Ret (eval_bin o (bits ty) vx vy, st).
  Proof.
    intros Hx Hy. apply (eval_pure_node _ _ _ _ _ _ _ _ [vx; vy]); [now left| |reflexivity].
    cbn. now rewrite Hx, Hy.
  Qed.

  Lemma eval_const_node e fcur objs sp (d : dag) ne st c ty :
    eval_node T e fcur objs sp d ne st (mkNode (SConst c) [] ty) ≈ Ret (norm (bits ty) c, st).
  Proof. apply (eval_pure_node _ _ _ _ _ _ _ _ []); [right; eauto|reflexivity|reflexivity]. Qed.

  Lemma eval_cast_node e fcur objs sp (d : dag) ne st k x ty vx :
    PositiveMap.find x ne = Some vx ->
    eval_node T e fcur objs sp d ne st (mkNode (SCast k) [x] ty)
    ≈ Ret (eval_cast k (bits (node_ty T d x)) (bits ty) vx, st).
  Proof.
    intros Hx. apply (eval_pure_node _ _ _ _ _ _ _ _ [vx]); [now left| |reflexivity].
    cbn. now rewrite Hx.
  Qed.

  Lemma const_val objs sp (d : dag) S ne regs look y c :
    inv T objs sp d S ne regs -> S y -> PositiveMap.find y (d_nodes d) = look y ->
    (forall nj, look y = Some nj -> node_ok T nj) ->
    const_of look y = Some c -> PositiveMap.find y ne = Some c.
  Proof.
    intros Hinv Hy Hl Hok Hc. unfold const_of in Hc.
    destruct (look y) as [[op args ty]|] eqn:E; try discriminate.
    destruct op; try discriminate. inversion Hc; subst.
    destruct (Hinv y Hy) as (ny & v & Hf & Hv & _ & Hs). rewrite Hl in Hf. inversion Hf; subst.
    destruct (Hok _ eq_refl) as [Ha Hr]. cbn in Ha, Hr. subst args.
    rewrite Hv. f_equal. specialize (Hs eq_refl). unfold sval in Hs. cbn in Hs.
    inversion Hs. now rewrite norm_small.
  Qed.

  Lemma consts_vals objs sp (d : dag) S ne regs look args : forall cs,
    inv T objs sp d S ne regs -> (forall a, In a args -> S a) ->
    (forall a, In a args -> PositiveMap.find a (d_nodes d) = look a) ->
    (forall a nj, In a args -> look a = Some nj -> node_ok T nj) ->
    opt_all (map (const_of look) args) = Some cs ->
    opt_all (map (fun a => PositiveMap.find a ne) args) = Some cs.
  Proof.
    induction args as [|a args IH]; cbn; intros cs Hinv HS Hl Hok Hcs; [exact Hcs|].
    destruct (const_of look a) as [c|] eqn:Ec; [|discriminate].
    destruct (opt_all (map (const_of look) args)) as [cs'|] eqn:E; [|discriminate].
    cbn in Hcs. inversion Hcs; subst.
    rewrite (const_val objs sp d S ne regs look a c Hinv (HS a (or_introl eq_refl))
               (Hl a (or_introl eq_refl)) (fun nj => Hok a nj (or_introl eq_refl)) Ec).
    rewrite (IH cs' Hinv); [reflexivity| | | |reflexivity].
    - intros a' Hin. apply HS. now right.
    - intros a' Hin. apply Hl. now right.
    - intros a' nj Hin. apply Hok. now right.
  Qed.

  Lemma dupable_stable (n : node) : dupable n = true -> stable T n = true.
  Proof. destruct n as [[] ? ?]; cbn; congruence. Qed.

  Lemma copy_of_spec look (n : node) x aux n' : copy_of look n x = Some (aux, n') ->
    aux = [] /\ look x = Some n' /\ dupable n' = true /\ n_ty n' = n_ty n.
  Proof.
    unfold copy_of. destruct (look x) as [nx|]; [|discriminate].
    destruct (dupable nx) eqn:Hd; [|discriminate]. destruct (mvt_eqb _ _) eqn:Ht; [|discriminate].
    cbn. intros H; inversion H; subst. auto using mvt_eqb_eq.
  Qed.

  (** ** Generic shapes of results *)

  Lemma copy_sound look next (n : node) x n' (A : nid -> Prop) :
    look x = Some n' -> dupable n' = true -> n_ty n' = n_ty n -> A x ->
    closed T A look -> (forall j nj, A j -> look j = Some nj -> node_ok T nj /\ P nj) ->
    (forall e fcur objs sp (d : dag) ne st vx,
       (forall j, A j -> PositiveMap.find j (d_nodes d) = look j) ->
       inv T objs sp d (fun j => A j \/ False) ne (s_regs st) ->
       PositiveMap.find x ne = Some vx -> 0 <= vx < 2 ^ bits (n_ty n) ->
       eval_node T e fcur objs sp d ne st n ≈ Ret (vx, st)) ->
    sound_at look next n [] n' A.
  Proof.
    intros Hx Hd Hty HA Hc Hok Hsem.
    destruct (Hok x n' HA Hx) as [Hokn' HPn'].
    split; [exact I|split; [|split; [exact Hokn'|split; [exact HPn'|split; [exact Hty|split; [|split]]]]]].
    - intros a Ha. left. eapply Hc; eauto.
    - intros r _. right. eauto.
    - intros r Hr. destruct n' as [[] ? ?]; cbn in *; discriminate.
    - intros e fcur objs sp d ne st Hl _ Hinv.
      destruct (Hinv x (or_introl HA)) as (nx & vx & Hf & Hv & Hr & Hs).
      rewrite Hl, Hx in Hf by auto. inversion Hf; subst nx.
      rewrite (Hsem e fcur objs sp d ne st vx Hl Hinv Hv) by (rewrite <- Hty; exact Hr).
      apply eval_stable_ret; [apply dupable_stable, Hd|]. apply Hs, dupable_stable, Hd.
  Qed.

  Lemma const_sound look next (n : node) c (A : nid -> Prop) :
    0 <= c < 2 ^ bits (n_ty n) -> P n ->
    (forall e fcur objs sp (d : dag) ne st,
       (forall j, A j -> PositiveMap.find j (d_nodes d) = look j) ->
       inv T objs sp d (fun j => A j \/ False) ne (s_regs st) ->
       eval_node T e fcur objs sp d ne st n ≈ Ret (c, st)) ->
    sound_at look next n [] (mkNode (SConst c) [] (n_ty n)) A.
  Proof.
    intros Hc HP Hsem.
    split; [exact I|split; [|split; [|split; [|split; [reflexivity|split; [|split]]]]]].
    - intros a [].
    - split; [reflexivity|exact Hc].
    - eapply P_ty; [|exact HP]. reflexivity.
    - intros r Hr; discriminate.
    - intros r Hr; discriminate.
    - intros e fcur objs sp d ne st Hl _ Hinv.
      rewrite (Hsem e fcur objs sp d ne st Hl Hinv), eval_const_node, norm_small by exact Hc.
      reflexivity.
  Qed.

  (** ** The rules *)

  Lemma pureop_range tya (n : node) vs v :
    is_pureop n = true -> sd_pure tya n vs = Some v -> 0 <= v < 2 ^ bits (n_ty n).
  Proof.
    destruct n as [[] args ty]; cbn; try discriminate; intros _ H;
      repeat (destruct vs as [|? vs]; try discriminate); inversion H; subst.
    - apply norm_range, bits_nonneg.
    - apply b2z_range.
    - destruct k; apply norm_range, bits_nonneg.
  Qed.

  Lemma r_fold_sound : rule_sound T P r_fold.
  Proof.
    intros look next n aux n' A Hf Hc Hlt Hok Ha Hokn HPn. cbn in Hf.
    destruct (is_pureop n) eqn:Hp; [|discriminate].
    destruct (opt_all (map (const_of look) (n_args n))) as [cs|] eqn:Hcs; [|discriminate].
    match type of Hf with context [sd_pure ?t n cs] =>
      destruct (sd_pure t n cs) as [v|] eqn:Hv; [|discriminate]; set (tya := t) in Hv end.
    inversion Hf; subst; clear Hf.
    apply const_sound; [eapply pureop_range; eauto|exact HPn|].
    intros e fcur objs sp d ne st Hl Hinv.
    apply (eval_pure_node _ _ _ _ _ _ _ _ cs); [now left| |].
    - eapply consts_vals; [exact Hinv| | | |exact Hcs].
      + intros a Hin. left. auto.
      + intros a Hin. apply Hl, Ha, Hin.
      + intros a nj Hin Hj. apply (Hok a nj); auto.
    - rewrite <- Hv. unfold first_ty, tya. destruct (n_args n) as [|a args] eqn:E; [reflexivity|].
      unfold node_ty. rewrite Hl by (apply Ha; now left). reflexivity.
  Qed.

  Lemma bin_zero_r o w x : 1 <= w -> 0 <= x < 2 ^ w ->
    o <> SMul -> o <> SAnd -> eval_bin o w x 0 = x.
  Proof.
    intros Hw Hx Hm Ha. unfold eval_bin.
    rewrite Z.mod_0_l by lia.
    destruct o; try congruence.
    - now rewrite Z.add_0_r, norm_small.
    - now rewrite Z.sub_0_r, norm_small.
    - now rewrite Z.lor_0_r, norm_small.
    - now rewrite Z.lxor_0_r, norm_small.
    - now rewrite Z.shiftl_0_r, norm_small.
    - now rewrite Z.shiftr_0_r, norm_small.
    - rewrite Z.shiftr_0_r, norm_sgn by lia. now apply norm_small.
  Qed.

  Lemma sval_01 objs sp (d : dag) ne regs c xa t v :
    sval T objs sp d ne regs (mkNode (SSetcc c) xa t) = Some v -> v = 0 \/ v = 1.
  Proof.
    unfold sval. cbn [n_args n_op]. destruct (opt_all _) as [vs|]; [|discriminate].
    destruct vs as [|? [|? [|]]]; cbn; try discriminate.
    intros H; inversion H; subst. unfold b2z. destruct (eval_cond _ _ _ _); auto.
  Qed.

  Lemma r_ident_sound : rule_sound T P r_ident.
  Proof.
    intros look next n aux n' A Hf Hc Hlt Hok Ha Hokn HPn.
    destruct n as [op args ty]. cbn [r_fire r_ident n_op n_args n_ty] in Hf, Ha, Hokn |- *.
    destruct op; try discriminate.
    - destruct args as [|x [|y [|]]]; try discriminate.
      assert (HAx : A x) by (apply Ha; now left).
      assert (HAy : A y) by (apply Ha; right; now left).
      destruct (const_of look y) as [cy|] eqn:Ey; [|destruct o; discriminate].
      assert (Hvy : forall objs sp (d : dag) ne regs,
                inv T objs sp d (fun j => A j \/ False) ne regs ->
                (forall j, A j -> PositiveMap.find j (d_nodes d) = look j) ->
                PositiveMap.find y ne = Some cy).
      { intros objs sp d ne regs Hinv Hl. eapply const_val; [exact Hinv|now left|now apply Hl| |exact Ey].
        intros nj Hj. apply (Hok y nj HAy Hj). }
      destruct o; destruct cy as [|[p|p|]|p]; cbn in Hf; try discriminate.
      all: try (apply copy_of_spec in Hf as (-> & Hx & Hd & Hty);
                apply (copy_sound look next _ x n' A Hx Hd Hty HAx Hc Hok);
                intros e fcur objs sp d ne st vx Hl Hinv Hvx Hr;
                rewrite (eval_bin_node e fcur objs sp d ne st _ x y _ vx _ Hvx (Hvy _ _ _ _ _ Hinv Hl));
                apply eutt_Ret; f_equal; cbn [n_ty] in Hr;
                pose proof (bits_ge1 ty)).
      all: try (rewrite bin_zero_r by (auto; discriminate); reflexivity).
      + (* x * 0 *) inversion Hf; subst. apply (const_sound look next (mkNode (SBin _) [x; y] ty) 0 A); [cbn; pose proof (pow_bits_pos ty); lia|exact HPn|].
        intros e fcur objs sp d ne st Hl Hinv.
        destruct (Hinv x (or_introl HAx)) as (nx & vx & _ & Hvx & _).
        rewrite (eval_bin_node e fcur objs sp d ne st _ x y _ vx _ Hvx (Hvy _ _ _ _ _ Hinv Hl)).
        apply eutt_Ret. f_equal. unfold eval_bin, norm. now rewrite Z.mul_0_r.
      + (* x * 1 *) unfold eval_bin. now rewrite Z.mul_1_r, norm_small.
      + (* x & 0 *) inversion Hf; subst. apply (const_sound look next (mkNode (SBin _) [x; y] ty) 0 A); [cbn; pose proof (pow_bits_pos ty); lia|exact HPn|].
        intros e fcur objs sp d ne st Hl Hinv.
        destruct (Hinv x (or_introl HAx)) as (nx & vx & _ & Hvx & _).
        rewrite (eval_bin_node e fcur objs sp d ne st _ x y _ vx _ Hvx (Hvy _ _ _ _ _ Hinv Hl)).
        apply eutt_Ret. f_equal. unfold eval_bin, norm. now rewrite Z.land_0_r.
      + (* setcc & 1 *)
        destruct (look x) as [[xop xa xt]|] eqn:Ex; try discriminate.
        destruct xop; try discriminate. inversion Hf; subst; clear Hf.
        destruct (Hok x _ HAx Ex) as [Hokx _]. cbn in Hokx.
        split; [exact I|split; [|split; [exact Hokx|split; [|split; [reflexivity|split; [|split]]]]]].
        * intros a Hin. left. eapply Hc; [exact HAx|exact Ex|exact Hin].
        * eapply P_ty; [|exact HPn]. reflexivity.
        * intros r Hr; discriminate.
        * intros r Hr; discriminate.
        * intros e fcur objs sp d ne st Hl _ Hinv.
          destruct (Hinv x (or_introl HAx)) as (nx & vx & Hfx & Hvx & _ & Hs).
          rewrite Hl, Ex in Hfx by exact HAx. inversion Hfx; subst nx.
          specialize (Hs eq_refl).
          rewrite (eval_bin_node e fcur objs sp d ne st _ x y _ vx _ Hvx (Hvy _ _ _ _ _ Hinv Hl)).
          replace (eval_bin SAnd (bits ty) vx 1) with vx.
          2: { destruct (sval_01 _ _ _ _ _ _ _ _ _ Hs) as [-> | ->]; unfold eval_bin; symmetry.
               - rewrite norm_small by (pose proof (pow_bits_pos ty); cbn; lia). reflexivity.
               - pose proof (bits_ge1 ty).
                 assert (2 <= 2 ^ bits ty) by (apply (Z.pow_le_mono_r 2 1); lia).
                 rewrite norm_small by (cbn; lia). reflexivity. }
          apply eval_stable_ret; [reflexivity|]. rewrite <- Hs. reflexivity.
    - (* cast of the same type *)
      destruct args as [|x [|]]; try discriminate.
      assert (HAx : A x) by (apply Ha; now left).
      destruct (look x) as [nx|] eqn:Ex; [|discriminate].
      destruct (mvt_eqb (n_ty nx) ty) eqn:Et; [|discriminate].
      apply copy_of_spec in Hf as (-> & Hx & Hd & Hty).
      apply (copy_sound look next _ x n' A Hx Hd Hty HAx Hc Hok).
      intros e fcur objs sp d ne st vx Hl Hinv Hvx Hr. cbn [n_ty] in Hr.
      rewrite (eval_cast_node e fcur objs sp d ne st k x ty vx Hvx).
      unfold node_ty. rewrite Hl, Ex by exact HAx. apply mvt_eqb_eq in Et. subst ty.
      apply eutt_Ret. f_equal. pose proof (bits_ge1 (n_ty nx)).
      destruct k; cbn; rewrite ?norm_sgn by lia; now apply norm_small.
  Qed.

  Lemma r_commute_sound : rule_sound T P r_commute.
  Proof.
    intros look next n aux n' A Hf Hc Hlt Hok Ha Hokn HPn.
    destruct n as [op args ty]. cbn [r_fire r_commute n_op n_args n_ty] in Hf, Ha, Hokn |- *.
    destruct op; try discriminate.
    destruct o; try discriminate; destruct args as [|x [|y [|]]]; try discriminate;
      destruct (const_of look x), (const_of look y); try discriminate;
      inversion Hf; subst; clear Hf.
    all: split; [exact I|split; [|split; [exact Hokn|split; [|split; [reflexivity|split; [|split]]]]]].
    all: try (intros a [<-|[<-|[]]]; left; apply Ha; cbn; auto).
    all: try (eapply P_ty; [|exact HPn]; reflexivity).
    all: try (intros r Hr; discriminate).
    all: intros e fcur objs sp d ne st Hl _ Hinv.
    all: destruct (Hinv x (or_introl (Ha x (or_introl eq_refl)))) as (nx & vx & _ & Hvx & _).
    all: destruct (Hinv y (or_introl (Ha y (or_intror (or_introl eq_refl))))) as (ny & vy & _ & Hvy & _).
    all: rewrite (eval_bin_node e fcur objs sp d ne st _ y x _ vy vx Hvy Hvx),
                 (eval_bin_node e fcur objs sp d ne st _ x y _ vx vy Hvx Hvy).
    all: apply eutt_Ret; f_equal; unfold eval_bin.
    - now rewrite Z.add_comm.
    - now rewrite Z.mul_comm.
    - now rewrite Z.land_comm.
    - now rewrite Z.lor_comm.
    - now rewrite Z.lxor_comm.
  Qed.

  Theorem combine_rules_sound : Forall (rule_sound T P) combine_rules.
  Proof.
    constructor; [apply r_fold_sound|constructor; [apply r_ident_sound|constructor; [apply r_commute_sound|constructor]]].
  Qed.
End Combine.

Lemma no_trule_sound T P PT : trule_sound T P PT no_trule.
Proof. intros look next t aux t' A Hf. discriminate. Qed.

(** Combine is correct under any type-determined node invariant. *)
Theorem combine_correct T P PT (d : sdag (opc T)) :
  (forall n m, n_ty m = n_ty n -> P n -> P m) -> dag_wf T P PT d ->
  dag_wf T P PT (combine (pure_mach T) d) /\
  (forall e fcur objs sp st, regs_ok T d (s_regs st) ->
     dag_tree T e fcur objs sp (combine (pure_mach T) d) st ≈ dag_tree T e fcur objs sp d st).
Proof.
  intros HP Hwf. apply rewrite_correct; auto using combine_rules_sound, no_trule_sound.
Qed.
