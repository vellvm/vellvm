(** * Correctness of frame lowering (pass 16, plan P14). *)

From Stdlib Require Import ZArith String List Bool PArith Lia.
From Stdlib Require Import FSets.FMapPositive.
From ITree Require Import ITree Eq HeterogeneousRelations.
From Vellvm Require Import Utils.rutt_cutoff Numeric.Integers Numeric.Rocqlib.
From Vellvm.Codegen Require Import Lib.Res Lib.Refine Sem.Events Sem.Word Sem.CMem Sem.FunSem
  IR.MIR IR.MAbi Target.Desc Machine.Frame Machine.CallConvproof.
Import ListNotations ITreeNotations.
Local Open Scope itree_scope.
Open Scope Z_scope.

(** ** Bytes and accessibility of [cmem]. *)
Definition zb : i8 := repr 0.
Definition inr8 (a : Z) (n : nat) (b : Z) : bool := (a <=? b) && (b <? a + Z.of_nat n).

Lemma inr8_spec a n b : inr8 a n b = true <-> a <= b < a + Z.of_nat n.
Proof. unfold inr8. rewrite andb_true_iff, Z.leb_le, Z.ltb_lt. tauto. Qed.

Lemma inr8_false a n b : inr8 a n b = false <-> ~ (a <= b < a + Z.of_nat n).
Proof. rewrite <- inr8_spec. destruct (inr8 a n b); split; congruence. Qed.

Lemma zkey_inj a b : zkey a = zkey b -> a = b.
Proof. destruct a, b; cbn; intros H; try discriminate; inversion H; auto. Qed.

Lemma find_poke_bytes l : forall bs a b,
  PositiveMap.find (zkey b) (poke_bytes bs a l) =
  if inr8 a (length l) b then nth_error l (Z.to_nat (b - a)) else PositiveMap.find (zkey b) bs.
Proof.
  induction l as [|x l IH]; intros bs a b; cbn [poke_bytes length].
  - destruct (inr8 a 0 b) eqn:E; auto. apply inr8_spec in E. lia.
  - rewrite IH. destruct (inr8 (a + 1) (length l) b) eqn:E1.
    + apply inr8_spec in E1. replace (inr8 a (S (length l)) b) with true by (symmetry; apply inr8_spec; lia).
      replace (Z.to_nat (b - a)) with (S (Z.to_nat (b - (a + 1)))) by lia. reflexivity.
    + apply inr8_false in E1. destruct (Z.eq_dec b a) as [->|Hne].
      * rewrite PositiveMap.gss. replace (inr8 a (S (length l)) a) with true by (symmetry; apply inr8_spec; lia).
        rewrite Z.sub_diag. reflexivity.
      * rewrite PositiveMap.gso by (intros H; apply zkey_inj in H; auto).
        replace (inr8 a (S (length l)) b) with false by (symmetry; apply inr8_false; lia). reflexivity.
Qed.

Lemma byte_poke_out m a n x b : ~ (a <= b < a + Z.of_nat n) -> byte_at (poke m a n x) b = byte_at m b.
Proof.
  intros H. unfold byte_at, poke. cbn [cm_bytes]. rewrite find_poke_bytes, encode_le_length.
  replace (inr8 a n b) with false by (symmetry; apply inr8_false; auto). reflexivity.
Qed.

Lemma byte_poke_in m a n x b : a <= b < a + Z.of_nat n ->
  byte_at (poke m a n x) b = nth (Z.to_nat (b - a)) (encode_le n x) zb.
Proof.
  intros H. unfold byte_at, poke. cbn [cm_bytes]. rewrite find_poke_bytes, encode_le_length.
  replace (inr8 a n b) with true by (symmetry; apply inr8_spec; auto).
  rewrite (nth_error_nth' _ zb) by (rewrite encode_le_length; lia). reflexivity.
Qed.

Lemma encode_le_zero n : encode_le n 0 = repeat zb n.
Proof. induction n; cbn; auto. rewrite IHn. reflexivity. Qed.

Lemma byte_poke_zero m a n b :
  byte_at (poke m a n 0) b = if inr8 a n b then zb else byte_at m b.
Proof.
  destruct (inr8 a n b) eqn:E.
  - apply inr8_spec in E. rewrite byte_poke_in by auto. rewrite encode_le_zero. apply nth_repeat.
  - apply inr8_false in E. apply byte_poke_out; auto.
Qed.

Lemma peek_ext m m' a n : (forall b, a <= b < a + Z.of_nat n -> byte_at m b = byte_at m' b) ->
  peek m a n = peek m' a n.
Proof.
  intros H. unfold peek, range. rewrite !List.map_map. f_equal. apply map_ext_in.
  intros i Hi. apply in_seq in Hi. apply H. lia.
Qed.

Lemma map_nth_seq' {A} (l : list A) d : map (fun i => nth i l d) (seq 0 (length l)) = l.
Proof.
  induction l as [|x l IH]; cbn; auto. f_equal. rewrite <- seq_shift, List.map_map. cbn. exact IH.
Qed.

Lemma peek_poke m a n x : peek (poke m a n x) a n = x mod 2 ^ (8 * Z.of_nat n).
Proof.
  unfold peek, range. rewrite List.map_map.
  rewrite (map_ext_in _ (fun i => nth i (encode_le n x) zb)).
  - replace (seq 0 n) with (seq 0 (length (encode_le n x))) by (rewrite encode_le_length; auto).
    rewrite map_nth_seq'. apply decode_encode_le.
  - intros i Hi. apply in_seq in Hi. rewrite byte_poke_in by lia. f_equal. lia.
Qed.

Lemma peek_poke_out m a n x b k : (b + Z.of_nat k <= a \/ a + Z.of_nat n <= b) ->
  peek (poke m a n x) b k = peek m b k.
Proof. intros H. apply peek_ext. intros c Hc. apply byte_poke_out. lia. Qed.

Lemma mem_fold_add l : forall acc b,
  PositiveMap.mem (zkey b) (fold_left (fun acc x => PositiveMap.add (zkey x) tt acc) l acc) =
  existsb (Z.eqb b) l || PositiveMap.mem (zkey b) acc.
Proof.
  induction l as [|x l IH]; intros acc b; cbn; auto.
  rewrite IH, !(@PositiveMap.mem_find unit). destruct (Z.eqb_spec b x) as [->|Hne].
  - rewrite PositiveMap.gss. destruct (existsb _ _); auto.
  - rewrite PositiveMap.gso by (intros H; apply zkey_inj in H; auto). reflexivity.
Qed.

Lemma mem_fold_remove l : forall (acc : PositiveMap.tree unit) b,
  PositiveMap.mem (zkey b) (fold_left (fun acc x => PositiveMap.remove (zkey x) acc) l acc) =
  negb (existsb (Z.eqb b) l) && PositiveMap.mem (zkey b) acc.
Proof.
  induction l as [|x l IH]; intros acc b; cbn; auto.
  rewrite IH, !(@PositiveMap.mem_find unit). destruct (Z.eqb_spec b x) as [->|Hne].
  - rewrite PositiveMap.grs. destruct (existsb _ _); auto.
  - rewrite PositiveMap.gro by (intros H; apply zkey_inj in H; auto). reflexivity.
Qed.

Lemma existsb_range a n b : existsb (Z.eqb b) (range a n) = inr8 a n b.
Proof.
  destruct (existsb _ _) eqn:E; symmetry.
  - apply existsb_exists in E as (x & Hx & Hb). apply Z.eqb_eq in Hb; subst.
    unfold range in Hx. apply in_map_iff in Hx as (i & <- & Hi). apply in_seq in Hi. apply inr8_spec. lia.
  - apply inr8_false. intros Hb. assert (Hin : In b (range a n)).
    { unfold range. apply in_map_iff. exists (Z.to_nat (b - a)). split; [lia|]. apply in_seq. lia. }
    assert (existsb (Z.eqb b) (range a n) = true) by (apply existsb_exists; exists b; split; auto; apply Z.eqb_refl).
    congruence.
Qed.

Lemma acc_mark m a n b : accessible (mark m a n) b = inr8 a n b || accessible m b.
Proof. unfold accessible, mark. cbn [cm_acc]. rewrite mem_fold_add, existsb_range. reflexivity. Qed.

Lemma acc_unmark m a n b : accessible (unmark m a n) b = negb (inr8 a n b) && accessible m b.
Proof. unfold accessible, unmark. cbn [cm_acc]. rewrite mem_fold_remove, existsb_range. reflexivity. Qed.

Lemma acc_poke m a n x b : accessible (poke m a n x) b = accessible m b.
Proof. reflexivity. Qed.

Lemma all_acc_spec m a n : all_acc m a n = true -> forall b, a <= b < a + Z.of_nat n -> accessible m b = true.
Proof.
  unfold all_acc. rewrite forallb_forall. intros H b Hb. apply H.
  unfold range. apply in_map_iff. exists (Z.to_nat (b - a)). split; [lia|]. apply in_seq. lia.
Qed.

(** Objects of a frame, as [(object, offset)] pairs. *)
Definition objl (objs : list fobj) := combine objs (fo_offs 0 objs).
Definition in_obj (objs : list fobj) (sp : Z) (b : Z) : bool :=
  existsb (fun '(o, off) => inr8 (sp - off) (obj_bytes o) b) (objl objs).

Lemma byte_mark m a n b : byte_at (mark m a n) b = byte_at m b.
Proof. reflexivity. Qed.

Lemma mark_objs_spec objs sp m b :
  accessible (mark_objs objs sp m) b = in_obj objs sp b || accessible m b /\
  byte_at (mark_objs objs sp m) b = if in_obj objs sp b then zb else byte_at m b.
Proof.
  unfold mark_objs, in_obj. fold (objl objs). generalize (objl objs) as l. intros l. revert m.
  induction l as [|[o off] l IH]; intros m; cbn [fold_left existsb]; auto.
  destruct (IH (mark (poke m (sp - off) (obj_bytes o) 0) (sp - off) (obj_bytes o))) as [H1 H2].
  split.
  - rewrite H1, acc_mark, acc_poke. destruct (inr8 _ _ b), (existsb _ l); reflexivity.
  - rewrite H2, byte_mark.
    rewrite byte_poke_zero. destruct (inr8 _ _ b), (existsb _ l); reflexivity.
Qed.

Lemma unmark_objs_acc objs sp m b :
  accessible (unmark_objs objs sp m) b = negb (in_obj objs sp b) && accessible m b.
Proof.
  unfold unmark_objs, in_obj. fold (objl objs). generalize (objl objs) as l. intros l. revert m.
  induction l as [|[o off] l IH]; intros m; cbn [fold_left existsb]; auto.
  rewrite IH, acc_unmark. destruct (inr8 _ _ b), (existsb _ l); reflexivity.
Qed.

Lemma unmark_objs_bytes objs sp m b : byte_at (unmark_objs objs sp m) b = byte_at m b.
Proof.
  unfold unmark_objs. generalize (combine objs (fo_offs 0 objs)) as l. intros l. revert m.
  induction l as [|[o off] l IH]; intros m; cbn [fold_left]; auto. rewrite IH. reflexivity.
Qed.

(** ** Frame offsets. *)
Lemma align_up_ge x a : x <= align_up x a.
Proof.
  unfold align_up. destruct (a <=? 0) eqn:E; [lia|]. apply Z.leb_gt in E.
  pose proof (Z.div_mod (x + a - 1) a ltac:(lia)). pose proof (Z.mod_pos_bound (x + a - 1) a E). nia.
Qed.

Lemma last_cons_d {A} l : forall (x d : A), last (x :: l) d = last l x.
Proof.
  induction l as [|y l IH]; intros x d; [reflexivity|].
  change (last (x :: y :: l) d) with (last (y :: l) d). rewrite !IH. reflexivity.
Qed.

Lemma fo_offs_spec objs : forall acc, 0 <= acc -> Forall (fun o => 0 <= fo_size o) objs ->
  acc <= last (fo_offs acc objs) acc /\
  forall o off, In (o, off) (combine objs (fo_offs acc objs)) -> acc + fo_size o <= off <= last (fo_offs acc objs) acc.
Proof.
  induction objs as [|o os IH]; intros acc Hacc Hpos; cbn [fo_offs combine].
  - split; [cbn; lia | intros ? ? []].
  - inversion Hpos as [|? ? Ho Hos]; subst. rewrite last_cons_d.
    set (a := align_up (acc + fo_size o) (fo_align o)).
    assert (Ha : acc + fo_size o <= a) by apply align_up_ge.
    destruct (IH a ltac:(lia) Hos) as [H1 H2]. split; [lia|].
    intros o' off [Heq | Hin]; [inversion Heq; subst; lia|]. specialize (H2 _ _ Hin). lia.
Qed.

Lemma objs_size_nonneg objs : Forall (fun o => 0 <= fo_size o) objs -> 0 <= objs_size objs.
Proof. intros H. apply (fo_offs_spec objs 0 ltac:(lia) H). Qed.

Lemma objl_bounds objs o off : Forall (fun o => 0 <= fo_size o) objs -> In (o, off) (objl objs) ->
  fo_size o <= off <= objs_size objs.
Proof. intros H Hin. pose proof (proj2 (fo_offs_spec objs 0 ltac:(lia) H) o off Hin). unfold objs_size. lia. Qed.

Lemma in_obj_bounds objs sp b : Forall (fun o => 0 <= fo_size o) objs -> in_obj objs sp b = true ->
  sp - objs_size objs <= b < sp.
Proof.
  intros H Hb. unfold in_obj in Hb. apply existsb_exists in Hb as ([o off] & Hin & Hr).
  apply inr8_spec in Hr. pose proof (objl_bounds _ _ _ H Hin).
  assert (0 <= fo_size o) by (rewrite Forall_forall in H; apply H; apply (in_combine_l _ _ _ _ Hin)).
  unfold obj_bytes in Hr. rewrite Z2Nat.id in Hr by lia. lia.
Qed.

(** ** Sequences of 8-byte writes. *)
Definition pokes (l : list (Z * Z)) (m : cmem) : cmem := fold_left (fun m '(a, v) => poke m a 8 v) l m.

Lemma byte_pokes_out l : forall m b, (forall a v, In (a, v) l -> ~ (a <= b < a + 8)) ->
  byte_at (pokes l m) b = byte_at m b.
Proof.
  induction l as [|[a v] l IH]; intros m b H; cbn [pokes fold_left]; auto.
  fold (pokes l (poke m a 8 v)).
  rewrite IH by (intros a' v' Hin; eapply H; right; eauto). apply byte_poke_out. cbn. apply (H a v). left; auto.
Qed.

Lemma byte_pokes_zero l : forall m b, (forall a v, In (a, v) l -> v = 0) ->
  byte_at (pokes l m) b = if existsb (fun '(a, _) => inr8 a 8 b) l then zb else byte_at m b.
Proof.
  induction l as [|[a0 v0] l IH]; intros m b H0; cbn [pokes fold_left existsb]; auto.
  fold (pokes l (poke m a0 8 v0)). rewrite IH by (intros; eapply H0; right; eauto).
  rewrite (H0 a0 v0) by (left; auto). rewrite byte_poke_zero.
  destruct (inr8 a0 8 b), (existsb _ l); reflexivity.
Qed.

Definition disj8 (x y : Z * Z) : Prop := fst x + 8 <= fst y \/ fst y + 8 <= fst x.

Lemma peek_pokes l : forall m a v, ForallOrdPairs disj8 l -> In (a, v) l ->
  peek (pokes l m) a 8 = v mod 2 ^ 64.
Proof.
  induction l as [|[a0 v0] l IH]; intros m a v Hd Hin; [destruct Hin|].
  inversion Hd as [|? ? Hh Ht]; subst. cbn [pokes fold_left]. fold (pokes l (poke m a0 8 v0)).
  destruct Hin as [Heq | Hin]; [inversion Heq; subst | apply IH; auto].
  rewrite (peek_ext _ (poke m a 8 v)).
  - apply peek_poke.
  - intros b Hb. apply byte_pokes_out. intros a' v' Hin' Hb'.
    rewrite Forall_forall in Hh. specialize (Hh _ Hin'). unfold disj8 in Hh. cbn in *. lia.
Qed.

(** ** 64-bit arithmetic. *)
Lemma add_repr_r (x : i64) c : add x (repr c) = repr (unsigned x + c).
Proof. rewrite add_unsigned. apply Integers.eqm_samerepr, Integers.eqm_add; [apply Integers.eqm_refl | apply Integers.eqm_sym, Integers.eqm_unsigned_repr]. Qed.

Lemma ltu_repr (a b : Z) : 0 <= a <= @max_unsigned 64 -> 0 <= b <= @max_unsigned 64 ->
  @ltu 64 (repr a) (repr b) = (a <? b).
Proof.
  intros Ha Hb. unfold ltu. rewrite !unsigned_repr by auto.
  destruct (Rocqlib.zlt a b); symmetry; [apply Z.ltb_lt | apply Z.ltb_ge]; lia.
Qed.

Lemma max64 : @max_unsigned 64 = 2 ^ 64 - 1.
Proof. reflexivity. Qed.
    Lemma in_combine_seq {X} (l : list X) : forall s j x, In (j, x) (combine (seq s (length l)) l) ->
      (s <= j)%nat /\ nth_error l (j - s) = Some x.
    Proof.
      induction l as [|y l IH]; intros s j x Hin; cbn in Hin; [contradiction|].
      destruct Hin as [Heq | Hin].
      - inversion Heq; subst. rewrite Nat.sub_diag. auto.
      - destruct (IH _ _ _ Hin) as [H1 H2]. split; [lia|].
        replace (j - s)%nat with (S (j - S s)) by lia. auto.
    Qed.

    Lemma nth_in_combine_seq {X} (l : list X) : forall s j x, nth_error l j = Some x ->
      In (s + j, x)%nat (combine (seq s (length l)) l).
    Proof.
      induction l as [|y l IH]; intros s j x Hj; [destruct j; discriminate|].
      destruct j as [|j]; cbn in Hj |- *.
      - inversion Hj; subst. left. f_equal. lia.
      - right. replace (s + S j)%nat with (S s + j)%nat by lia. auto.
    Qed.

    Lemma map_snd_combine_seq {X} (l : list X) : forall s, map snd (combine (seq s (length l)) l) = l.
    Proof. induction l as [|y l IH]; intros s; cbn; f_equal; auto. Qed.

    Lemma res_map_map {A B C} (g : B -> res C) (h : A -> B) l : res_map g (map h l) = res_map (fun x => g (h x)) l.
    Proof. induction l as [|x l IH]; cbn; auto. rewrite IH. reflexivity. Qed.

    Lemma res_map_ext {A B} (g h : A -> res B) l : (forall x, g x = h x) -> res_map g l = res_map h l.
    Proof. intros H. induction l as [|x l IH]; cbn; auto. rewrite H, IH. reflexivity. Qed.

Lemma fop_seq {X} (g : nat * X -> Z * Z) (h : nat -> Z) (Hg : forall j x, fst (g (j, x)) = h j)
  (Hh : forall i j, (i < j)%nat -> h j + 8 <= h i) :
  forall l s, ForallOrdPairs disj8 (map g (combine (seq s (length l)) l)).
Proof.
  induction l as [|x l IH]; intros s; cbn [length seq combine map]; constructor; auto.
  apply Forall_forall. intros y Hy. apply in_map_iff in Hy as ([j x'] & <- & Hin).
  apply in_combine_seq in Hin as [Hj _]. unfold disj8. rewrite !Hg. specialize (Hh s j ltac:(lia)). lia.
Qed.

Lemma iter_step {E A R} (body : A -> itree E (A + R)) a :
  ITree.iter body a ≈ ITree.bind (body a) (fun r => match r with inl a' => ITree.iter body a' | inr x => Ret x end).
Proof.
  rewrite unfold_iter. apply eutt_eq_bind. intros [a'|x]; [apply tau_eutt | reflexivity].
Qed.

(** ** Frame lowering. *)
Section FR.
  Context (T : TargetData) (e : env).

  Abbreviation MI := (minstr (opc T) (preg T)).
  Abbreviation MF := (mfun (opc T) (preg T)).
  Abbreviation RF := (preg T -> i64).
  Abbreviation AS := (astate T).
  Abbreviation FS := (fstate T).

  (** Obligations of the target (all in [Target/Proofs.v] except [ft_ld_pos], [ft_st_pos],
      [ft_special] and [ft_cs], which hold for RV64). *)
  Record fr_target : Prop := {
    ft_addi : forall c o x, mk_addi T c = Some o -> op_sem T o [x] = Some (add x (repr c));
    ft_li : forall c, op_sem T (mk_li T c) [] = Some (repr c);
    ft_ld : forall c o, mk_ld T c = Some o -> ld_spec T o = Some (8%nat, false, c);
    ft_sd : forall c o, mk_sd T c = Some o -> st_spec T o = Some (8%nat, c);
    ft_bltu : forall x y, br_sem T (mk_bltu T) [x; y] = Some (ltu x y);
    ft_ld_pos : forall o n sx off, ld_spec T o = Some (n, sx, off) -> (0 < n)%nat;
    ft_st_pos : forall o n off, st_spec T o = Some (n, off) -> (0 < n)%nat;
    ft_special : NoDup [zero T; sp T; ra T; tmp1 T; tmp2 T];
    ft_cs : forall r, In r (callee_saved T) -> ~ In r [zero T; sp T; ra T; tmp1 T; tmp2 T] }.

  (** The stack lies in the unsigned range, above the largest frame. *)
  Record fr_env : Prop := {
    fe_lo : 2032 <= stk_limit e; fe_le : stk_limit e <= stk_top e; fe_hi : stk_top e <= @max_unsigned 64 }.

  (** Registers the function body must not mention: the frame owns them. *)
  Definition XR : list (preg T) := [sp T; ra T; tmp1 T; tmp2 T].

  Definition mem_rel (m mt : cmem) : Prop := forall a, accessible m a = true -> byte_at mt a = byte_at m a.

  (** Calls ([FS] of [Correctness/Middle.v]): registers equal but for the frame temporaries,
      related memories, the stack pointer in the stack, accessible memory at or above it. *)
  Definition fr_st (g : fname) (rs : RF) (m : cmem) (rt : RF) (mt : cmem) : Prop :=
    (forall r, r <> tmp1 T -> r <> tmp2 T -> rs r = rt r) /\ mem_rel m mt /\
    stk_limit e <= unsigned (rs (sp T)) <= stk_top e /\
    (forall a, accessible m a = true -> unsigned (rs (sp T)) <= a < stk_top e).

  (** Answers ([FA]): callee-saved registers, [sp] and [ra] restored in the target; the others
      equal; memories related; no new accessible address; target bytes at or above the
      callee's [sp] unchanged unless accessible (the frame rule). *)
  Definition fr_ar (g : fname) (rs : RF) (m : cmem) (rt : RF) (mt : cmem) (x y : RF * cmem) : Prop :=
    let '(rs', m') := x in let '(rt', mt') := y in
    (forall r, is_callee_saved T r = true \/ r = ra T -> rt' r = rt r) /\
    (forall r, is_callee_saved T r = false -> ~ In r XR -> rt' r = rs' r) /\
    mem_rel m' mt' /\ (forall a, accessible m' a = true -> accessible m a = true) /\
    (forall a, unsigned (rs (sp T)) <= a -> accessible m a = false -> byte_at mt' a = byte_at mt a).

  Definition fr_pre : prerel (CallA T) (CallA T) :=
    fun A B c d => match c, d with AbiCall g rs m, AbiCall g' rt mt => g = g' /\ fr_st g rs m rt mt end.

  Definition fr_post : postrel (CallA T) (CallA T) :=
    fun A B c a d b =>
      match c in CallA _ A', d in CallA _ B' return A' -> B' -> Prop with
      | AbiCall g rs m, AbiCall _ rt mt => fun x y => fr_ar g rs m rt mt x y
      end a b.

  Definition regs_ok (l : list (preg T)) : Prop := forall r, In r l -> ~ In r XR.
  Definition slot_ok (n : nat) (i : MI) : Prop :=
    match i with MSlotLoad _ k | MSlotStore _ k => (k < n)%nat | _ => True end.

  (** The function: [fsz] is its frame size, it does not touch the frame registers, its
      slots are below [mf_nslots]. *)
  Record fr_fun_ok (fn : fname) (f : MF) : Prop := {
    ff_fsz : fsz e fn = frame_size T f;
    ff_blocks : forall b blk, PositiveMap.find b (mf_blocks f) = Some blk ->
      Forall (fun i => regs_ok (instr_defs i ++ instr_uses i) /\ slot_ok (mf_nslots f) i) (mb_body blk) /\
      regs_ok (term_uses (mb_term blk)) }.

  Lemma special_facts : fr_target ->
    zero T <> sp T /\ zero T <> ra T /\ zero T <> tmp1 T /\ zero T <> tmp2 T /\ sp T <> ra T /\
    sp T <> tmp1 T /\ sp T <> tmp2 T /\ ra T <> tmp1 T /\ ra T <> tmp2 T /\ tmp1 T <> tmp2 T.
  Proof.
    intros Ht. pose proof (ft_special Ht) as N.
    repeat match goal with H : NoDup (_ :: _) |- _ => inversion H; subst; clear H end.
    cbn in *. intuition (try congruence).
  Qed.

  Lemma in_stack_iff a n : in_stack e a n = true <-> stk_limit e <= a /\ a + Z.of_nat n <= stk_top e.
  Proof. unfold in_stack. rewrite andb_true_iff, !Z.leb_le. tauto. Qed.

  Lemma cs_is_cs r : In r (callee_saved T) -> is_callee_saved T r = true.
  Proof.
    intros H. unfold is_callee_saved. apply orb_true_iff. right. apply existsb_exists.
    exists r. split; auto. apply peqb_refl.
  Qed.

  Lemma sp_is_cs : is_callee_saved T (sp T) = true.
  Proof. unfold is_callee_saved. rewrite peqb_refl. reflexivity. Qed.

  (** ** Simulation inside one activation. *)
  Section Body.
    Context (Ht : fr_target) (He : fr_env) (fn : fname) (f : MF) (Hf : fr_fun_ok fn f)
      (Hpos : Forall (fun o => 0 < fo_size o /\ fo_size o mod 8 = 0) (mf_objs f))
      (F : Z) (HF : F = frame_size T f) (HF2 : F <= 2032)
      (rt0 : RF) (m0 mt0 : cmem) (sp0 : Z) (Hsp0 : unsigned (rt0 (sp T)) = sp0)
      (Hlim : stk_limit e <= sp0 - F) (Htop : sp0 <= stk_top e)
      (Hacc0 : forall a, accessible m0 a = true -> sp0 <= a < stk_top e).

    Abbreviation objs := (mf_objs f).
    Abbreviation ns := (mf_nslots f).
    Abbreviation svd := (saved_regs T f).

    Lemma pos0 : Forall (fun o => 0 <= fo_size o) objs.
    Proof. eapply Forall_impl; [|exact Hpos]. intros o [H _]. lia. Qed.

    Lemma osz0 : 0 <= objs_size objs.
    Proof. apply objs_size_nonneg, pos0. Qed.

    Lemma F_ge : objs_size objs + 8 * Z.of_nat (ns + length svd) <= F.
    Proof. subst F. unfold frame_size, frame_need. apply align_up_ge. Qed.

    Lemma sp_range : 0 <= sp0 - F /\ sp0 <= @max_unsigned 64 /\ 0 <= F.
    Proof. pose proof (fe_lo He). pose proof (fe_hi He). pose proof F_ge. pose proof osz0. lia. Qed.

    Lemma rt0_sp : rt0 (sp T) = repr sp0.
    Proof. rewrite <- Hsp0, repr_unsigned. reflexivity. Qed.

    Definition sa (k : nat) : Z := sp0 - slot_off objs k.
    Definition va (j : nat) : Z := sp0 - save_off objs ns j.

    Lemma sa_range k : (k < ns)%nat -> sp0 - F <= sa k /\ sa k + 8 <= sp0 - objs_size objs.
    Proof. intros Hk. pose proof F_ge. unfold sa, slot_off. lia. Qed.

    Lemma va_range j : (j < length svd)%nat ->
      sp0 - F <= va j /\ va j + 8 <= sp0 - objs_size objs - 8 * Z.of_nat ns.
    Proof. intros Hj. pose proof F_ge. unfold va, save_off. lia. Qed.

    Record inv (s : AS) (t : FS) : Prop := {
      i_regs : forall r, ~ In r XR -> as_regs T s r = fs_regs T t r;
      i_sp : fs_regs T t (sp T) = repr (sp0 - F);
      i_cs : forall r, In r (callee_saved T) -> ~ In r (defined_regs T f) -> fs_regs T t r = rt0 r;
      i_mem : mem_rel (as_mem T s) (fs_mem T t);
      i_slots : forall k v, as_slots T s k = Some v -> (k < ns)%nat /\ peek (fs_mem T t) (sa k) 8 = unsigned v;
      i_save : forall j r, nth_error svd j = Some r -> peek (fs_mem T t) (va j) 8 = unsigned (rt0 r);
      i_acc : forall a, accessible (as_mem T s) a = true -> accessible m0 a = true \/ in_obj objs sp0 a = true;
      i_frame : forall a, sp0 <= a -> accessible m0 a = false -> byte_at (fs_mem T t) a = byte_at mt0 a }.

    Lemma acc_bounds s t a : inv s t -> accessible (as_mem T s) a = true ->
      sp0 - objs_size objs <= a < stk_top e.
    Proof.
      intros Hi Ha. destruct (i_acc _ _ Hi a Ha) as [H | H].
      - apply Hacc0 in H. pose proof osz0. lia.
      - apply in_obj_bounds in H; [lia | apply pos0].
    Qed.

    Lemma unacc_low s t a : inv s t -> a < sp0 - objs_size objs -> accessible (as_mem T s) a = false.
    Proof.
      intros Hi Ha. destruct (accessible (as_mem T s) a) eqn:E; auto. apply (acc_bounds _ _ _ Hi) in E. lia.
    Qed.

    Lemma unacc_high s t a : inv s t -> sp0 <= a -> accessible m0 a = false -> accessible (as_mem T s) a = false.
    Proof.
      intros Hi Ha H0. destruct (accessible (as_mem T s) a) eqn:E; auto.
      destruct (i_acc _ _ Hi a E) as [H | H]; [congruence|].
      apply in_obj_bounds in H; [lia | apply pos0].
    Qed.

    Lemma rd_eqv s t r : inv s t -> ~ In r XR -> MAbi.rd T (as_regs T s) r = MAbi.rd T (fs_regs T t) r.
    Proof. intros Hi Hr. unfold MAbi.rd. destruct (preg_eqb T r (zero T)); auto. apply (i_regs _ _ Hi); auto. Qed.

    Lemma rget_eqv s t l : inv s t -> regs_ok l -> rget_all T (as_regs T s) l = rget_all T (fs_regs T t) l.
    Proof. intros Hi Hl. apply map_ext_in. intros r Hr. apply rd_eqv; auto. Qed.

    Lemma addr_sp (rt : RF) off : rt (sp T) = repr (sp0 - F) -> 0 <= off <= F ->
      unsigned (add (MAbi.rd T rt (sp T)) (repr off)) = sp0 - F + off.
    Proof.
      intros H Ho. destruct (special_facts Ht) as (Hzs & _).
      rewrite rd_nz by auto. rewrite H, add_repr_r. pose proof sp_range.
      rewrite (unsigned_repr (sp0 - F)) by lia. rewrite unsigned_repr by lia. reflexivity.
    Qed.

    Lemma inv_set s t d v : inv s t -> ~ In d XR -> In d (defined_regs T f) ->
      inv (mkAS T (rupd T (as_regs T s) d v) (as_slots T s) (as_mem T s))
          (mkFS T (rupd T (fs_regs T t) d v) (fs_mem T t)).
    Proof.
      intros [Hr Hs Hc Hm Hsl Hsv Ha Hfr] Hd Hdef. constructor; cbn [as_regs as_slots as_mem fs_regs fs_mem]; auto.
      - intros r Hr'. unfold rupd. destruct (preg_eqb T r d); auto.
      - rewrite rupd_neq; auto. intros Heq. apply Hd. rewrite <- Heq. left; auto.
      - intros r Hcs Hnd. rewrite rupd_neq; auto. intros ->. contradiction.
    Qed.

    (** A store to accessible memory, on both sides. *)
    Lemma inv_store s t a n x : inv s t -> all_acc (as_mem T s) a n = true -> (0 < n)%nat ->
      inv (mkAS T (as_regs T s) (as_slots T s) (poke (as_mem T s) a n x))
          (mkFS T (fs_regs T t) (poke (fs_mem T t) a n x)).
    Proof.
      intros Hi Hall Hn. pose proof (all_acc_spec _ _ _ Hall) as Hacc.
      assert (Hlo : sp0 - objs_size objs <= a).
      { apply (acc_bounds _ _ _ Hi). apply Hacc. lia. }
      destruct Hi as [Hr Hs Hc Hm Hsl Hsv Ha Hfr]. constructor; cbn [as_regs as_slots as_mem fs_regs fs_mem]; auto.
      - intros b Hb. rewrite acc_poke in Hb.
        destruct (inr8 a n b) eqn:E.
        + apply inr8_spec in E. rewrite !byte_poke_in by auto. reflexivity.
        + apply inr8_false in E. rewrite !byte_poke_out by auto. auto.
      - intros k v Hk. destruct (Hsl k v Hk) as [Hk' Hp]. split; auto.
        rewrite peek_poke_out; auto. pose proof (sa_range k Hk'). lia.
      - intros j r Hj. rewrite peek_poke_out; auto.
        assert (Hj' : (j < length svd)%nat) by (apply nth_error_Some; congruence).
        pose proof (va_range j Hj'). pose proof osz0. lia.
      - intros b Hb Hb0. rewrite byte_poke_out; auto. intros Hin.
        assert (Hab : accessible (as_mem T s) b = true) by (apply Hacc; lia).
        destruct (Ha b Hab) as [H | H]; [congruence|]. apply in_obj_bounds in H; [lia | apply pos0].
    Qed.

    (** A spill-slot store, target only. *)
    Lemma inv_slot s t k v : inv s t -> (k < ns)%nat ->
      inv (mkAS T (as_regs T s) (fun j => if Nat.eqb j k then Some v else as_slots T s j) (as_mem T s))
          (mkFS T (fs_regs T t) (poke (fs_mem T t) (sa k) 8 (unsigned v))).
    Proof.
      intros Hi Hk. pose proof (sa_range k Hk) as Hsk. pose proof osz0.
      pose proof Hi as Hinv. destruct Hi as [Hr Hs Hc Hm Hsl Hsv Ha Hfr]. constructor; cbn [as_regs as_slots as_mem fs_regs fs_mem]; auto.
      - intros b Hb. rewrite byte_poke_out; auto. intros Hin.
        assert (accessible (as_mem T s) b = false) by (apply (unacc_low _ _ _ Hinv); cbn; lia). congruence.
      - intros k' v' Hk'. destruct (Nat.eqb_spec k' k) as [-> | Hne].
        + inversion Hk'; subst. split; auto. rewrite peek_poke.
          apply Z.mod_small. pose proof (unsigned_range v'). cbn in *. lia.
        + destruct (Hsl k' v' Hk') as [Hk'' Hp]. split; auto. rewrite peek_poke_out; auto.
          pose proof (sa_range k' Hk''). unfold sa, slot_off in *.
          assert (k' <> k) by auto. lia.
      - intros j r Hj. rewrite peek_poke_out; auto.
        assert (Hj' : (j < length svd)%nat) by (apply nth_error_Some; congruence).
        pose proof (va_range j Hj'). unfold sa, va, slot_off, save_off in *. lia.
      - intros b Hb Hb0. rewrite byte_poke_out; auto. cbn. lia.
    Qed.

    Lemma acc_range s t a n : inv s t -> (0 < n)%nat -> all_acc (as_mem T s) a n = true ->
      sp0 - objs_size objs <= a /\ a + Z.of_nat n <= stk_top e.
    Proof.
      intros Hi Hn Hall. pose proof (all_acc_spec _ _ _ Hall) as Hacc.
      pose proof (acc_bounds _ _ a Hi (Hacc a ltac:(lia))).
      pose proof (acc_bounds _ _ (a + Z.of_nat n - 1) Hi (Hacc (a + Z.of_nat n - 1) ltac:(lia))). lia.
    Qed.

    Lemma in_stack_acc s t a n : inv s t -> (0 < n)%nat -> all_acc (as_mem T s) a n = true ->
      in_stack e a n = true.
    Proof.
      intros Hi Hn Hall. destruct (acc_range _ _ _ _ Hi Hn Hall). pose proof F_ge.
      apply in_stack_iff. lia.
    Qed.

    Lemma peek_acc s t a n : inv s t -> all_acc (as_mem T s) a n = true ->
      peek (fs_mem T t) a n = peek (as_mem T s) a n.
    Proof.
      intros Hi Hall. apply peek_ext. intros b Hb. apply (i_mem _ _ Hi). eapply all_acc_spec; eauto.
    Qed.

    Lemma sp_nz : sp T <> zero T.
    Proof. destruct (special_facts Ht) as (H & _). auto. Qed.

    Definition defs_ok (i : MI) : Prop := forall d, In d (instr_defs i) -> In d (defined_regs T f).

    Lemma instr_sim s t i i' : inv s t -> regs_ok (instr_defs i ++ instr_uses i) -> slot_ok ns i ->
      defs_ok i -> lower_instr T f F i = OK i' ->
      frefines fr_pre fr_post inv (abi_instr T e fn f sp0 s i) (frm_instr T e fn t i').
    Proof.
      intros Hi Hok Hsl Hdef Hl. pose proof (special_facts Ht) as (Hzs & Hzr & Hz1 & Hz2 & Hsr & Hs1 & Hs2 & Hr1 & Hr2 & H12).
      assert (Hd : forall d, In d (instr_defs i) -> ~ In d XR) by (intros d Hd; apply Hok, in_or_app; auto).
      assert (Hu : forall u, In u (instr_uses i) -> ~ In u XR) by (intros u Hu; apply Hok, in_or_app; auto).
      destruct i as [o d ss | d s0 | d k | o d b | o s0 b | d k | s0 k | d g args | g site];
        cbn [lower_instr instr_defs instr_uses slot_ok] in *.
      - inversion Hl; subst i'. cbn [abi_instr frm_instr]. unfold exec_op. rewrite !bind_bind.
        rewrite (rget_eqv _ _ ss Hi Hu).
        destruct (op_sem T o (rget_all T (fs_regs T t) ss)); cbn [of_opt].
        + rewrite !bind_ret_l. apply frefines_ret. apply inv_set; [exact Hi | apply Hd; left; auto | apply Hdef; left; auto].
        + apply fr_fail_l.
      - inversion Hl; subst i'. cbn [abi_instr frm_instr]. rewrite (rd_eqv _ _ s0 Hi (Hu _ (or_introl eq_refl))).
        apply frefines_ret. apply inv_set; [exact Hi | apply Hd; left; auto | apply Hdef; left; auto].
      - destruct (mk_addi T (F - fo_off objs k)) as [o|] eqn:Ho; cbn in Hl; [|discriminate].
        inversion Hl; subst i'. cbn [abi_instr frm_instr]. unfold exec_op. cbn [rget_all map].
        rewrite (rd_nz T _ _ sp_nz), (i_sp _ _ Hi), (ft_addi Ht _ _ _ Ho). cbn [of_opt]. rewrite !bind_ret_l.
        pose proof sp_range. pose proof F_ge. pose proof osz0. rewrite add_repr_r, (unsigned_repr (sp0 - F)) by lia.
        replace (sp0 - F + (F - fo_off objs k)) with (sp0 - fo_off objs k) by lia.
        apply frefines_ret. apply inv_set; [exact Hi | apply Hd; left; auto | apply Hdef; left; auto].
      - inversion Hl; subst i'. cbn [abi_instr frm_instr].
        rewrite (rd_eqv _ _ b Hi (Hu _ (or_introl eq_refl))).
        destruct (ld_spec T o) as [[[n sx] off]|] eqn:Hld; [|apply fr_fail_l0].
        pose proof (ft_ld_pos Ht _ _ _ _ Hld) as Hn.
        unfold load. set (a := unsigned (add (MAbi.rd T (fs_regs T t) b) (repr off))).
        destruct (all_acc (as_mem T s) a n) eqn:Hall; cbn [of_opt_ub]; [|apply fr_ub_l].
        rewrite (in_stack_acc _ _ _ _ Hi Hn Hall), (peek_acc _ _ _ _ Hi Hall), bind_ret_l.
        apply frefines_ret. apply inv_set; [exact Hi | apply Hd; left; auto | apply Hdef; left; auto].
      - inversion Hl; subst i'. cbn [abi_instr frm_instr].
        rewrite (rd_eqv _ _ b Hi (Hu _ (or_intror (or_introl eq_refl)))),
                (rd_eqv _ _ s0 Hi (Hu _ (or_introl eq_refl))).
        destruct (st_spec T o) as [[n off]|] eqn:Hst; [|apply fr_fail_l0].
        pose proof (ft_st_pos Ht _ _ _ Hst) as Hn.
        unfold store. set (a := unsigned (add (MAbi.rd T (fs_regs T t) b) (repr off))).
        destruct (all_acc (as_mem T s) a n) eqn:Hall; cbn [of_opt_ub]; [|apply fr_ub_l].
        rewrite (in_stack_acc _ _ _ _ Hi Hn Hall), bind_ret_l.
        apply frefines_ret. apply inv_store; auto.
      - unfold ld_at in Hl. destruct (mk_ld T (F - slot_off objs k)) as [o|] eqn:Ho; cbn in Hl; [|discriminate].
        inversion Hl; subst i'. cbn [abi_instr frm_instr]. rewrite (ft_ld Ht _ _ Ho).
        destruct (as_slots T s k) as [v|] eqn:Hk; cbn [of_opt]; [|apply fr_fail_l].
        rewrite bind_ret_l. destruct (i_slots _ _ Hi _ _ Hk) as [Hk' Hp].
        pose proof (sa_range k Hk') as Hsa. pose proof osz0.
        rewrite (addr_sp _ _ (i_sp _ _ Hi)) by (unfold sa, slot_off in *; lia).
        replace (sp0 - F + (F - slot_off objs k)) with (sa k) by (unfold sa; lia).
        replace (in_stack e (sa k) 8) with true by (symmetry; apply in_stack_iff; pose proof F_ge; cbn; lia).
        rewrite Hp, repr_unsigned. apply frefines_ret. apply inv_set; [exact Hi | apply Hd; left; auto | apply Hdef; left; auto].
      - unfold sd_at in Hl. destruct (mk_sd T (F - slot_off objs k)) as [o|] eqn:Ho; cbn in Hl; [|discriminate].
        inversion Hl; subst i'. cbn [abi_instr frm_instr]. rewrite (ft_sd Ht _ _ Ho).
        pose proof (sa_range k Hsl) as Hsa. pose proof osz0.
        rewrite (addr_sp _ _ (i_sp _ _ Hi)) by (unfold sa, slot_off in *; lia).
        replace (sp0 - F + (F - slot_off objs k)) with (sa k) by (unfold sa; lia).
        replace (in_stack e (sa k) 8) with true by (symmetry; apply in_stack_iff; pose proof F_ge; cbn; lia).
        rewrite <- (rd_eqv _ _ s0 Hi (Hu _ (or_introl eq_refl))).
        apply frefines_ret. apply inv_slot; auto.
      - discriminate.
      - inversion Hl; subst i'. cbn [abi_instr frm_instr].
        apply fr_call.
        + cbn. split; [auto|]. split; [|split; [|split]].
          * intros r Hr1' Hr2'. unfold rupd.
            destruct (preg_eqb T r (ra T)) eqn:Er; auto.
            destruct (preg_eqb T r (sp T)) eqn:Es.
            -- apply peqb_true in Es; subst r. rewrite (i_sp _ _ Hi), (ff_fsz _ _ Hf), <- HF. reflexivity.
            -- apply (i_regs _ _ Hi). cbn. intros [H|[H|[H|[H|[]]]]]; subst r;
                 try rewrite peqb_refl in *; congruence.
          * apply (i_mem _ _ Hi).
          * rewrite rupd_neq by auto. rewrite rupd_eq, (ff_fsz _ _ Hf), <- HF.
            pose proof sp_range. rewrite unsigned_repr by lia. pose proof (fe_le He). lia.
          * intros a Ha. rewrite rupd_neq by auto. rewrite rupd_eq, (ff_fsz _ _ Hf), <- HF.
            pose proof sp_range. rewrite unsigned_repr by lia.
            pose proof (acc_bounds _ _ _ Hi Ha). pose proof F_ge. lia.
        + intros [rs' m'] [rt' mt'] (Hcs & Hncs & Hmr & Hsub & Hfr). apply frefines_ret.
          rewrite rupd_neq in Hfr by auto. rewrite rupd_eq, (ff_fsz _ _ Hf), <- HF in Hfr.
          pose proof sp_range as Hspr. rewrite unsigned_repr in Hfr by lia.
          assert (Hrt : forall r, r <> ra T -> is_callee_saved T r = true -> rt' r = fs_regs T t r).
          { intros r Hr Hc. rewrite Hcs by auto. apply rupd_neq; auto. }
          destruct Hi as [Hr Hs Hc Hm Hsl' Hsv Ha Hfr0].
          assert (Hlow : forall a, sp0 - F <= a < sp0 - objs_size objs -> byte_at mt' a = byte_at (fs_mem T t) a).
          { intros a Ha'. apply Hfr; [lia|]. destruct (accessible (as_mem T s) a) eqn:E; auto.
            pose proof (acc_bounds s t a (Build_inv _ _ Hr Hs Hc Hm Hsl' Hsv Ha Hfr0) E). lia. }
          constructor; cbn [as_regs as_slots as_mem fs_regs fs_mem].
          * intros r Hx. destruct (is_callee_saved T r) eqn:Ec.
            -- rewrite Hrt; auto. intros ->. apply Hx. right; left; auto.
            -- symmetry. apply Hncs; auto.
          * rewrite Hrt; auto. apply sp_is_cs.
          * intros r Hin Hnd. rewrite Hrt; auto.
            -- intros ->. apply (ft_cs Ht _ Hin). right; right; left; auto.
            -- apply cs_is_cs; auto.
          * exact Hmr.
          * intros k v Hk. destruct (Hsl' k v Hk) as [Hk' Hp]. split; auto. rewrite <- Hp.
            apply peek_ext. intros b Hb. apply Hlow. pose proof (sa_range k Hk'). cbn in Hb. lia.
          * intros j r Hj. rewrite <- (Hsv j r Hj). apply peek_ext. intros b Hb. apply Hlow.
            assert (Hj' : (j < length svd)%nat) by (apply nth_error_Some; congruence).
            pose proof (va_range j Hj'). pose proof osz0. cbn in Hb. lia.
          * intros a Ha'. apply Ha, Hsub, Ha'.
          * intros a Ha1 Ha2. rewrite Hfr; [apply Hfr0; auto| lia |].
            apply (unacc_high s t); auto. constructor; auto.
    Qed.

    Lemma body_sim l l' s t : inv s t ->
      Forall (fun i => regs_ok (instr_defs i ++ instr_uses i) /\ slot_ok ns i /\ defs_ok i) l ->
      res_map (lower_instr T f F) l = OK l' ->
      frefines fr_pre fr_post inv (abi_body T e fn f sp0 s l) (frm_body T e fn t l').
    Proof.
      intros Hi Hok Hl. apply res_map_ok in Hl. revert s t Hi. induction Hl as [|i i' l l' Hi' Hl IH]; intros s t Hinv.
      - apply frefines_ret. auto.
      - inversion Hok as [|? ? (Hr & Hs & Hd) Hok']; subst. cbn [abi_body frm_body].
        eapply frefines_bind; [eapply instr_sim; eauto|]. intros s' t' Hst. apply IH; auto.
    Qed.

    (** Straight-line stores and loads relative to [sp = sp0 - F]. *)
    Lemma frm_body_app l1 l2 t :
      frm_body T e fn t (l1 ++ l2) ≅ ITree.bind (frm_body T e fn t l1) (fun t' => frm_body T e fn t' l2).
    Proof.
      revert t; induction l1 as [|i l1 IH]; intros t; cbn [frm_body app].
      - rewrite bind_ret_l. reflexivity.
      - rewrite bind_bind. apply eq_itree_bind with (UU := Logic.eq); [reflexivity|]. intros ? ? ->. apply IH.
    Qed.

    Definition st_list (rs : RF) (l : list (preg T * Z)) : list (Z * Z) :=
      map (fun '(r, off) => (sp0 - F + off, unsigned (MAbi.rd T rs r))) l.

    Lemma stores_run l ls t : fs_regs T t (sp T) = repr (sp0 - F) ->
      Forall (fun '(r, off) => 0 <= off /\ off + 8 <= F) l ->
      res_map (fun '(r, off) => sd_at T r off) l = OK ls ->
      frm_body T e fn t ls ≈ Ret (mkFS T (fs_regs T t) (pokes (st_list (fs_regs T t) l) (fs_mem T t))).
    Proof.
      intros Hsp Hok Hl. apply res_map_ok in Hl. revert t Hsp.
      induction Hl as [|[r off] i l ls Hi Hl IH]; intros t Hsp; cbn [frm_body st_list map pokes fold_left].
      - destruct t; reflexivity.
      - inversion Hok as [|? ? Ho Hok']; subst. unfold sd_at in Hi.
        destruct (mk_sd T off) as [o|] eqn:Hsd; cbn in Hi; [|discriminate]. inversion Hi; subst i.
        cbn [frm_instr]. rewrite (ft_sd Ht _ _ Hsd). rewrite (addr_sp _ _ Hsp) by lia.
        pose proof sp_range. pose proof (fe_lo He). pose proof (fe_hi He).
        replace (in_stack e (sp0 - F + off) 8) with true by (symmetry; apply in_stack_iff; cbn; lia).
        rewrite bind_ret_l. rewrite IH by auto. reflexivity.
    Qed.

    Definition ld_regs (m : cmem) (rs : RF) (l : list (preg T * Z)) : RF :=
      fold_left (fun rs '(r, off) => rupd T rs r (repr (peek m (sp0 - F + off) 8))) l rs.

    Lemma loads_run l ls t : fs_regs T t (sp T) = repr (sp0 - F) ->
      Forall (fun '(r, off) => 0 <= off /\ off + 8 <= F /\ r <> sp T) l ->
      res_map (fun '(r, off) => ld_at T r off) l = OK ls ->
      frm_body T e fn t ls ≈ Ret (mkFS T (ld_regs (fs_mem T t) (fs_regs T t) l) (fs_mem T t)).
    Proof.
      intros Hsp Hok Hl. apply res_map_ok in Hl. revert t Hsp.
      induction Hl as [|[r off] i l ls Hi Hl IH]; intros t Hsp; cbn [frm_body ld_regs fold_left].
      - destruct t; reflexivity.
      - inversion Hok as [|? ? Ho Hok']; subst. cbn in Ho. destruct Ho as (Ho1 & Ho2 & Hr). unfold ld_at in Hi.
        destruct (mk_ld T off) as [o|] eqn:Hld; cbn in Hi; [|discriminate]. inversion Hi; subst i.
        cbn [frm_instr]. rewrite (ft_ld Ht _ _ Hld). rewrite (addr_sp _ _ Hsp) by lia.
        pose proof sp_range. pose proof (fe_lo He). pose proof (fe_hi He).
        replace (in_stack e (sp0 - F + off) 8) with true by (symmetry; apply in_stack_iff; cbn; lia).
        rewrite bind_ret_l. rewrite IH.
        + reflexivity.
        + auto.
        + cbn [fs_regs]. rewrite rupd_neq; auto.
    Qed.

    Lemma ld_regs_spec m rs l x : (forall r off, In (r, off) l -> repr (peek m (sp0 - F + off) 8) = rt0 r) ->
      ld_regs m rs l x = if existsb (preg_eqb T x) (map fst l) then rt0 x else rs x.
    Proof.
      unfold ld_regs. revert rs; induction l as [|[r off] l IH]; intros rs H; cbn [fold_left map existsb fst]; auto.
      rewrite IH by (intros; eapply H; right; eauto).
      destruct (preg_eqb T x r) eqn:E; cbn [orb].
      - apply peqb_true in E; subst. destruct (existsb _ (map fst l)); [reflexivity|].
        rewrite rupd_eq. apply (H r off). left; auto.
      - destruct (existsb _ (map fst l)); auto. rewrite rupd_neq; auto.
        intros ->. rewrite peqb_refl in E. discriminate.
    Qed.

    (** ** Blocks. *)
    Context (rs0 : RF) (Hrs0 : forall r, r <> tmp1 T -> r <> tmp2 T -> rs0 r = rt0 r)
      (Hmem0 : mem_rel m0 mt0)
      (f' : MF) (rsl : list MI) (Hrsl : restores T f F = OK rsl) (up : opc T) (Hup : mk_addi T F = Some up).

    Definition lowered (blk blk' : mblock (opc T) (preg T)) : Prop :=
      mb_phis blk' = [] /\ exists body', res_map (lower_instr T f F) (mb_body blk) = OK body' /\
      match mb_term blk with
      | MRetP => mb_body blk' = body' ++ rsl ++ [MOp up (sp T) [sp T]] /\ mb_term blk' = MRetP
      | MRet _ => False
      | t => mb_body blk' = body' /\ mb_term blk' = t
      end.

    Definition RRf (a b : RF * cmem) : Prop :=
      fr_post (RF * cmem) (RF * cmem) (AbiCall T fn rs0 m0) a (AbiCall T fn rt0 mt0) b.

    Lemma defs_in c blk i : PositiveMap.find c (mf_blocks f) = Some blk -> In i (mb_body blk) -> defs_ok i.
    Proof.
      intros Hfb Hin d Hd. unfold defined_regs. apply in_flat_map.
      exists (c, blk). split; [apply PositiveMap.elements_correct; auto|].
      apply in_flat_map. eauto.
    Qed.

    Definition rl : list (preg T * Z) :=
      map (fun '(j, r) => (r, F - save_off objs ns j)) (combine (seq 0 (length svd)) svd).

    Lemma rl_ok : res_map (fun '(r, off) => ld_at T r off) rl = OK rsl.
    Proof.
      rewrite <- Hrsl. unfold rl, restores. rewrite res_map_map. subst F.
      apply res_map_ext. intros [j r]. reflexivity.
    Qed.

    Lemma rl_fst : map fst rl = svd.
    Proof.
      unfold rl. rewrite List.map_map. transitivity (map snd (combine (seq 0 (length svd)) svd)).
      - apply map_ext. intros [j r]. reflexivity.
      - apply map_snd_combine_seq.
    Qed.

    Lemma in_rl r off : In (r, off) rl -> exists j, nth_error svd j = Some r /\ off = F - save_off objs ns j.
    Proof.
      unfold rl. intros Hin. apply in_map_iff in Hin as ([j r'] & Heq & Hin). inversion Heq; subst.
      apply in_combine_seq in Hin as [_ Hj]. rewrite Nat.sub_0_r in Hj. eauto.
    Qed.

    Lemma in_svd r : In r svd <-> r = ra T \/ (In r (callee_saved T) /\ In r (defined_regs T f)).
    Proof.
      unfold saved_regs. cbn [In]. rewrite filter_In, existsb_exists.
      split; intros [H | H]; auto; right.
      - destruct H as [H1 (x & Hx & Hb)]. apply peqb_true in Hb; subst. auto.
      - destruct H as [H1 H2]. split; auto. exists r. split; auto. apply peqb_refl.
    Qed.

    Lemma svd_not_sp r : In r svd -> r <> sp T.
    Proof.
      intros H ->. apply in_svd in H as [H | [H _]].
      - destruct (special_facts Ht) as (_ & _ & _ & _ & Hsr & _). auto.
      - apply (ft_cs Ht _ H). right; left; auto.
    Qed.

    Lemma existsb_svd x : existsb (preg_eqb T x) svd = true <-> In x svd.
    Proof.
      rewrite existsb_exists. split.
      - intros (y & Hy & E). apply peqb_true in E; subst; auto.
      - intros H. exists x. split; auto. apply peqb_refl.
    Qed.

    Lemma is_cs_inv r : is_callee_saved T r = true -> r = sp T \/ In r (callee_saved T).
    Proof.
      unfold is_callee_saved. intros H. apply orb_true_iff in H as [H | H].
      - apply peqb_true in H. auto.
      - apply existsb_exists in H as (y & Hy & E). apply peqb_true in E; subst. auto.
    Qed.

    Definition R1 (t : FS) : RF := ld_regs (fs_mem T t) (fs_regs T t) rl.

    Lemma R1_spec s t x : inv s t -> R1 t x = if existsb (preg_eqb T x) svd then rt0 x else fs_regs T t x.
    Proof.
      intros Hi. unfold R1. rewrite ld_regs_spec, rl_fst; auto.
      intros r off Hin. apply in_rl in Hin as (j & Hj & ->).
      replace (sp0 - F + (F - save_off objs ns j)) with (va j) by (unfold va; lia).
      rewrite (i_save _ _ Hi _ _ Hj). apply repr_unsigned.
    Qed.

    Lemma epilogue s t : inv s t ->
      frm_body T e fn t (rsl ++ [MOp up (sp T) [sp T]]) ≈
      Ret (mkFS T (rupd T (R1 t) (sp T) (repr sp0)) (fs_mem T t)).
    Proof.
      intros Hi. rewrite frm_body_app. rewrite (loads_run rl rsl t (i_sp _ _ Hi)).
      - rewrite bind_ret_l. cbn [frm_body frm_instr fs_regs fs_mem]. unfold exec_op. cbn [rget_all map].
        rewrite (rd_nz T _ _ sp_nz). fold (R1 t). rewrite (R1_spec _ _ _ Hi).
        replace (existsb (preg_eqb T (sp T)) svd) with false
          by (symmetry; apply not_true_iff_false; rewrite existsb_svd; intros H; exact (svd_not_sp _ H eq_refl)).
        rewrite (i_sp _ _ Hi), (ft_addi Ht _ _ _ Hup). cbn [of_opt]. rewrite !bind_ret_l.
        pose proof sp_range. rewrite add_repr_r, unsigned_repr by lia.
        replace (sp0 - F + F) with sp0 by lia. reflexivity.
      - rewrite Forall_forall. intros [r off] Hin. pose proof (in_rl _ _ Hin) as (j & Hj & ->).
        assert (Hj' : (j < length svd)%nat) by (apply nth_error_Some; congruence).
        pose proof (va_range j Hj'). unfold va in *. pose proof osz0. unfold save_off in *.
        split; [lia|]. split; [lia|]. apply svd_not_sp. eapply nth_error_In; eauto.
      - apply rl_ok.
    Qed.

    Definition blk_rel : (bid * AS + RF * cmem) -> (bid * FS + RF * cmem) -> Prop :=
      sum_rel (fun '(n, s) '(n', t) => n = n' /\ inv s t) RRf.

    Lemma block_sim p c blk blk' s t :
      PositiveMap.find c (mf_blocks f) = Some blk -> PositiveMap.find c (mf_blocks f') = Some blk' ->
      lowered blk blk' -> inv s t ->
      frefines fr_pre fr_post blk_rel
        (abi_block T e fn f sp0 p c s) (frm_block T e fn f' (rt0 (ra T)) (rt0 (sp T)) p c t).
    Proof.
      intros Hfb Hfb' (Hph' & body' & Hbody & Hterm) Hi.
      destruct (ff_blocks _ _ Hf _ _ Hfb) as [Hok Htok].
      assert (Hok' : Forall (fun i => regs_ok (instr_defs i ++ instr_uses i) /\ slot_ok ns i /\ defs_ok i) (mb_body blk)).
      { rewrite Forall_forall in *. intros i Hin. destruct (Hok i Hin). split; auto. split; auto. eapply defs_in; eauto. }
      unfold abi_block, frm_block. rewrite Hfb, Hfb'. cbn [of_opt]. rewrite !bind_ret_l. rewrite Hph'.
      destruct (mb_phis blk) eqn:Hph; [|apply fr_fail_l]. rewrite !bind_ret_l.
      destruct (mb_term blk) as [r | b | o ss bt bf | | ] eqn:Htm; [contradiction| | | |];
        destruct Hterm as [Hb' Ht']; rewrite Hb', Ht'.
      - eapply frefines_bind; [eapply body_sim; eauto|]. intros s' t' Hst.
        cbn [branch]. rewrite !bind_ret_l. apply frefines_ret. constructor. split; auto.
      - eapply frefines_bind; [eapply body_sim; eauto|]. intros s' t' Hst.
        cbn [branch]. rewrite !bind_bind. cbn in Htok. rewrite (rget_eqv _ _ ss Hst Htok).
        destruct (br_sem T o (rget_all T (fs_regs T t') ss)) as [cb|]; cbn [of_opt].
        + rewrite !bind_ret_l. apply frefines_ret. constructor. split; auto.
        + apply fr_fail_l.
      - rewrite frm_body_app, bind_bind. eapply frefines_bind; [eapply body_sim; eauto|]. intros s' t' Hst.
        rewrite (epilogue _ _ Hst), bind_ret_l. cbn [fs_regs fs_mem].
        pose proof (special_facts Ht) as (Hzs & Hzr & Hz1 & Hz2 & Hsr & Hs1 & Hs2 & Hr1 & Hr2 & H12).
        assert (Hra_svd : In (ra T) svd) by (apply in_svd; auto).
        rewrite rupd_neq by auto. rewrite rupd_eq, (R1_spec _ _ _ Hst).
        replace (existsb (preg_eqb T (ra T)) svd) with true by (symmetry; apply existsb_svd; auto).
        rewrite <- rt0_sp, !Integers.eq_true. cbn [andb].
        apply frefines_ret. constructor. unfold RRf. cbn [fr_post fr_ar].
        assert (Hsp_in : unsigned (rs0 (sp T)) = sp0) by (rewrite Hrs0; auto).
        split; [|split; [|split; [|split]]].
        + intros r Hr. destruct (preg_eq T r (sp T)) as [-> | Hne]; [rewrite rupd_eq; reflexivity|].
          rewrite rupd_neq, (R1_spec _ _ _ Hst) by auto.
          destruct (existsb (preg_eqb T r) svd) eqn:Ein; auto.
          assert (Hn : ~ In r svd) by (rewrite <- existsb_svd, Ein; discriminate).
          destruct Hr as [Hr | ->]; [|contradiction].
          destruct (is_cs_inv _ Hr) as [-> | Hcs]; [contradiction|].
          apply (i_cs _ _ Hst _ Hcs). intros Hd. apply Hn, in_svd. auto.
        + intros r Hcs Hx. assert (Hne : r <> sp T) by (intros ->; apply Hx; left; auto).
          rewrite rupd_neq, (R1_spec _ _ _ Hst) by auto.
          replace (existsb (preg_eqb T r) svd) with false.
          * symmetry. apply (i_regs _ _ Hst); auto.
          * symmetry. apply not_true_iff_false. rewrite existsb_svd, in_svd.
            intros [-> | [Hc _]]; [apply Hx; right; left; auto|]. rewrite cs_is_cs in Hcs by auto. discriminate.
        + intros a Ha. rewrite unmark_objs_acc in Ha. apply andb_true_iff in Ha as [_ Ha].
          rewrite unmark_objs_bytes. apply (i_mem _ _ Hst); auto.
        + intros a Ha. rewrite unmark_objs_acc in Ha. apply andb_true_iff in Ha as [Ho Ha].
          destruct (i_acc _ _ Hst _ Ha) as [H | H]; auto. rewrite H in Ho. discriminate.
        + intros a Ha Ha0. rewrite Hsp_in in Ha. apply (i_frame _ _ Hst); auto.
      - eapply frefines_bind; [eapply body_sim; eauto|]. intros s' t' Hst. apply fr_oom_r0.
    Qed.

    (** ** The prologue establishes the invariant. *)
    Definition zl : list Z :=
      flat_map (fun '(o, off) => map (fun j => F - off + 8 * Z.of_nat j) (seq 0 (Z.to_nat (fo_size o / 8))))
        (combine objs (fo_offs 0 objs)).

    Lemma in_zl off : In off zl -> exists o ofs j, In (o, ofs) (objl objs) /\ (j < Z.to_nat (fo_size o / 8))%nat /\
      off = F - ofs + 8 * Z.of_nat j.
    Proof.
      unfold zl. intros H. apply in_flat_map in H as ([o ofs] & Hin & H).
      apply in_map_iff in H as (j & <- & Hj). apply in_seq in Hj. exists o, ofs, j. repeat split; auto. lia.
    Qed.

    Lemma obj_pos o ofs : In (o, ofs) (objl objs) -> 0 < fo_size o /\ fo_size o mod 8 = 0.
    Proof. intros H. rewrite Forall_forall in Hpos. apply Hpos. eapply in_combine_l; eauto. Qed.

    Lemma word_in_obj o ofs j : In (o, ofs) (objl objs) -> (j < Z.to_nat (fo_size o / 8))%nat ->
      sp0 - objs_size objs <= sp0 - ofs + 8 * Z.of_nat j /\ sp0 - ofs + 8 * Z.of_nat j + 8 <= sp0.
    Proof.
      intros Hin Hj. pose proof (objl_bounds _ _ _ pos0 Hin). pose proof (obj_pos _ _ Hin) as [Hs _].
      pose proof (Z.mul_div_le (fo_size o) 8 ltac:(lia)).
      assert (Z.of_nat j + 1 <= fo_size o / 8) by (apply Nat2Z.inj_lt in Hj; rewrite Z2Nat.id in Hj; [lia|];
        apply Z.div_pos; lia).
      lia.
    Qed.

    Section Init.
      Context (Rk : RF) (HRsp : Rk (sp T) = repr (sp0 - F))
        (HRk : forall r, r <> sp T -> r <> tmp1 T -> r <> tmp2 T -> Rk r = rt0 r).

      Definition zsl := st_list Rk (map (fun off => (zero T, off)) zl).
      Definition ssl := st_list Rk rl.

      Lemma zsl_spec a v : In (a, v) zsl -> v = 0 /\ sp0 - objs_size objs <= a /\ a + 8 <= sp0.
      Proof.
        unfold zsl, st_list. rewrite List.map_map. intros H. apply in_map_iff in H as (off & Heq & Hin).
        injection Heq as <- <-. apply in_zl in Hin as (o & ofs & j & Hin & Hj & ->).
        pose proof (word_in_obj _ _ _ Hin Hj). split; [|lia].
        unfold MAbi.rd. rewrite peqb_refl. reflexivity.
      Qed.

      Lemma ssl_spec a v : In (a, v) ssl -> sp0 - F <= a /\ a + 8 <= sp0 - objs_size objs.
      Proof.
        unfold ssl, st_list. intros H. apply in_map_iff in H as ([r off] & Heq & Hin).
        injection Heq as <- <-. apply in_rl in Hin as (j & Hj & ->).
        assert (Hj' : (j < length svd)%nat) by (apply nth_error_Some; congruence).
        pose proof (va_range j Hj'). unfold va in *. pose proof osz0. lia.
      Qed.

      Lemma zsl_cover a : in_obj objs sp0 a = true -> existsb (fun '(a', _) => inr8 a' 8 a) zsl = true.
      Proof.
        intros Ha. unfold in_obj in Ha. apply existsb_exists in Ha as ([o ofs] & Hin & Hr).
        apply inr8_spec in Hr. pose proof (obj_pos _ _ Hin) as [Hs Hm]. unfold obj_bytes in Hr.
        rewrite Z2Nat.id in Hr by lia.
        set (d := a - (sp0 - ofs)). set (j := Z.to_nat (d / 8)).
        assert (Hd : 0 <= d < fo_size o) by (unfold d; lia).
        pose proof (Z.div_mod (fo_size o) 8 ltac:(lia)) as Hsz. rewrite Hm, Z.add_0_r in Hsz.
        assert (Hdj : 0 <= d / 8 < fo_size o / 8) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
        pose proof (Z.div_mod d 8 ltac:(lia)). pose proof (Z.mod_pos_bound d 8 ltac:(lia)).
        apply existsb_exists. exists (sp0 - F + (F - ofs + 8 * Z.of_nat j), 0). split.
        - unfold zsl, st_list. rewrite List.map_map. apply in_map_iff. exists (F - ofs + 8 * Z.of_nat j).
          split; [unfold MAbi.rd; rewrite peqb_refl; reflexivity|].
          unfold zl. apply in_flat_map. exists (o, ofs). split; [exact Hin|].
          apply in_map_iff. exists j. split; [reflexivity|]. apply in_seq. unfold j. lia.
        - apply inr8_spec. unfold j. rewrite Z2Nat.id by lia. lia.
      Qed.

      Lemma inv_init : inv (mkAS T rs0 (fun _ => None) (mark_objs objs sp0 m0))
                           (mkFS T Rk (pokes ssl (pokes zsl mt0))).
      Proof.
        pose proof (special_facts Ht) as (Hzs & Hzr & Hz1 & Hz2 & Hsr & Hs1 & Hs2 & Hr1 & Hr2 & H12).
        assert (Hout : forall a, sp0 <= a -> byte_at (pokes ssl (pokes zsl mt0)) a = byte_at mt0 a).
        { intros a Ha. rewrite !byte_pokes_out; auto.
          - intros a' v Hin. apply zsl_spec in Hin. lia.
          - intros a' v Hin. apply ssl_spec in Hin. pose proof osz0. lia. }
        constructor; cbn [as_regs as_slots as_mem fs_regs fs_mem].
        - intros r Hr.
          assert (r <> sp T /\ r <> tmp1 T /\ r <> tmp2 T) as (Ha1 & Ha2 & Ha3)
            by (repeat split; intros ->; apply Hr; cbn; auto).
          rewrite HRk, Hrs0 by auto. reflexivity.
        - exact HRsp.
        - intros r Hin _. pose proof (ft_cs Ht _ Hin) as Hn.
          assert (r <> sp T /\ r <> tmp1 T /\ r <> tmp2 T) as (Ha1 & Ha2 & Ha3)
            by (repeat split; intros ->; apply Hn; cbn; tauto).
          apply HRk; auto.
        - intros a Ha. destruct (mark_objs_spec objs sp0 m0 a) as [Hacc Hb]. rewrite Hb. rewrite Hacc in Ha.
          destruct (in_obj objs sp0 a) eqn:Eo.
          + pose proof (in_obj_bounds _ _ _ pos0 Eo).
            rewrite byte_pokes_out by (intros a' v Hin; apply ssl_spec in Hin; lia).
            rewrite byte_pokes_zero by (intros a' v Hin; apply zsl_spec in Hin; tauto).
            rewrite zsl_cover; auto.
          + cbn in Ha. pose proof (Hacc0 a Ha). rewrite Hout by lia. apply Hmem0; auto.
        - intros k v H. discriminate.
        - intros j r Hj. assert (Hr : In r svd) by (eapply nth_error_In; eauto).
          assert (Hrn : r <> zero T /\ r <> sp T /\ r <> tmp1 T /\ r <> tmp2 T).
          { apply in_svd in Hr as [-> | [Hc _]]; [repeat split; congruence|]. pose proof (ft_cs Ht _ Hc) as Hn.
            repeat split; intros ->; apply Hn; cbn; tauto. }
          destruct Hrn as (Hrz & Hrs & Hrt1 & Hrt2).
          rewrite (peek_pokes _ _ (va j) (unsigned (MAbi.rd T Rk r))).
          + rewrite rd_nz, HRk by auto. apply Z.mod_small. pose proof (unsigned_range (rt0 r)). cbn in *. lia.
          + unfold ssl, st_list, rl. rewrite List.map_map.
            apply (fop_seq _ (fun j => sp0 - F + (F - save_off objs ns j))); [reflexivity|].
            intros i j' Hij. unfold save_off. lia.
          + unfold ssl, st_list, rl. rewrite List.map_map. apply in_map_iff. exists (j, r). split.
            * f_equal. unfold va. lia.
            * apply (nth_in_combine_seq svd 0 j r Hj).
        - intros a Ha. destruct (mark_objs_spec objs sp0 m0 a) as [Hacc _]. rewrite Hacc in Ha.
          apply orb_true_iff in Ha as [H | H]; auto.
        - intros a Ha Ha0. apply Hout; auto.
      Qed.
    End Init.

    (** ** The loop over the original blocks. *)
    Context (Hlow : forall c blk, PositiveMap.find c (mf_blocks f) = Some blk ->
                    exists blk', PositiveMap.find c (mf_blocks f') = Some blk' /\ lowered blk blk').

    Lemma run_sim Rk (HRsp : Rk (sp T) = repr (sp0 - F))
      (HRk : forall r, r <> sp T -> r <> tmp1 T -> r <> tmp2 T -> Rk r = rt0 r) p' :
      frefines fr_pre fr_post RRf
        (run_cfg (abi_block T e fn f sp0) (mf_entry f) (mkAS T rs0 (fun _ => None) (mark_objs objs sp0 m0)))
        (ITree.iter (fun '(p, c, st) =>
           r <- frm_block T e fn f' (rt0 (ra T)) (rt0 (sp T)) p c st;;
           match r with inl (nxt, st') => Ret (inl (c, nxt, st')) | inr x => Ret (inr x) end)
         (p', mf_entry f, mkFS T Rk (pokes (ssl Rk) (pokes (zsl Rk) mt0)))).
    Proof.
      unfold run_cfg.
      eapply frefines_iter with (II := fun '(p, c, s) '(p', c', t) => c = c' /\ inv s t).
      - intros [[p c] s] [[p1 c'] t] [<- Hi].
        eapply frefines_bind with (RT := blk_rel).
        + destruct (PositiveMap.find c (mf_blocks f)) as [blk|] eqn:Hfb.
          * destruct (Hlow _ _ Hfb) as (blk' & Hfb' & Hl).
            change (frm_block T e fn f' (rt0 (ra T)) (rt0 (sp T)) p1 c t)
              with (frm_block T e fn f' (rt0 (ra T)) (rt0 (sp T)) p c t).
            eapply block_sim; eauto.
          * unfold abi_block. rewrite Hfb. cbn [of_opt]. apply fr_fail_l.
        + intros r1 r2 Hr. destruct Hr as [[n s'] [n' t'] [<- Hst] | x y H];
            apply frefines_ret; constructor; auto.
      - split; auto. apply inv_init; auto.
    Qed.
    (** ** Bounds and shapes of the prologue stores. *)
    Lemma F_ge_objs : objs_size objs + 8 <= F.
    Proof.
      assert (Hin : In (ra T) svd) by (apply in_svd; auto).
      destruct svd as [|r l] eqn:Esvd; [contradiction|].
      pose proof (va_range 0 ltac:(rewrite Esvd; cbn; lia)). unfold va in *. pose proof (Zle_0_nat ns). lia.
    Qed.

    Lemma zl_bounds : Forall (fun '(r, off) => 0 <= off /\ off + 8 <= F) (map (fun off => (zero T, off)) zl).
    Proof.
      apply Forall_forall. intros [r off] H. apply in_map_iff in H as (off' & Heq & Hin). injection Heq as <- <-.
      apply in_zl in Hin as (o & ofs & j & Hin & Hj & ->). pose proof (word_in_obj _ _ _ Hin Hj).
      pose proof F_ge_objs. lia.
    Qed.

    Lemma rl_bounds : Forall (fun '(r, off) => 0 <= off /\ off + 8 <= F) rl.
    Proof.
      apply Forall_forall. intros [r off] H. apply in_rl in H as (j & Hj & ->).
      assert (Hj' : (j < length svd)%nat) by (apply nth_error_Some; congruence).
      pose proof (va_range j Hj'). unfold va in *. pose proof osz0. pose proof (Zle_0_nat ns). lia.
    Qed.

    Lemma zero_objs_rl zs : zero_objs T f F = OK zs ->
      res_map (fun '(r, off) => sd_at T r off) (map (fun off => (zero T, off)) zl) = OK zs.
    Proof. unfold zero_objs. rewrite res_map_map. intros H; exact H. Qed.

    Lemma saves_rl sv : saves T f F = OK sv -> res_map (fun '(r, off) => sd_at T r off) rl = OK sv.
    Proof.
      unfold saves, rl. rewrite res_map_map. intros <-. apply res_map_ext. intros [j r]. reflexivity.
    Qed.
  End Body.

End FR.

(** ** Main theorem. *)
Lemma fold_max_acc l : forall acc, (acc <= fold_left Pos.max l acc)%positive.
Proof. induction l as [|y l IH]; intros acc; cbn; [lia|]. etransitivity; [|apply IH]. lia. Qed.

Lemma fold_max_in l : forall acc x, In x l -> (x <= fold_left Pos.max l acc)%positive.
Proof.
  induction l as [|y l IH]; intros acc x H; cbn in *; [contradiction|].
  destruct H as [-> | H]; auto. etransitivity; [|apply fold_max_acc]. lia.
Qed.

Lemma forall2_keys {X Y} (P : bid -> X -> Y -> Prop) (l : list (bid * X)) (bs : list (bid * Y)) :
  Forall2 (fun '(b, x) y => exists y', y = (b, y') /\ P b x y') l bs ->
  map fst bs = map fst l /\ forall b x, In (b, x) l -> exists y, In (b, y) bs /\ P b x y.
Proof.
  induction 1 as [|[b x] y l bs Hxy _ [IH1 IH2]]; [split; [reflexivity | intros ? ? []]|].
  destruct Hxy as (y' & -> & HP). cbn. split; [f_equal; auto|].
  intros b0 x0 [Heq | Hin]; [inversion Heq; subst; eauto|].
  destruct (IH2 _ _ Hin) as (y0 & ? & ?). eauto.
Qed.

Section Main.
  Context (T : TargetData) (e : env).

  Theorem frame_correct limit fn f f' F rs m rt mt :
    fr_target T -> fr_env e -> limit = stk_limit e ->
    (forall b blk, PositiveMap.find b (mf_blocks f) = Some blk ->
      Forall (fun i => regs_ok T (instr_defs i ++ instr_uses i) /\ slot_ok T (mf_nslots f) i) (mb_body blk) /\
      regs_ok T (term_uses (mb_term blk))) ->
    frame T limit f = OK (f', F) -> fsz e fn = F -> fr_st T e fn rs m rt mt ->
    frefines (fr_pre T e) (fr_post T) (fr_ar T fn rs m rt mt) (abi_fun T e fn f rs m) (frm_fun T e fn f' rt mt).
  Proof.
    intros Ht He Hlim Hblk Hfr Hfsz Hst.
    destruct Hst as (Hregs & Hmem & Hspr & Hacc).
    unfold frame in Hfr.
    destruct (2032 <? frame_size T f) eqn:E1; [discriminate|]. apply Z.ltb_ge in E1.
    destruct (objs_ok T f) eqn:E2; cbn [negb] in Hfr; [|discriminate].
    destruct (mk_addi T (- frame_size T f)) as [down|] eqn:Ed; cbn [imm res_bind OK Error] in Hfr; [|discriminate].
    destruct (mk_addi T 0) as [keep|] eqn:Ek; cbn [imm res_bind OK Error] in Hfr; [|discriminate].
    destruct (mk_addi T (frame_size T f)) as [up|] eqn:Eu; cbn [imm res_bind OK Error] in Hfr; [|discriminate].
    destruct (saves T f (frame_size T f)) as [|sv] eqn:Esv; cbn [res_bind] in Hfr; [discriminate|].
    destruct (zero_objs T f (frame_size T f)) as [|zs] eqn:Ezs; cbn [res_bind] in Hfr; [discriminate|].
    destruct (restores T f (frame_size T f)) as [|rsl] eqn:Ersl; cbn [res_bind] in Hfr; [discriminate|].
    match type of Hfr with context [res_bind (res_map ?g ?l) _] =>
      destruct (res_map g l) as [|bs] eqn:Ebs end; cbn [res_bind] in Hfr; [discriminate|].
    cbn [OK] in Hfr. injection Hfr as Hf' HF. subst f'.
    set (F' := frame_size T f) in *. subst F.
    apply res_map_ok in Ebs.
    assert (Ebs' : Forall2 (fun '(b, x) y => exists y', y = (b, y') /\ lowered T f F' rsl up x y') (fun_blocks f) bs).
    { induction Ebs as [|[b blk] y l l' Hy _ IH]; constructor; auto.
      destruct (res_map (lower_instr T f F') (mb_body blk)) as [|body] eqn:Eb;
        cbn [res_bind] in Hy; [discriminate|].
      destruct (mb_term blk) eqn:Et; cbn [OK Error] in Hy; try discriminate; injection Hy as <-; eexists;
        (split; [reflexivity|]); (split; [reflexivity|]); exists body; (split; [exact Eb|]); rewrite Et;
        cbn; auto. }
    destruct (forall2_keys (fun _ blk blk' => lowered T f F' rsl up blk blk') _ _ Ebs') as [Hkeys Hlow0].
    set (e' := Pos.succ (max_bid T f)) in *. set (k' := Pos.succ e') in *. set (o' := Pos.succ k') in *.
    assert (Hmax : forall b, In b (map fst (fun_blocks f)) -> (b <= max_bid T f)%positive)
      by (intros b Hb; apply fold_max_in; auto).
    assert (Hnd : NoDup (map fst ((e', mkMBlock [] [MOp down (tmp1 T) [sp T]; MOp (mk_li T limit) (tmp2 T) []]
                                    (MBr (mk_bltu T) [tmp1 T; tmp2 T] o' k'))
         :: (k', mkMBlock [] (MOp keep (sp T) [tmp1 T] :: zs ++ sv) (MJmp (mf_entry f)))
         :: (o', mkMBlock [] [] MOom) :: bs))).
    { assert (Hbs : forall b, In b (map fst bs) -> (b <= max_bid T f)%positive)
        by (intros b Hb; rewrite Hkeys in Hb; apply fold_max_in; auto).
      assert (Hn' : NoDup (map fst bs)) by (rewrite Hkeys; apply elements_nodup).
      cbn [map fst]. repeat constructor; auto; cbn [In]; intros H;
        repeat match goal with H : _ \/ _ |- _ => destruct H as [H | H] end;
        try (apply Hbs in H); unfold e', k', o' in *; lia. }
    pose proof (special_facts T Ht) as (Hzs & Hzr & Hz1 & Hz2 & Hsr & Hs1 & Hs2 & Hr1 & Hr2 & H12).
    match goal with |- context [frm_fun T e fn ?g] => set (f2 := g) end.
    match type of Hnd with NoDup (map fst ?L) => set (bl := L) in Hnd end.
    assert (Hfind : forall b y, In (b, y) bl -> PositiveMap.find b (mf_blocks f2) = Some y).
    { intros b y Hin.
      transitivity (PositiveMap.find b (fold_left (fun m '(b, blk) => PositiveMap.add b blk m) bl (PositiveMap.empty _)));
        [reflexivity | apply fold_add_find; [exact Hnd | exact Hin]]. }
    assert (Hlow : forall c blk, PositiveMap.find c (mf_blocks f) = Some blk ->
                    exists blk', PositiveMap.find c (mf_blocks f2) = Some blk' /\ lowered T f F' rsl up blk blk').
    { intros c blk Hc. destruct (Hlow0 c blk (PositiveMap.elements_correct _ _ Hc)) as (blk' & Hin & Hl).
      exists blk'. split; auto. apply Hfind. right; right; right; auto. }
    assert (Hrsp : rs (sp T) = rt (sp T)) by (apply Hregs; auto).
    set (sp0 := unsigned (rs (sp T))) in *.
    assert (Hsp0 : unsigned (rt (sp T)) = sp0) by (rewrite <- Hrsp; reflexivity).
    assert (HF0 : 0 <= F').
    { unfold F', frame_size, frame_need. etransitivity; [|apply align_up_ge].
      assert (Forall (fun o => 0 <= fo_size o) (mf_objs f)).
      { unfold objs_ok in E2. rewrite forallb_forall in E2. apply Forall_forall. intros o Ho.
        specialize (E2 o Ho). apply andb_true_iff in E2 as [E2 _]. apply Z.ltb_lt in E2. lia. }
      pose proof (objs_size_nonneg _ H). lia. }
    pose proof (fe_lo e He). pose proof (fe_le e He). pose proof (fe_hi e He).
    unfold abi_fun, frm_fun, run_cfg. cbv zeta. fold sp0.
    replace (mf_entry f2) with e' by reflexivity.
    rewrite (iter_step _ (e', e', mkFS T rt mt)). cbv beta iota. rewrite bind_bind.
    set (st1 := mkFS T (rupd T (rupd T rt (tmp1 T) (repr (sp0 - F'))) (tmp2 T) (repr limit)) mt).
    assert (Hfe : frm_block T e fn f2 (rt (ra T)) (rt (sp T)) e' e' (mkFS T rt mt) ≈
                  Ret (inl (if sp0 - F' <? limit then o' else k', st1))).
    { unfold frm_block. rewrite (Hfind e' _ (or_introl eq_refl)). cbv beta iota delta [of_opt mb_phis mb_body mb_term].
      rewrite !bind_ret_l. cbn [frm_body frm_instr fs_regs fs_mem]. unfold exec_op. cbn [rget_all map].
      rewrite (rd_nz T _ (sp T)) by congruence. rewrite (ft_addi T Ht _ _ _ Ed). cbn [of_opt]. rewrite !bind_ret_l.
      rewrite (ft_li T Ht). cbn [of_opt]. rewrite !bind_ret_l. cbn [fs_regs fs_mem branch rget_all map].
      rewrite (rd_nz T _ (tmp1 T)), (rd_nz T _ (tmp2 T)) by congruence.
      rewrite rupd_eq, rupd_neq, rupd_eq by auto. rewrite (ft_bltu T Ht). cbn [of_opt]. rewrite !bind_ret_l.
      rewrite add_repr_r, Hsp0. replace (sp0 + - F') with (sp0 - F') by lia.
      rewrite ltu_repr by (subst limit; lia). reflexivity. }
    rewrite Hfe, !bind_ret_l. cbv beta iota.
    destruct (sp0 - F' <? limit) eqn:Eo.
    - cbv beta iota. rewrite (iter_step _ (e', o', st1)). cbv beta iota. rewrite bind_bind.
      unfold frm_block at 1. rewrite (Hfind o' _ (or_intror (or_intror (or_introl eq_refl)))).
      cbv beta iota delta [of_opt mb_phis mb_body mb_term frm_body]. rewrite !bind_ret_l. apply fr_oom_r.
    - assert (Hlim' : stk_limit e <= sp0 - F') by (apply Z.ltb_ge in Eo; lia).
      assert (Hpos : Forall (fun o => 0 < fo_size o /\ fo_size o mod 8 = 0) (mf_objs f)).
      { unfold objs_ok in E2. rewrite forallb_forall in E2. apply Forall_forall. intros o Ho.
        specialize (E2 o Ho). apply andb_true_iff in E2 as [Ea Eb]. apply Z.ltb_lt in Ea. apply Z.eqb_eq in Eb. auto. }
      assert (Hff : fr_fun_ok T e fn f) by (constructor; auto).
      unfold enter. rewrite Hfsz. replace (sp0 - F' <? stk_limit e) with false by (subst limit; auto).
      rewrite bind_ret_l.
      rewrite (iter_step _ (e', k', st1)). cbv beta iota. rewrite bind_bind.
      unfold frm_block at 1. rewrite (Hfind k' _ (or_intror (or_introl eq_refl))).
      cbv beta iota delta [of_opt mb_phis mb_body mb_term]. rewrite !bind_ret_l.
      cbn [frm_body frm_instr fs_regs fs_mem]. unfold exec_op. cbn [rget_all map].
      rewrite (rd_nz T _ (tmp1 T)) by congruence. rewrite (ft_addi T Ht _ _ _ Ek). cbn [of_opt].
      unfold st1; cbn [fs_regs fs_mem]. rewrite rupd_neq, rupd_eq by auto. rewrite !bind_ret_l, !bind_bind.
      set (Rk := rupd T (rupd T (rupd T rt (tmp1 T) (repr (sp0 - F'))) (tmp2 T) (repr limit)) (sp T)
                   (add (repr (sp0 - F')) (repr 0))).
      assert (HRsp : Rk (sp T) = repr (sp0 - F')) by (unfold Rk; rewrite rupd_eq; apply add_zero).
      assert (HRk : forall r, r <> sp T -> r <> tmp1 T -> r <> tmp2 T -> Rk r = rt r)
        by (intros r Hq1 Hq2 Hq3; unfold Rk; rewrite !rupd_neq by auto; reflexivity).
      rewrite frm_body_app, bind_bind.
      assert (Htop' : sp0 <= stk_top e) by lia.
      assert (Hacc' : forall a, accessible m a = true -> sp0 <= a < stk_top e) by exact Hacc.
      pose proof (zl_bounds T e f Hpos F' eq_refl E1 rt m sp0 Hsp0 Hlim' Htop' Hacc' rsl Ersl up Eu) as Hb1.
      pose proof (rl_bounds T e f Hpos F' eq_refl E1 rt m sp0 Hsp0 Hlim' Htop' Hacc' rsl Ersl up Eu) as Hb2.
      rewrite (stores_run T e Ht He fn f Hpos F' eq_refl E1 sp0 Hlim' Htop' _ _ (mkFS T Rk mt) HRsp Hb1
                 (zero_objs_rl T f F' zs Ezs)).
      rewrite bind_ret_l. cbn [fs_regs fs_mem].
      rewrite (stores_run T e Ht He fn f Hpos F' eq_refl E1 sp0 Hlim' Htop' _ _ (mkFS T Rk (pokes (st_list T F' sp0 Rk (map (fun off => (zero T, off)) (zl T f F'))) mt)) HRsp Hb2 (saves_rl T f F' sv Esv)).
      rewrite !bind_ret_l. cbn [branch]. rewrite !bind_ret_l. cbv beta iota.
      cbn [fs_regs fs_mem].
      eapply (run_sim T e Ht He fn f Hff Hpos F' eq_refl E1 rt m mt sp0 Hsp0 Hlim' Htop' Hacc' rs); eauto.
  Qed.
End Main.
