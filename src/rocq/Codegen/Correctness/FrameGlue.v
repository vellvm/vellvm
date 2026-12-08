(** * Discharging P14 (frame lowering) in the middle theorem: the frame registers are never
    mentioned by [callconv]'s output and its slots are below [mf_nslots]; the RV64 target and
    the image's environment meet [frame_correct]'s requirements; Flatten's initial state is
    an [fr_st] state. *)

From Stdlib Require Import ZArith NArith List String Bool PArith Lia SetoidList.
From Stdlib Require Import FSets.FMapPositive MSets.MSetPositive.
From Vellvm Require Import Numeric.Integers.
From Vellvm.Codegen Require Import Lib.Res Lib.Refine Sem.FunSem Sem.Word Sem.CMem IR.MIR IR.MAbi IR.SDag
  IR.SDagSem IR.Asm Target.Desc Target.Proofs Machine.Parmove Machine.PhiElim Machine.CallConv Machine.Frame
  ISel.Selection ISel.LegalizeTypes RegAlloc.Generic RegAlloc.Spill RISCV.Target RISCV.Lowering
  RISCV.Machine Emit.Image Emit.Layout.
From Vellvm.Codegen Require Machine.PhiElimproof Machine.CallConvproof Machine.Frameproof
  Machine.Expandproof ISel.Scheduleproof ISel.Build ISel.LegalizeTypesproof Compiler Emit.Flatten
  Correctness.Middle Correctness.Glue.
From Vellvm.Codegen Require Import RISCV.Targetproof ISel.Iselproof.
Import ListNotations.

(** ** Slots below [mf_nslots] *)

Definition sl_ok {opc R} (n : nat) (i : minstr opc R) : Prop :=
  match i with MSlotLoad _ k | MSlotStore _ k => (k < n)%nat | _ => True end.
Definition slots_ok {opc R} (f : mfun opc R) : Prop :=
  forall b blk, PositiveMap.find b (mf_blocks f) = Some blk -> Forall (sl_ok (mf_nslots f)) (mb_body blk).

Lemma Forall_mapi {A B} (P : B -> Prop) (g : nat -> A -> B) l :
  (forall k x, In x l -> P (g k x)) -> forall k0, Forall P (mapi g k0 l).
Proof.
  induction l as [|x l IH]; intros H k0; cbn; constructor; [apply H; now left|].
  apply IH. intros; apply H; now right.
Qed.

Lemma Forall_concat' {A} (P : A -> Prop) (ls : list (list A)) : Forall (Forall P) ls -> Forall P (List.concat ls).
Proof. induction 1; cbn; [constructor|]. apply Forall_app; auto. Qed.

Lemma fold_nmax_ge l : forall a, (a <= fold_left Nat.max l a)%nat.
Proof. induction l as [|x l IH]; cbn; intros a; [lia|]. specialize (IH (Nat.max a x)); lia. Qed.

Lemma fold_nmax_in l : forall a x, In x l -> (x <= fold_left Nat.max l a)%nat.
Proof.
  induction l as [|y l IH]; cbn; intros a x H; [tauto|]. destruct H as [->|H]; auto.
  pose proof (fold_nmax_ge l (Nat.max a x)); lia.
Qed.

Lemma index_of_lt v l : In v l -> (index_of v l < List.length l)%nat.
Proof.
  induction l as [|x l IH]; cbn; [tauto|]. intros H.
  destruct (Pos.eqb x v) eqn:E; [lia|]. destruct H as [->|H]; [now rewrite Pos.eqb_refl in E|].
  specialize (IH H); lia.
Qed.

Section SpillSlots.
  Context {opc : Type} (S : PositiveSet.t) (f : mfun opc vreg).
  Abbreviation n := (sbase f + PositiveSet.cardinal S)%nat.
  Abbreviation mi := (minstr opc vreg).
  Abbreviation slk := (@sl_ok opc vreg n).
  Definition PK (rk : vreg * nat) : Prop := (snd rk < n)%nat.

  Lemma slot_lt v : spilled S v = true -> (slot S f v < n)%nat.
  Proof.
    unfold spilled, slot. intros H. apply PositiveSet.mem_spec, PositiveSet.elements_spec1 in H.
    apply InA_alt in H as (y & <- & H). apply index_of_lt in H.
    rewrite PositiveSet.cardinal_spec. lia.
  Qed.

  Lemma ld_ok rks : Forall PK rks -> Forall (slk) (map (@ld opc) rks).
  Proof. intros H. apply Forall_map. eapply Forall_impl; [|exact H]. intros [x k]; auto. Qed.
  Lemma st_ok rks : Forall PK rks -> Forall (slk) (map (@st opc) rks).
  Proof. intros H. apply Forall_map. eapply Forall_impl; [|exact H]. intros [x k]; auto. Qed.

  Lemma pk_filter (g : vreg -> vreg) l : Forall PK (map (fun v => (g v, slot S f v)) (filter (spilled S) l)).
  Proof.
    apply Forall_map, Forall_forall. intros v Hv. apply filter_In in Hv as [_ Hv]. apply slot_lt, Hv.
  Qed.

  Lemma stores_ok ds : Forall (slk) (stores S f ds).
  Proof. apply st_ok, (pk_filter (fun d => d)). Qed.

  Lemma reloads_ok b site us : Forall (slk) (reloads S f b site us).
  Proof.
    apply ld_ok. unfold rl. apply Forall_concat', Forall_mapi. intros j u _.
    destruct (spilled S u) eqn:E; constructor; auto. apply slot_lt, E.
  Qed.

  Lemma orig_ok b blk i : PositiveMap.find b (mf_blocks f) = Some blk -> In i (mb_body blk) ->
    @sl_ok opc vreg (sbase f) i.
  Proof.
    intros Hb Hi.
    assert (H : forall k, In k (instr_slots i) -> (k < sbase f)%nat).
    { intros k Hk. unfold sbase. apply fold_nmax_in, in_map_iff. exists k. split; [reflexivity|].
      apply in_flat_map. exists (b, blk). split; [apply PositiveMap.elements_correct, Hb|].
      apply in_flat_map. exists i. auto. }
    destruct i; cbn in *; auto.
  Qed.

  Lemma spill_instr_ok b blk site i : PositiveMap.find b (mf_blocks f) = Some blk -> In i (mb_body blk) ->
    Forall (slk) (spill_instr S f b site i).
  Proof.
    intros Hb Hi. unfold spill_instr. apply Forall_app. split; [apply reloads_ok|].
    constructor; [|apply stores_ok]. pose proof (orig_ok _ _ _ Hb Hi) as H.
    destruct i; cbn in *; auto; lia.
  Qed.

  Lemma edge_loads_ok p s : Forall (slk) (edge_loads S f p s).
  Proof.
    unfold edge_loads. destruct (is_entry f s); [constructor|].
    destruct (PositiveMap.find s (mf_blocks f)) as [blk|]; [|constructor].
    apply ld_ok, Forall_concat', Forall_mapi. intros i [d args] _.
    apply Forall_concat', Forall_mapi. intros j [q v] _.
    destruct (Pos.eqb q p && spilled S v) eqn:E; constructor; auto.
    apply andb_true_iff in E as [_ E]. apply slot_lt, E.
  Qed.

  Lemma entry_prefix_ok : Forall (slk) (entry_prefix S f).
  Proof.
    unfold entry_prefix. apply Forall_app. split; [|apply stores_ok].
    assert (Hj : Forall (fun v => spilled S v = true) (junk_set S f)).
    { apply Forall_forall. intros v Hv. unfold junk_set in Hv. now apply filter_In in Hv as [_ Hv]. }
    destruct (junk_set S f) as [|v J]; [constructor|].
    constructor; [exact I|]. apply st_ok, Forall_map. eapply Forall_impl; [|exact Hj].
    intros x Hx. unfold PK; cbn. apply slot_lt, Hx.
  Qed.

  Theorem spill_set_slots : slots_ok (spill_set S f).
  Proof.
    intros b blk Hb. cbn [spill_set mf_blocks mf_nslots] in *. rewrite PositiveMap.gmapi in Hb.
    destruct (PositiveMap.find b (mf_blocks f)) as [blk0|] eqn:Hb0; cbn in Hb; [|discriminate].
    injection Hb as <-. unfold spill_block. cbn [mb_body].
    apply Forall_app; split; [destruct (is_entry f b); [apply entry_prefix_ok|constructor]|].
    apply Forall_app; split; [apply stores_ok|].
    apply Forall_app; split.
    { apply Forall_concat', Forall_mapi. intros k i Hi. eapply spill_instr_ok; eauto. }
    apply Forall_app; split; [|apply reloads_ok].
    apply Forall_concat', Forall_map, Forall_forall. intros s _. apply edge_loads_ok.
  Qed.
End SpillSlots.

Lemma map_fun_slots {opc R R'} (s : R -> R') (f : mfun opc R) : slots_ok f -> slots_ok (map_fun s f).
Proof.
  intros H b blk Hb. cbn in Hb |- *. rewrite find_map in Hb.
  destruct (PositiveMap.find b (mf_blocks f)) as [b0|] eqn:E; cbn in Hb; [|discriminate].
  injection Hb as <-. cbn. apply Forall_map. eapply Forall_impl; [|exact (H _ _ E)].
  intros i Hi. destruct i; exact Hi.
Qed.

Section PESlots.
  Context (T : TargetData) (f : mfun (opc T) (preg T)).
  Abbreviation n := (mf_nslots f).
  Definition Inv2 (bl : PositiveMap.tree (mblock (opc T) (preg T))) : Prop :=
    forall k b, PositiveMap.find k bl = Some b -> Forall (@sl_ok (opc T) (preg T) n) (mb_body b).

  Lemma moves_slots (sb : mblock (opc T) (preg T)) p : Forall (@sl_ok (opc T) (preg T) n) (edge_moves T sb p).
  Proof. unfold edge_moves. apply Forall_map, Forall_forall. intros [d s] _. exact I. Qed.

  Lemma Inv2_add bl k b : Inv2 bl -> Forall (@sl_ok (opc T) (preg T) n) (mb_body b) -> Inv2 (PositiveMap.add k b bl).
  Proof.
    intros H Hb k' b' E. destruct (Pos.eq_dec k' k) as [->|Hne].
    - rewrite PositiveMap.gss in E. now injection E as <-.
    - rewrite PositiveMap.gso in E by auto. eauto.
  Qed.

  Lemma lower_slots bl nx p s j : Inv2 bl -> Inv2 (fst (fst (lower_edge T f bl nx p s j))).
  Proof.
    intros H. unfold lower_edge.
    destruct (PositiveMap.find s (mf_blocks f)) as [sb|]; [|exact H].
    destruct (mb_phis sb); [exact H|]. destruct j.
    - destruct (PositiveMap.find p bl) as [pb|] eqn:Hp; [|exact H]. cbn.
      apply Inv2_add; auto. cbn. apply Forall_app. split; [exact (H _ _ Hp)|apply moves_slots].
    - cbn. apply Inv2_add; auto. apply moves_slots.
  Qed.

  Lemma stp_slots l : forall st, Inv2 (fst st) -> Inv2 (fst (fold_left (PhiElimproof.stp T f) l st)).
  Proof.
    induction l as [|[p pb] l IH]; intros [bl nx] H; cbn [fold_left]; auto.
    apply IH. cbn [PhiElimproof.stp]. destruct (mb_term pb) as [r|s|o ss bt bf| |]; try exact H.
    - destruct (lower_edge T f bl nx p s true) as [[bl2 nx2] s2] eqn:E.
      pose proof (lower_slots bl nx p s true H) as H2. rewrite E in H2. exact H2.
    - destruct (lower_edge T f bl nx p bt false) as [[bl2 nx2] bt'] eqn:E1.
      pose proof (lower_slots bl nx p bt false H) as H2. rewrite E1 in H2. cbn in H2.
      destruct (lower_edge T f bl2 nx2 p bf false) as [[bl3 nx3] bf'] eqn:E2.
      pose proof (lower_slots bl2 nx2 p bf false H2) as H3. rewrite E2 in H3. cbn in H3.
      destruct (PositiveMap.find p bl3) as [b|] eqn:Hb; [|exact H3].
      apply Inv2_add; auto. exact (H3 _ _ Hb).
  Qed.

  Theorem phi_elim_slots pe : slots_ok f -> phi_elim T f = OK pe -> slots_ok pe.
  Proof.
    intros Hs. unfold phi_elim. destruct (phi_elim_ok T f); [|discriminate]. intros [= <-].
    intros b blk Hb. rewrite PhiElimproof.phi_elim_blocks_eq in Hb.
    assert (Hn : mf_nslots (phi_elim_core T f) = n) by (unfold phi_elim_core; now destruct (fold_left _ _ _)).
    rewrite Hn. refine (stp_slots (fun_blocks f) _ _ _ _ Hb).
    intros k b' E. cbn in E. rewrite find_map in E.
    destruct (PositiveMap.find k (mf_blocks f)) as [b0|] eqn:E0; cbn in E; [|discriminate].
    injection E as <-. exact (Hs _ _ E0).
  Qed.
End PESlots.

Lemma stage_pe_slots T f pe : Middle.stage_pe T f = OK pe -> slots_ok pe.
Proof.
  intros H. destruct (Middle.stage_pe_inv T f pe H) as (f1 & m & a & _ & _ & _ & Hra & Hpe).
  unfold regalloc_with in Hra. apply res_bind_ok in Hra as (f2 & Hsp & Hra).
  apply res_bind_ok in Hra as (s & _ & Hra). injection Hra as <-.
  apply hg_spill_spec in Hsp as (S & ->).
  eapply phi_elim_slots; [|exact Hpe]. apply map_fun_slots, spill_set_slots.
Qed.

(** ** [callconv]'s output avoids the frame registers *)

Lemma fold_res_inv {X St} (g : res St -> X -> res St) (P : St -> Prop) l : forall acc y,
  (forall a x s, In x l -> g a x = OK s -> exists s0, a = OK s0 /\ (P s0 -> P s)) ->
  fold_left g l acc = OK y -> (forall s0, acc = OK s0 -> P s0) -> P y.
Proof.
  induction l as [|x l IH]; cbn; intros acc y Hg Hf Hacc; [eauto|].
  eapply IH; [intros; eapply Hg; eauto| exact Hf|].
  intros s0 E. destruct (Hg _ _ _ (or_introl eq_refl) E) as (s1 & E1 & H). eauto.
Qed.

Section CCFrame.
  Context (T : TargetData).
  Abbreviation MI := (minstr (opc T) (preg T)).
  Definition G (r : preg T) : Prop := ~ In r (Frameproof.XR T).
  Definition Pi (n : nat) (i : MI) : Prop :=
    Frameproof.regs_ok T (instr_defs i ++ instr_uses i) /\ Frameproof.slot_ok T n i.

  Context (A : list (preg T)) (HA : forall r, In r A -> G r) (H0 : G (tmp0 T))
    (Harg : forall r, In r (arg_regs T) -> G r) (Hret : G (ret_reg T)).

  Lemma bok_regs v l : CallConvproof.bok T A v l ->
    forall i, In i l -> forall r, In r (instr_defs i ++ instr_uses i) -> G r.
  Proof.
    revert v; induction l as [|i l IH]; intros v Hb j Hj r Hr; [destruct Hj|]. destruct Hb as [Hi Hl].
    destruct Hj as [<-|Hj]; [|eauto].
    assert (Rk : forall v x, CallConvproof.rok T A v x -> G x).
    { intros w x [Hx|[_ ->]]; auto. }
    assert (Dk : forall x, CallConvproof.dok T A x -> G x).
    { intros x [Hx| ->]; auto. }
    destruct i; cbn in Hi, Hr; try contradiction;
      repeat match goal with H : _ /\ _ |- _ => destruct H end;
      repeat (destruct Hr as [<-|Hr]; [solve [eauto]|]); try contradiction;
      rewrite Forall_forall in *; eauto.
  Qed.

  Lemma tok_regs v t : CallConvproof.tok T A v t -> forall r, In r (term_uses t) -> G r.
  Proof.
    assert (Rk : forall v x, CallConvproof.rok T A v x -> G x) by (intros w x [Hx|[_ ->]]; auto).
    destruct t as [x|b|o ss bt bf| |]; cbn; intros H r Hr; try contradiction.
    - destruct Hr as [<-|[]]; eauto.
    - rewrite Forall_forall in H. eauto.
  Qed.

  Lemma pm_loop_regs (Pr : preg T -> Prop) fuel : Pr (tmp0 T) -> forall ms out,
    (forall d s, In (d, s) ms -> Pr d /\ Pr s) -> (forall d s, In (d, s) out -> Pr d /\ Pr s) ->
    forall d s, In (d, s) (pm_loop (preg_eqb T) fuel (tmp0 T) ms out) -> Pr d /\ Pr s.
  Proof.
    intros Ht. induction fuel as [|fuel IH]; intros ms out Hms Hout d s Hin; cbn in Hin.
    - apply in_rev in Hin. eauto.
    - set (ms' := filter _ ms) in Hin.
      assert (Hms' : forall d s, In (d, s) ms' -> Pr d /\ Pr s).
      { intros d' s' H. apply filter_In in H as [H _]. eauto. }
      destruct ms' as [|[d0 s0] rest] eqn:Em; [apply in_rev in Hin; eauto|].
      destruct (find _ _) as [[d1 s1]|] eqn:Ef.
      + apply find_some in Ef as [Ef _]. eapply IH; [| |exact Hin].
        * intros d' s' H. apply Hms'.
          assert (Hrm : forall l, In (d', s') (remove_dst (preg_eqb T) d1 l) -> In (d', s') l).
          { induction l as [|[x y] l IHl]; cbn; [tauto|].
            destruct (preg_eqb T d1 x); [tauto|]. intros [E|E]; [now left|right; auto]. }
          exact (Hrm _ H).
        * intros d' s' [E|E]; [inversion E; subst; eauto|eauto].
      + eapply IH; [| |exact Hin].
        * intros d' s' H. apply in_map_iff in H as ([x y] & E & H). inversion E; subst.
          destruct (Hms' _ _ H). split; auto. destruct (preg_eqb T y d0); auto.
        * intros d' s' [E|E]; [inversion E; subst|eauto]. split; auto.
          exact (proj1 (Hms' _ _ (or_introl eq_refl))).
  Qed.

  Lemma arg_moves_ok n dsts srcs l : arg_moves T dsts srcs = OK l ->
    (forall r, In r dsts -> G r) -> (forall r, In r srcs -> G r) -> Forall (Pi n) l.
  Proof.
    unfold arg_moves. destruct (_ <=? _)%nat; [|discriminate]. intros [= <-] Hd Hs.
    apply Forall_map, Forall_forall. intros [d s] Hin.
    destruct (pm_loop_regs G _ H0 (combine dsts srcs) [] ltac:(intros d' s' H; split;
      [apply Hd; eapply in_combine_l, H | apply Hs; eapply in_combine_r, H]) ltac:(intros ? ? []) d s Hin) as [G1 G2].
    split; [|exact I]. intros r [<-|[<-|[]]]; auto.
  Qed.

  Lemma cc_body_ok n l : forall site l' s', cc_body T site l = OK (l', s') ->
    Forall (Pi n) l -> Forall (Pi n) l'.
  Proof.
    induction l as [|i l IH]; intros site l' s' H Hl; cbn in H.
    - injection H as <- _. constructor.
    - inversion Hl as [|? ? Hi Hl']; subst.
      destruct i; try (apply res_bind_ok in H as ([l2 s2] & H1 & H); injection H as <- _;
                       constructor; [exact Hi | eapply IH; eauto]).
      apply res_bind_ok in H as (mv & Hmv & H). apply res_bind_ok in H as ([l2 s2] & H1 & H).
      injection H as <- _. destruct Hi as [Hr _].
      apply Forall_app. split; [eapply arg_moves_ok; [exact Hmv|auto|]|].
      { intros r Hin. apply Hr. right. exact Hin. }
      constructor; [split; [intros r []|exact I]|]. constructor; [|eapply IH; eauto].
      split; [|exact I]. intros r [<-|[<-|[]]]; [apply Hr; now left|exact Hret].
  Qed.

  Theorem callconv_blocks pe c : CallConvproof.cc_fun_ok T A pe -> slots_ok pe -> callconv T pe = OK c ->
    forall b blk, PositiveMap.find b (mf_blocks c) = Some blk ->
      Forall (fun i => Frameproof.regs_ok T (instr_defs i ++ instr_uses i) /\ Frameproof.slot_ok T (mf_nslots c) i)
        (mb_body blk) /\ Frameproof.regs_ok T (term_uses (mb_term blk)).
  Proof.
    intros Hok Hsl H. unfold callconv in H.
    apply res_bind_ok in H as (pm & Hpm & H). apply res_bind_ok in H as ([bs x] & Hf & H).
    injection H as <-. cbn [mf_blocks mf_nslots].
    assert (Hpm' : Forall (Pi (mf_nslots pe)) pm).
    { eapply arg_moves_ok; [exact Hpm| |].
      - intros r Hr. apply HA, (CallConvproof.cf_params_A T A pe Hok), Hr.
      - intros r Hr. apply Harg. rewrite <- (firstn_skipn (List.length (mf_params pe)) (arg_regs T)).
        apply in_or_app; now left. }
    set (InvC := fun (bs : PositiveMap.tree (mblock (opc T) (preg T))) => forall k blk, PositiveMap.find k bs = Some blk ->
      Forall (Pi (mf_nslots pe)) (mb_body blk) /\ Frameproof.regs_ok T (term_uses (mb_term blk))).
    enough (Hinv : InvC bs) by exact Hinv.
    refine (fold_res_inv _ (fun '(bs, _) => InvC bs) _ _ (bs, x) _ Hf _); cycle 1.
    { intros [bs0 s0] [= <-] k blk E. rewrite PositiveMap.gempty in E. discriminate. }
    intros a [b pb] st Hin E. destruct a as [err|[bs1 s1]]; cbn in E; [discriminate|].
    exists (bs1, s1). split; [reflexivity|]. intros Hinv.
    apply PositiveMap.elements_complete in Hin.
    destruct (CallConvproof.cf_blocks T A pe Hok _ _ Hin) as (_ & Hbok & Htok & _).
    assert (Hbody : Forall (Pi (mf_nslots pe)) (mb_body pb)).
    { apply Forall_forall. intros i Hi. split; [intros r Hr; exact (bok_regs _ _ Hbok _ Hi _ Hr)|].
      pose proof (proj1 (Forall_forall _ _) (Hsl _ _ Hin) _ Hi) as Hs. destruct i; exact Hs. }
    destruct (cc_body T s1 (mb_body pb)) as [err|[body s2]] eqn:Ecb; cbn in E; [discriminate|].
    pose proof (cc_body_ok _ _ _ _ _ Ecb Hbody) as Hb'.
    assert (Hb2 : Forall (Pi (mf_nslots pe)) (if Pos.eqb b (mf_entry pe) then pm ++ body else body)).
    { destruct (Pos.eqb b (mf_entry pe)); auto. apply Forall_app; auto. }
    pose proof (tok_regs _ _ Htok) as Ht.
    assert (Hadd : forall blk, Forall (Pi (mf_nslots pe)) (mb_body blk) -> Frameproof.regs_ok T (term_uses (mb_term blk)) ->
              InvC (PositiveMap.add b blk bs1)).
    { intros blk H1 H2 k blk' E'. destruct (Pos.eq_dec k b) as [->|Hne].
      - rewrite PositiveMap.gss in E'. injection E' as <-. auto.
      - rewrite PositiveMap.gso in E' by auto. exact (Hinv _ _ E'). }
    destruct (mb_term pb) as [r|bj|o ss bt bf| |] eqn:Et; cbn in E; injection E as <-; apply Hadd; cbn; auto; try (intros ? []).
    apply Forall_app. split; [exact Hb2|]. constructor; [|constructor].
    split; [|exact I]. intros q [<-|[<-|[]]]; [exact Hret | apply Ht; now left].
  Qed.
End CCFrame.

(** ** RV64 *)

Lemma rv_G (r : rreg) : ~ In (rnum r) [2; 1; 6; 7]%N -> G T_rv r.
Proof. intros H Hin. apply H. change (In (rnum r) (map rnum (Frameproof.XR T_rv))). apply in_map, Hin. Qed.

Ltac rv_list := let H := fresh in
  intros H; cbn [alloc_regs arg_regs callee_saved T_rv rv_alloc rv_args rv_callee_saved] in H;
  apply in_map_iff in H as (? & <- & H); cbn in H;
  repeat (destruct H as [<-|H]); try contradiction.

Lemma rv_alloc_G r : In r (alloc_regs T_rv) -> G T_rv r.
Proof. rv_list; apply rv_G; vm_compute; intuition discriminate. Qed.
Lemma rv_args_G r : In r (arg_regs T_rv) -> G T_rv r.
Proof. rv_list; apply rv_G; vm_compute; intuition discriminate. Qed.
Lemma rv_tmp0_G : G T_rv (tmp0 T_rv).
Proof. apply rv_G; vm_compute; intuition discriminate. Qed.
Lemma rv_ret_G : G T_rv (ret_reg T_rv).
Proof. apply rv_G; vm_compute; intuition discriminate. Qed.

Lemma rv_fr_target : Frameproof.fr_target T_rv.
Proof.
  pose proof rv_target_proofs as TP. constructor.
  - exact (tp_addi T_rv TP).
  - exact (tp_li T_rv TP).
  - exact (tp_ld T_rv TP).
  - exact (tp_sd T_rv TP).
  - exact (tp_bltu T_rv TP).
  - intros o n sx off H. destruct o; cbn in H; try discriminate. injection H as <- _ _. lia.
  - intros o n off H. destruct o; cbn in H; try discriminate. injection H as <- _. lia.
  - apply (NoDup_map_inv rnum). vm_compute. repeat constructor; cbn; intuition discriminate.
  - intros r. rv_list; apply Glue.rv_notin; vm_compute; intuition discriminate.
Qed.

Lemma layout_top ap main base limit top img : layout ap main base limit top = OK img -> img_stk_top img = top.
Proof.
  unfold layout. intros H. apply res_bind_ok in H as (tm & _ & H). apply res_bind_ok in H as (stub & _ & H).
  apply res_bind_ok in H as ([[code ras] pc] & _ & H). inversion H; subst img. reflexivity.
Qed.

Section Image.
  Context (ap : aprog ropc rreg) (main : fname) (img : image)
    (L : layout ap main Compiler.rv_base Compiler.rv_stk_limit Compiler.rv_stk_top = OK img).
  Abbreviation e := (Flatten.env_of img).

  Lemma img_limit : stk_limit e = Compiler.rv_stk_limit.
  Proof. exact (proj2 (Glue.layout_inv _ _ _ _ _ _ L)). Qed.
  Lemma img_top : stk_top e = Compiler.rv_stk_top.
  Proof. exact (layout_top _ _ _ _ _ _ L). Qed.

  Lemma img_fr_env : Frameproof.fr_env e.
  Proof.
    constructor; rewrite ?img_limit, ?img_top; apply Z.leb_le; vm_compute; reflexivity.
  Qed.

  Lemma fold_rset_other l rs k : (forall r v, In (r, v) l -> N.succ_pos r <> k) ->
    PositiveMap.find k (fold_left (fun rs '(r, v) => rset r v rs) l rs) = PositiveMap.find k rs.
  Proof.
    revert rs; induction l as [|[r v] l IH]; intros rs H; cbn; [reflexivity|].
    rewrite IH by (intros; eapply H; right; eauto). unfold rset.
    destruct (r =? 0)%N; [reflexivity|]. apply PositiveMap.gso. intros E; eapply H; [left; reflexivity|auto].
  Qed.

  Lemma asm_regs0_sp args : Flatten.asm_regs0 img args (sp T_rv) = repr Compiler.rv_stk_top.
  Proof.
    unfold Flatten.asm_regs0, Flatten.ms_start, rget. cbn [regs rnum sp T_rv proj1_sig r_sp xr].
    vm_compute (N.succ_pos 2). unfold rset at 1. cbn [N.eqb]. rewrite PositiveMap.gso by discriminate.
    unfold rvm_init. cbn [regs]. rewrite fold_rset_other.
    - unfold rset. cbn [N.eqb]. rewrite PositiveMap.gss. now rewrite <- img_top.
    - intros r v H. apply in_combine_l in H. cbn in H.
      repeat (destruct H as [<-|H]); try contradiction; discriminate.
  Qed.

  (** Flatten's initial state is related to itself by [fr_st]. *)
  Lemma fr_st_init fn args : Frameproof.fr_st T_rv e fn (Flatten.asm_regs0 img args) cmem_empty
                                               (Flatten.asm_regs0 img args) cmem_empty.
  Proof.
    split; [reflexivity|]. split; [intros a _; reflexivity|]. split.
    - rewrite asm_regs0_sp, img_limit, img_top. split; apply Z.leb_le; vm_compute; reflexivity.
    - intros a H. unfold accessible, cmem_empty in H. cbn [cm_acc] in H. rewrite PositiveMap.mem_find, PositiveMap.gempty in H. discriminate.
  Qed.

  (** P14 at the image's environment. *)
  Lemma P14_img : forall lp sdp nm fn f c fr F rs m rs' m',
    @Build.build (opc T_rv) lp = OK (sdp, nm) -> PositiveMap.find fn sdp = Some f ->
    Middle.stage_cc T_rv f = OK c -> frame T_rv Compiler.rv_stk_limit c = OK (fr, F) -> fsz e fn = F ->
    Frameproof.fr_st T_rv e fn rs m rs' m' ->
    frefines (Middle.fr_call T_rv (Frameproof.fr_st T_rv e)) (Middle.fr_ans T_rv (Frameproof.fr_ar T_rv))
      (Frameproof.fr_ar T_rv fn rs m rs' m') (abi_fun T_rv e fn c rs m) (frm_fun T_rv e fn fr rs' m').
  Proof.
    intros lp sdp nm fn f c fr F rs m rs' m' _ _ Hc Hfr Hfsz HFS.
    unfold Middle.stage_cc in Hc. apply res_bind_ok in Hc as (pe & Hpe & Hc).
    refine (Frameproof.frame_correct T_rv e Compiler.rv_stk_limit fn c fr F rs m rs' m'
              rv_fr_target img_fr_env (Logic.eq_sym img_limit) _ Hfr Hfsz HFS).
    exact (callconv_blocks T_rv (alloc_regs T_rv) rv_alloc_G rv_tmp0_G rv_args_G rv_ret_G pe c
             (Glue.cc_fun_ok_stage T_rv rv_target_proofs f pe Hpe) (stage_pe_slots T_rv f pe Hpe) Hc).
  Qed.
End Image.

(** ** The middle theorem for RV64, with no open hypothesis: the SDag program [build] produces
    against the assembly [compile_asm] returns, at the environment of the laid-out image. *)
Theorem middle_correct_rv lp ap main img sdp nm fn args m s rs rs' m' :
  Compiler.compile_asm T_rv Compiler.rv_stk_limit lp = OK ap -> wf_aprog_b ap = true ->
  layout ap main Compiler.rv_base Compiler.rv_stk_limit Compiler.rv_stk_top = OK img ->
  @Build.build (opc T_rv) lp = OK (sdp, nm) ->
  Middle.cc_call T_rv _ _ (CCall fn args m s) (AbiCall T_rv fn rs m) ->
  Frameproof.fr_st T_rv (Flatten.env_of img) fn rs m rs' m' ->
  refines (fun x y => exists w, Middle.cc_ans T_rv _ _ (CCall fn args m s) x (AbiCall T_rv fn rs m) w /\
                                Frameproof.fr_ar T_rv fn rs m rs' m' w y)
    (sd_prog T_rv (Flatten.env_of img) sdp _ (CCall fn args m s))
    (asm_prog T_rv (Flatten.env_of img) ap _ (AbiCall T_rv fn rs' m')).
Proof.
  intros Hc W L Hb Hcc HFS.
  exact (Middle.middle_correct T_rv rv_target_proofs Scheduleproof.rv_Hld Expandproof.rv_li_imm
    (Flatten.env_of img) Compiler.rv_stk_limit
    (rv_isel_combine_correct (Flatten.env_of img)) (rv_isel_dag_correct (Flatten.env_of img))
    (Glue.P13_of_callconv T_rv rv_target_proofs (Flatten.env_of img) Glue.rv_cc_target (Glue.img_cc_env _ _ _ _ Hc L))
    (Frameproof.fr_st T_rv (Flatten.env_of img)) (Frameproof.fr_ar T_rv) (P14_img ap main img L)
    lp ap sdp nm fn args m s rs rs' m' Hc Hb (fun g a Hin => Glue.img_fsz_frame _ _ _ _ _ _ g a L W Hin) Hcc HFS).
Qed.
