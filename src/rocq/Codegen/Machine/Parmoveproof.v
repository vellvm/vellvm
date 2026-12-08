(** * Correctness of [parmove] (Hack--Goos, Theorem 16). *)

From Stdlib Require Import List Bool Arith Lia.
From Vellvm.Codegen Require Import Machine.Parmove.
Import ListNotations.

Section Proof.
  Context {R V : Type} (eqb : R -> R -> bool) (eqb_spec : forall a b, eqb a b = true <-> a = b).

  Lemma eqb_refl a : eqb a a = true.
  Proof. apply eqb_spec; reflexivity. Qed.

  Lemma eqb_neq a b : a <> b -> eqb a b = false.
  Proof. intros H; destruct (eqb a b) eqn:E; auto; apply eqb_spec in E; congruence. Qed.

  Lemma Rdec (a b : R) : {a = b} + {a <> b}.
  Proof.
    destruct (eqb a b) eqn:E; [left; apply eqb_spec; auto|right; intros ->; rewrite eqb_refl in E; discriminate].
  Qed.

  (** Sequential and parallel semantics on a register file [R -> V]. *)
  Definition updv (rs : R -> V) (d : R) (v : V) : R -> V := fun x => if eqb x d then v else rs x.

  Fixpoint seq_exec (l : list (R * R)) (rs : R -> V) : R -> V :=
    match l with [] => rs | (d, s) :: l => seq_exec l (updv rs d (rs s)) end.

  Fixpoint par (ms : list (R * R)) (rs : R -> V) (r : R) : V :=
    match ms with [] => rs r | (d, s) :: ms => if eqb r d then rs s else par ms rs r end.

  (** Every read of the sequence satisfies [P] at the time it happens. *)
  Fixpoint reads_ok (P : V -> Prop) (l : list (R * R)) (rs : R -> V) : Prop :=
    match l with [] => True | (d, s) :: l => P (rs s) /\ reads_ok P l (updv rs d (rs s)) end.

  Lemma updv_eq rs d v : updv rs d v d = v.
  Proof. unfold updv; rewrite eqb_refl; auto. Qed.
  Lemma updv_neq rs d v x : x <> d -> updv rs d v x = rs x.
  Proof. intros H; unfold updv; rewrite eqb_neq; auto. Qed.

  Lemma in_fst {A B} (a : A) (b : B) l : In (a, b) l -> In a (map fst l).
  Proof. intros H; apply in_map_iff; exists (a, b); auto. Qed.
  Lemma in_snd {A B} (a : A) (b : B) l : In (a, b) l -> In b (map snd l).
  Proof. intros H; apply in_map_iff; exists (a, b); auto. Qed.
  Lemma in_fst_inv {A B} (a : A) (l : list (A * B)) : In a (map fst l) -> exists b, In (a, b) l.
  Proof. intros H; apply in_map_iff in H as [[x y] [<- H]]; eauto. Qed.
  Lemma in_snd_inv {A B} (b : B) (l : list (A * B)) : In b (map snd l) -> exists a, In (a, b) l.
  Proof. intros H; apply in_map_iff in H as [[x y] [<- H]]; eauto. Qed.

  Lemma par_notin ms rs r : ~ In r (map fst ms) -> par ms rs r = rs r.
  Proof.
    induction ms as [|[d s] ms IH]; cbn; auto; intros H.
    rewrite eqb_neq by (intros ->; tauto); auto.
  Qed.

  Lemma par_in ms rs d s : NoDup (map fst ms) -> In (d, s) ms -> par ms rs d = rs s.
  Proof.
    induction ms as [|[d' s'] ms IH]; cbn; [tauto|]; intros Hnd [H|H]; inversion Hnd; subst.
    - inversion H; subst; rewrite eqb_refl; auto.
    - rewrite eqb_neq; auto. intros ->; apply H2; eapply in_fst; eauto.
  Qed.

  Lemma nodup_in_fst (ms : list (R * R)) d s s' :
    NoDup (map fst ms) -> In (d, s) ms -> In (d, s') ms -> s = s'.
  Proof.
    induction ms as [|[a b] ms IH]; cbn; [tauto|]; intros Hnd H1 H2; inversion Hnd; subst.
    destruct H1 as [H1|H1], H2 as [H2|H2]; try congruence.
    - inversion H1; subst; exfalso; eapply H3, in_fst; eauto.
    - inversion H2; subst; exfalso; eapply H3, in_fst; eauto.
    - eauto.
  Qed.

  (** ** Facts about the three list operations of [pm_loop]. *)
  Definition nontriv : R * R -> bool := fun '(d, s) => negb (eqb d s).

  Lemma nodup_filter_fst (f : R * R -> bool) ms : NoDup (map fst ms) -> NoDup (map fst (filter f ms)).
  Proof.
    induction ms as [|[d s] ms IH]; cbn; auto; intros Hnd; inversion Hnd; subst.
    destruct (f (d, s)); cbn; auto. constructor; auto.
    intros H; apply in_fst_inv in H as [b H]; apply filter_In in H as [H _]; eapply H1, in_fst; eauto.
  Qed.

  Lemma in_filt x ms : In x (filter nontriv ms) <-> In x ms /\ fst x <> snd x.
  Proof.
    rewrite filter_In; destruct x as [d s]; cbn.
    split; intros [H1 H2]; split; auto.
    - intros ->; rewrite eqb_refl in H2; discriminate.
    - rewrite eqb_neq; auto.
  Qed.

  Lemma par_filt ms rs r : NoDup (map fst ms) -> par (filter nontriv ms) rs r = par ms rs r.
  Proof.
    induction ms as [|[d s] ms IH]; cbn; auto; intros Hnd; inversion Hnd; subst.
    destruct (eqb d s) eqn:E; cbn.
    - apply eqb_spec in E; subst. destruct (eqb r s) eqn:E2; auto.
      apply eqb_spec in E2; subst. rewrite IH by auto.
      rewrite par_notin; auto.
    - rewrite IH; auto.
  Qed.

  Lemma in_remove_dst d ms x : NoDup (map fst ms) -> In x (remove_dst eqb d ms) <-> In x ms /\ fst x <> d.
  Proof.
    induction ms as [|[d' s'] ms IH]; cbn; [tauto|]; intros Hnd; inversion Hnd; subst.
    destruct (eqb d d') eqn:E.
    - apply eqb_spec in E; subst. split; [intros H; split; auto; destruct x; cbn; intros ->; eapply H1, in_fst; eauto|].
      intros [[<-|H] H']; [cbn in H'; congruence|auto].
    - cbn. rewrite IH by auto. split; [intros [<-|[H H']]; split; auto; cbn; intros ->; rewrite eqb_refl in E; discriminate|].
      intros [[<-|H] H']; auto.
  Qed.

  Lemma remove_dst_props d ms : NoDup (map fst ms) -> In d (map fst ms) ->
    NoDup (map fst (remove_dst eqb d ms)) /\ S (length (remove_dst eqb d ms)) = length ms.
  Proof.
    induction ms as [|[d' s'] ms IH]; cbn; [tauto|]; intros Hnd Hin; inversion Hnd; subst.
    destruct (eqb d d') eqn:E; auto.
    assert (d <> d') by (intros ->; rewrite eqb_refl in E; discriminate).
    destruct Hin as [Hin|Hin]; [congruence|].
    destruct (IH H2 Hin) as [IH1 IH2]; cbn; split; auto.
    constructor; auto. intros Hx; apply in_fst_inv in Hx as [b Hx].
    apply in_remove_dst in Hx as [Hx _]; auto. eapply H1, in_fst; eauto.
  Qed.

  Definition subst_src (tmp d0 : R) : R * R -> R * R := fun '(d, s) => (d, if eqb s d0 then tmp else s).

  Lemma map_fst_subst tmp d0 ms : map fst (map (subst_src tmp d0) ms) = map fst ms.
  Proof. induction ms as [|[d s] ms IH]; cbn; f_equal; auto. Qed.

  Lemma in_subst tmp d0 ms x y :
    In (x, y) (map (subst_src tmp d0) ms) <-> exists s, In (x, s) ms /\ y = if eqb s d0 then tmp else s.
  Proof.
    rewrite in_map_iff; split.
    - intros [[a b] [H1 H2]]; cbn in H1; inversion H1; subst; eauto.
    - intros [s [H ->]]; exists (x, s); auto.
  Qed.

  Lemma is_src_iff ms r : is_src eqb ms r = true <-> In r (map snd ms).
  Proof.
    unfold is_src; rewrite existsb_exists; split.
    - intros [[d s] [H1 H2]]; apply eqb_spec in H2; subst; eapply in_snd; eauto.
    - intros H; apply in_snd_inv in H as [a H]; exists (a, r); rewrite eqb_refl; auto.
  Qed.

  Lemma loop_app fuel tmp : forall ms out, pm_loop eqb fuel tmp ms out = rev out ++ pm_loop eqb fuel tmp ms [].
  Proof.
    induction fuel as [|fuel IH]; intros ms out; cbn; [rewrite app_nil_r; auto|].
    destruct (filter _ ms) as [|[d0 s0] l]; [rewrite app_nil_r; auto|].
    destruct (find _ _) as [[d s]|].
    - rewrite IH, (IH _ [_]); cbn; rewrite <- app_assoc; auto.
    - rewrite IH, (IH _ [_]); cbn; rewrite <- app_assoc; auto.
  Qed.

  (** Fuel measure: a cycle break is always followed by an ordinary move. *)
  Definition enough (fuel : nat) (ms : list (R * R)) : Prop :=
    2 * length ms < fuel \/
    (2 * length ms <= fuel /\ exists d s, In (d, s) ms /\ d <> s /\ ~ In d (map snd ms)).

  Lemma loop_correct tmp : forall fuel ms rs, enough fuel ms -> NoDup (map fst ms) -> ~ In tmp (map fst ms) ->
    (forall r, r <> tmp -> seq_exec (pm_loop eqb fuel tmp ms []) rs r = par ms rs r) /\
    (forall P, (forall s, In s (map snd ms) -> P (rs s)) -> reads_ok P (pm_loop eqb fuel tmp ms []) rs) /\
    (forall d s, In (d, s) (pm_loop eqb fuel tmp ms []) ->
       (In d (map fst ms) \/ d = tmp) /\ (In s (map snd ms) \/ s = tmp)).
  Proof.
    induction fuel as [|fuel IH]; intros ms rs Hen Hnd Ht.
    { exfalso. destruct Hen as [H|[H [d [s [Hin _]]]]]; [lia|destruct ms; cbn in *; [tauto|lia]]. }
    cbn [pm_loop]. fold nontriv.
    assert (Hfnd := nodup_filter_fst nontriv ms Hnd).
    assert (Hfpar := fun rs r => par_filt ms rs r Hnd).
    assert (Hflen : length (filter nontriv ms) <= length ms) by apply filter_length_le.
    assert (Hfin := fun x => in_filt x ms).
    destruct (filter nontriv ms) as [|[d0 s0] mf] eqn:Hmf.
    { cbn; split; [|split; [auto|tauto]]. intros r _; rewrite <- Hfpar; auto. }
    set (mf0 := (d0, s0) :: mf) in *.
    assert (Hdst : forall x, In x (map fst mf0) -> In x (map fst ms)).
    { intros x Hx; apply in_fst_inv in Hx as [b Hx]; apply Hfin in Hx as [Hx _]; eapply in_fst; eauto. }
    assert (Hsrc : forall x, In x (map snd mf0) -> In x (map snd ms)).
    { intros x Hx; apply in_snd_inv in Hx as [b Hx]; apply Hfin in Hx as [Hx _]; eapply in_snd; eauto. }
    destruct (find _ mf0) as [[d s]|] eqn:Hf.
    - (* ordinary move [(d, s)] *)
      apply find_some in Hf as [Hin Hns]; change (negb (is_src eqb mf0 d) = true) in Hns; apply negb_true_iff in Hns.
      assert (Hns' : ~ In d (map snd mf0)) by (rewrite <- is_src_iff, Hns; discriminate).
      destruct (remove_dst_props d mf0 Hfnd (in_fst _ _ _ Hin)) as [Hrnd Hrlen].
      assert (Hrin := fun x => in_remove_dst d mf0 x Hfnd).
      assert (Hdt : d <> tmp) by (intros ->; apply Ht, Hdst; eapply in_fst; eauto).
      rewrite loop_app; cbn [rev app].
      destruct (IH (remove_dst eqb d mf0) (updv rs d (rs s))) as [IH1 [IH2 IH3]].
      { left. destruct Hen as [H|[H _]]; cbn in *; lia. }
      { auto. }
      { intros Hx; apply in_fst_inv in Hx as [b Hx]; apply Hrin in Hx as [Hx _]; apply Ht, Hdst; eapply in_fst; eauto. }
      split; [|split].
      + intros r Hr; cbn; rewrite IH1 by auto. rewrite <- Hfpar.
        destruct (in_dec Rdec r (map fst (remove_dst eqb d mf0))) as [Hx|Hx].
        * apply in_fst_inv in Hx as [s' Hx]. rewrite (par_in _ _ _ _ Hrnd Hx).
          apply Hrin in Hx as [Hx Hne]; cbn in Hne.
          rewrite (par_in _ _ _ _ Hfnd Hx), updv_neq; auto.
          intros ->; apply Hns'; eapply in_snd; eauto.
        * rewrite par_notin by auto. destruct (Rdec r d) as [->|Hne].
          { rewrite updv_eq, (par_in _ _ _ _ Hfnd Hin); auto. }
          rewrite updv_neq, par_notin; auto.
          intros Hy; apply in_fst_inv in Hy as [b Hy]; apply Hx, (in_fst _ b); apply Hrin; auto.
      + intros P HP; cbn; split; [apply HP, Hsrc; eapply in_snd; eauto|].
        apply IH2; intros x Hx. apply in_snd_inv in Hx as [a Hx]; apply Hrin in Hx as [Hx _].
        unfold updv; destruct (eqb x d); apply HP, Hsrc; eapply in_snd; eauto.
      + intros x y [Hxy|Hxy].
        { inversion Hxy; subst; split; left; [apply Hdst; eapply in_fst|apply Hsrc; eapply in_snd]; eauto. }
        destruct (IH3 _ _ Hxy) as [Hx Hy]; split.
        * destruct Hx as [Hx|Hx]; auto. apply in_fst_inv in Hx as [b Hx]; apply Hrin in Hx as [Hx _].
          left; apply Hdst; eapply in_fst; eauto.
        * destruct Hy as [Hy|Hy]; auto. apply in_snd_inv in Hy as [b Hy]; apply Hrin in Hy as [Hy _].
          left; apply Hsrc; eapply in_snd; eauto.
    - (* cycle: every destination is a source *)
      assert (Hall : forall x y, In (x, y) mf0 -> In x (map snd mf0)).
      { intros x y Hxy; pose proof (find_none _ _ Hf _ Hxy) as H; change (negb (is_src eqb mf0 x) = false) in H.
        apply negb_false_iff, is_src_iff in H; auto. }
      assert (Htsrc : ~ In tmp (map snd mf0)).
      { intros H. assert (Hl : length (tmp :: map fst mf0) <= length (map snd mf0)).
        { apply NoDup_incl_length; [constructor; [intros Hx; apply Ht, Hdst; auto|auto]|].
          intros x [<-|Hx]; auto. apply in_fst_inv in Hx as [b Hx]; eauto. }
        cbn [length] in Hl; rewrite !length_map in Hl; lia. }
      assert (Hd0 : In (d0, s0) mf0) by (left; auto).
      assert (Hd0t : d0 <> tmp) by (intros ->; apply Ht, Hdst; eapply in_fst; eauto).
      assert (Hd0s : d0 <> s0) by (apply Hfin in Hd0 as [_ H]; auto).
      set (ms' := map (subst_src tmp d0) mf0).
      assert (Hnd' : NoDup (map fst ms')) by (unfold ms'; rewrite map_fst_subst; auto).
      rewrite loop_app; cbn [rev app].
      destruct (IH ms' (updv rs tmp (rs d0))) as [IH1 [IH2 IH3]].
      { right. split.
        - unfold ms'; rewrite length_map. destruct Hen as [H|[H [d [s [Hin [Hne Hn]]]]]]; [lia|].
          exfalso; apply Hn, Hsrc, (Hall d s), Hfin; auto.
        - exists d0, s0; split; [apply in_subst; exists s0; split; auto; rewrite eqb_neq; auto|].
          split; auto. intros Hx; apply in_snd_inv in Hx as [a Hx]; apply in_subst in Hx as [s' [Hx Hy]].
          destruct (eqb s' d0) eqn:E; [congruence|]. subst s'; rewrite eqb_refl in E; discriminate. }
      { auto. }
      { unfold ms'; rewrite map_fst_subst; intros H; apply Ht, Hdst; auto. }
      split; [|split].
      + intros r Hr; cbn; rewrite IH1 by auto. rewrite <- Hfpar.
        destruct (in_dec Rdec r (map fst mf0)) as [Hx|Hx].
        * apply in_fst_inv in Hx as [s' Hx]. rewrite (par_in _ _ _ _ Hfnd Hx).
          rewrite (par_in _ _ _ (if eqb s' d0 then tmp else s') Hnd') by (apply in_subst; eauto).
          destruct (eqb s' d0) eqn:E; [apply eqb_spec in E; subst; apply updv_eq|].
          apply updv_neq; intros ->; apply Htsrc; eapply in_snd; eauto.
        * rewrite !par_notin, updv_neq; auto. unfold ms'; rewrite map_fst_subst; auto.
      + intros P HP; cbn; split; [apply HP, Hsrc, (Hall d0 s0); auto|].
        apply IH2; intros x Hx. apply in_snd_inv in Hx as [a Hx]; apply in_subst in Hx as [s' [Hx ->]].
        destruct (eqb s' d0) eqn:E; [rewrite updv_eq; apply HP, Hsrc, (Hall d0 s0); auto|].
        unfold updv; destruct (eqb s' tmp); [apply HP, Hsrc, (Hall d0 s0); auto|apply HP, Hsrc; eapply in_snd; eauto].
      + intros x y [Hxy|Hxy].
        { injection Hxy as Ex Ey; rewrite <- Ex, <- Ey; split; auto. left; apply Hsrc, (Hall d0 s0); auto. }
        destruct (IH3 _ _ Hxy) as [Hx Hy]; split.
        * destruct Hx as [Hx|Hx]; auto. left; apply Hdst; unfold ms' in Hx; rewrite map_fst_subst in Hx; auto.
        * destruct Hy as [Hy|Hy]; auto. apply in_snd_inv in Hy as [a Hy]; apply in_subst in Hy as [s' [Hy ->]].
          destruct (eqb s' d0); auto. left; apply Hsrc; eapply in_snd; eauto.
  Qed.

  (** ** Main results. [tmp] may even be a source: only [NoDup] destinations and [tmp] not a destination are needed. *)
  Lemma enough_init ms : enough (S (2 * length ms)) ms.
  Proof. left; lia. Qed.

  Theorem parmove_correct tmp ms rs :
    NoDup (map fst ms) -> ~ In tmp (map fst ms) ->
    forall r, r <> tmp -> seq_exec (parmove eqb tmp ms) rs r = par ms rs r.
  Proof. intros; eapply loop_correct; eauto using enough_init. Qed.

  Theorem parmove_reads_ok tmp ms rs (P : V -> Prop) :
    NoDup (map fst ms) -> ~ In tmp (map fst ms) ->
    (forall s, In s (map snd ms) -> P (rs s)) -> reads_ok P (parmove eqb tmp ms) rs.
  Proof. intros; eapply loop_correct; eauto using enough_init. Qed.

End Proof.

Theorem parmove_regs {R} (eqb : R -> R -> bool) (eqb_spec : forall a b, eqb a b = true <-> a = b) tmp ms :
  NoDup (map fst ms) -> ~ In tmp (map fst ms) ->
  forall d s, In (d, s) (parmove eqb tmp ms) ->
    (In d (map fst ms) \/ d = tmp) /\ (In s (map snd ms) \/ s = tmp).
Proof.
  intros Hnd Ht d s H.
  destruct (@loop_correct R unit eqb eqb_spec tmp _ ms (fun _ => tt) (enough_init ms) Hnd Ht) as [_ [_ H3]]; eauto.
Qed.

(** ** Connection to the [MIR] semantics: a [parmove] block of [MCopy]s performs the parallel update. *)
From ITree Require Import ITree Eq.
From Vellvm.Codegen Require Import Sem.Events Sem.FunSem IR.MIR Target.Desc.
Import ITreeNotations.

Section Mir.
  Context (T : TargetData) (e : env) {R : Type} (Reqb : R -> R -> bool)
    (Reqb_spec : forall a b, Reqb a b = true <-> a = b).

  Definition copies (l : list (R * R)) : list (minstr (opc T) R) := map (fun '(d, s) => MCopy d s) l.

  Lemma exec_copies fn f sp l : forall st,
    reads_ok Reqb (fun v => v <> None) l (ms_regs st) ->
    exec_body T e Reqb fn f sp st (copies l) ≈ Ret (mkMS (seq_exec Reqb l (ms_regs st)) (ms_slots st) (ms_mem st)).
  Proof.
    induction l as [|[d s] l IH]; intros st Hok; cbn in *; [destruct st; reflexivity|].
    destruct Hok as [Hs Hok]. unfold rd, of_opt.
    destruct (ms_regs st s) as [v|] eqn:E; [|congruence].
    rewrite !bind_ret_l. apply (IH (set_reg Reqb st d v)). exact Hok.
  Qed.

  Theorem parmove_mir fn f sp tmp ms st :
    NoDup (map fst ms) -> ~ In tmp (map fst ms) ->
    (forall s, In s (map snd ms) -> ms_regs st s <> None) ->
    exists rs', (forall r, r <> tmp -> rs' r = par Reqb ms (ms_regs st) r) /\
      exec_body T e Reqb fn f sp st (copies (parmove Reqb tmp ms)) ≈ Ret (mkMS rs' (ms_slots st) (ms_mem st)).
  Proof.
    intros Hnd Ht Hsrc. exists (seq_exec Reqb (parmove Reqb tmp ms) (ms_regs st)); split.
    - apply parmove_correct; auto.
    - apply exec_copies, parmove_reads_ok; auto.
  Qed.
End Mir.
