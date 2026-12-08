(** * P10: the interference graph of an SSA function is chordal (Hack–Goos, Lemma 14, Theorem 15):
    the reverse of [hg_color]'s assignment order is a perfect elimination order. *)

From Stdlib Require Import List PArith Arith Lia.
From Stdlib Require Import FSets.FMapPositive MSets.MSetPositive.
From Vellvm.Codegen Require Import Lib.Res Sem.FunSem IR.MIR Target.Desc
  Analysis.Dom Analysis.Live Analysis.SSA Analysis.Domproof Analysis.Liveproof Analysis.SSAproof
  RegAlloc.Interface RegAlloc.HackGoos RegAlloc.HackGoosproof.
Import ListNotations.

(** ** Graphs on vregs (Definitions 9–10). *)

Definition graph := vreg -> vreg -> Prop.

(** [v] is simplicial in the subgraph induced by [S ∪ {v}]: its neighbours in [S] form a clique. *)
Definition simplicial (G : graph) (S : vreg -> Prop) (v : vreg) : Prop :=
  forall a b, S a -> S b -> G v a -> G v b -> a <> b -> G a b.

(** Perfect elimination order: each vertex is simplicial among the vertices after it. *)
Definition peo (G : graph) (l : list vreg) : Prop :=
  NoDup l /\ (forall u v, G u v -> In u l) /\
  forall l1 v l2, l = l1 ++ v :: l2 -> simplicial G (fun a => In a l2) v.

(** Every cycle of length at least 4 has a chord. *)
Definition chordal (G : graph) : Prop :=
  forall c, NoDup c -> 4 <= List.length c ->
    (forall j, S j < List.length c -> G (nth j c 1%positive) (nth (S j) c 1%positive)) ->
    G (nth (List.length c - 1) c 1%positive) (nth 0 c 1%positive) ->
    exists p q, p + 1 < q < List.length c /\ ~ (p = 0 /\ q = List.length c - 1) /\
      G (nth p c 1%positive) (nth q c 1%positive).

Lemma peo_min (c l : list vreg) : (forall z, In z c -> In z l) -> c <> [] ->
  exists l1 v l2, l = l1 ++ v :: l2 /\ In v c /\ forall z, In z c -> z <> v -> In z l2.
Proof.
  induction l as [|h l IH]; intros Hc Hn.
  - destruct c as [|z c]; [congruence|]. destruct (Hc z (or_introl eq_refl)).
  - destruct (in_dec Pos.eq_dec h c) as [Hh|Hh].
    + exists [], h, l. split; [auto|]. split; [auto|]. intros z Hz Hne. destruct (Hc z Hz); [congruence|auto].
    + destruct IH as (l1 & v & l2 & -> & Hv & H).
      * intros z Hz. destruct (Hc z Hz) as [<-|]; [contradiction|auto].
      * auto.
      * exists (h :: l1), v, l2. auto.
Qed.

Theorem peo_chordal (G : graph) l : (forall u v, G u v -> G v u) -> peo G l -> chordal G.
Proof.
  intros Gs (ND & Hl & Hs) c NDc Hk Hcyc Hlast. set (k := List.length c) in *.
  assert (Ek : k = List.length c) by reflexivity. set (n := fun j => nth j c 1%positive).
  assert (Hin : forall z, In z c -> In z l).
  { intros z Hz. apply (In_nth _ _ 1%positive) in Hz as (j & Hj & <-).
    destruct (Nat.eq_dec j (k - 1)) as [->|]; [eapply Hl; exact Hlast|]. eapply Hl. apply Hcyc. lia. }
  destruct (peo_min c l Hin) as (l1 & v & l2 & El & Hv & Hafter); [intros Ec; rewrite Ec in Ek; simpl in Ek; lia|].
  specialize (Hs l1 v l2 El).
  apply (In_nth _ _ 1%positive) in Hv as (i & Hi & Ev).
  assert (Hdist : forall p, p < k -> p <> i -> In (n p) l2).
  { intros p Hp Hpi. apply Hafter; [apply nth_In; auto|]. rewrite <- Ev. intros E.
    apply Hpi. eapply (proj1 (NoDup_nth c 1%positive)); eauto. }
  assert (Hne : forall p q, p < k -> q < k -> p <> q -> n p <> n q).
  { intros p q Hp Hq Hpq E. apply Hpq. eapply (proj1 (NoDup_nth c 1%positive)); eauto. }
  destruct (Nat.eq_dec i 0) as [->|Hi0]; [|destruct (Nat.eq_dec i (k - 1)) as [->|Hik]].
  - exists 1, (k - 1). split; [lia|]. split; [lia|]. apply Gs.
    apply (Hs (n (k - 1)) (n 1)); try (apply Hdist; lia); [rewrite <- Ev; apply Gs, Hlast| |apply Hne; lia].
    rewrite <- Ev. apply (Hcyc 0). lia.
  - exists 0, (k - 2). split; [lia|]. split; [lia|]. apply Gs.
    apply (Hs (n (k - 2)) (n 0)); try (apply Hdist; lia); [|rewrite <- Ev; apply Hlast|apply Hne; lia].
    rewrite <- Ev. apply Gs. replace (k - 1) with (S (k - 2)) by lia. apply Hcyc. lia.
  - exists (i - 1), (S i). split; [lia|]. split; [lia|].
    apply (Hs (n (i - 1)) (n (S i))); try (apply Hdist; lia); [| |apply Hne; lia].
    + rewrite <- Ev. apply Gs. replace i with (S (i - 1)) at 2 by lia. apply Hcyc. lia.
    + rewrite <- Ev. apply Hcyc. lia.
Qed.

Lemma prefix_incl (A B P Q : list vreg) x : NoDup (A ++ x :: B) -> A ++ x :: B = P ++ Q -> In x P ->
  forall y, In y A -> In y P.
Proof.
  revert P; induction A as [|a A IH]; intros P ND E Hx y Hy; [destruct Hy|].
  destruct P as [|p P]; [destruct Hx|]. simpl in E. injection E as -> E.
  destruct Hy as [<-|Hy]; [left; auto|right].
  inversion ND as [|? ? Ha ND']; subst.
  destruct Hx as [->|Hx]; [exfalso; apply Ha, in_or_app; right; left; auto|].
  eapply IH; eauto.
Qed.

(** ** The interference graph. *)
Section Interf.
  Context (T : TargetData) (f : mfun (opc T) vreg).

  Definition interf : graph := fun u v => u <> v /\ exists b i, live_at f u b i /\ live_at f v b i.

  Lemma interf_sym u v : interf u v -> interf v u.
  Proof. intros [Hne (b & i & H1 & H2)]. split; [auto|]. eauto. Qed.

  Context (Hwf : wf_mssa T f) (L : live_info) (HL : liveness f = OK L).
  Let W := check_mssa_sound f Hwf.
  Let ND := ssa_unique f W.

  (** Lemma 14: the reverse of the assignment order of [hg_color] is a perfect elimination order. *)
  Theorem interf_peo D : dominators f = OK D -> peo interf (rev (map fst (events T f L D))).
  Proof.
    intros HD. pose proof (events_nodup T f W L D) as NDe. split; [now apply NoDup_rev|]. split.
    - intros u v [_ (b & i & Hu & _)]. apply in_rev. rewrite rev_involutive.
      destruct (live_dom f W _ _ _ Hu) as (s & Hs & _).
      apply in_map_iff. eexists; split; [|exact (ev_of_site T f W L D u s Hs)]. reflexivity.
    - intros l1 x l2 El.
      assert (Ev : map fst (events T f L D) = rev l2 ++ x :: rev l1)
        by (rewrite <- (rev_involutive (map fst _)), El, rev_app_distr; simpl; rewrite <- app_assoc; reflexivity).
      (* an earlier neighbour of [x] is live right after the definition of [x] *)
      assert (Key : forall y, In y l2 -> interf x y ->
                exists sx, site_of f x = Some sx /\ live_at f y (sblock f sx) (spos sx)).
      { intros y Hy [Hne (b & i & Hx & Hyl)].
        destruct (live_dom f W _ _ _ Hx) as (sx & Hsx & Dx), (live_dom f W _ _ _ Hyl) as (sy & Hsy & Dy).
        exists sx. split; [auto|].
        destruct (live_at_block f _ _ _ Hx) as [blk B].
        destruct (site_chain f sy sx b i (reach_block f W _ _ B) Dy Dx) as [H|[H|<-]].
        - eapply live_at_def; eauto.
        - exfalso. destruct (order_split T f W L D HD x y sx sy Hsx Hsy H) as (P & Q & E & HxP & HyP).
          apply HyP. rewrite Ev in NDe.
          apply (prefix_incl (rev l2) (rev l1) (map fst P) (map fst Q) x NDe); auto.
          + rewrite <- Ev, E, List.map_app. reflexivity.
          + exact (proj1 (in_rev l2 y) Hy).
        - destruct sy as [|a|a k].
          + eapply live_at_def; eauto.
          + eapply live_at_def; eauto.
          + exfalso. apply Hne. eapply site_instr_eq; eauto. }
      intros a b Ha Hb Hxa Hxb Hab.
      destruct (Key a Ha Hxa) as (sx & Hsx & La), (Key b Hb Hxb) as (sx' & Hsx' & Lb).
      rewrite Hsx in Hsx'. injection Hsx' as <-. split; [auto|]. eauto.
  Qed.

  (** Theorem 15: the interference graph is chordal. *)
  Corollary interf_chordal : chordal interf.
  Proof.
    destruct (check_mssa_dom f Hwf) as [D HD].
    exact (peo_chordal interf _ interf_sym (interf_peo D HD)).
  Qed.
End Interf.
