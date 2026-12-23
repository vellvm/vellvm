(** [freeze] is monotone, at the simulation indexed
    by a world.

    The port of the part on trees of Theory/FreezeMonotone.v.  The part
    on values of that file (the bits of a byte value, [strip], the
    aggregates: all before "The draw") is used as it is, at the
    relation [RP K w] of one world. *)

From Stdlib Require Import Program.Equality List String ZArith Lia.

From CTree Require Import
  CTree Eq Eq.WSim Interp.Fold Interp.Recursion Interp.WSimInterp Interp.WSimRec.

From ITree Require Import Basics.Basics.

From Vellvm Require Import
  Theory.EOURel
  Utils Numeric Syntax Params EOU VellvmIntegers
  Semantics.DynamicValues Semantics.MemoryBytes Semantics.LLVMEvents Semantics.Handlers
  Semantics.Operations Semantics.Denotation Semantics.InterpretationStack
  Theory.Refinement.InterpRefinement
  Theory.ValueRefinement Theory.FreezeFacts Theory.MemoryBytesFacts
  Theory.DenotationRelations Theory.FreezeMonotone.

From Vellvm Require Import Theory.WSimK.WSimK.
From Vellvm Require Import Theory.World Theory.DenotationRulesK.

Import ListNotations.

Section FreezeK.
  Context {Pa : Params}.
  Variable K : world.
  Context {KL : world_laws K}.

  Abbreviation mono_top := (mono_topK K).
  Abbreviation tgt_all := (tgt_allK K).

  Abbreviation has := dvalue_has_dtyp.
  Abbreviation wd := dvalue_well_defined.
  Abbreviation bitsof := dvalue_bv_to_memory_bits.
  Abbreviation DV := (draw_value (E := MCFGEtop) (B := DrawB)).
  Abbreviation FRZ := (freeze (Pa := Pa) (E := MCFGEtop) (B := DrawB)).
  Abbreviation FRZB := (freeze_base (Pa := Pa) (E := MCFGEtop) (B := DrawB)).
  Abbreviation FF := (@freeze_fields Pa MCFGEtop DrawB _ _ _ _).
  Abbreviation FE := (@freeze_elts Pa MCFGEtop DrawB _ _ _ _).

  (* the relations on the results, as families *)
  Definition frozen2K (dt : dtyp) : K -> rel dvalue dvalue :=
    fun w => frozen2 (RP K w) dt.
  Definition frozens2K (ts : list dtyp) : K -> rel (list dvalue) (list dvalue) :=
    fun w => frozens2 (RP K w) ts.

  #[export] Instance Later_frozen2 dt r' r : Later (fun w => frozen2 (RP K w) dt r' r).
  Proof. unfold frozen2. typeclasses eauto. Qed.

  #[export] Instance Later_frozens2 ts xs' xs : Later (fun w => frozens2 (RP K w) ts xs' xs).
  Proof.
    intros w w' EX. induction 1 as [| t x' x ts xs' xs Hx _ IH]; constructor; [| exact IH].
    exact (@later _ _ (fun w => frozen2 (RP K w) t x' x) _ w w' EX Hx).
  Qed.

  (** ** The draw *)

  (* the target draws: any value that [draw_ok] accepts *)
  Lemma tgt_drawK dt d :
    default_dvalue_of_dtyp dt = raise_ret d ->
    tgt_all (fun x => draw_ok dt x = true) (DV dt).
  Proof.
    intros D Y RR w s HK. unfold draw_value. rewrite D.
    eapply wsimK_Seq_l with (t := Active (Br _ _));
      [constructor; symmetry; apply bind_branch |].
    apply wsimK_br_l. intros v. destruct (draw_ok dt v) eqn:OK.
    - now apply HK.
    - apply wsimK_stuck_Seq. reflexivity.
  Qed.

  (* the source draws the value it needs, and goes on *)
  Lemma src_draw_bindK {X Y} (RR : K -> rel X Y) w dt r (x : X) (k : dvalue -> MCFGtop Y) :
    draw_ok dt r = true ->
    mono_top RR w (Ret x) (k r) ->
    mono_top RR w (Ret x) (CTree.bind (DV dt) k).
  Proof.
    intros OK H.
    eapply wsimK_Seq_l with (t := Active (CTree.bind (Ret tt) (fun _ : unit => Ret x)));
      [apply ActAct; exact (@Equ.bind_ret_l _ _ _ _ tt (fun _ : unit => Ret x)) |].
    unfold draw_value. destruct (default_dvalue_of_dtyp dt).
    1-3: eapply mono_topK_bind with (KL := KL) (SS := fun _ _ _ => False)
           (t := Ret tt) (k := fun _ : unit => Ret x);
      [apply mono_topK_fail | intros ? ? ? ? []].
    eapply mono_topK_bind with (KL := KL) (SS := fun w' _ y => w' = w /\ y = r)
      (t := Ret tt) (k := fun _ : unit => Ret x).
    - eapply wsimK_Seq_r with (s := Active (Br _ _));
        [constructor; symmetry; apply bind_branch |].
      eapply wsimK_br_r with (x := r). rewrite OK.
      apply wsimK_ret; [reflexivity | split; reflexivity].
    - intros ? [] y _ [-> ->]. exact H.
  Qed.

  Lemma src_drawK {X} (RR : K -> rel X dvalue) w dt r (x : X) :
    draw_ok dt r = true -> RR w x r -> mono_top RR w (Ret x) (DV dt).
  Proof.
    intros OK H.
    eapply wsimK_Seq_r with (s := Active (CTree.bind (DV dt) (fun y => Ret y)));
      [apply ActAct; apply Equ.bind_ret_r |].
    apply src_draw_bindK with (r := r); [exact OK |]. now tret.
  Qed.

  (** ** A byte value *)

  Ltac tgt_id :=
    cbn; unfold CTree.map;
    match goal with
    | |- tgt_allK _ _ (CTree.bind (Ret ?b) _) =>
        eapply tgt_allK_bind with (P := fun x => x = b);
        [apply tgt_allK_ret; reflexivity | intros ? ->; apply tgt_allK_ret]
    end.

  (* the target alone: no world, so any relation on pointers *)
  Lemma tgt_base_bvK (R : ptr -> ptr -> Prop) sz (bv' : dvalue_bv sz) bits dt :
    has (DVALUE_Base (DVALUE_B sz bv')) dt ->
    Forall2 (bit_refine R) (bitsof bv') bits ->
    tgt_all (fun r' => exists bvr : dvalue_bv sz,
                 r' = DVALUE_Base (DVALUE_B sz bvr) /\ frozen dt r'
                 /\ Forall2 (bit_refine R) (bitsof bvr) bits)
      (FRZB dt (DVALUE_B sz bv')).
  Proof.
    intros H F. destruct (bv_typed H) as [L ->].
    destruct bv' as [p i | x | bits'].
    1, 2: tgt_id; eexists; split; [reflexivity | split; [split; [exact H | reflexivity] | exact F]].
    cbn [freeze_base]. destruct (existsb is_poison_bit bits') eqn:EP.
    2: { tgt_id. eexists; split; [reflexivity | split; [split; [exact H |] | exact F]].
         cbn. now rewrite EP. }
    eapply tgt_allK_bind; [eapply tgt_drawK; reflexivity |].
    intros x OK. apply draw_ok_frozen in OK as [Hx Wx].
    destruct (typed_bv Hx Wx) as [bvx ->]. apply tgt_allK_ret.
    cbn [dvalue_bv_to_memory_bits] in L.
    destruct (bv_typed Hx) as [Lx _]. pose proof (bv_wd _ Wx) as Nx.
    assert (NP : existsb is_poison_bit (freeze_bits (bitsof bvx) bits') = false)
      by (apply freeze_bits_no_poison; [lia | exact Nx]).
    eexists; split; [reflexivity | split; [split |]].
    - now apply freeze_mixed_bits_typed.
    - now apply freeze_mixed_bits_wd.
    - rewrite freeze_mixed_bits_bits by exact L. now apply freeze_bits_refine_l.
  Qed.

  Ltac src_id :=
    cbn; unfold CTree.map;
    match goal with
    | |- context [CTree.bind (Ret ?b) ?k] =>
        eapply wsimK_Seq_r with (s := Active (k b));
        [apply ActAct; symmetry; exact (@Equ.bind_ret_l _ _ _ _ b k) |];
        tret
    end.

  Lemma frz_bvK w sz (bv' bv : dvalue_bv sz) dt :
    bv_refine (RP K w) bv' bv ->
    has (DVALUE_Base (DVALUE_B sz bv')) dt -> has (DVALUE_Base (DVALUE_B sz bv)) dt ->
    mono_top (frozen2K dt) w (FRZB dt (DVALUE_B sz bv')) (FRZB dt (DVALUE_B sz bv)).
  Proof.
    intros R H' H. apply (tgt_base_bvK H' R).
    intros r' (bvr & -> & [Hr Wr] & F).
    destruct (bv_typed H) as [L ->].
    assert (ID : wd (DVALUE_Base (DVALUE_B sz bv)) = true ->
                 frozen2K (DTYPE_Base (DTYPE_B sz)) w (DVALUE_Base (DVALUE_B sz bvr))
                   (DVALUE_Base (DVALUE_B sz bv))).
    { intros W. split; [split; [| split] | split]; auto. do 2 constructor. exact F. }
    destruct bv as [p i | x | bits].
    1, 2: src_id; apply ID; reflexivity.
    cbn [freeze_base]. destruct (existsb is_poison_bit bits) eqn:EP.
    2: { src_id. apply ID. cbn. now rewrite EP. }
    destruct (strip_ok (RP K w) (RP_strip KL w) Hr Wr) as (r & OK & V).
    destruct (draw_ok_frozen _ _ OK) as [Hs Ws].
    destruct (typed_bv Hs Ws) as [bvs ->]. apply vref_B_inv in V.
    apply src_draw_bindK with (r := DVALUE_Base (DVALUE_B sz bvs)); [exact OK |].
    tret.
    cbn [dvalue_bv_to_memory_bits] in L, F.
    destruct (bv_typed Hs) as [Ls _]. pose proof (bv_wd _ Ws) as Ns.
    assert (NP : existsb is_poison_bit (freeze_bits (bitsof bvs) bits) = false)
      by (apply freeze_bits_no_poison; [lia | exact Ns]).
    split; [split; [| split] | split]; auto.
    - do 2 constructor. unfold bv_refine. rewrite freeze_mixed_bits_bits by exact L.
      now apply freeze_bits_refine_r.
    - now apply freeze_mixed_bits_typed.
    - now apply freeze_mixed_bits_wd.
  Qed.

  (** ** The target alone, at any value *)

  Lemma tgt_frz_baseK dt b d :
    has (DVALUE_Base b) dt -> default_dvalue_of_dtyp dt = raise_ret d ->
    tgt_all (frozen dt) (FRZB dt b).
  Proof.
    intros H D. destruct b.
    all: first
      [ cbn [freeze_base]; eapply tgt_allK_impl; [apply draw_ok_frozen | eapply tgt_drawK; exact D]
      | eapply tgt_allK_impl;
        [| apply (tgt_base_bvK H (bits_refine_psn (fun _ _ => True) _))];
        intros ? (_ & _ & HQ & _); exact HQ
      | tgt_id; split; [exact H | reflexivity] ].
  Qed.

  (** ** The target alone *)
  Abbreviation TGT := (fun v => forall dt d,
      has v dt -> default_dvalue_of_dtyp dt = raise_ret d -> tgt_all (frozen dt) (FRZ dt v)).

  Lemma tgt_fieldsK fs :
    Forall TGT fs ->
    forall dts, Forall2 has fs dts ->
    Forall (fun t => exists d, default_dvalue_of_dtyp t = raise_ret d) dts ->
    forall acc tsr, frozens tsr acc ->
    tgt_all (frozens (rev_append tsr dts)) (FF fs dts acc).
  Proof.
    induction 1 as [| v fs Hv _ IH]; intros dts F D acc tsr A; inversion F; subst; cbn.
    - apply tgt_allK_ret. apply frozens_rev_append; [exact A | constructor].
    - inversion D as [| ? ? [d Hd] D']; subst.
      eapply tgt_allK_bind; [eapply Hv; eauto |]. intros x Qx.
      match goal with HF : Forall2 has fs _ |- _ =>
        apply (IH _ HF D' (x :: acc) (_ :: tsr)) end.
      now constructor.
  Qed.

  Lemma tgt_eltsK t d es :
    Forall TGT es -> Forall (fun x => has x t) es ->
    default_dvalue_of_dtyp t = raise_ret d ->
    forall acc, Forall (frozen t) acc ->
    tgt_all (fun r => Forall (frozen t) r /\ length r = (length acc + length es)%nat)
      (FE t es acc).
  Proof.
    induction 1 as [| v es Hv _ IH]; intros F D acc A; inversion F; subst; cbn.
    - apply tgt_allK_ret. rewrite rev_append_rev, app_nil_r. split.
      + now apply Forall_rev.
      + rewrite length_rev. lia.
    - eapply tgt_allK_bind; [eapply Hv; eauto |]. intros x Qx.
      eapply tgt_allK_impl; [| apply IH with (acc := x :: acc); auto].
      cbn. intros r [? ?]. split; [assumption | lia].
  Qed.

  Theorem tgt_frzK : forall v, TGT v.
  Proof.
    induction v as [b | p fields IH | w elts IH] using dvalue_ind; intros dt d H D.
    - rewrite freeze_Base_eq. eapply tgt_frz_baseK; eauto.
    - inversion H; subst. apply default_struct_inv in D as (ds & -> & DF).
      rewrite freeze_Struct_eq.
      assert (DA : Forall (fun t => exists d, default_dvalue_of_dtyp t = raise_ret d) dts)
        by (clear - DF; induction DF; constructor; eauto).
      eapply tgt_allK_bind;
        [apply (tgt_fieldsK IH ltac:(eassumption) DA (acc := []) (tsr := [])); constructor |].
      intros xs UX. cbn [rev_append] in UX. apply tgt_allK_ret.
      pose proof (frozens_has UX). pose proof (frozens_wd UX).
      split; [constructor; [now apply agg_struct | assumption] | assumption].
    - inversion H; subst. apply default_array_inv in D as (dv & -> & Dt).
      rewrite freeze_Array_eq.
      eapply tgt_allK_bind;
        [apply (tgt_eltsK IH ltac:(eassumption) Dt (acc := [])); constructor |].
      intros xs [FQ L]. cbn in L. apply tgt_allK_ret.
      pose proof (Forall_frozen_wd FQ) as W.
      split; [| exact W].
      constructor; auto.
      + apply agg_array; [exact W | congruence].
      + eapply Forall_impl; [| exact FQ]. now intros ? [? ?].
      + congruence.
  Qed.

  (** ** Both sides *)

  Lemma src_poisonK w v' dt :
    has v' dt -> mono_top (frozen2K dt) w (FRZ dt v') (DV dt).
  Proof.
    intros H. destruct (default_dvalue_of_dtyp dt) as [| | | d] eqn:D.
    1-3: unfold draw_value; rewrite D; apply mono_topK_fail.
    apply (tgt_frzK H D). intros r' [Hr Wr].
    destruct (strip_ok (RP K w) (RP_strip KL w) Hr Wr) as (r & OK & V).
    apply src_drawK with (r := r); [exact OK |].
    destruct (draw_ok_frozen _ _ OK). repeat split; auto.
  Qed.

  (* the two trees are related from every world later than [w] *)
  Definition BOTH (w : K) (v' v : dvalue) : Prop :=
    forall w', ext K w w' -> forall dt,
      has v' dt -> has v dt -> mono_top (frozen2K dt) w' (FRZ dt v') (FRZ dt v).

  #[export] Instance Later_BOTH v' v : Later (fun w => BOTH w v' v).
  Proof. intros w w' EX H w'' EX'. apply H. eapply (ext_trans KL); eauto. Qed.

  Lemma frz_fieldsK w s' s :
    Forall2 (BOTH w) s' s ->
    forall dts, Forall2 has s' dts -> Forall2 has s dts ->
    forall acc' acc tsr, frozens2K tsr w acc' acc ->
    mono_top (frozens2K (rev_append tsr dts)) w (FF s' dts acc') (FF s dts acc).
  Proof.
    revert w s. induction s' as [| v' s' IH]; intros w s HB dts F' F acc' acc tsr A;
      inversion HB as [| ? v ? s0 Hv HB']; subst; inversion F'; subst; inversion F; subst; cbn.
    - tret. apply frozens2_rev_append; [exact A | constructor].
    - tbind; [apply (Hv _ (ext_refl KL w)); eassumption |].
      unfold frozens2K in A. tnext x' x HR.
      match goal with HF' : Forall2 has s' _, HF : Forall2 has s0 _ |- _ =>
        apply (IH _ _ HB' _ HF' HF (x' :: acc') (x :: acc) (_ :: tsr)) end.
      now constructor.
  Qed.

  Lemma frz_eltsK t w s' s :
    Forall2 (BOTH w) s' s ->
    Forall (fun x => has x t) s' -> Forall (fun x => has x t) s ->
    forall acc' acc, Forall2 (frozen2K t w) acc' acc ->
    mono_top (fun w r' r => Forall2 (frozen2K t w) r' r
                            /\ length r' = (length acc' + length s')%nat)
      w (FE t s' acc') (FE t s acc).
  Proof.
    revert w s. induction s' as [| v' s' IH]; intros w s HB F' F acc' acc A;
      inversion HB as [| ? v ? s0 Hv HB']; subst; inversion F'; subst; inversion F; subst; cbn.
    - tret. split.
      + apply Forall2_rev_append; [exact A | constructor].
      + rewrite rev_append_rev, app_nil_r, length_rev. lia.
    - tbind; [apply (Hv _ (ext_refl KL w)); eassumption |].
      unfold frozen2K in A. tnext x' x HR.
      tweaken;
        [| apply IH with (acc' := x' :: acc') (acc := x :: acc); auto; constructor; auto].
      cbn. intros w2 r' r _ [? ?]. split; [assumption | lia].
  Qed.

  Theorem freeze_mono_frozenK w : forall v' v, vref (RP K w) v' v -> BOTH w v' v.
  Proof.
    refine (dvalue_refine_ind (RP := RP K w) (P := BOTH w) _ _ _ _).
    - intros v' w1 EX dt H' H. rewrite (freeze_Base_eq _ _ _ _ dt DVALUE_Poison).
      cbn [freeze_base]. now apply src_poisonK.
    - intros b' b Hb w1 EX dt H' H. later EX.
      destruct Hb.
      1: { rewrite (freeze_Base_eq _ _ _ _ dt DVALUE_Poison).
           cbn [freeze_base]. now apply src_poisonK. }
      7: { rewrite !freeze_Base_eq. now apply frz_bvK. }
      all: rewrite !freeze_Base_eq; cbn; unfold CTree.map; apply mono_idK;
        (split; [split; [repeat constructor; auto | auto] | split; reflexivity]).
    - intros p s' s F IHF w1 EX dt H' H. later EX.
      inversion H'; subst; inversion H; subst.
      rewrite !freeze_Struct_eq.
      tbind;
        [apply (frz_fieldsK IHF ltac:(eassumption) ltac:(eassumption) (frozens2_nil _)) |].
      tnext xs' xs A. cbn [rev_append] in A. tret.
      destruct (frozens2_facts A) as (V & T' & T & W' & W).
      split; [split; [now constructor | split] | split; assumption];
        (constructor; [now apply agg_struct | assumption]).
    - intros a s' s F IHF w1 EX dt H' H. later EX.
      inversion H'; subst; inversion H; subst.
      rewrite !freeze_Array_eq.
      tbind;
        [apply (frz_eltsK IHF ltac:(eassumption) ltac:(eassumption) (acc' := []) (acc := []));
         constructor |].
      tnext xs' xs [A L]. cbn in L. tret.
      destruct (Forall2_frozen2_facts A) as (V & T' & T & W' & W & LL).
      split; [split; [now constructor | split] | split; assumption];
        (constructor; auto; [apply agg_array; auto; congruence | congruence]).
  Qed.

  (** ** [freeze] is monotone *)
  Theorem freeze_monoK w dt v' v :
    vat (RP K w) dt v' v ->
    mono_top (fun w => vat (RP K w) dt) w
      (freeze (E := MCFGEtop) (B := DrawB) dt v') (freeze (E := MCFGEtop) (B := DrawB) dt v).
  Proof.
    intros (R & H' & H). tweaken;
      [| apply (@freeze_mono_frozenK w v' v R w (ext_refl KL w) dt H' H)].
    now intros ? ? ? _ [? _].
  Qed.

End FreezeK.
