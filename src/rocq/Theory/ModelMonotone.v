(** The model refines itself, at one world.

    The instance of the theorems at a world for a fixed relation on
    pointers, [ptr_refine]: the world structure with one world, the
    relation on memories of series V ([SR]), and what series V proved
    of the memory (Theory/MemoryMonotone.v,
    Theory/MemIntrinsicsMonotone.v).  The three things that
    HandlersMonotoneK.v asks of a world are proved here, and the
    statement comes back to [wsim], with no world in it. *)

From Stdlib Require Import Program.Equality List String ZArith.
From ExtLib Require Import Structures.Maps Structures.Monads.
From CTree Require Import
  CTree Eq Eq.WSim Interp.Fold Interp.Recursion Interp.WSimInterp Interp.WSimTranslate
  Interp.WSimRec.
From ITree Require Import Basics.Basics Basics.HeterogeneousRelations.
From Vellvm Require Import
  Utils Syntax Params EOU Interfaces.Memory Implementations.Memory
  Semantics.DynamicValues Semantics.LLVMEvents Semantics.Handlers
  Semantics.Denotation Semantics.InterpretationStack Semantics.TopLevel
  Theory.Refinement.InterpRefinement
  Theory.EOURel Theory.ValueRefinement Theory.PointerRefinement
  Theory.DenotationRelations
  Theory.MemRel.MemRel Theory.MemRel.MemRelModel
  Theory.MemoryMonotone Theory.MemIntrinsicsMonotone Theory.HandlersMonotone.
From Vellvm Require Import Theory.WSimK.WSimK Theory.WSimK.WSimKForget.
From Vellvm Require Import Theory.World Theory.DenotationRelationsK Theory.DenotationRulesK
  Theory.InstrMonotoneK Theory.HandlersMonotoneK Theory.TopLevelMonotoneK.

Import ListNotations.

Existing Instance MemoryModelStateV.
Existing Instance MemoryModelPrimitivesV.

Section OneWorld.
  Context {Pa : Params} {Ob : ExtObs}.
  Variable Ro : obs -> obs -> Prop.

  Abbreviation RP := (@ptr_refine Pa).

  (** ** The world *)
  Definition K1 : world := one_world RP.

  #[local] Instance K1_laws : world_laws K1.
  Proof.
    constructor; cbn; auto.
    - intros _ p'. exists tt, p'. repeat split; apply ptr_refine_refl.
    - intros _. apply ptr_refine_addr.
    - intros _. apply ptr_refine_int_to_ptr.
    - intros _. apply ptr_refine_bytes.
    - intros _. apply ptr_refine_strip.
    - intros _ z. destruct (int_to_ptr z nil_prov); constructor. apply ptr_refine_refl.
  Qed.

  (* an external call: as in series V, asked at observations related by
     [Ro] and answered the same on the two sides *)
  Definition ask_call1 (_ : K1) [A B] (e : ExternalCallE obs A) (f : ExternalCallE obs B) : Prop :=
    ask_ExternalCall RP Ro e f.
  Definition rcv_call1 (_ : K1) [A B] (e : ExternalCallE obs A) (f : ExternalCallE obs B)
    (x : A) (y : B) (_ : K1) : Prop :=
    DenotationRelations.ans_ExternalCall e f x y.

  Abbreviation mbot1 := (mono_botK K1 ask_call1 rcv_call1).
  Abbreviation SR1 := (fun _ : K1 => SR).
  Abbreviation fref1 := (fused_refK K1 SR1 tt).

  (** ** Between [wsim] and the one world *)
  Lemma bot_one {X Y} (RR : rel X Y) (RRk : K1 -> rel X Y) t s :
    (forall x y, RR x y -> RRk tt x y) -> mono_bot Ro RR t s -> mbot1 RRk tt t s.
  Proof.
    intros SUB H. unfold mono_bot in H. apply wsim_wsim_unit in H.
    unfold mono_botK, mono_tgtK. unfold wsim_unit in H.
    eapply wsimK_labels; [| | | exact H].
    - intros [] x y HR. apply SUB, HR.
    - intros [] A B e f HA. exact HA.
    - intros [] A B e f x y []. reflexivity.
  Qed.

  Lemma one_bot {X Y} (RR : rel X Y) (RRk : K1 -> rel X Y) t s :
    (forall x y, RRk tt x y -> RR x y) -> mbot1 RRk tt t s -> mono_bot Ro RR t s.
  Proof.
    intros SUB H. unfold mono_bot. apply wsim_unit_wsim. unfold wsim_unit.
    unfold mono_botK, mono_tgtK in H.
    eapply wsimK_labels; [| | | exact H].
    - intros [] x y HR. apply SUB, HR.
    - intros [] A B e f HA. exact HA.
    - intros [] A B e f x y []. reflexivity.
  Qed.
  (** ** What series V proved of the memory, at the one world *)

  Lemma ref_to_same t v : DenotationRelationsK.ref_to RP t v v.
  Proof. split; [apply dvalue_refine_refl, ptr_refine_refl | auto]. Qed.

  Lemma gref_same v : DenotationRelationsK.gref RP RP v v.
  Proof.
    split; [apply ref_to_same |]. intros p' p -> E. inversion E. apply ptr_refine_refl.
  Qed.

  Lemma ref_to_old t v' v :
    DenotationRelations.ref_to RP t v' v -> DenotationRelationsK.ref_to RP t v' v.
  Proof. intros [H | ->]; [now apply DenotationRelationsK.vat_ref_to | apply ref_to_same]. Qed.

  Lemma memory_one (w : K1) A B (e : MemoryE A) (f : MemoryE B) m' m :
    DenotationRelationsK.ask_Memory RP RP e f -> SR m' m ->
    mbot1 (st_refK K1 SR1 w (fun _ => DenotationRelationsK.ans_Memory RP RP e f)) w
      (handle_memory (E := MCFGEmodel) (B := ModelB) memM_angel e m')
      (handle_memory (E := MCFGEmodel) (B := ModelB) memM_angel f m).
  Proof.
    intros H Hm. destruct w.
    apply bot_one with (RR := st_ref (DenotationRelationsK.ans_Memory RP RP e f)).
    { intros a b [HS HR]. split; [exact HS | split; [exact I | exact HR]]. }
    unfold handle_memory. apply memM_mono.
    destruct e, f; cbn in H; try contradiction;
      repeat match goal with H : _ /\ _ |- _ => destruct H end; subst;
      try match goal with H : DenotationRelationsK.gref _ _ _ _ |- _ => destruct H as [[H _] _] end;
      (eapply mem_rel_mono;
       [| eapply handle_memoryM_mono; [solve [econstructor; eauto] | exact Hm]]);
      cbn; intros ? ? ? ? [? R]; (split; [assumption |]);
      first [ exact I | exact R
            | apply DenotationRelationsK.vat_ref_to; exact R
            | destruct R as [R | R];
              [apply DenotationRelationsK.vat_ref_to; exact R | subst; apply ref_to_same]
            | subst; apply gref_same ].
  Qed.

  Lemma intrinsic_one (w : K1) A B (e : IntrinsicE A) (f : IntrinsicE B) m' m :
    ask_Intrinsic RP e f -> SR m' m ->
    mbot1 (st_refK K1 SR1 w (fun _ => DenotationRelationsK.ans_Intrinsic RP e f)) w
      (handle_intrinsic (E := MCFGEmodel) (B := ModelB) memM_angel e m')
      (handle_intrinsic (E := MCFGEmodel) (B := ModelB) memM_angel f m).
  Proof.
    intros H Hm. destruct w.
    apply bot_one with (RR := st_ref (DenotationRelationsK.ans_Intrinsic RP e f)).
    { intros a b [HS HR]. split; [exact HS | split; [exact I | exact HR]]. }
    unfold handle_intrinsic. apply memM_mono.
    destruct e as [t n a va], f as [t0 n0 a0 va0]. cbn in H. destruct H as (-> & -> & HA & HV).
    eapply mem_rel_mono; [| apply handle_intrinsicM_mono; [exact HA | exact Hm]].
    cbn. intros ? ? ? ? [? R]. split; [assumption |].
    unfold DenotationRelations.ret_to in R. unfold DenotationRelationsK.ret_to.
    destruct x1, x2; cbn in *; auto. now apply ref_to_old.
  Qed.

  (** ** The external calls

      What the observation is to satisfy, on the states related at the
      world: as [ObsOK] of series V. *)
  Class ObsOK1 : Prop := {
      obs_get_ref1 : forall σ' σ, fref1 σ' σ -> Ro (obs_get σ') (obs_get σ);
      obs_put_ref1 : forall o σ' σ, fref1 σ' σ -> fref1 (obs_put o σ') (obs_put o σ)
    }.
  Context {OK : ObsOK1}.

  Lemma ext_one (w : K1) A B (e : ExternalCallE unit A) (f : ExternalCallE unit B) σ' σ :
    ask_ExternalCall RP Ro_top e f -> fused_refK K1 SR1 w σ' σ ->
    mbot1 (hres K1 SR1 w (fun _ => DenotationRelationsK.ans_ExternalCall RP e f)) w
      (fused_ext (fun σ => σ) (fun σ _ => σ) e σ') (fused_ext (fun σ => σ) (fun σ _ => σ) f σ).
  Proof.
    intros H HS. destruct w.
    apply bot_one with
      (RR := fun a b => fref1 (fst a) (fst b) /\ DenotationRelations.ans_ExternalCall e f (snd a) (snd b)).
    { intros [s1 x1] [s2 x2] [HS' HR]. cbn in *. split; [exact HS' |]. split; [exact I |].
      destruct e, f; cbn in *; try contradiction; auto.
      subst. split; [reflexivity | apply ref_to_same]. }
    destruct σ' as [m' r'], σ as [m r].
    destruct e, f; cbn in H; try contradiction.
    - destruct H as (_ & <- & HF & HA). unfold fused_ext.
      eapply mono_bot_bind with (SS := Logic.eq).
      + unfold CTree.trigger, mono_bot. apply wsim_event.
        * cbn. split; [apply obs_get_ref1; exact HS | auto].
        * intros [].
        * intros [].
        * intros x. exists x. reflexivity.
        * intros x y Hxy. apply wsim_ret. exact Hxy.
      + intros [o1 v1] ? <-. apply mono_bot_ret.
        split; cbn; [| reflexivity]. unfold fused_put. cbn.
        rewrite !pair_eta_let. apply obs_put_ref1. exact HS.
    - subst. unfold fused_ext.
      eapply mono_bot_bind with (SS := fun _ _ : unit => True).
      + unfold CTree.trigger, mono_bot. apply wsim_event; cbn; auto.
        * intros _. exists tt. exact I.
        * intros x y Hxy. apply wsim_ret. exact Hxy.
      + intros x y Hxy. apply mono_bot_ret. split; cbn; auto.
    - subst. unfold fused_ext.
      eapply mono_bot_bind with (SS := fun _ _ : unit => True).
      + unfold CTree.trigger, mono_bot. apply wsim_event; cbn; auto.
        * intros _. exists tt. exact I.
        * intros x y Hxy. apply wsim_ret. exact Hxy.
      + intros x y Hxy. apply mono_bot_ret. split; cbn; auto.
  Qed.

  (** ** The model

      Two runs of one program, from related states and on arguments
      that refine: the final states are related, and so are the
      results.  The statement of series V ([model_mono]), with the
      relations that have no "same value". *)
  Definition res_ref1 {X Y} (RR : rel X Y) : rel (Res X) (Res Y) :=
    fun a b => fref1 (fst a) (fst b) /\ RR (snd a) (snd b).

  Theorem model_mono_one ret_typ entry arg_gen' arg_gen prog σ' σ :
    mono_topK K1 (targsK K1) tt arg_gen' arg_gen -> fref1 σ' σ ->
    mono_bot Ro (res_ref1 (DenotationRelationsK.ref_to RP ret_typ))
      (interp_mcfg (denote_gen ret_typ entry arg_gen' prog) σ')
      (interp_mcfg (denote_gen ret_typ entry arg_gen prog) σ).
  Proof.
    intros HG HS.
    apply one_bot with (RRk := res_refK K1 SR1 (ref_toK K1 ret_typ)).
    { intros a b H. exact H. }
    eapply model_monoK with (SRK := SR1); try eassumption.
    - exact K1_laws.
    - intros. now apply memory_one.
    - intros. now apply intrinsic_one.
    - intros. now apply ext_one.
  Qed.

  Lemma initial_fused_ref1 : fref1 initial_fused_state initial_fused_state.
  Proof.
    constructor; cbn.
    - constructor; cbn; try reflexivity.
      + split; [apply IntMaps.IM_Refine_empty |].
        intros z b aid E. unfold memory_empty in E. rewrite IntMaps.IP.F.empty_o in E. discriminate E.
      + apply IntMaps.IM_Refine_empty.
    - constructor; cbn; [apply RM_Refine_empty | exact I | reflexivity].
    - constructor.
    - apply RM_Refine_empty.
  Qed.

  (** A program from [main], with the arguments of the command line,
      from the initial state: the model refines itself. *)
  Corollary model_main_one args prog :
    mono_bot Ro (res_ref1 (DenotationRelationsK.ref_to RP (DTYPE_I 32%positive)))
      (model_gen (DTYPE_I 32%positive) (Name "main") (build_main_args args) prog)
      (model_gen (DTYPE_I 32%positive) (Name "main") (build_main_args args) prog).
  Proof.
    unfold model_gen. apply model_mono_one; [| apply initial_fused_ref1].
    apply (build_main_args_monoK (K := K1)).
  Qed.
End OneWorld.

(* an external call that sees nothing of the state *)
Lemma no_obs_ok1 {Pa : Params} : @ObsOK1 Pa no_obs (fun _ _ => True).
Proof. split; auto. Qed.
