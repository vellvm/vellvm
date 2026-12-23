(** * The model refines itself

    Two runs of one program in the model with the angel, from states
    of which the target's refines the source's.  The statement has no
    world in it: it is in [wsim], at the label relation on the events
    that are left after the interpretation ([L_bot], [mono_bot]), with
    the pointers related by [ptr_refine].

    The proof is the instance of the theorems at a world
    (Theory/TopLevelMonotone.v) at the world structure with one world.
    The relation on memories is [SR], and the three things that
    Theory/HandlersMonotone.v asks of a world are proved here from
    what is proved of the memory with it (Theory/MemoryMonotone.v,
    Theory/MemIntrinsicsMonotone.v).

    An external call is asked on arguments that refine and on
    observations related by [Ro], and is answered the same on both
    sides (C26). *)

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
From Vellvm Require Import Theory.World Theory.DenotationRelations Theory.DenotationRules
  Theory.InstrMonotone Theory.HandlersMonotone Theory.TopLevelMonotone.

Import ListNotations.

Existing Instance MemoryModelStateV.
Existing Instance MemoryModelPrimitivesV.

(** ** The relation with no world *)
Section NoWorld.
  Context {Pa : Params} {Ob : ExtObs}.

  Abbreviation RP := (@ptr_refine Pa).

  (** ** The events after interpretation *)

  (* C26: what an external call observes of the state is related by [Ro] *)
  Variable Ro : obs -> obs -> Prop.

  Definition ask_ext : forall [A B], MCFGEbot obs A -> MCFGEbot obs B -> Prop :=
    sum_ask (ask_ExternalCall RP Ro)
      (sum_ask (@ask_any OOME)
         (sum_ask (ask_Exc RP)
            (sum_ask (@ask_any UBE) (@ask_any FailureE)))).

  Definition ans_ext : forall [A B], MCFGEbot obs A -> MCFGEbot obs B -> A -> B -> Prop :=
    sum_rcv (ans_ExternalCall_same (O := obs))
      (sum_rcv (@ans_none OOME OOME)
         (sum_rcv (@ans_none _ _)
            (sum_rcv (@ans_none UBE UBE) (@ans_none FailureE FailureE)))).

  (* the event of the angel is no question: it is angelic on both sides
     ([ang_bot]) *)
  Definition ask_bot : forall [A B], MCFGEmodel A -> MCFGEmodel B -> Prop :=
    sum_ask (fun _ _ (_ : ProvE _) (_ : ProvE _) => False) ask_ext.

  Definition ans_bot : forall [A B], MCFGEmodel A -> MCFGEmodel B -> A -> B -> Prop :=
    sum_rcv (fun A B (_ : ProvE A) (_ : ProvE B) (_ : A) (_ : B) => False) ans_ext.

  Definition L_bot {X Y} (RR : rel X Y) : lrel MCFGEmodel MCFGEmodel X Y :=
    {| RR := RR; Rask := ask_bot; Rrcv := ans_bot |}.

  Definition mono_bot {X Y} (RR : rel X Y) (t : MCFGmodel X) (s : MCFGmodel Y) : Prop :=
    wsim (L_bot RR) oom_bot ub_bot ang_bot ang_bot (Active t) (Active s).

  (** ** Rules *)

  Lemma mono_bot_ret {X Y} (RR : rel X Y) x y : RR x y -> mono_bot RR (Ret x) (Ret y).
  Proof. intros HR. apply wsim_ret. exact HR. Qed.

  Lemma mono_bot_bind {X Y X' Y'} (SS : rel X Y) (RR : rel X' Y')
    (t : MCFGmodel X) (s : MCFGmodel Y) (k : X -> MCFGmodel X') (k' : Y -> MCFGmodel Y') :
    mono_bot SS t s -> (forall x y, SS x y -> mono_bot RR (k x) (k' y)) ->
    mono_bot RR (CTree.bind t k) (CTree.bind s k').
  Proof. intros HT HK. eapply wsim_bind with (SS := SS); [exact HK | exact HT]. Qed.

  Lemma pair_eta_let {S T} (p : S * T) : (let '(a, b) := p in (a, b)) = p.
  Proof. now destruct p. Qed.

  (** ** Memory and the intrinsics that use it

      Related computations of the memory monad give related trees of the
      model with the angel ([mem_rel_angel]). *)

  Definition st_ref {X Y} (RR : rel X Y) : rel (state * X) (state * Y) :=
    fun a b => SR (fst a) (fst b) /\ RR (snd a) (snd b).

  Lemma memM_mono {X Y} (RR : rel X Y) (m' : memM X) (m : memM Y) σ' σ :
    mem_rel (A1 := ptr) (A2 := ptr) angel_sem angel_sem
      (fun σ' x' σ x => SR σ' σ /\ RR x' x) m' σ' m σ ->
    mono_bot (st_ref RR)
      (memM_angel (E := MCFGEmodel) (B := ModelB) m' σ')
      (memM_angel (E := MCFGEmodel) (B := ModelB) m σ).
  Proof.
    intros H. unfold mono_bot.
    eapply mem_rel_angel with (Φ := fun σ' x' σ x => SR σ' σ /\ RR x' x);
      [| | | | | | | exact H]; cbn; auto; try (intros; exact I); try (intros ? []).
  Qed.

End NoWorld.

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

  (* an external call: asked at observations related by [Ro] and
     answered the same on the two sides *)
  Definition ask_call1 (_ : K1) [A B] (e : ExternalCallE obs A) (f : ExternalCallE obs B) : Prop :=
    ask_ExternalCall RP Ro e f.
  Definition rcv_call1 (_ : K1) [A B] (e : ExternalCallE obs A) (f : ExternalCallE obs B)
    (x : A) (y : B) (_ : K1) : Prop :=
    ans_ExternalCall_same e f x y.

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
  (** ** What is proved of the memory, at the one world *)

  Lemma ref_to_same t v : DenotationRelations.ref_to RP t v v.
  Proof. split; [apply dvalue_refine_refl, ptr_refine_refl | auto]. Qed.

  Lemma gref_same v : DenotationRelations.gref RP RP v v.
  Proof.
    split; [apply ref_to_same |]. intros p' p -> E. inversion E. apply ptr_refine_refl.
  Qed.

  Lemma memory_one (w : K1) A B (e : MemoryE A) (f : MemoryE B) m' m :
    DenotationRelations.ask_Memory RP RP e f -> SR m' m ->
    mbot1 (st_refK K1 SR1 w (fun _ => DenotationRelations.ans_Memory RP RP e f)) w
      (handle_memory (E := MCFGEmodel) (B := ModelB) memM_angel e m')
      (handle_memory (E := MCFGEmodel) (B := ModelB) memM_angel f m).
  Proof.
    intros H Hm. destruct w.
    apply bot_one with (RR := st_ref (DenotationRelations.ans_Memory RP RP e f)).
    { intros a b [HS HR]. split; [exact HS | split; [exact I | exact HR]]. }
    unfold handle_memory. apply memM_mono.
    destruct e, f; cbn in H; try contradiction;
      repeat match goal with H : _ /\ _ |- _ => destruct H end; subst;
      try match goal with H : DenotationRelations.gref _ _ _ _ |- _ => destruct H as [[H _] _] end;
      (eapply mem_rel_mono;
       [| eapply handle_memoryM_mono; [solve [econstructor; eauto] | exact Hm]]);
      cbn; intros ? ? ? ? [? R]; (split; [assumption |]);
      first [ exact I | exact R
            | apply DenotationRelations.vat_ref_to; exact R
            | destruct R as [R | R];
              [apply DenotationRelations.vat_ref_to; exact R | subst; apply ref_to_same]
            | subst; apply gref_same ].
  Qed.

  Lemma intrinsic_one (w : K1) A B (e : IntrinsicE A) (f : IntrinsicE B) m' m :
    ask_Intrinsic RP e f -> SR m' m ->
    mbot1 (st_refK K1 SR1 w (fun _ => DenotationRelations.ans_Intrinsic RP e f)) w
      (handle_intrinsic (E := MCFGEmodel) (B := ModelB) memM_angel e m')
      (handle_intrinsic (E := MCFGEmodel) (B := ModelB) memM_angel f m).
  Proof.
    intros H Hm. destruct w.
    apply bot_one with (RR := st_ref (DenotationRelations.ans_Intrinsic RP e f)).
    { intros a b [HS HR]. split; [exact HS | split; [exact I | exact HR]]. }
    unfold handle_intrinsic. apply memM_mono.
    destruct e as [t n a va], f as [t0 n0 a0 va0]. cbn in H. destruct H as (-> & -> & HA & HV).
    eapply mem_rel_mono; [| apply handle_intrinsicM_mono; [exact HA | exact Hm]].
    cbn. intros ? ? ? ? [? R]. split; [assumption |].
    exact R.
  Qed.

  (** ** The external calls

      What the observation is to satisfy, on the states related at the
      world. *)
  Class ObsOK : Prop := {
      obs_get_ref : forall σ' σ, fref1 σ' σ -> Ro (obs_get σ') (obs_get σ);
      obs_put_ref : forall o σ' σ, fref1 σ' σ -> fref1 (obs_put o σ') (obs_put o σ)
    }.
  Context {OK : ObsOK}.

  Lemma ext_one (w : K1) A B (e : ExternalCallE unit A) (f : ExternalCallE unit B) σ' σ :
    ask_ExternalCall RP Ro_top e f -> fused_refK K1 SR1 w σ' σ ->
    mbot1 (hres K1 SR1 w (fun _ => DenotationRelations.ans_ExternalCall RP e f)) w
      (fused_ext (fun σ => σ) (fun σ _ => σ) e σ') (fused_ext (fun σ => σ) (fun σ _ => σ) f σ).
  Proof.
    intros H HS. destruct w.
    apply bot_one with
      (RR := fun a b => fref1 (fst a) (fst b) /\ ans_ExternalCall_same e f (snd a) (snd b)).
    { intros [s1 x1] [s2 x2] [HS' HR]. cbn in *. split; [exact HS' |]. split; [exact I |].
      destruct e, f; cbn in *; try contradiction; auto.
      subst. split; [reflexivity | apply ref_to_same]. }
    destruct σ' as [m' r'], σ as [m r].
    destruct e, f; cbn in H; try contradiction.
    - destruct H as (_ & <- & HF & HA). unfold fused_ext.
      eapply mono_bot_bind with (SS := Logic.eq).
      + unfold CTree.trigger, mono_bot. apply wsim_event.
        * cbn. split; [apply obs_get_ref; exact HS | auto].
        * intros [].
        * intros [].
        * intros x. exists x. reflexivity.
        * intros x y Hxy. apply wsim_ret. exact Hxy.
      + intros [o1 v1] ? <-. apply mono_bot_ret.
        split; cbn; [| reflexivity]. unfold fused_put. cbn.
        rewrite !pair_eta_let. apply obs_put_ref. exact HS.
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
      results. *)
  Definition res_ref {X Y} (RR : rel X Y) : rel (Res X) (Res Y) :=
    fun a b => fref1 (fst a) (fst b) /\ RR (snd a) (snd b).

  Theorem model_mono ret_typ entry arg_gen' arg_gen prog σ' σ :
    mono_topK K1 (targsK K1) tt arg_gen' arg_gen -> fref1 σ' σ ->
    mono_bot Ro (res_ref (DenotationRelations.ref_to RP ret_typ))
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

  Lemma initial_fused_ref : fref1 initial_fused_state initial_fused_state.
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
  Corollary model_main args prog :
    mono_bot Ro (res_ref (DenotationRelations.ref_to RP (DTYPE_I 32%positive)))
      (model_gen (DTYPE_I 32%positive) (Name "main") (build_main_args args) prog)
      (model_gen (DTYPE_I 32%positive) (Name "main") (build_main_args args) prog).
  Proof.
    unfold model_gen. apply model_mono; [| apply initial_fused_ref].
    apply (build_main_args_monoK (K := K1)).
  Qed.
End OneWorld.

(* an external call that sees nothing of the state *)
Lemma no_obs_ok {Pa : Params} : @ObsOK Pa no_obs (fun _ _ => True).
Proof. split; auto. Qed.
