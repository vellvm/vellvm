(** * The implementation by late binding refines the model

    C36, at the angel's world (AngelWorld.v): the handlers of the
    memory and of its intrinsics of the implementation refine the
    model's ([memory_late_angel], [intrinsic_late_angel]), which is
    what HandlersLate.v asks of a world, and so the implementation
    refines the model ([late_refines_model]), from the initial state
    and for a program from [main] ([late_refines_model_main]).

    The relation on states is [SRL] with the invariant of the model's
    memory (Theory/MemoryInvariant.v).  What is assumed is named as a
    hypothesis of the section: of the lifetime markers
    ([marker_named], notes/series-x-design-log.md, entry 24) and of
    the external calls ([ext_late]). *)

From Stdlib Require Import List ZArith String Lia Bool.
From ITree Require Import Basics.HeterogeneousRelations.
From CTree Require Import CTree Eq Eq.WSim Interp.Fold.
From Vellvm Require Import
  Utils Syntax Params EOU DynamicValues MemoryBytes IntMaps
  Semantics.LLVMEvents Semantics.Interfaces.Memory
  Semantics.Implementations.Memory Semantics.Handlers.Memory Semantics.Handlers.MemoryLate
  Theory.EOURel Theory.ValueRefinement Theory.BytesMonotone Theory.PointerRefinement
  Theory.DenotationRelations
  Theory.MemoryBytesFacts Theory.MemRel.MemRel Theory.MemRel.MemRelModel Theory.MemoryMonotone
  Theory.MemIntrinsicsMonotone Semantics.VellvmIntegers Semantics.IntrinsicsDefinitions
  Theory.OperationMonotone Theory.OperationFailure Theory.OperationTyped Semantics.Operations.
From Vellvm Require Import Semantics.Handlers Semantics.InterpretationStack Semantics.TopLevel
  Theory.HandlersMonotone.
From Vellvm Require Import Theory.WSimK.WSimK.
From Vellvm Require Import Theory.World Theory.DenotationRelations Theory.DenotationRules Theory.HandlersMonotone Theory.TopLevelMonotone.
From Vellvm Require Import
  Theory.ImplRefinesModel.ProvenanceLaws
  Theory.ImplRefinesModel.LateRel
  Theory.ImplRefinesModel.HandlersLate
  Theory.ImplRefinesModel.HeapObject.
From Vellvm Require Import
  Theory.ImplRefinesModel.AngelWorld
  Theory.ImplRefinesModel.LockstepMemory
  Theory.ImplRefinesModel.MemoryEventsLate
  Theory.ImplRefinesModel.IntrinsicsLate.

Import ListNotations.

Existing Instance MemoryModelStateV.
Existing Instance MemoryModelPrimitivesV.

Section ImplRefinesModel.
  Context {Pa : Params}.
  Context {PL : ProvenanceLaws (P := PROV)}.

  (** ** The relation on states of C36

      [SRL], and the target's memory is well formed ([mem_inv],
      Theory/ImplRefinesModel/HeapObject.v).  The invariant is a fact about the model
      alone: every operation keeps it ([handle_memoryM_keeps],
      [handle_intrinsicM_keeps]), so it is added to what the lemmas
      about the events give ([late_postA_inv]) and none of them proves
      it again. *)
  Definition SRLi (w : answers) (m' : LateS) (σ : State) : Prop :=
    SRL w m' σ /\ mem_inv (fst m').

  Lemma late_postA_inv w {X Y} (RA : answers -> X -> Y -> Prop)
    (m' : memM X) (m : memM Y) σ' tb σ :
    keeps m' -> mem_inv σ' ->
    late_rel (late_postA w RA) m' σ' tb m σ ->
    late_rel (fun σ1 tb1 x1 σ2 x2 =>
                exists w', ext_ans w w' /\ SRLi w' (σ1, tb1) σ2 /\ RA w' x1 x2)
      m' σ' tb m σ.
  Proof.
    intros K Iv H. eapply late_rel_mono; [| eapply late_rel_holds; [exact H | apply K, Iv]].
    intros s1 tb1 x1 s2 x2 [(w' & EX & S & R) Iv1]. exists w'.
    split; [exact EX |]. split; [split; [exact S | exact Iv1] | exact R].
  Qed.

  (** ** The handler of the memory, for the implementation

      The events proved above, put together: the hypothesis
      [memory_lateK] of HandlersLate.v at the angel's world.  What
      is assumed is a named hypothesis, in the form the proof uses
      (notes/series-x-design-log.md, entries 8, 9 and 15). *)
  Section Handler.
    Context {Ob : ExtObs}.
    Variable ask_call :
      answers -> forall [A B], ExternalCallE obs A -> ExternalCallE obs B -> Prop.
    Variable rcv_call :
      answers -> forall [A B], ExternalCallE obs A -> ExternalCallE obs B -> A -> B -> answers -> Prop.

    (** ** Conversions between pointers and integers

        [inttoptr] asks the angel ([Inttoptr_prov_late]).  [ptrtoint]
        exposes the object of its pointer on both sides
        ([Expose_late]).  Where the source's operand is poison the
        target does either alone. *)
    Lemma convert_impure_base_late w conv t1 t2 b' b σ' tb σ :
      SRL w (σ', tb) σ -> base_refine_at (ptr_relK w) t1 b' b ->
      late_rel (late_postA w (fun w' => base_refine (ptr_relK w')))
        (convert_impure_base conv t1 b' t2) σ' tb (convert_impure_base conv t1 b t2) σ.
    Proof.
      intros HSL (R & T' & T). unfold base_typed in T, T'.
      pose proof HSL as [HS OK]. cbn [fst snd] in HS, OK.
      unfold convert_impure_base. destruct conv; [| | | apply LR_err].
      - (* inttoptr *)
        destruct t1, t2; try apply LR_err.
        all: destruct R as [bx | p' p HP | sz0 x | x | x | x | | sz0 bv' bv Hbv];
          cbn in T; try discriminate T; cbn in T'; try discriminate T'.
        all: try (destruct bx; cbn in T'; try discriminate T').
        all: cbn -[Inttoptr_prov int_to_ptr].
        all: first
          [ (* poison on both sides *)
            apply LR_ret; exists w; split; [apply ext_ans_refl |]; split; [exact HSL | constructor]
          | (* the target asks alone *)
            eapply late_bind_l; [apply Inttoptr_prov_tgt; exact HSL |];
            intros s1 tb1 pr s2 [] (w1 & EX & S1);
            apply late_tgt_lift; [apply (ok_fmap DVALUE_Pointer); split; apply int_to_ptr_no_ub_err |];
            intros a _; exists w1; split; [exact EX |]; split; [exact S1 | constructor]
          | (* both ask *)
            eapply late_rel_bind; [apply Inttoptr_prov_late; exact HSL |];
            intros s1 tb1 pr' s2 pr (w1 & EX & S1 & HP1);
            apply (@late_lift_fmap _ _ _ _ _ (ptr_relK w1) DVALUE_Pointer DVALUE_Pointer);
            [apply int_to_ptr_relK; exact HP1 |];
            intros a' a Ha; exists w1; split; [exact EX |]; split; [exact S1 |];
            constructor; exact Ha ].
      - (* ptrtoint *)
        destruct t1, t2; try apply LR_err.
        all: destruct R as [bx | p' p HP | sz0 x | x | x | x | | sz0 bv' bv Hbv];
          cbn in T; try discriminate T; cbn in T'; try discriminate T'.
        all: try (destruct bx; cbn in T'; try discriminate T').
        all: cbn -[Expose coerce_integer_to_int].
        all: first
          [ apply LR_ret; exists w; split; [apply ext_ans_refl |]; split; [exact HSL | constructor]
          | (* the target exposes alone *)
            apply (@tgt_Expose _ _ _ w); [exact HS |]; intros σ'' HS'';
            apply late_tgt_lift; [apply coerce_ok |];
            intros a _; exists w; split; [apply ext_ans_refl |];
            split; [split; assumption | constructor]
          | (* both expose *)
            eapply late_rel_bind; [apply Expose_late; [exact HSL | exact HP] |];
            intros s1 tb1 [] s2 [] S1; rewrite (proj1 HP);
            apply late_lift_same; intros a; exists w; split; [apply ext_ans_refl |];
            split; [exact S1 | apply base_refine_refl, ptr_relK_refl] ].
      - (* ptrtoaddr: the same integer, and nothing is exposed *)
        destruct t1, t2; try apply LR_err.
        all: destruct R as [bx | p' p HP | sz0 x | x | x | x | | sz0 bv' bv Hbv];
          cbn in T; try discriminate T; cbn in T'; try discriminate T'.
        all: try (destruct bx; cbn in T'; try discriminate T').
        all: cbn -[coerce_integer_to_int].
        all: first
          [ apply LR_ret; exists w; split; [apply ext_ans_refl |]; split; [exact HSL | constructor]
          | apply late_tgt_lift; [apply coerce_ok |];
            intros a _; exists w; split; [apply ext_ans_refl |]; split; [exact HSL | constructor]
          | rewrite (proj1 HP);
            apply late_lift_same; intros a; exists w; split; [apply ext_ans_refl |];
            split; [exact HSL | apply base_refine_refl, ptr_relK_refl] ].
    Qed.

    (* A conversion answers at the type it converts to, or with the same
       value on both sides (a vector of no lanes; see
       [convert_impure_mono], Theory/MemoryMonotone.v). *)
    Lemma convert_impure_late w conv t1 t2 v' v σ' tb σ :
      SRL w (σ', tb) σ -> dvalue_refine_at (ptr_relK w) t1 v' v ->
      late_rel (late_postA w (fun w' r' r => dvalue_refine_at (ptr_relK w') t2 r' r \/ r' = r))
        (convert_impure conv t1 v' t2) σ' tb (convert_impure conv t1 v t2) σ.
    Proof.
      intros HSL H. unfold convert_impure.
      destruct t1 as [a | ? ? | [|] sz t1].
      - apply refine_at_base_inv in H as (x' & x & -> & -> & Hx).
        destruct (get_base_conversion_type _ t2) as [[a' b'] |] eqn:G; [| apply LR_err].
        destruct t2; inversion G; subst.
        eapply late_rel_bind;
          [apply late_rel_returns;
           [apply convert_impure_base_ok | apply convert_impure_base_ok
           | eapply convert_impure_base_late; eassumption] |].
        intros s1 tb1 r' s2 r ((w1 & EX & S1 & Hr) & [O' _] & [O _]). apply LR_ret.
        exists w1. split; [exact EX |]. split; [exact S1 |].
        left. repeat split; [now apply dvalue_refine_Base | now apply base_ok_has..].
      - destruct v as [x | |]; [| apply LR_err | apply LR_err]. cbn. apply LR_err.
      - destruct (get_vector_conversion_type _ t2) as [[a b] |] eqn:G;
          [| destruct (vector_elts sz v); apply LR_err].
        assert (t1 = DTYPE_Base a /\ t2 = DTYPE_Array true sz (DTYPE_Base b)) as [-> ->].
        { cbn in G. destruct t1; try discriminate G. destruct t2 as [| | [|] n []]; try discriminate G.
          destruct (N.eqb _ _) eqn:Q; inversion G. apply N.eqb_eq in Q. now subst. }
        pose proof (proj1 (proj2 H)) as T'. pose proof (proj2 (proj2 H)) as T.
        destruct (refine_at_lanes H) as (xs' & xs & E' & E & F).
        pose proof (vector_elts_length T' E') as L'. pose proof (vector_elts_length T E) as L.
        rewrite length_map in L', L. rewrite E', E.
        rewrite !map_monad_to_base.
        eapply late_rel_bind
          with (Φ := fun s1 tb1 l' s2 l => s1 = σ' /\ tb1 = tb /\ s2 = σ /\ l' = xs' /\ l = xs);
          [apply LR_ret; auto |].
        intros ? ? l' ? l (-> & -> & -> & -> & ->).
        eapply late_rel_bind.
        { apply late_rel_returns;
            [apply returns_map_monad; intros; apply convert_impure_base_ok
            | apply returns_map_monad; intros; apply convert_impure_base_ok |].
          eapply late_map_monad
            with (RX := fun w => base_refine_at (ptr_relK w) a)
                 (RY := fun w => base_refine (ptr_relK w)); [| | | exact F | exact HSL].
          - intros w0 w1 y' y EX (R & Ty' & Ty). split; [| split; assumption].
            eapply base_refine_incl; [| exact R]. intros; eapply ptr_relK_later; eauto.
          - intros w0 w1 y' y EX R.
            eapply base_refine_incl; [| exact R]. intros; eapply ptr_relK_later; eauto.
          - intros; now apply convert_impure_base_late. }
        intros s1 tb1 r' s2 r ((w1 & EX & S1 & Fr) & [O' Lr'] & [O Lr]). apply LR_ret.
        exists w1. split; [exact EX |]. split; [exact S1 |].
        destruct O as [| x r [Ox NV] O].
        + right. inversion Fr. reflexivity.
        + left. repeat split; [now apply canonicalize_lanes_mono | |].
          * apply canonicalize_lanes_typed; [exact NV | | congruence].
            eapply Forall_impl; [| exact O']. now intros ? [].
          * apply canonicalize_lanes_typed; [exact NV | | congruence].
            constructor; [exact Ox |]. eapply Forall_impl; [| exact O]. now intros ? [].
      - destruct v as [x | |]; [| apply LR_err | apply LR_err]. cbn. apply LR_err.
    Qed.

    Lemma Conv_late : forall w c t v' v t' σ' tb σ,
        SRL w (σ', tb) σ -> dvalue_refine_at (ptr_relK w) t v' v ->
        late_rel (late_postA w (fun w' => test_at (ptr_relK w') t'))
          (handle_memoryM (Conv c t v' t')) σ' tb (handle_memoryM (Conv c t v t')) σ.
    Proof.
      intros w c t v' v t' σ' tb σ HSL H. cbn [handle_memoryM].
      eapply late_rel_mono; [| apply convert_impure_late; eauto].
      intros s1 tb1 r' s2 r (w1 & EX & S1 & [(R & T' & T) | ->]);
        exists w1; (split; [exact EX |]); (split; [exact S1 |]); split; auto.
      apply dvalue_refine_refl, ptr_relK_refl.
    Qed.

    (** ** The bounds check

        The implementation does not resolve the base of a bounds check:
        the event goes to the model as it is.  That is sound.  Where the
        two bases have the same provenance the two checks are the same
        check.  A base of the source with no provenance is in bounds of
        nothing: the source has poison if a step moves the pointer, and
        where none does the target's check passes too.  Otherwise the
        target's base has a variable among its members; it is then based
        on no object on record and is not without provenance, so the
        target checks nothing and keeps its result, which refines the
        source's result and poison alike. *)
    Lemma no_keys_nil : forall pr : prov,
        pr <> wildcard_prov -> prov_keys pr = [] -> pr = nil_prov.
    Proof. exact pl_no_keys_nil. Qed.

    (* a pointer with a variable among its members is based on no object
       on record, and is not a pointer without provenance *)
    Lemma variable_no_object w σ' σ p' v :
      SRa w σ' σ -> In v (prov_keys (ptr_provenance p')) -> w v <> None ->
      alloc_of_ptr p' (state_allocs σ') = None /\ ptr_no_provenance p' = false.
    Proof.
      intros HS IN Hv. pose proof (sa_inv HS) as [_ _ M]. split.
      - destruct (alloc_of_ptr p' (state_allocs σ')) as [[aid' r''] |] eqn:Et; [| reflexivity].
        exfalso. unfold alloc_of_ptr in Et.
        destruct (prov_allocation_id (ptr_provenance p')) as [aid1 |] eqn:PA'; [| discriminate Et].
        unfold lookup_alloc in Et.
        destruct (allocation_id_key aid1) as [k' |] eqn:K'; [| discriminate Et].
        destruct (@prov_aid_keys _ _ _ _ _ PA' K') as [_ Ks']. rewrite Ks' in IN.
        destruct IN as [<- | []]. rewrite (M k' Hv) in Et. discriminate Et.
      - destruct (ptr_no_provenance p') eqn:NPv; [| reflexivity]. exfalso.
        unfold ptr_no_provenance in NPv.
        destruct (int_to_ptr (ptr_to_int p') nil_prov) as [| | | q] eqn:I; try discriminate NPv.
        destruct (eq_dec_ptr p' q) as [<- |]; [| discriminate NPv].
        apply int_to_ptr_provenance in I. rewrite I, prov_keys_nil in IN. exact IN.
    Qed.

    Lemma InBounds_late : forall w t a' a vs' vs r' r σ' tb σ,
        SRL w (σ', tb) σ ->
        dvalue_refine_at (ptr_relK w) (DTYPE_Base DTYPE_Pointer) r' r ->
        (dvalue_refine (ptr_relK w) a' a /\ a <> DVALUE_Base DVALUE_Poison /\ vs' = vs)
        \/ r = DVALUE_Base DVALUE_Poison ->
        late_rel (late_postA w (fun w' => test_at (ptr_relK w') (DTYPE_Base DTYPE_Pointer)))
          (handle_memoryM (InBounds t a' vs' r')) σ' tb (handle_memoryM (InBounds t a vs r)) σ.
    Proof.
      intros w t a' a vs' vs r' r σ' tb σ HSL (Rr & Tr' & Tr) C.
      pose proof HSL as [HS OK]. cbn [fst snd] in HS, OK.
      (* the answers that are related: the two results, and whatever
         the target answers where the source answers poison *)
      assert (OK1 : late_postA w (fun w' => test_at (ptr_relK w') (DTYPE_Base DTYPE_Pointer))
                      σ' tb r' σ r).
      { exists w. split; [apply ext_ans_refl |]. split; [exact HSL |]. split; auto. }
      assert (OK2 : forall x', x' = r' \/ x' = DVALUE_Base DVALUE_Poison ->
                          late_postA w (fun w' => test_at (ptr_relK w') (DTYPE_Base DTYPE_Pointer))
                            σ' tb x' σ (DVALUE_Base DVALUE_Poison)).
      { intros x' Hx'. exists w. split; [apply ext_ans_refl |]. split; [exact HSL |].
        split; [constructor |]. intros T. destruct Hx' as [-> | ->]; assumption. }
      destruct C as [(Ha & NP & ->) | ->].
      2: { (* the source's result is poison *)
        cbn -[gep_in_bounds gep_stays].
        assert (SRC : forall x', x' = r' \/ x' = DVALUE_Base DVALUE_Poison ->
                  late_rel (late_postA w (fun w' => test_at (ptr_relK w') (DTYPE_Base DTYPE_Pointer)))
                    (Mret x') σ' tb
                    (handle_memoryM (InBounds t a vs (DVALUE_Base DVALUE_Poison))) σ).
        { intros x' Hx'. cbn -[gep_in_bounds gep_stays].
          destruct a as [[] | |]; try (apply LR_ret; now apply OK2).
          unfold Object_bounds, get_allocs. cbn -[gep_in_bounds gep_stays]. apply LR_get_r.
          destruct (alloc_of_ptr _ _) as [[aid rc] |]; cbn -[gep_in_bounds gep_stays];
            [destruct (gep_in_bounds _ _ _ _ _) | destruct (ptr_no_provenance _ && _)];
            apply LR_ret; now apply OK2. }
        destruct a' as [[] | |]; try (apply SRC; auto).
        unfold Object_bounds, get_allocs. cbn -[gep_in_bounds gep_stays handle_memoryM]. apply LR_get_l.
        destruct (alloc_of_ptr _ _) as [[aid rc] |]; cbn -[gep_in_bounds gep_stays handle_memoryM];
          [destruct (gep_in_bounds _ _ _ _ _) | destruct (ptr_no_provenance _ && _)];
          apply SRC; auto. }
      inversion Ha as [| b' b Hb | |]; subst; [contradiction | | |];
        try (cbn; apply LR_ret; exact OK1).
      destruct Hb as [b' | p' p [A PR] | | | | | |];
        try (cbn; apply LR_ret; exact OK1).
      - contradiction.
      - assert (GS : gep_stays t vs = true -> forall base size, gep_in_bounds t p' vs base size = true)
          by (intros S base size; unfold gep_in_bounds; now rewrite S).
        cbn -[gep_in_bounds gep_stays]. unfold Object_bounds, get_allocs.
        cbn -[gep_in_bounds gep_stays]. apply LR_get_r, LR_get_l.
        destruct PR as [E | (NW & [E | (NW' & (v & IN & Hv) & ST)])].
        + (* the same provenance: the same check *)
          assert (EP : p' = p) by (apply ptr_ext; assumption). subst p'.
          destruct (alloc_of_ptr_refine p (sa_allocs HS)) as [| [aid' r1'] [aid1 r1] [_ (B & Sz & _)]];
            cbn -[gep_in_bounds gep_stays] in *.
          * destruct (ptr_no_provenance _ && _); apply LR_ret; [now apply OK2; right | exact OK1].
          * rewrite B, Sz. destruct (gep_in_bounds _ _ _ _ _); apply LR_ret;
              [exact OK1 | now apply OK2; right].
        + (* the source's base has no provenance *)
          pose proof (no_keys_nil NW E) as N.
          rewrite (alloc_of_ptr_nil _ (state_allocs σ) N), (ptr_no_provenance_nil _ N).
          cbn -[gep_in_bounds gep_stays].
          destruct (gep_stays t vs) eqn:S; cbn -[gep_in_bounds gep_stays].
          * destruct (alloc_of_ptr _ _) as [[aid rc] |]; cbn -[gep_in_bounds gep_stays].
            -- rewrite (GS eq_refl). apply LR_ret. exact OK1.
            -- rewrite andb_false_r. apply LR_ret. exact OK1.
          * destruct (alloc_of_ptr _ _) as [[aid rc] |]; cbn -[gep_in_bounds gep_stays];
              [destruct (gep_in_bounds _ _ _ _ _) | destruct (ptr_no_provenance _ && _)];
              apply LR_ret; apply OK2; auto.
        + (* the target's base has a variable: nothing is checked *)
          destruct (@variable_no_object w σ' σ p' v HS IN Hv) as [Et Nv].
          rewrite Et, Nv. cbn -[gep_in_bounds gep_stays].
          destruct (alloc_of_ptr p (state_allocs σ)) as [[aid rc] |]; cbn -[gep_in_bounds gep_stays];
            [destruct (gep_in_bounds _ _ _ _ _) | destruct (ptr_no_provenance _ && _)];
            apply LR_ret; first [exact OK1 | apply OK2; auto].
    Qed.

    (** ** Sealing

        A global is sealed through the pointer its allocation gave,
        which is one pointer on the two sides ([gref], at the relation
        of this world on the pointers that name an object).  The two
        computations are then in step.  A source that seals what is no
        pointer fails. *)
    Lemma SRa_seal w p σ' σ aid' r' aid r :
      SRa w σ' σ ->
      alloc_of_ptr p (state_allocs σ') = Some (aid', r') ->
      alloc_of_ptr p (state_allocs σ) = Some (aid, r) ->
      SRa w (mkState (state_memory_stack σ') (state_provenance σ')
               (set_alloc aid' (mkAllocRecord (ar_base r') (ar_size r') (ar_kind r') false
                                  (ar_alive r') (ar_exposed r')) (state_allocs σ')))
            (mkState (state_memory_stack σ) (state_provenance σ)
               (set_alloc aid (mkAllocRecord (ar_base r) (ar_size r) (ar_kind r) false
                                 (ar_alive r) (ar_exposed r)) (state_allocs σ))).
    Proof.
      intros HS E' E. pose proof HS as [M F Hp A P U C5].
      pose proof (alloc_of_ptr_refine p A) as RA. rewrite E', E in RA.
      inversion RA as [| ? ? [EA (B & Sz & Kd & Wr & Al & Ex)]]; subst. cbn in EA. subst aid'.
      cbn [snd] in *.
      constructor; cbn; auto.
      - apply allocs_refine_set; [repeat split; cbn; auto | exact A].
      - eapply alloc_inv_keeps; [| exact C5]. intros k0 r0 Fk.
        unfold alloc_of_ptr in E'.
        destruct (prov_allocation_id (ptr_provenance p)) as [aid0 |]; [| discriminate E'].
        unfold lookup_alloc in E'. unfold set_alloc in Fk.
        destruct (allocation_id_key aid0) as [k |] eqn:K; [| discriminate E'].
        destruct (IM.find k (state_allocs σ')) as [rr |] eqn:F0; inversion E'; subst.
        rewrite K in Fk. rewrite IP.F.add_o in Fk.
        destruct (IP.F.eq_dec k k0) as [<- |]; [| eauto].
        injection Fk as <-. eexists. split; [exact F0 | auto].
    Qed.

    Lemma Seal_late : forall w a' a σ' tb σ,
        SRL w (σ', tb) σ -> gref (ptr_relK w) (@Logic.eq ptr) a' a ->
        late_rel (late_postA w (fun _ (_ _ : unit) => True))
          (handle_memoryM (Seal a')) σ' tb (handle_memoryM (Seal a)) σ.
    Proof.
      intros w a' a σ' tb σ HSL [[Ha _] G]. pose proof HSL as [HS OK]. cbn [fst snd] in HS, OK.
      cbn [handle_memoryM]. destruct a as [[p | | | | | | |] | |]; try apply LR_err.
      assert (E : a' = DVALUE_Base (DVALUE_Pointer p)).
      { inversion Ha as [| b' b Hb | |]; subst. inversion Hb; subst.
        f_equal. f_equal. now apply G. }
      subst a'. cbn. unfold Seal_object, get_allocs, app_allocs. cbn.
      apply LR_get_r.
      destruct (alloc_of_ptr p (state_allocs σ)) as [[aid r] |] eqn:Es; cbn; [| apply LR_err].
      apply LR_get_l.
      pose proof (alloc_of_ptr_refine p (sa_allocs HS)) as RA. rewrite Es in RA.
      destruct (alloc_of_ptr p (state_allocs σ')) as [[aid' r'] |] eqn:Et;
        [| inversion RA]. cbn.
      apply LR_get_l, LR_put_l, LR_get_r, LR_put_r, LR_ret.
      exists w. split; [apply ext_ans_refl |]. split; [| exact I].
      split; [| exact OK]. cbn [fst]. eapply SRa_seal; eauto.
    Qed.

    Theorem memory_late_angel (w : answers) A B (e : MemoryE A) (f : MemoryE B) m' m :
      ask_Memory (ptr_relK w) (@Logic.eq ptr) e f -> SRLi w m' m ->
      mono_lateK angel_world ask_call rcv_call
        (st_refK angel_world SRLi w (fun w' => ans_Memory (ptr_relK w') (@Logic.eq ptr) e f)) w
        (late_memory e m')
        (handle_memory (E := MCFGEmodel) (B := ModelB) memM_angel f m).
    Proof.
      intros ASK [HS Inv]. destruct m' as [σ' tb]. cbn [fst] in Inv.
      apply (late_memory_relK (K := angel_world) (ask_call := ask_call) (rcv_call := rcv_call)
               (SRL := SRLi)).
      apply late_postA_inv; [apply handle_memoryM_keeps | exact Inv |].
      destruct e, f; cbn in ASK; try contradiction.
      - apply MemPush_late. exact HS.
      - apply MemPop_late. exact HS.
      - destruct ASK as (-> & -> & -> & ->).
        eapply late_rel_mono; [| apply Alloca_late; exact HS].
        intros ? ? ? ? ? (w' & EX & HS' & ->). exists w'. split; [exact EX |]. split; [exact HS' |].
        split; [split; [apply dvalue_refine_refl, ptr_relK_refl | auto] | congruence].
      - destruct ASK as (-> & Ha). apply Load_late; assumption.
      - destruct ASK as (-> & Ha & Hv). apply Store_late; assumption.
      - destruct ASK as (-> & -> & Hv & ->). apply Conv_late; assumption.
      - destruct ASK as (-> & Hr & Hs). apply InBounds_late; assumption.
      - apply Seal_late; assumption.
      - apply Callee_late; assumption.
    Qed.

    (** ** The intrinsics

        [memcpy], [memmove], [memset], [malloc] and [free] are proved;
        [free] is where the invariant of the target's memory is used.
        The markers of a lifetime are proved for one pointer on the two
        sides ([Lifetime_late]).  That their pointer is one is asked:
        it is false of a pair of pointers that [inttoptr] made, where
        the implementation's marker fails and the model's does not, and
        it holds where the operand is a local that an [alloca] defined,
        which is what the well-formedness of a module says of every
        marker (notes/series-x-design-log.md, entries 8 and 24). *)
    Hypothesis marker_named : forall w t name args' args va' va,
        lookup_intrinsic name = Some Intr_lifetime_start
        \/ lookup_intrinsic name = Some Intr_lifetime_end ->
        ask_Intrinsic (ptr_relK w) (Intrinsic t name args' va') (Intrinsic t name args va) ->
        forall p' p, In (DVALUE_Base (DVALUE_Pointer p')) (List.map snd args') ->
                In (DVALUE_Base (DVALUE_Pointer p)) (List.map snd args) -> p' = p.

    (* a source that fails once the arguments are converted *)
    Lemma src_conv_errL {X Z} vs s (m' : memM X)
      (Φ : State -> Candidates -> X -> State -> Z -> Prop) σ' tb σ :
      late_rel Φ m' σ' tb (a <- lift (map_monad dvalue_to_dvalue_base vs);; (merr s : memM Z)) σ.
    Proof. destruct (to_base_cases vs) as [[e ->] | (bs & -> & _)]; cbn; apply LR_err. Qed.

    Ltac sig_invw SG :=
      do 60 (first
        [ discriminate SG
        | match type of SG with
          | context [List.map fst ?a] => is_var a; destruct a as [| [? ?] ?]; cbn in SG
          | context [match ?x with _ => _ end] => is_var x; destruct x; cbn in SG
          end
        | idtac ]).

    Ltac args_invw H :=
      unfold DenotationRelations.targs in H;
      repeat match goal with
        | H : Forall2 _ _ (_ :: _) |- _ =>
            let a := fresh "a" in let V := fresh "V" in
            inversion H as [| a ? ? ? V ?]; subst; clear H; destruct a as [? ?]; cbn in V;
            destruct V as [-> V]; apply vat_basew in V as (? & ? & -> & -> & V)
        | H : Forall2 _ _ [] |- _ => inversion H; subst; clear H
        end.

    Lemma targs_sndw w a' a :
      targs (ptr_relK w) a' a ->
      Forall2 (dvalue_refine (ptr_relK w)) (List.map snd a') (List.map snd a).
    Proof. induction 1 as [| x y l l' [_ V] _ IH]; cbn; constructor; auto. apply V. Qed.

    Ltac done_unitw w :=
      let s1 := fresh in let s2 := fresh in let tb1 := fresh in let HSL := fresh in
      intros s1 tb1 [] s2 [] HSL; apply LR_ret; exists w;
      split; [apply ext_ans_refl |]; split; [exact HSL |];
      cbn; split; [apply dvalue_refine_refl, ptr_relK_refl | auto].

    Lemma resolve_intr_fst tb σ' t name args va :
      fst (resolve_intrinsic tb σ' (Intrinsic t name args va))
      = Intrinsic t name (fst (resolve_args tb σ' name args)) va.
    Proof. unfold resolve_intrinsic. destruct (resolve_args tb σ' name args). reflexivity. Qed.

    Lemma resolve_intr_snd tb σ' t name args va :
      snd (resolve_intrinsic tb σ' (Intrinsic t name args va))
      = snd (resolve_args tb σ' name args).
    Proof. unfold resolve_intrinsic. destruct (resolve_args tb σ' name args). reflexivity. Qed.

    Ltac open_intr L :=
      rewrite resolve_intr_fst, resolve_intr_snd; unfold handle_intrinsicM; cbn zeta;
      rewrite !L.

    (** ** The markers of a lifetime

        A marker finds its object by the provenance of the pointer and
        fails without one.  Through the one pointer on the two sides
        the two computations are in step: the records of the object
        agree, and the bytes written are poison under its id. *)
    Lemma SRa_set w p σ' σ aid r' x' x :
      SRa w σ' σ -> alloc_of_ptr p (state_allocs σ') = Some (aid, r') ->
      alloc_refine x' x -> (ar_exposed r' = true -> ar_exposed x' = true) ->
      SRa w (mkState (state_memory_stack σ') (state_provenance σ')
               (set_alloc aid x' (state_allocs σ')))
            (mkState (state_memory_stack σ) (state_provenance σ)
               (set_alloc aid x (state_allocs σ))).
    Proof.
      intros HS E' RX EX. pose proof HS as [M F Hp A P U C5].
      constructor; cbn; auto.
      - apply allocs_refine_set; [exact RX | exact A].
      - eapply alloc_inv_keeps; [| exact C5]. intros k0 r0 Fk.
        unfold alloc_of_ptr in E'.
        destruct (prov_allocation_id (ptr_provenance p)) as [aid0 |]; [| discriminate E'].
        unfold lookup_alloc in E'. unfold set_alloc in Fk.
        destruct (allocation_id_key aid0) as [k |] eqn:K; [| discriminate E'].
        destruct (IM.find k (state_allocs σ')) as [rr |] eqn:F0; inversion E'; subst.
        rewrite K in Fk. rewrite IP.F.add_o in Fk.
        destruct (IP.F.eq_dec k k0) as [<- |]; [| eauto].
        injection Fk as <-. eexists. split; [exact F0 | exact EX].
    Qed.

    Lemma Set_lifetime_late w alive p σ' tb σ :
      SRL w (σ', tb) σ ->
      late_rel (fun s1 tb1 (_ : unit) s2 (_ : unit) => SRL w (s1, tb1) s2)
        (Set_lifetime alive p) σ' tb (Set_lifetime alive p) σ.
    Proof.
      intros [HS OK]. cbn [fst snd] in HS, OK.
      unfold Set_lifetime, get_allocs. cbn -[app_mem app_allocs].
      apply LR_get_r.
      destruct (alloc_of_ptr p (state_allocs σ)) as [[aid r] |] eqn:Es;
        cbn -[app_mem app_allocs]; [| apply LR_err].
      apply LR_get_l.
      pose proof (alloc_of_ptr_refine p (sa_allocs HS)) as RA. rewrite Es in RA.
      destruct (alloc_of_ptr p (state_allocs σ')) as [[aid' r'] |] eqn:Et; [| inversion RA].
      cbn -[app_mem app_allocs].
      inversion RA as [| ? ? [EA (B & Sz & Kd & Wr & Al & Ex)]]; subst.
      cbn in EA, B, Sz, Kd, Wr, Al, Ex. subst aid'.
      assert (Ky : allocation_id_key aid <> None).
      { unfold alloc_of_ptr in Es.
        destruct (prov_allocation_id (ptr_provenance p)) as [aid0 |]; [| discriminate Es].
        unfold lookup_alloc in Es.
        destruct (allocation_id_key aid0) eqn:K0; [| discriminate Es].
        destruct (IM.find _ _); inversion Es; subst. congruence. }
      rewrite Kd, B, Sz, Wr. destruct (ar_kind r); try apply LR_err.
      destruct (_ =? _)%Z; [| apply LR_err].
      unfold app_allocs. cbn -[app_mem].
      apply LR_get_l, LR_put_l, LR_get_r, LR_put_r.
      eapply late_rel_mono;
        [| eapply lock_late with (RS := SRa w);
           [intros; eapply SRa_choices; eauto
           | apply lk_app_mem; intros m' m M;
             apply memrelK_add_all; [exact Ky | apply poison_bytes_ok | exact M]
           | eapply SRa_set; [exact HS | exact Et | repeat split; cbn; auto | cbn; auto] ]].
      intros σ1 tb2 x1 σ2 x2 (HS1 & -> & _). split; assumption.
    Qed.

    Lemma handle_lifetime_late w alive bs' bs σ' tb σ :
      SRL w (σ', tb) σ -> Forall2 (base_refine (ptr_relK w)) bs' bs ->
      (forall p' p, In (DVALUE_Pointer p') bs' -> In (DVALUE_Pointer p) bs -> p' = p) ->
      late_rel (fun s1 tb1 (_ : unit) s2 (_ : unit) => SRL w (s1, tb1) s2)
        (handle_lifetime alive bs') σ' tb (handle_lifetime alive bs) σ.
    Proof.
      intros HSL F N.
      destruct F as [| b' b l' l Hb F]; [apply LR_err |].
      destruct F as [| b2' b2 l' l Hb2 F].
      - destruct b; try apply LR_err.
        inversion Hb; subst. rewrite (N p' p) by (cbn; auto).
        cbn. now apply Set_lifetime_late.
      - destruct F; [| destruct b, b2; apply LR_err].
        destruct b2; try (destruct b; apply LR_err).
        inversion Hb2; subst. rewrite (N p' p) by (cbn; auto).
        destruct b, b'; cbn; now apply Set_lifetime_late.
    Qed.

    Lemma Lifetime_late : forall w t name args' args va' va σ' tb σ,
        lookup_intrinsic name = Some Intr_lifetime_start
        \/ lookup_intrinsic name = Some Intr_lifetime_end ->
        targs (ptr_relK w) args' args ->
        (* the pointer among the arguments is one pointer on the two sides *)
        (forall p' p, In (DVALUE_Base (DVALUE_Pointer p')) (List.map snd args') ->
                 In (DVALUE_Base (DVALUE_Pointer p)) (List.map snd args) -> p' = p) ->
        SRL w (σ', tb) σ ->
        late_rel (late_postA w (fun w' => ret_to (ptr_relK w') t))
          (handle_intrinsicM (Intrinsic t name args' va')) σ' tb
          (handle_intrinsicM (Intrinsic t name args va)) σ.
    Proof.
      intros w t name args' args va' va σ' tb σ L H N HSL.
      assert (ET : List.map fst args' = List.map fst args).
      { clear -H. induction H as [| ? ? ? ? [E _]]; cbn; congruence. }
      unfold handle_intrinsicM. cbn zeta. rewrite ET.
      assert (CORE : forall alive,
        late_rel (late_postA w (fun w' => ret_to (ptr_relK w') t))
          (a <- lift (map_monad dvalue_to_dvalue_base (List.map snd args')) ;;
           mem_at_sig sig_lifetime t (List.map fst args) (handle_lifetime alive a ;; ret (inr NONE)))
          σ' tb
          (a <- lift (map_monad dvalue_to_dvalue_base (List.map snd args)) ;;
           mem_at_sig sig_lifetime t (List.map fst args) (handle_lifetime alive a ;; ret (inr NONE)))
          σ).
      { intros alive. unfold mem_at_sig.
        destruct (sig_lifetime t (List.map fst args)) eqn:SG; [| apply src_conv_errL].
        unfold sig_lifetime in SG. revert N. sig_invw SG; args_invw H; intros N.
        all: cbn -[handle_lifetime];
          (eapply late_rel_bind;
           [apply handle_lifetime_late;
            [exact HSL
            | repeat (apply Forall2_cons;
                      [match goal with V : batw _ _ ?a ?b |- base_refine _ ?a ?b =>
                         apply dvalue_refine_base_inv; exact (proj1 V) end |]);
              apply Forall2_nil
            | intros p' p I' I0; apply N; cbn; cbn in I', I0; intuition (subst; auto)]
           | done_unitw w]). }
      destruct L as [L | L]; rewrite L; apply CORE.
    Qed.

    Lemma Intrinsic_late : forall w A B (e : IntrinsicE A) (f : IntrinsicE B) σ' tb σ,
        ask_Intrinsic (ptr_relK w) e f -> SRL w (σ', tb) σ -> mem_inv σ' ->
        late_rel (late_postA w (fun w' => ans_Intrinsic (ptr_relK w') e f))
          (handle_intrinsicM (fst (resolve_intrinsic tb σ' e))) σ'
          (snd (resolve_intrinsic tb σ' e))
          (handle_intrinsicM f) σ.
    Proof.
      intros w A B e f σ' tb σ ASK HSL Inv. pose proof ASK as ASK0.
      destruct e as [t name args' va'], f as [t2 name2 args va]. cbn in ASK.
      destruct ASK as (<- & <- & H & _).
      destruct (lookup_intrinsic name) as [fam |] eqn:L;
        [| open_intr L; apply src_conv_errL].
      destruct fam;
        try (rewrite resolve_intr_fst, resolve_intr_snd; unfold resolve_args; rewrite L;
             cbn [fst snd];
             apply Lifetime_late;
             [rewrite L; auto | exact H
             | eapply marker_named; [rewrite L; auto | exact ASK0] | exact HSL]; fail);
        try (open_intr L; apply src_conv_errL; fail).
      - (* memcpy *)
        open_intr L. unfold mem_at_sig.
        destruct (sig_memtransfer t (List.map fst args)) eqn:SG; [| apply src_conv_errL].
        unfold sig_memtransfer in SG. sig_invw SG; args_invw H;
          unfold resolve_args; rewrite L; rewrite !resolve_dv_b;
          cbn -[handle_memcpy resolve_b len_pos]; unfold handle_memcpy;
          (eapply late_rel_bind;
           [eapply handle_memtransfer_late; eauto; discriminate | done_unitw w]).
      - (* memmove *)
        open_intr L. unfold mem_at_sig.
        destruct (sig_memtransfer t (List.map fst args)) eqn:SG; [| apply src_conv_errL].
        unfold sig_memtransfer in SG. sig_invw SG; args_invw H;
          unfold resolve_args; rewrite L; rewrite !resolve_dv_b;
          cbn -[handle_memmove resolve_b len_pos]; unfold handle_memmove;
          (eapply late_rel_bind;
           [eapply handle_memtransfer_late; eauto; discriminate | done_unitw w]).
      - (* memset *)
        open_intr L. unfold mem_at_sig.
        destruct (sig_memset t (List.map fst args)) eqn:SG; [| apply src_conv_errL].
        unfold sig_memset in SG. sig_invw SG; args_invw H;
          unfold resolve_args; rewrite L; rewrite !resolve_dv_b;
          cbn -[handle_memset resolve_b len_pos];
          (eapply late_rel_bind; [eapply handle_memset_late; eauto | done_unitw w]).
      - (* malloc *)
        open_intr L. unfold resolve_args. rewrite L. cbn [fst snd].
        destruct (to_base_cases (List.map snd args)) as [[e E] | (bs & E & EM)];
          [rewrite E; cbn; apply LR_err |].
        pose proof (targs_sndw H) as F. rewrite EM in F. rewrite E.
        remember (List.map snd args') as vs' eqn:EV. clear EV EM E H.
        destruct bs as [| [] []]; try (cbn; apply LR_err).
        all: cbn in F; inversion F as [| v' ? l' ? Hv Hl]; subst; inversion Hl; subst;
          inversion Hv as [| ? ? Hb | |]; subst;
          (apply base_refine_rigid in Hb; [| reflexivity]); subst;
          cbn -[handle_malloc];
          (eapply late_rel_bind;
           [unfold handle_malloc; apply allocate_bytes_late; [apply HSL | apply poison_bytes_ok] |]);
          intros s1 tb1 q' s2 q (HS1 & -> & ->); apply LR_ret; exists w;
          (split; [apply ext_ans_refl |]); (split; [split; [exact HS1 | apply HSL] |]);
          cbn; split; [apply dvalue_refine_refl, ptr_relK_refl | auto].
      - (* free *)
        open_intr L.
        destruct (to_base_cases (List.map snd args)) as [[e E] | (bs & E & EM)];
          [rewrite E; cbn; apply LR_err |].
        pose proof (targs_sndw H) as F. rewrite EM in F. rewrite E.
        destruct bs as [| b bs]; [cbn; apply LR_err |].
        destruct b, bs; try (cbn; first [apply LR_err | apply LR_ub]).
        destruct args' as [| [t0 v0] [| ? ?]]; cbn in F;
          inversion F as [| ? ? ? ? Hv Hl]; subst; try (inversion Hl; fail).
        inversion Hv as [| ? ? Hb | |]; subst. inversion Hb as [| ? ? HP | | | | | |]; subst.
        unfold resolve_args. rewrite L.
        pose proof (@handle_free_late _ _ w _ _ σ' tb σ HSL (@mem_inv_heap_wf _ σ' Inv) HP) as HF.
        cbn zeta in HF.
        cbn -[handle_free resolve_to block_at Z.eqb].
        destruct (ptr_to_int p' =? ptr_to_int null)%Z.
        + cbn -[handle_free] in HF |- *.
          eapply late_rel_bind; [exact HF | done_unitw w].
        + destruct (resolve_to true tb (block_at σ' (ptr_to_int p')) p') as [q tb1].
          cbn -[handle_free] in HF |- *.
          eapply late_rel_bind; [exact HF | done_unitw w].
    Qed.

    Theorem intrinsic_late_angel (w : answers) A B (e : IntrinsicE A) (f : IntrinsicE B) m' m :
      ask_Intrinsic (ptr_relK w) e f -> SRLi w m' m ->
      mono_lateK angel_world ask_call rcv_call
        (st_refK angel_world SRLi w (fun w' => ans_Intrinsic (ptr_relK w') e f)) w
        (late_intrinsic e m')
        (handle_intrinsic (E := MCFGEmodel) (B := ModelB) memM_angel f m).
    Proof.
      intros ASK [HS Inv]. destruct m' as [σ' tb]. cbn [fst] in Inv.
      apply (late_intrinsic_relK (K := angel_world) (ask_call := ask_call) (rcv_call := rcv_call)
               (SRL := SRLi)).
      apply late_postA_inv; [apply handle_intrinsicM_keeps | exact Inv |].
      apply Intrinsic_late; assumption.
    Qed.

    Hypothesis ext_late :
      forall (w : answers) A B (e : ExternalCallE unit A) (f : ExternalCallE unit B) σ' σ,
        ask_ExternalCall (ptr_relK w) Ro_top e f -> fused_refK angel_world SRLi w σ' σ ->
        mono_lateK angel_world ask_call rcv_call
          (hres angel_world SRLi w (fun w' => ans_ExternalCall (ptr_relK w') e f)) w
          (fused_ext fst late_upd e σ') (fused_ext (fun σ => σ) (fun σ _ => σ) f σ).

    (** ** C36

        The implementation refines the model, for two trees related at
        the angel's world, from related states. *)
    Theorem late_refines_model {X Y} (RR : answers -> X -> Y -> Prop) (w : answers)
      (t : MCFGtop X) (s : MCFGtop Y) σ' σ :
      mono_topK angel_world RR w t s -> fused_refK angel_world SRLi w σ' σ ->
      mono_lateK angel_world ask_call rcv_call (res_refK angel_world SRLi RR) w
        (interp_mcfg_late t σ') (interp_mcfg s σ).
    Proof.
      intros HT HS.
      eapply interp_mcfg_lateK with (K := angel_world) (SRL := SRLi); try eassumption.
      all: first [ exact angel_world_laws
                 | intros; now apply memory_late_angel
                 | intros; now apply intrinsic_late_angel
                 | intros; now apply ext_late ].
    Qed.

    (* no answer yet *)
    Definition no_answers : answers := fun _ => None.

    Lemma initial_late_ref :
      fused_refK angel_world SRLi no_answers (late_init initial_fused_state) initial_fused_state.
    Proof.
      constructor; cbn.
      - split; [| exact mem_inv_initial]. split; cbn.
        + constructor; cbn; try reflexivity.
          * split; [apply IntMaps.IM_Refine_empty |].
            intros z b aid E. unfold memory_empty in E.
            rewrite IntMaps.IP.F.empty_o in E. discriminate E.
          * apply IntMaps.IM_Refine_empty.
          * now left.
          * intros v p H. now elim H.
          * constructor.
            -- intros k r E. rewrite IntMaps.IP.F.empty_o in E. discriminate E.
            -- intros v o E. discriminate E.
            -- intros v E. now elim E.
        + split.
          * intros v o H. discriminate H.
          * intros v H. elim H. unfold candidates. now rewrite IntMaps.IP.F.empty_o.
      - constructor; cbn; [apply RM_Refine_empty | exact I | reflexivity].
      - constructor.
      - apply RM_Refine_empty.
    Qed.

    (** From the initial state, with no variable. *)
    Corollary late_refines_model_init {X Y} (RR : answers -> X -> Y -> Prop)
      (t : MCFGtop X) (s : MCFGtop Y) :
      mono_topK angel_world RR no_answers t s ->
      mono_lateK angel_world ask_call rcv_call (res_refK angel_world SRLi RR) no_answers
        (interp_mcfg_late t (late_init initial_fused_state))
        (interp_mcfg s initial_fused_state).
    Proof. intros H. apply late_refines_model; [exact H | apply initial_late_ref]. Qed.

    (** A program, from [main] with the arguments of the command line
        and from the initial state: the implementation by late binding
        refines the model.  What it rests on: the hypotheses of this
        section. *)
    Theorem late_refines_model_main args prog :
      mono_lateK angel_world ask_call rcv_call
        (res_refK angel_world SRLi (ref_toK angel_world (DTYPE_I 32%positive))) no_answers
        (interp_mcfg_late
           (denote_gen (DTYPE_I 32%positive) (Name "main") (build_main_args args) prog)
           (late_init initial_fused_state))
        (model_gen (DTYPE_I 32%positive) (Name "main") (build_main_args args) prog).
    Proof.
      unfold model_gen. apply late_refines_model_init.
      apply (denote_main_monoK (K := angel_world)).
    Qed.
  End Handler.

  (** ** The external calls, for the interpreter's lens

      With [no_obs] an external call sees nothing of the state and
      gives nothing back.  The two sides ask the same call with
      related arguments; the answers are related in the same world
      (the world does not grow here: [SRa] is not kept by a later
      world). *)
  Definition ask_call0 (w : answers) [A B]
    (e : ExternalCallE (@obs _ no_obs) A) (f : ExternalCallE (@obs _ no_obs) B) : Prop :=
    ask_ExternalCall (ptr_relK w) (fun _ _ => True) e f.

  Definition rcv_call0 (w : answers) [A B]
    (e : ExternalCallE (@obs _ no_obs) A) (f : ExternalCallE (@obs _ no_obs) B)
    (x : A) (y : B) (w' : answers) : Prop :=
    w' = w /\ ans_ExternalCall (ptr_relK w) e f x y.

  Lemma ext_late_no_obs :
    forall (w : answers) A B (e : ExternalCallE unit A) (f : ExternalCallE unit B) σ' σ,
      ask_ExternalCall (ptr_relK w) Ro_top e f -> fused_refK angel_world SRLi w σ' σ ->
      mono_lateK (Ob := no_obs) angel_world ask_call0 rcv_call0
        (hres angel_world SRLi w (fun w' => ans_ExternalCall (ptr_relK w') e f)) w
        (fused_ext (Ob := no_obs) fst late_upd e σ')
        (fused_ext (Ob := no_obs) (fun σ => σ) (fun σ _ => σ) f σ).
  Proof.
    intros w A B e f σ' σ ASK HS. unfold mono_lateK, mono_tgtK.
    destruct e, f; cbn in ASK; try contradiction; cbn [fused_ext].
    all: unfold CTree.trigger.
    all: eapply wsimK_Seq_l; [apply equ_Seq_active; symmetry; apply Equ.bind_vis |].
    all: eapply wsimK_Seq_r; [apply equ_Seq_active; symmetry; apply Equ.bind_vis |].
    all: apply wsimK_event; [apply ext_ans_refl | | intros [] | intros [] | |].
    - cbn. exact ASK.
    - intros x. exists x, w. cbn. split; [reflexivity |]. destruct x as [xo xv]. cbn.
      split; [reflexivity |]. split; [apply dvalue_refine_refl, ptr_relK_refl | auto].
    - intros [xo' xv'] [xo xv] w' [-> [EO HV]]. cbn in EO, HV.
      eapply wsimK_Seq_l; [apply equ_Seq_active; symmetry; apply Equ.bind_ret_l |].
      eapply wsimK_Seq_r; [apply equ_Seq_active; symmetry; apply Equ.bind_ret_l |].
      apply wsimK_ret; [apply ext_ans_refl |]. cbn.
      destruct σ' as [[σm tb] rest'], σ as [m rest]. cbn.
      split; [exact HS |]. split; [apply ext_ans_refl |]. split; [reflexivity | exact HV].
    - cbn. exact ASK.
    - intros x. exists x, w. cbn. split; [reflexivity | exact I].
    - intros x y w' [-> _].
      eapply wsimK_Seq_l; [apply equ_Seq_active; symmetry; apply Equ.bind_ret_l |].
      eapply wsimK_Seq_r; [apply equ_Seq_active; symmetry; apply Equ.bind_ret_l |].
      apply wsimK_ret; [apply ext_ans_refl |]. cbn.
      split; [exact HS |]. split; [apply ext_ans_refl | exact I].
    - cbn. exact ASK.
    - intros x. exists x, w. cbn. split; [reflexivity | exact I].
    - intros x y w' [-> _].
      eapply wsimK_Seq_l; [apply equ_Seq_active; symmetry; apply Equ.bind_ret_l |].
      eapply wsimK_Seq_r; [apply equ_Seq_active; symmetry; apply Equ.bind_ret_l |].
      apply wsimK_ret; [apply ext_ans_refl |]. cbn.
      split; [exact HS |]. split; [apply ext_ans_refl | exact I].
  Qed.
End ImplRefinesModel.
