(** * The angel's world

    The world of C36: the answers given to the angel so far.  The
    target is the implementation by late binding
    (Handlers/MemoryLate.v): where the model, which asked the angel,
    holds the provenance of the object the angel answered, or none, the
    implementation holds a provenance it reserved, a variable.  A world
    maps the variables made so far to those answers, and the target's
    pointer refines the source's when its provenance can stand, under
    the world, for whatever the source's allows.

    The memory states of the two sides are both states of the model;
    the implementation has its table of candidates beside ([SRL]).
    This file has the world, its order and its laws, the relation on
    states, and the two places where the sides differ: the answer to
    the angel ([Inttoptr_prov_late]) and the resolution of a pointer
    before an access ([resolve_to_spec]).

    What is assumed of the interface of provenances, and is not among
    its laws today, is the class [ProvenanceLaws]; ProvenanceLaws.v
    proves it of [ProvenanceV]. *)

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

Import ListNotations.

Existing Instance MemoryModelStateV.
Existing Instance MemoryModelPrimitivesV.

Section AngelWorld.
  Context {Pa : Params}.

  (** The key of a provenance *)
  Definition key (p : provenance) : option Z :=
    allocation_id_key (provenance_to_allocation_id p).

  (** ** Laws that the interface of provenances does not have yet

      They are the class [ProvenanceLaws] (ProvenanceLaws.v), which is
      proved of [ProvenanceV]; they are restated here under the names
      the proofs use. *)
  Context {PL : ProvenanceLaws (P := PROV)}.
  Lemma key_total : forall p, exists k, key p = Some k.
  Proof. exact pl_key_total. Qed.
  Lemma key_inj : forall p q k, key p = Some k -> key q = Some k -> p = q.
  Proof. exact pl_key_inj. Qed.
  Lemma prov_keys_one : forall p k, key p = Some k -> prov_keys (provenance_to_prov p) = [k].
  Proof. exact pl_prov_keys_one. Qed.
  Lemma one_not_wildcard : forall p, provenance_to_prov p <> wildcard_prov.
  Proof. exact pl_one_not_wildcard. Qed.
  Lemma nil_not_wildcard : nil_prov <> wildcard_prov.
  Proof. exact pl_nil_not_wildcard. Qed.
  Lemma wildcard_dec : forall pr : prov, {pr = wildcard_prov} + {pr <> wildcard_prov}.
  Proof. exact pl_wildcard_dec. Defined.
  (* an access is allowed when every member is the object, and there is one *)
  Lemma access_keys : forall pr aid o,
      pr <> wildcard_prov -> allocation_id_key aid = Some o ->
      access_allowed pr aid
      = negb (Nat.eqb (length (prov_keys pr)) 0) && forallb (fun v => Z.eqb v o) (prov_keys pr).
  Proof. exact pl_access_keys. Qed.
  (* the provenance put together from two: the wildcard asks nothing;
     otherwise the members of both, and none if either has none *)
  (* an id with no key is the wildcard's: every provenance with a member
     may access it *)
  Lemma access_no_key : forall pr aid,
      pr <> wildcard_prov -> allocation_id_key aid = None ->
      access_allowed pr aid = negb (Nat.eqb (length (prov_keys pr)) 0).
  Proof. exact pl_access_no_key. Qed.
  Lemma join_wildcard_l : forall pr, prov_join wildcard_prov pr = pr.
  Proof. exact pl_join_wildcard_l. Qed.
  Lemma join_wildcard_r : forall pr, prov_join pr wildcard_prov = pr.
  Proof. exact pl_join_wildcard_r. Qed.
  Lemma join_not_wildcard : forall a b,
      a <> wildcard_prov -> b <> wildcard_prov -> prov_join a b <> wildcard_prov.
  Proof. exact pl_join_not_wildcard. Qed.
  Lemma join_keys_none : forall a b,
      a <> wildcard_prov -> b <> wildcard_prov ->
      prov_keys a = [] \/ prov_keys b = [] -> prov_keys (prov_join a b) = [].
  Proof. exact pl_join_keys_none. Qed.
  Lemma join_keys : forall a b k,
      a <> wildcard_prov -> b <> wildcard_prov -> prov_keys a <> [] -> prov_keys b <> [] ->
      In k (prov_keys (prov_join a b)) <-> In k (prov_keys a) \/ In k (prov_keys b).
  Proof. exact pl_join_keys. Qed.

  (** ** The world: the answers given to the angel so far

      A provenance variable, by its key, is mapped to the answer the angel
      gave when it was made: the key of an object, or none.  A key that is
      not mapped is not a variable. *)
  Definition answers := Z -> option (option Z).

  Definition ext_ans (w w' : answers) : Prop := forall v, w v <> None -> w' v = w v.

  (* under [w], the member [v] of a provenance of the target stands for
     the object [o] *)
  Definition stands (w : answers) (o v : Z) : Prop := v = o \/ w v = Some (Some o).

  (** The target's provenance refines the source's: they are the same; or
      the source's has no member, and allows nothing; or the target's has
      a variable among its members, and every member stands for the one
      object that the source's allows, if there is one. *)
  Definition prov_relK (w : answers) (pr' pr : prov) : Prop :=
    pr' = pr \/
    (pr <> wildcard_prov /\
     (prov_keys pr = [] \/
      (pr' <> wildcard_prov /\ (exists v, In v (prov_keys pr') /\ w v <> None) /\
       forall o, Forall (fun v => v = o) (prov_keys pr) -> Forall (stands w o) (prov_keys pr')))).

  Definition ptr_relK (w : answers) (p' p : ptr) : Prop :=
    ptr_to_int p' = ptr_to_int p /\ prov_relK w (ptr_provenance p') (ptr_provenance p).

  (* The implementation's allocations are the model's: the pointers
     that name one object on the two sides are the same pointer. *)
  Definition angel_world : world :=
    {| W := answers; ext := ext_ans; RP := ptr_relK; RG := fun _ p' p => p' = p |}.

  (** ** The order *)

  Lemma ext_ans_refl w : ext_ans w w.
  Proof. intros v _. reflexivity. Qed.

  Lemma ext_ans_trans w1 w2 w3 : ext_ans w1 w2 -> ext_ans w2 w3 -> ext_ans w1 w3.
  Proof.
    intros H12 H23 v Hv. rewrite <- (H12 v Hv). apply H23. now rewrite (H12 v Hv).
  Qed.

  Lemma stands_mono w w' o v : ext_ans w w' -> stands w o v -> stands w' o v.
  Proof.
    intros EX [-> | H]; [now left | right]. rewrite (EX v); [exact H | congruence].
  Qed.

  Lemma prov_relK_mono w w' pr' pr : ext_ans w w' -> prov_relK w pr' pr -> prov_relK w' pr' pr.
  Proof.
    intros EX [-> | (NW & [E | (NW' & NE & H)])]; [now left | right; split; auto ..].
    right. split; [exact NW' |]. split.
    - destruct NE as (v & IN & Hv). exists v. split; [exact IN |]. rewrite (EX v Hv). exact Hv.
    - intros o F. eapply Forall_impl; [| exact (H o F)]. intros v. now apply stands_mono.
  Qed.

  Lemma prov_relK_refl w pr : prov_relK w pr pr.
  Proof. now left. Qed.

  (* a source with no provenance is refined by every provenance *)
  Lemma prov_relK_nil w pr' : prov_relK w pr' nil_prov.
  Proof. right. split; [exact nil_not_wildcard | left; apply prov_keys_nil]. Qed.

  (* what a relation other than the wildcard's gives: the target is no
     wildcard, has a member, and its members stand for the source's
     object *)
  Lemma prov_relK_inv w pr' pr :
    prov_relK w pr' pr -> pr <> wildcard_prov -> prov_keys pr <> [] ->
    pr' <> wildcard_prov /\ prov_keys pr' <> [] /\
    forall o, Forall (fun v => v = o) (prov_keys pr) -> Forall (stands w o) (prov_keys pr').
  Proof.
    intros [-> | (_ & [E | (NW' & (v & IN & _) & H)])] NW NE; [| contradiction |].
    - repeat split; auto. intros o F. eapply Forall_impl; [| exact F].
      intros v ->. now left.
    - repeat split; auto. intros E. rewrite E in IN. exact IN.
  Qed.

  (** ** Provenances put together *)
  Lemma prov_relK_join w a' a b' b :
    prov_relK w a' a -> prov_relK w b' b -> prov_relK w (prov_join a' b') (prov_join a b).
  Proof.
    intros Ha Hb.
    assert (VAR : (a' = a /\ b' = b) \/
                  (prov_keys a <> [] -> prov_keys b <> [] ->
                   exists v, (In v (prov_keys a') \/ In v (prov_keys b')) /\ w v <> None)).
    { destruct Ha as [Ea | (_ & [E | (_ & (v & IN & Hv) & _)])].
      - destruct Hb as [Eb | (_ & [E | (_ & (v & IN & Hv) & _)])]; [now left | right ..].
        + intros _ NE. contradiction.
        + intros _ _. exists v. split; [now right | exact Hv].
      - right. intros NE _. contradiction.
      - right. intros _ _. exists v. split; [now left | exact Hv]. }
    destruct VAR as [[-> ->] | VAR]; [now left |].
    destruct (wildcard_dec a) as [-> | NWa].
    { destruct Ha as [-> | [NW _]]; [| contradiction]. now rewrite !join_wildcard_l. }
    destruct (wildcard_dec b) as [-> | NWb].
    { destruct Hb as [-> | [NW _]]; [| contradiction]. now rewrite !join_wildcard_r. }
    right. split; [now apply join_not_wildcard |].
    destruct (prov_keys a) as [| ka la] eqn:Ka; [left; apply join_keys_none; auto |].
    destruct (prov_keys b) as [| kb lb] eqn:Kb; [left; apply join_keys_none; auto |].
    right.
    destruct (@prov_relK_inv _ _ _ Ha NWa ltac:(congruence)) as (NWa' & NEa' & Fa).
    destruct (@prov_relK_inv _ _ _ Hb NWb ltac:(congruence)) as (NWb' & NEb' & Fb).
    assert (NEa : prov_keys a <> []) by congruence.
    assert (NEb : prov_keys b <> []) by congruence.
    split; [now apply join_not_wildcard |]. split.
    - destruct (VAR ltac:(discriminate) ltac:(discriminate)) as (v & IN & Hv). exists v. split; [| exact Hv].
      now apply (proj2 (@join_keys a' b' v NWa' NWb' NEa' NEb')).
    - intros o F. rewrite Forall_forall in F. apply Forall_forall. intros v IN.
      apply (proj1 (@join_keys a' b' v NWa' NWb' NEa' NEb')) in IN.
      assert (FA : Forall (fun v => v = o) (prov_keys a)).
      { apply Forall_forall. intros u Hu. apply F.
        apply (proj2 (@join_keys a b u NWa NWb NEa NEb)). now left. }
      assert (FB : Forall (fun v => v = o) (prov_keys b)).
      { apply Forall_forall. intros u Hu. apply F.
        apply (proj2 (@join_keys a b u NWa NWb NEa NEb)). now right. }
      destruct IN as [IN | IN].
      + specialize (Fa o FA). rewrite Forall_forall in Fa. now apply Fa.
      + specialize (Fb o FB). rewrite Forall_forall in Fb. now apply Fb.
  Qed.

  (** ** The laws of a world *)

  Lemma int_to_ptr_relK w z pr' pr :
    prov_relK w pr' pr -> eou_rel (ptr_relK w) (int_to_ptr z pr') (int_to_ptr z pr).
  Proof.
    intros H. destruct (int_to_ptr_no_ub_err z pr') as [U' N'].
    destruct (int_to_ptr z pr') as [| | | a'] eqn:E'; cbn in U', N'; try tauto; try (constructor; fail).
    edestruct int_to_ptr_between with (x := z) (p := pr) as [a Ea]; [exact E' | exact E' | lia |].
    rewrite Ea. constructor. split.
    - now rewrite (ptr_to_int_int_to_ptr _ _ E'), (ptr_to_int_int_to_ptr _ _ Ea).
    - now rewrite (int_to_ptr_provenance _ _ E'), (int_to_ptr_provenance _ _ Ea).
  Qed.

  (* bits that refine pointer bits have a provenance that refines *)
  Lemma bits_prov_relK w bits' bits :
    Forall2 (bit_refine (ptr_relK w)) bits' bits -> Forall is_ptr_bit bits ->
    forall pr' pr, prov_relK w pr' pr ->
    prov_relK w (fold_right bit_prov pr' bits') (fold_right bit_prov pr bits).
  Proof.
    induction 1 as [| b' b bits' bits Hb _ IH]; intros F pr' pr H; [exact H |].
    inversion F as [| ? ? Fb F']; subst. specialize (IH F' _ _ H).
    destruct Hb as [b' | q' q j [_ Hq] | x]; cbn in Fb; try contradiction.
    cbn [fold_right bit_prov]. now apply prov_relK_join.
  Qed.

  Lemma ptr_relK_bytes w p' p dbs' dbs :
    ptr_relK w p' p -> Forall2 (byte_refine (ptr_relK w)) dbs' dbs ->
    valid_pointer_bytes p 0 (List.map (rebase_byte p) dbs) = raise_ret (NoPois true) ->
    eou_rel (ptr_relK w) (int_to_ptr (ptr_to_int p') (bytes_prov p' dbs'))
                         (int_to_ptr (ptr_to_int p) (bytes_prov p dbs)).
  Proof.
    intros [A H] F V. rewrite A. apply int_to_ptr_relK. rewrite !bytes_prov_bits.
    apply bits_prov_relK; [| eapply valid_bytes_ptr, V | exact H].
    clear V. unfold bits_of. induction F as [| b' b dbs' dbs Hb _ IH]; cbn [flat_map]; [constructor |].
    apply Forall2_app; [| exact IH]. now apply byte_refine_bits.
  Qed.

  #[export] Instance angel_world_laws : world_laws angel_world.
  Proof.
    constructor; cbn.
    - exact ext_ans_refl.
    - exact ext_ans_trans.
    - intros w w' p' p EX [A H]. split; [exact A | eapply prov_relK_mono; eauto].
    - intros w w' p' p _ E. exact E.
    - intros w p'. exists w, p'. split; [apply ext_ans_refl |]. split; [reflexivity |].
      split; [reflexivity | apply prov_relK_refl].
    - intros w p' p [A _]. exact A.
    - intros w p' p z [_ H]. now apply int_to_ptr_relK.
    - exact ptr_relK_bytes.
    - intros w p. destruct (int_to_ptr_ptr_to_int_exists p nil_prov) as (q & E & A & P).
      exists q. split; [exact E |]. split; [now symmetry |]. rewrite P. apply prov_relK_nil.
    - intros w z. apply int_to_ptr_relK. apply prov_relK_refl.
  Qed.

  (* a pointer refines itself, at every world *)
  Lemma ptr_relK_refl w p : ptr_relK w p p.
  Proof. split; [reflexivity | apply prov_relK_refl]. Qed.

  (** ** The relation on states

      The two memory states are states of the model.  They are related
      as in series V ([SR], Theory/MemoryMonotone.v) at the pointers of
      the world, but for the provenances used: the target, which
      reserves the variables, has used at least the provenances of the
      source, and the variables are among those it has used.

      The table of the implementation is beside its state
      ([table_ok]): it still allows what the angel answered, and only
      variables have candidates. *)
  Definition cell_relK (w : answers) (c' c : byte) : Prop :=
    byte_refine (ptr_relK w) (fst c') (fst c) /\ snd c' = snd c
    (* the byte is of an object: its id has a key *)
    /\ allocation_id_key (snd c) <> None.

  Definition mem_relK (w : answers) (m' m : memory) : Prop :=
    IM_Refine (cell_relK w) m' m /\ mem_wf m.

  (* What the records of the implementation and its supply of
     provenances say of the world: the key of a record is that of a
     provenance already used; the object the angel answered was used,
     and stays exposed while it has a record; a variable is the key of
     no record. *)
  Record alloc_inv (w : answers) (cur : provenance) (al : Allocs) : Prop :=
    { ai_keys : forall k r, IM.find k al = Some r ->
                       exists p, key p = Some k /\ ~ provenance_lt cur p;
      ai_ans : forall v o, w v = Some (Some o) ->
                      (exists p, key p = Some o /\ ~ provenance_lt cur p)
                      /\ forall r, IM.find o al = Some r -> ar_exposed r = true;
      ai_var : forall v, w v <> None -> IM.find v al = None }.

  Record SRa (w : answers) (σ' σ : State) : Prop :=
    { sa_mem : mem_relK w (Memory_stack_memory (state_memory_stack σ'))
                          (Memory_stack_memory (state_memory_stack σ));
      sa_frames : Memory_stack_frame_stack (state_memory_stack σ')
                  = Memory_stack_frame_stack (state_memory_stack σ);
      sa_heap : Memory_stack_heap (state_memory_stack σ')
                = Memory_stack_heap (state_memory_stack σ);
      sa_allocs : allocs_refine (state_allocs σ') (state_allocs σ);
      (* the target has used at least the provenances of the source *)
      sa_prov : state_provenance σ = state_provenance σ'
                \/ provenance_lt (state_provenance σ) (state_provenance σ');
      (* the variables are provenances already used *)
      sa_used : forall v p, w v <> None -> key p = Some v ->
                       ~ provenance_lt (state_provenance σ') p;
      sa_inv : alloc_inv w (state_provenance σ') (state_allocs σ') }.

  Record table_ok (w : answers) (tb : Candidates) : Prop :=
    { (* the angel's answer is still a candidate *)
      tk_answer : forall v o, w v = Some (Some o) -> In o (candidates v tb);
      (* only variables have candidates *)
      tk_dom : forall v, candidates v tb <> [] -> w v <> None }.

  Definition SRL (w : answers) (m' : LateS) (σ : State) : Prop :=
    SRa w (fst m') σ /\ table_ok w (snd m').

  Lemma cell_relK_mono w w' c' c : ext_ans w w' -> cell_relK w c' c -> cell_relK w' c' c.
  Proof.
    intros EX [H E]. split; [| exact E].
    exact (@Later_bv _ angel_world _ 8 (fst c') (fst c) w w' EX H).
  Qed.

  Lemma mem_relK_mono w w' m' m : ext_ans w w' -> mem_relK w m' m -> mem_relK w' m' m.
  Proof.
    intros EX [[D H] WF]. split; [| exact WF]. split; [exact D |].
    intros k e e' L L'. eapply cell_relK_mono; eauto.
  Qed.

  Lemma candidates_add_eq v l (tb : Candidates) : candidates v (IM.add v l tb) = l.
  Proof. unfold candidates. now rewrite IP.F.add_eq_o. Qed.

  Lemma candidates_add_neq u v l (tb : Candidates) :
    v <> u -> candidates u (IM.add v l tb) = candidates u tb.
  Proof. intros NE. unfold candidates. now rewrite IP.F.add_neq_o. Qed.

  Lemma used_grow cur cur' k :
    provenance_lt cur cur' ->
    (exists p, key p = Some k /\ ~ provenance_lt cur p) ->
    exists p, key p = Some k /\ ~ provenance_lt cur' p.
  Proof.
    intros LT (p & Kp & NL). exists p. split; [exact Kp |].
    intros LT'. apply NL. eapply provenance_lt_trans; eauto.
  Qed.

  Lemma alloc_inv_grow w cur cur' al :
    provenance_lt cur cur' -> alloc_inv w cur al -> alloc_inv w cur' al.
  Proof.
    intros LT [J K M]. constructor.
    - intros k r Fk. eapply used_grow; eauto.
    - intros v o Hv. destruct (K v o Hv) as [U Ex]. split; [eapply used_grow; eauto | exact Ex].
    - exact M.
  Qed.

  (* the records change, none is added and none is hidden again *)
  Lemma alloc_inv_keeps w cur (al al2 : Allocs) :
    (forall k r, IM.find k al2 = Some r ->
            exists r0, IM.find k al = Some r0 /\ (ar_exposed r0 = true -> ar_exposed r = true)) ->
    alloc_inv w cur al -> alloc_inv w cur al2.
  Proof.
    intros H [J K M]. constructor.
    - intros k r Fk. destruct (H k r Fk) as (r0 & F0 & _). eauto.
    - intros v o Hv. destruct (K v o Hv) as [U Ex]. split; [exact U |].
      intros r Fr. destruct (H o r Fr) as (r0 & F0 & E). eauto.
    - intros v Hv. destruct (IM.find v al2) as [r |] eqn:Fr; [| reflexivity].
      destruct (H v r Fr) as (r0 & F0 & _). rewrite (M v Hv) in F0. discriminate F0.
  Qed.

  (* a new record, under a provenance that is used, is no answer and no
     variable *)
  Lemma alloc_inv_alloc w cur (al : Allocs) pr r :
    alloc_inv w cur al -> ~ provenance_lt cur pr ->
    (forall v o, w v = Some (Some o) -> key pr <> Some o) ->
    (forall kp, key pr = Some kp -> w kp = None) ->
    alloc_inv w cur (set_alloc (provenance_to_allocation_id pr) r al).
  Proof.
    intros [J K M] U NA NV. unfold set_alloc. destruct (key_total pr) as [kp Ekp].
    pose proof Ekp as Ekp'. unfold key in Ekp'. rewrite Ekp'. constructor.
    - intros k r0 Fk. rewrite IP.F.add_o in Fk. destruct (IP.F.eq_dec kp k) as [<- |]; eauto.
    - intros v o Hv. destruct (K v o Hv) as [Uo Ex]. split; [exact Uo |].
      intros r0 Fr. rewrite IP.F.add_neq_o in Fr; [eauto |].
      intros <-. exact (NA v kp Hv Ekp).
    - intros v Hv. rewrite IP.F.add_neq_o; [now apply M |].
      intros <-. apply Hv. now apply NV.
  Qed.

  (* the implementation reserves a variable: the world maps it to the
     answer, which is none when nobody asked *)
  Lemma reserve_SRL w σ' tb σ v kv (ans : option Z) :
    SRL w (σ', tb) σ -> provenance_lt (state_provenance σ') v -> key v = Some kv ->
    (forall o, ans = Some o -> In o (exposed_keys (state_allocs σ'))) ->
    ext_ans w (fun u => if Z.eqb u kv then Some ans else w u)
    /\ SRL (fun u => if Z.eqb u kv then Some ans else w u)
         (with_provenance σ' v, reserve v (exposed_keys (state_allocs σ')) tb) σ.
  Proof.
    intros [[Hmem Hfr Hhp Hal Hprov Hused [J K M]] [Hans Hdom]] Hv Hkv Hex. cbn [fst snd] in *.
    assert (FRESH : w kv = None).
    { destruct (w kv) eqn:E; [| reflexivity].
      exfalso. eapply Hused; [| exact Hkv | exact Hv]. congruence. }
    assert (EXT : ext_ans w (fun u => if Z.eqb u kv then Some ans else w u)).
    { intros u Hu. destruct (Z.eqb_spec u kv); [subst; congruence | reflexivity]. }
    split; [exact EXT |]. split; cbn [fst snd].
    - constructor; cbn.
      + eapply mem_relK_mono; eauto.
      + exact Hfr.
      + exact Hhp.
      + exact Hal.
      + right. destruct Hprov as [E | LT]; [rewrite E; exact Hv |].
        eapply provenance_lt_trans; eauto.
      + intros u p Hu Hp LT. destruct (Z.eqb_spec u kv) as [-> | NE].
        * rewrite (@key_inj _ _ _ Hp Hkv) in LT.
          now apply provenance_lt_nrefl in LT.
        * eapply Hused; [exact Hu | exact Hp |].
          eapply provenance_lt_trans; eauto.
      + constructor.
        * intros k r Fk. eapply used_grow; eauto.
        * intros u o Hu. destruct (Z.eqb_spec u kv) as [-> | NE].
          -- injection Hu as Hu. apply Hex in Hu.
             apply exposed_keys_spec in Hu as (r & Fr & Er). split.
             ++ eapply used_grow; eauto.
             ++ intros r0 F0. rewrite Fr in F0. injection F0 as <-. exact Er.
          -- destruct (K u o Hu) as [U Ex]. split; [eapply used_grow; eauto | exact Ex].
        * intros u Hu. destruct (Z.eq_dec u kv) as [E | NE].
          2: { apply M. destruct (Z.eqb_spec u kv); [contradiction | exact Hu]. }
          rewrite E. clear Hu.
          destruct (IM.find kv (state_allocs σ')) as [r |] eqn:Fr; [| reflexivity]. exfalso.
          destruct (J kv r Fr) as (p & Kp & NL). rewrite (@key_inj _ _ _ Kp Hkv) in NL.
          contradiction.
    - unfold reserve. fold (key v). rewrite Hkv. constructor.
      + intros u o Hu. destruct (Z.eqb_spec u kv) as [-> | NE].
        * rewrite candidates_add_eq. injection Hu as Hu. now apply Hex.
        * rewrite candidates_add_neq by congruence. now apply Hans.
      + intros u Hu. destruct (Z.eqb_spec u kv) as [-> | NE]; [discriminate |].
        apply Hdom. now rewrite candidates_add_neq in Hu by congruence.
  Qed.

  (** ** [inttoptr]

      The implementation reserves a provenance and the table gets the
      objects that are exposed as its candidates.  Under every answer
      of the angel the world maps the variable to the answer, and the
      variable can still stand for it. *)
  Lemma Inttoptr_prov_late w σ' tb σ :
    SRL w (σ', tb) σ ->
    late_rel
      (fun σ1 tb1 pr1 σ2 pr2 =>
         exists w', ext_ans w w' /\ SRL w' (σ1, tb1) σ2 /\ prov_relK w' pr1 pr2)
      Inttoptr_prov σ' tb Inttoptr_prov σ.
  Proof.
    intros HSL. pose proof HSL as [[Hmem Hfr Hhp Hal Hprov Hused Hinv] [Hans Hdom]].
    cbn [fst snd] in *.
    unfold Inttoptr_prov, exposed_prov, Mexposed_prov. cbn.
    apply LR_ans_l. intros v Hv. cbn.
    apply LR_ang_r. intros a Ha. cbn in Ha. cbn.
    apply LR_ret.
    destruct (key_total v) as [kv Hkv].
    (* the answer, as a key *)
    set (ans := match a with
                | Some p => key p
                | None => None
                end).
    destruct (@reserve_SRL w σ' tb σ v kv ans HSL Hv Hkv) as [EXT S].
    { intros o E. subst ans. destruct a as [p |]; [| discriminate E].
      destruct Ha as (k & Hk & Hin). unfold key in E. rewrite Hk in E. injection E as <-.
      eapply exposed_keys_refine; eauto. }
    eexists. split; [exact EXT |]. split; [exact S |].
    destruct a as [p |]; [| apply prov_relK_nil].
    right. split; [apply one_not_wildcard |]. right.
    split; [apply one_not_wildcard |].
    rewrite (@prov_keys_one _ _ Hkv). split.
    - exists kv. split; [now left |]. rewrite Z.eqb_refl. discriminate.
    - intros o ALL. constructor; [| constructor].
      right. rewrite Z.eqb_refl. subst ans.
      destruct Ha as (k & Hk & Hin). unfold key. rewrite Hk.
      rewrite (@prov_keys_one _ _ Hk) in ALL. inversion ALL; subst. reflexivity.
  Qed.

  (** ** The table under narrowing *)
  Lemma narrow_keeps w o vs (tb : Candidates) :
    Forall (stands w o) vs -> table_ok w tb ->
    table_ok w (fold_right (narrow_candidates o) tb vs).
  Proof.
    intros F; induction F as [| u vs Hu F IH]; intros OK; cbn [fold_right]; [exact OK |].
    destruct (IH OK) as [Hans' Hdom'].
    unfold narrow_candidates at 1. destruct (Z.eqb_spec u o) as [-> | NE];
      [split; assumption |].
    destruct Hu as [-> | Hu]; [contradiction |].
    split.
    - intros v o' Hv. destruct (Z.eq_dec u v) as [<- | NEv].
      + rewrite candidates_add_eq. rewrite Hu in Hv. injection Hv as <-. now left.
      + rewrite candidates_add_neq by exact NEv. now apply Hans'.
    - intros v Hv. destruct (Z.eq_dec u v) as [<- | NEv]; [congruence |].
      apply Hdom'. now rewrite candidates_add_neq in Hv by exact NEv.
  Qed.

  (* a member that stands for the object, under a table that still
     allows the angel's answers, can stand for it *)
  Lemma stands_can w o vs (tb : Candidates) :
    table_ok w tb -> Forall (stands w o) vs -> forallb (can_stand_for tb o) vs = true.
  Proof.
    intros OK F. apply forallb_forall. intros v Hv. rewrite Forall_forall in F.
    unfold can_stand_for. destruct (F v Hv) as [-> | Hw]; [now rewrite Z.eqb_refl |].
    apply orb_true_iff. right. apply existsb_exists. exists o.
    split; [exact (tk_answer OK _ Hw) | apply Z.eqb_refl].
  Qed.

  (** ** Resolving a pointer

      What the model's operations ask of the address operand of an
      access is that the target's pointer may access whatever the
      source's may ([ptr_acc]).  A pointer that holds a variable does
      not have that, and the implementation resolves it before the
      access.  After the resolution either the pointers are so related
      and the table still allows the angel's answers, or the source's
      pointer may not access what is at its address ([dead]), and an
      access through it is undefined behaviour. *)

  Lemma wildcard_keys : prov_keys wildcard_prov = [].
  Proof. exact pl_wildcard_keys. Qed.
  Lemma aid_prov_keys : forall aid o,
      allocation_id_key aid = Some o -> prov_keys (allocation_id_to_prov aid) = [o].
  Proof. exact pl_aid_prov_keys. Qed.
  Lemma aid_prov_not_wildcard : forall aid o,
      allocation_id_key aid = Some o -> allocation_id_to_prov aid <> wildcard_prov.
  Proof. exact pl_aid_prov_not_wildcard. Qed.
  Lemma prov_aid_keys : forall pr aid k,
      prov_allocation_id pr = Some aid -> allocation_id_key aid = Some k ->
      pr <> wildcard_prov /\ prov_keys pr = [k].
  Proof. exact pl_prov_aid_keys. Qed.
  Lemma aid_prov_aid : forall aid k,
      allocation_id_key aid = Some k -> prov_allocation_id (allocation_id_to_prov aid) = Some aid.
  Proof. exact pl_aid_prov_aid. Qed.

  Definition prov_acc (pr' pr : prov) : Prop :=
    forall aid, access_allowed pr aid = true -> access_allowed pr' aid = true.

  Definition ptr_acc (p' p : ptr) : Prop :=
    ptr_to_int p' = ptr_to_int p /\ prov_acc (ptr_provenance p') (ptr_provenance p).

  Definition dead (σ : State) (p : ptr) : Prop :=
    forall b aid, read_byte_raw_mem (state_mem σ) (ptr_to_int p) = Some (b, aid) ->
             access_allowed (ptr_provenance p) aid = false.

  Lemma with_prov_spec p pr :
    ptr_to_int (with_prov p pr) = ptr_to_int p /\ ptr_provenance (with_prov p pr) = pr.
  Proof.
    unfold with_prov. destruct (int_to_ptr_ptr_to_int_exists p pr) as (q & E & A & P).
    rewrite E. split; assumption.
  Qed.

  (* a provenance with no member, that is no wildcard, allows nothing *)
  Lemma no_keys_no_access pr aid :
    pr <> wildcard_prov -> prov_keys pr = [] -> access_allowed pr aid = false.
  Proof.
    intros NW E. destruct (allocation_id_key aid) eqn:K;
      [rewrite (@access_keys _ _ _ NW K) | rewrite (@access_no_key _ _ NW K)];
      rewrite E; reflexivity.
  Qed.

  (* a provenance that may access an object: its members are that object *)
  Lemma access_members pr aid o :
    pr <> wildcard_prov -> allocation_id_key aid = Some o -> access_allowed pr aid = true ->
    prov_keys pr <> [] /\ Forall (fun v => v = o) (prov_keys pr).
  Proof.
    intros NW K AL. rewrite (@access_keys _ _ _ NW K) in AL.
    apply andb_true_iff in AL as [NE ALL]. split.
    - intros E. rewrite E in NE. discriminate NE.
    - apply Forall_forall. intros u Hu. rewrite forallb_forall in ALL. now apply Z.eqb_eq, ALL.
  Qed.

  (* the object's own provenance may access whatever a provenance that
     may access the object may *)
  Lemma own_prov_acc aid o pr :
    allocation_id_key aid = Some o -> pr <> wildcard_prov ->
    access_allowed pr aid = true -> prov_acc (allocation_id_to_prov aid) pr.
  Proof.
    intros K NW AL aid2 AL2.
    destruct (@access_members _ _ _ NW K AL) as [NE ALL].
    pose proof (@aid_prov_not_wildcard _ _ K) as NW1.
    destruct (allocation_id_key aid2) as [k |] eqn:K2.
    - rewrite (@access_keys _ _ _ NW1 K2), (@aid_prov_keys _ _ K). cbn.
      destruct (@access_members _ _ _ NW K2 AL2) as [_ ALL2].
      destruct (prov_keys pr) as [| v vs]; [contradiction |].
      inversion ALL; inversion ALL2; subst. subst. now rewrite Z.eqb_refl.
    - rewrite (@access_no_key _ _ NW1 K2), (@aid_prov_keys _ _ K). reflexivity.
  Qed.

  Lemma resolve_spec w bind tb σ' σ p' p :
    SRa w σ' σ -> table_ok w tb -> ptr_relK w p' p ->
    ptr_to_int (fst (resolve bind tb σ' p')) = ptr_to_int p /\
    (bind = false -> snd (resolve bind tb σ' p') = tb) /\
    ((ptr_acc (fst (resolve bind tb σ' p')) p /\ table_ok w (snd (resolve bind tb σ' p')))
     \/ dead σ p).
  Proof.
    intros HS OK [A REL]. unfold resolve, resolve_to.
    (* the byte at the address, on the two sides *)
    assert (OB : (object_at σ' (ptr_to_int p') = None
                  /\ read_byte_raw_mem (state_mem σ) (ptr_to_int p) = None)
                 \/ exists b aid o,
                     read_byte_raw_mem (state_mem σ) (ptr_to_int p) = Some (b, aid)
                     /\ allocation_id_key aid = Some o
                     /\ object_at σ' (ptr_to_int p') = Some (allocation_id_to_prov aid, o)).
    { destruct (sa_mem HS) as [M _].
      pose proof (IM_Refine_lookup _ _ _ M (ptr_to_int p)) as L. unfold lookup in L.
      unfold object_at, read_byte_raw_mem, state_mem in *. rewrite A.
      destruct (IM.find (ptr_to_int p) (Memory_stack_memory (state_memory_stack σ)))
        as [[b aid] |] eqn:E; inversion L as [| [b' aid'] ? [_ [EA KY]]]; subst; [| now left].
      cbn in EA, KY. subst aid'. right.
      destruct (allocation_id_key aid) as [o |] eqn:Ko; [| now elim KY].
      exists b, aid, o. cbn. auto. }
    destruct (prov_keys (ptr_provenance p')) as [| v vs] eqn:K'.
    - (* no member: the pointer stays *)
      cbn [fst snd]. split; [exact A |]. split; [reflexivity |]. left. split; [| exact OK].
      split; [exact A |].
      destruct REL as [E | (NW & [E | (NW' & (u & IN & _) & _)])].
      + rewrite E. intros aid H. exact H.
      + intros aid H. rewrite (@no_keys_no_access _ aid NW E) in H. discriminate H.
      + rewrite K' in IN. destruct IN.
    - destruct OB as [[O R] | (b & aid & o & R & Ko & O)]; rewrite O.
      + (* no byte at the address *)
        cbn [fst snd]. split; [exact A |]. split; [reflexivity |]. right.
        intros b aid R2. rewrite R in R2. discriminate R2.
      + destruct (access_allowed (ptr_provenance p) aid) eqn:AL.
        * (* the source may access the object: so may the target's
             members, by the table *)
          assert (NW : ptr_provenance p <> wildcard_prov).
          { intros EW. destruct REL as [E | (NW & _)]; [| contradiction].
            rewrite E, EW, wildcard_keys in K'. discriminate K'. }
          destruct (@access_members _ _ _ NW Ko AL) as [NE ALL].
          assert (ST : Forall (stands w o) (v :: vs)).
          { rewrite <- K'. exact (proj2 (proj2 (@prov_relK_inv _ _ _ REL NW NE)) o ALL). }
          rewrite (@stands_can _ _ _ _ OK ST). cbn [fst snd].
          destruct (with_prov_spec p' (allocation_id_to_prov aid)) as [WA WP].
          split; [rewrite WA; exact A |]. split; [intros ->; reflexivity |]. left. split.
          -- split; [rewrite WA; exact A | rewrite WP; eapply own_prov_acc; eauto].
          -- destruct bind; [now apply narrow_keeps | exact OK].
        * (* it may not *)
          assert (D : dead σ p).
          { intros b2 aid2 R2. rewrite R in R2. injection R2 as <- <-. exact AL. }
          destruct (forallb (can_stand_for tb o) (v :: vs)); cbn [fst snd].
          -- destruct (with_prov_spec p' (allocation_id_to_prov aid)) as [WA _].
             split; [rewrite WA; exact A |]. split; [intros ->; reflexivity |]. now right.
          -- split; [exact A |]. split; [reflexivity |]. now right.
  Qed.
End AngelWorld.
