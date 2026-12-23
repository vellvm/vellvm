(** * Infinite to finite, as an instance of the relation on memory computations

    [I2F_memS] relates two computations of the same shape, state by state.
    It implies [mem_rel] whenever the choices are compatible with the
    relation on states: an answer that the target's state allows is allowed
    by the source's, and leaves the states related.  For the two models
    this is the case, so the trees of computations related by [I2F_memS]
    are related at the world [unit], by [mem_rel_angel]. *)

From Stdlib Require Import List ZArith.

From CTree Require Import
  CTree
  Eq
  Eq.WSim.

From Vellvm Require Import
  Utils
  Syntax
  Params
  EOU
  Implementations.DataLayout
  Implementations.Memory
  Implementations.ParamsV
  Interfaces.Memory
  Semantics.LLVMEvents
  Semantics.Handlers
  Semantics.InterpretationStack
  Theory.Refinement.InterpRefinement
  Theory.I2F.I2FRelations
  Theory.I2F.I2FMemS
  Theory.I2F.I2FMemory
  Theory.MemRel.MemRel
  Theory.MemRel.MemRelModel
  Theory.WSimK.WSimK.

Existing Instance MemoryModelStateV.
Existing Instance MemoryModelPrimitivesV.

(** ** Any two levels with compatible choices *)
Section I2F_MemRel.
  Context {S1 S2 A1 A2 P : Type}.
  Context (sem1 : choice_sem S1 P) (sem2 : choice_sem S2 P).
  Variable RS : S1 -> S2 -> Prop.

  Hypothesis ang1 : forall c, an_angelic sem1 c = true.
  Hypothesis ang2 : forall c, an_angelic sem2 c = true.
  Hypothesis choices : forall c σ1 σ2 a,
      RS σ1 σ2 -> ch_ok sem1 c σ1 a ->
      ch_ok sem2 c σ2 a /\ RS (ch_upd sem1 c a σ1) (ch_upd sem2 c a σ2).
  (* an answer of the angel of the source is one of the angel of the
     target *)
  Hypothesis answers : forall c σ1 σ2 a,
      RS σ1 σ2 -> an_ok sem2 c σ2 a ->
      an_ok sem1 c σ1 a /\ RS (an_upd sem1 c a σ1) (an_upd sem2 c a σ2).

  Theorem I2F_memS_mem_rel {X1 X2} (RR : X1 -> X2 -> Prop)
    (m1 : memS S1 A1 P X1) (m2 : memS S2 A2 P X2) :
    I2F_memS RS RR m1 m2 ->
    mem_triple sem1 sem2 RS m1 m2 (fun σ1 x1 σ2 x2 => RS σ1 σ2 /\ RR x1 x2).
  Proof.
    induction 1 as [x1 x2 HR | s m1 | s m1 | m2 s | k1 k2 _ IH
                   | σa σb k1 k2 HS _ IH | c k1 k2 _ IH | c k1 k2 _ IH];
      intros σ1 σ2 Hσ.
    - apply MR_ret. auto.
    - apply MR_err.
    - apply MR_ub.
    - apply MR_oom.
    - apply MR_get_l, MR_get_r. now apply IH.
    - apply MR_put_l, MR_put_r. now apply IH.
    - apply MR_dem_l. intros a Ha.
      edestruct choices as [Ha2 Hσ']; [exact Hσ | exact Ha |].
      eapply MR_dem_r; [exact Ha2 |]. now apply IH.
    - apply MR_ang_r; [apply ang2 |]. intros a Ha.
      edestruct answers as [Ha1 Hσ']; [exact Hσ | exact Ha |].
      eapply MR_ang_l; [apply ang1 | exact Ha1 |]. now apply IH.
  Qed.

End I2F_MemRel.

(** ** The two models *)
Section I2F_Model.
  Variable dl : data_layout.
  Context {OR : ObsRel dl}.

  (* the two memories have the same addresses *)
  Lemma I2F_key_ok {V W} (R : V -> W -> Prop) (m1 : IntMap V) (m2 : IntMap W) size align z :
    IM_Refine R m1 m2 -> key_ok m1 size align z -> key_ok m2 size align z.
  Proof.
    intros [DOM _] (P & A & F). repeat split; auto.
    intros i Hi IN. apply (F i Hi).
    apply IntMaps.IM.mem_2. apply DOM. apply IntMaps.IM.mem_1. exact IN.
  Qed.

  (* and their heaps have blocks at the same addresses *)
  Lemma I2F_addr_free σ1 σ2 size align z :
    @I2F_State dl σ1 σ2 ->
    @addr_free (PFin dl) σ1 size align z -> @addr_free (PInf dl) σ2 size align z.
  Proof.
    intros Hσ [KM KH]. split.
    - exact (I2F_key_ok (i2f_ms_memory (i2f_st_ms Hσ)) KM).
    - exact (I2F_key_ok (i2f_ms_heap (i2f_st_ms Hσ)) KH).
  Qed.

  (* every address is one of the infinite model *)
  Lemma addr_ok_inf z : @addr_ok (PInf dl) z.
  Proof. eexists. reflexivity. Qed.

  Lemma I2F_place_ok k σ1 σ2 size align a :
    @I2F_State dl σ1 σ2 ->
    @place_ok (PFin dl) k σ1 size align a -> @place_ok (PInf dl) k σ2 size align a.
  Proof.
    intros Hσ. destruct a as [z |]; cbn; auto.
    intros [K _]. split; [exact (I2F_addr_free Hσ K) | split; apply addr_ok_inf].
  Qed.

  Definition st_rel {X1 X2} (RR : X1 -> X2 -> Prop) :
    rel (@State (PFin dl) * X1) (@State (PInf dl) * X2) :=
    fun a b => @I2F_State dl (fst a) (fst b) /\ RR (snd a) (snd b).

  (* the source makes the choice of the target: the two memories have the
     same addresses, and every address is one of the infinite model *)
  Lemma I2F_model_choices c σ1 σ2 a :
    @I2F_State dl σ1 σ2 ->
    ch_ok (angel_sem (Pa := PFin dl)) c σ1 a ->
    ch_ok (angel_sem (Pa := PInf dl)) c σ2 a /\
    @I2F_State dl (ch_upd (angel_sem (Pa := PFin dl)) c a σ1)
                  (ch_upd (angel_sem (Pa := PInf dl)) c a σ2).
  Proof.
    intros Hσ Ha.
    pose proof (i2f_ms_memory (i2f_st_ms Hσ)) as Hmem.
    destruct c as [size align | pk size align |]; cbn in *.
    - split; [eapply I2F_addr_free; eauto | exact Hσ].
    - split; [eapply I2F_place_ok; eauto | exact Hσ].
    - split; [rewrite <- (i2f_st_prov Hσ); exact Ha |].
      destruct Hσ. constructor; cbn; auto.
  Qed.

  (* the same objects are exposed in the two models, so an answer of
     the angel of the source is one of the angel of the target *)
  Lemma I2F_model_answers c σ1 σ2 a :
    @I2F_State dl σ1 σ2 ->
    an_ok (angel_sem (Pa := PInf dl)) c σ2 a ->
    an_ok (angel_sem (Pa := PFin dl)) c σ1 a /\
    @I2F_State dl (an_upd (angel_sem (Pa := PFin dl)) c a σ1)
                  (an_upd (angel_sem (Pa := PInf dl)) c a σ2).
  Proof.
    intros Hσ Ha. destruct c; cbn in *. split; [| exact Hσ].
    rewrite (i2f_st_allocs Hσ). exact Ha.
  Qed.

  (** Related computations of the memory monad give related trees.  The
      cut of the source holds failure besides undefined behaviour, as
      [mem_rel] asks. *)
  Theorem F2I_memM_model {X1 X2} (RR : X1 -> X2 -> Prop) m1 m2 :
    I2F_memS (@I2F_State dl) RR m1 m2 ->
    forall σ1 σ2, @I2F_State dl σ1 σ2 ->
      F2I_bot (dl := dl) (st_rel RR)
        (memM_angel (Pa := PFin dl)
           (E := @MCFGEmodel (PFin dl) (@obsF dl OR))
           (B := @ModelB (PFin dl)) m1 σ1)
        (memM_angel (Pa := PInf dl)
           (E := @MCFGEmodel (PInf dl) (@obsI dl OR))
           (B := @ModelB (PInf dl)) m2 σ2).
  Proof.
    intros HM σ1 σ2 Hσ. unfold F2I_bot, wsim_unit.
    eapply mem_rel_angel
      with (Φ := fun σ1 x1 σ2 x2 => @I2F_State dl σ1 σ2 /\ RR x1 x2);
      unit_ord;
      [intros; exact I | intros; exact I | intros; exact I | intros ? [] | | | |].
    - intros ? ? ? ? [? ?]. split; auto.
    - intros; exact I.
    - intros; exact I.
    - eapply I2F_memS_mem_rel; [reflexivity | reflexivity | | | exact HM | exact Hσ].
      + intros; now apply I2F_model_choices.
      + intros; now apply I2F_model_answers.
  Qed.

End I2F_Model.
