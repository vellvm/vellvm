(** * Infinite to finite, as an instance of the relation on memory computations

    [I2F_memS] relates two computations of the same shape, state by state.
    It implies [mem_rel] whenever the choices are compatible with the
    relation on states: an answer that the target's state allows is allowed
    by the source's, and leaves the states related.  For the two models
    this is the case, so the trees of computations related by [I2F_memS]
    are related by [wsim], by [mem_rel_model]. *)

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
  Theory.I2F.I2FInterp
  Theory.MemRel.MemRel
  Theory.MemRel.MemRelModel.

Existing Instance MemoryModelStateV.
Existing Instance MemoryModelPrimitivesV.

(** ** Any two levels with compatible choices *)
Section I2F_MemRel.
  Context {S1 S2 A1 A2 P : Type}.
  Context (sem1 : choice_sem S1 P) (sem2 : choice_sem S2 P).
  Variable RS : S1 -> S2 -> Prop.

  Hypothesis dem1 : forall c, an_angelic sem1 c = false.
  Hypothesis dem2 : forall c, an_angelic sem2 c = false.
  Hypothesis choices : forall c σ1 σ2 a,
      RS σ1 σ2 -> ch_ok sem2 c σ2 a ->
      ch_ok sem1 c σ1 a /\ RS (ch_upd sem1 c a σ1) (ch_upd sem2 c a σ2).
  Hypothesis answers : forall c σ1 σ2 a,
      RS σ1 σ2 -> an_ok sem2 c σ2 a ->
      an_ok sem1 c σ1 a /\ RS (an_upd sem1 c a σ1) (an_upd sem2 c a σ2).

  Theorem I2F_memS_mem_rel {X1 X2} (RR : X1 -> X2 -> Prop)
    (m1 : memS S1 A1 P X1) (m2 : memS S2 A2 P X2) :
    I2F_memS RS RR m1 m2 ->
    mem_triple sem1 sem2 RS m1 m2 (fun σ1 x1 σ2 x2 => RS σ1 σ2 /\ RR x1 x2).
  Proof.
    induction 1 as [x1 x2 HR | s1 s2 | s m2 | m1 s | k1 k2 _ IH
                   | σa σb k1 k2 HS _ IH | c k1 k2 _ IH | c k1 k2 _ IH];
      intros σ1 σ2 Hσ.
    - apply MR_ret. auto.
    - apply MR_err.
    - apply MR_ub.
    - apply MR_oom.
    - apply MR_get_l, MR_get_r. now apply IH.
    - apply MR_put_l, MR_put_r. now apply IH.
    - apply MR_dem_r. intros a Ha.
      edestruct choices as [Ha1 Hσ']; [exact Hσ | exact Ha |].
      eapply MR_dem_l; [exact Ha1 |]. now apply IH.
    - apply MR_ans_r; [apply dem2 |]. intros a Ha.
      edestruct answers as [Ha1 Hσ']; [exact Hσ | exact Ha |].
      eapply MR_ans_l; [apply dem1 | exact Ha1 |]. now apply IH.
  Qed.

End I2F_MemRel.

(** ** The two models *)
Section I2F_Model.
  Variable dl : data_layout.
  Context {OR : ObsRel dl}.

  (* the source makes the choice of the target: the two memories have the
     same addresses, and every address is one of the infinite model *)
  Lemma I2F_model_choices c σ1 σ2 a :
    @I2F_State dl σ1 σ2 ->
    ch_ok (model_sem (Pa := PFin dl)) c σ2 a ->
    ch_ok (model_sem (Pa := PInf dl)) c σ1 a /\
    @I2F_State dl (ch_upd (model_sem (Pa := PInf dl)) c a σ1)
                  (ch_upd (model_sem (Pa := PFin dl)) c a σ2).
  Proof.
    intros Hσ Ha.
    pose proof (i2f_ms_memory (i2f_st_ms Hσ)) as Hmem.
    destruct c as [size align | pk size align |]; cbn in *.
    - split; [eapply I2F_addr_free; eauto | exact Hσ].
    - split; [eapply I2F_place_ok; eauto | exact Hσ].
    - split; [rewrite (i2f_st_prov Hσ); exact Ha |].
      destruct Hσ. constructor; cbn; auto.
  Qed.

  (* late binding gives the two sides the same variable *)
  Lemma I2F_model_answers c σ1 σ2 a :
    @I2F_State dl σ1 σ2 ->
    an_ok (model_sem (Pa := PFin dl)) c σ2 a ->
    an_ok (model_sem (Pa := PInf dl)) c σ1 a /\
    @I2F_State dl (an_upd (model_sem (Pa := PInf dl)) c a σ1)
                  (an_upd (model_sem (Pa := PFin dl)) c a σ2).
  Proof.
    intros Hσ Ha. destruct c; cbn in *.
    destruct Ha as (v & -> & Hv). split.
    - exists v. split; [reflexivity |]. rewrite (i2f_st_prov Hσ); exact Hv.
    - now apply I2F_with_prov_variable.
  Qed.

  (** [F2I_memM_model], for a cut of the source that holds failure. *)
  Theorem F2I_memM_model_cut {X1 X2} (RR : X1 -> X2 -> Prop)
    (ub : forall Z, @MCFGEbot (PInf dl) (@obs (PInf dl) (@obsI dl OR)) Z -> Prop)
    m1 m2 :
    (forall u, ub void (subevent void (ThrowUB u))) ->
    (forall k u, ub void (subevent void (Throw k u))) ->
    I2F_memS (@I2F_State dl) RR m1 m2 ->
    forall σ1 σ2, @I2F_State dl σ1 σ2 ->
      wsim (L_bot (st_rel (dl := dl) RR)) (@oom_bot (PFin dl) (@obsF dl OR)) ub
        (@no_ang _) (@no_ang _)
        (Active (memM_model (Pa := PFin dl)
                   (E := @MCFGEbot (PFin dl) (@obs (PFin dl) (@obsF dl OR)))
                   (B := @ModelB (PFin dl)) m2 σ2))
        (Active (memM_model (Pa := PInf dl)
                   (E := @MCFGEbot (PInf dl) (@obs (PInf dl) (@obsI dl OR)))
                   (B := @ModelB (PInf dl)) m1 σ1)).
  Proof.
    intros Hub Hfail HM σ1 σ2 Hσ.
    eapply mem_rel_model
      with (Φ := fun σ1 x1 σ2 x2 => @I2F_State dl σ1 σ2 /\ RR x1 x2);
      [exact Hub | exact Hfail | intros; exact I | intros ? [] | |].
    - intros ? ? ? ? [? ?]. split; auto.
    - eapply I2F_memS_mem_rel; [reflexivity | reflexivity | | | exact HM | exact Hσ].
      + intros; now apply I2F_model_choices.
      + intros; now apply I2F_model_answers.
  Qed.

End I2F_Model.
