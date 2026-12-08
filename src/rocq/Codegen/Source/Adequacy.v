(** * [Source/Adequacy.v]: VeLLVM's [interpreter_gen] at [PFin] against [LMach.lm_prog].

    The prefix of [denote_vellvm] is [AdequacyInit]; the rest is
    [denote_mcfg]'s [mrec], which [interp_intrinsics] and [interp_vellvm_h]
    enter ([StateMrec.interp_mrec_commute], [AdequacyLib.interp_state_mrec_split]);
    the two [mrec]s are related by [ruttc_mrec], each function body by
    [fun_sim_mod] (from [Source/AdequacyFun.v]). *)

From Stdlib Require Import ZArith List String Program.
From Coinduction Require Import all.
From ITree Require Import ITree Eq Events.State Events.StateFacts InterpFacts TranslateFacts Interp.Recursion
  HeterogeneousRelations.
From ExtLib Require Import Structures.Maps.
From Vellvm Require Import
  Utils Syntax Params EOU VellvmIntegers Operations
  Semantics.LLVMEvents Semantics.DynamicValues Semantics.Attributes
  Semantics.Denotation Semantics.InterpretationStack Semantics.TopLevel
  Semantics.IntrinsicsDefinitions Semantics.Libraries
  Interfaces.Memory Implementations.Memory Handlers
  Utils.rutt_cutoff Theory.I2F.Refinement.
From Vellvm.Codegen Require Import Sem.Events Lib.StateMrec Source.AdequacyLib Source.LMach
  Source.Supported Source.AdequacyDefs Source.AdequacyExp Source.AdequacyInit.
Import ListNotations ITreeNotations.
Local Open Scope itree_scope.

Section Adequacy.
  Context {Pa : Params}.
  Existing Instance MemoryModelPrimitivesV.

  (** The body of [denote_mcfg]'s [mrec]. *)
  Definition vbody (fundefs : IntMap function_denotation) : CallE ~> CFGtop :=
    fun T call =>
      match call with
      | Call dt cc fv args =>
          EOU_to_itree (check_callee fv);;
          match lookup_defn fv fundefs with
          | Some f_den => f_den cc dt args
          | None => inr <$> external_call dt fv args
          end
      end.

  Lemma denote_mcfg_vbody fundefs dt f args :
    denote_mcfg fundefs dt f args = mrec (vbody fundefs) (Call dt CC_Ccc f args).
  Proof. reflexivity. Qed.

  (** One function body: [Source/AdequacyFun.v]'s [fun_sim], with its side
      conditions discharged for the definitions of a supported module. *)
  Definition fun_sim_mod : Prop :=
    forall p g0 tbl fundefs, supported p = true ->
      (forall fv, lookup_defn fv fundefs = option_map denote_function (lm_lookup fv tbl)) ->
      (forall fv df, lm_lookup fv tbl = Some df -> In df (m_definitions p)) ->
      (forall fn, In fn (dnames p) -> forall v, RM.find fn g0 = Some v -> callee_ok tbl v) ->
      forall A B (d1 : DSE A) (d2 : CallL B), RCall g0 tbl d1 d2 ->
      ruttc CLb CRb (REb g0 tbl) RAb (fun a b => @RCall' _ A B d1 a d2 b)
        (match d1 in DS A0 return itree (DSE +' MCFGEbot) A0 with
         | DSCall c s => ITree.map (fun '(s1, a) => (a, to_sf s1)) (LBT (vbody fundefs c) s)
         end)
        (lm_call g0 tbl d2).

  Definition s0 : FusedS := (initial_state, ((Build_stack_frame Maps.empty None None, []), Maps.empty)).

  Lemma interpreter_gen_split prog entry args p :
    p = convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS prog)) -> m_declarations p = [] ->
    interpreter_gen (DTYPE_I 64) entry (Ret args) prog ≈ interp_mcfg (lm_init p entry >>= vellvm_k args) s0.
  Proof.
    intros -> Hd.
    assert (E : (ITree.bind (Ret args) (fun a => denote_vellvm (DTYPE_I 64) entry a
                  (convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS prog)))) : MCFGtop dvalue) ≈
                lm_init (convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS prog))) entry >>= vellvm_k args)
      by (rewrite Eqit.bind_ret_l; now apply denote_vellvm_split).
    unfold interp_mcfg, interp_intrinsics. rewrite <- E. reflexivity.
  Qed.

  Theorem lmach_adequate_gen (Hfun : fun_sim_mod) prog entry args p :
    p = convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS prog)) -> supported p = true ->
    ruttc cutV FF1 FF4 FF6 (fun (x : Res dvalue) (y : dvalue * state) => snd x = fst y /\ fst (fst x) = snd y)
      (interpreter_gen (DTYPE_I 64) entry (Ret args) prog) (lm_prog (DTYPE_I 64) p entry args).
  Proof.
    intros Hp Hs. pose proof (supported_globals p Hs) as (_ & Hd & _).
    rewrite (interpreter_gen_split prog entry args Hp Hd). unfold lm_prog.
    apply init_sim; [exact Hs | reflexivity |]. intros [m [ls g]] [defns addr] HQ.
    cbn [vellvm_k]. rewrite interp_mcfg_bind, denote_mcfg_vbody.
    set (tbl := IP.of_list defns). set (fundefs := IP.of_list (den_tbl defns)).
    change (interp_mcfg (mrec (vbody fundefs) (Call (DTYPE_I 64) CC_Ccc addr args)) (m, (ls, g)))
      with (interp_state interp_vellvm_h (interp ih (mrec (vbody fundefs) (Call (DTYPE_I 64) CC_Ccc addr args))) (m, (ls, g))).
    rewrite interp_mrec_commute, (interp_state_mrec_split to_sf of_sf of_to_sf). unfold ITree.map.
    rewrite Eqit.bind_bind.
    eapply ruttc_bind.
    - apply (ruttc_mrec cutV FF1 FF4 FF6 (@RCall _ g tbl) (@RCall' _)).
      + intros A B d1 d2 Hc.
        pose proof (Hfun p g tbl fundefs Hs (fun fv => lookup_defn_table defns fv)
          (fun fv df => @lm_lookup_in _ p entry _ defns addr fv df HQ)
          (fun fn Hfn v Hv => @callee_ok_names _ p entry _ defns addr fn HQ Hfn v Hv) A B d1 d2 Hc) as H.
        destruct d1 as [X c s]. unfold CLb, CRb, REb, RAb, LBT, lsh, lh in H.
        (* [AdequacyDefs] uses [Refinement]'s computing [sum_prerel]/[sum_postrel]; [ruttc_mrec] the inductive ones. *)
        eapply (ruttc_weaken _ _ _ _ (Refinement.sum_prerel (RCall g tbl) FF4) _ (Refinement.sum_postrel RCall' FF6));
          try exact H; try (intros; assumption).
        * intros A0 B0 [e1 | e1] [e2 | e2]; cbn; try contradiction; intros; now constructor.
        * intros A0 B0 e1 a e2 b HA. destruct HA; cbn; auto.
      + constructor; [reflexivity |]. eapply callee_ok_entry; eauto.
    - intros [r s'] [v sm] [-> Hs']. cbn in Hs'. rewrite Eqit.bind_ret_l. cbn.
      unfold interp_mcfg, interp_intrinsics. rewrite interp_ret, interp_state_ret.
      apply ruttc_ret. cbn. rewrite Hs'. now split.
  Qed.
End Adequacy.

(** At the finite parameters, given the function-level simulation. *)
Theorem lmach_adequate (Hfun : @fun_sim_mod PFin) prog entry args p :
  p = convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS prog)) -> supported p = true ->
  ruttc cutV FF1 FF4 FF6 (fun (x : Res dvalue) (y : dvalue * state) => snd x = fst y /\ fst (fst x) = snd y)
    (@interpreter_gen PFin (DTYPE_I 64) entry (Ret args) prog) (@lm_prog PFin (DTYPE_I 64) p entry args).
Proof. intros Hp Hs. now apply lmach_adequate_gen. Qed.
