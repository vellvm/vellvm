(** * Correctness of [build]: calls.

    Calls are related by [RCp] ("some [j] satisfies [cpre j]") and answered by [RCq] ("every
    [j] satisfying [cpre j] satisfies [cpost j]"): the callee is proved once per caller view
    [j], and the views are intersected ([Lib/RuttcFacts.v]). *)

From Stdlib Require Import ZArith List String Bool PArith Lia.
From Stdlib Require Import FSets.FMapPositive.
From ITree Require Import ITree Eq HeterogeneousRelations Events.State Events.StateFacts.
From ExtLib Require Import Structures.Maps Structures.Monads Core.RelDec.
From Vellvm Require Import
  Utils Syntax Params EOU VellvmIntegers Operations
  Semantics.LLVMEvents Semantics.DynamicValues Semantics.Attributes Semantics.MemoryBytes
  Semantics.Denotation Semantics.InterpretationStack Semantics.IntrinsicsDefinitions
  Interfaces.Memory Implementations.Memory Handlers.
From Vellvm Require Import Numeric.Integers Utils.rutt_cutoff.
From Vellvm.Codegen Require Import Lib.Res Lib.Lists Lib.Refine Sem.Events Sem.Word Sem.CMem
  Sem.FunSem IR.SDag IR.SDagSem Target.Desc Source.Supported Source.LMach ISel.Build
  ISel.BuildOperand ISel.BuildBlock ISel.BuildLoadStore ISel.BuildFrame.
Import ListNotations ITreeNotations.
Import ITree.Eq.Eqit.
Local Open Scope itree_scope.
Local Open Scope Z_scope.

(** ** The call relations *)
Section Calls.
  Context {Pa : Params}.
  Existing Instance MemoryModelPrimitivesV.
  Context (e : env) (tbl : IntMap (definition dtyp (cfg dtyp))) (funs : list (raw_id * fname))
    (sites : list (function_id * list dtyp)).

  (** The callee: its name and arity, argument types, and a return type of the call's width. *)
  Definition callee_ok (df : definition dtyp (cfg dtyp)) (f : fname) (t : dtyp) (args : list (dtyp * dvalue)) : Prop :=
    lookup_raw (dc_name (df_prototype df)) funs = Some f /\
    List.length (df_args df) = List.length args /\
    (forall k t' a, nth_error (param_tys sites (dc_name (df_prototype df))) k = Some t' ->
       nth_error args k = Some a -> vtyped t' (snd a)) /\
    is_int t = true /\ same_ty t (ret_ty df) = true.

  Definition cpre (j : Z -> option Z) {A B} (c1 : CallL A) (c2 : CallC B) : Prop :=
    match c1, c2 with
    | LCall t _ fv args m, CCall f ws cm sp =>
        (forall df, lm_lookup fv tbl = Some df -> callee_ok df f t args) /\
        Forall2 (fun a w => vrel j (snd a) (unsigned w)) args ws /\
        mrelb j m cm /\ jdisj j /\ aids_ok m /\ (forall a b, j a = Some b -> 0 <= b /\ b + 8 <= 2 ^ 64) /\
        read_byte_raw_mem (mem_of m) 0 = None /\
        (forall b, accessible cm b = true -> sp <= b) /\ sp <= stk_top e
    end.

  Definition cpost (j : Z -> option Z) {A B} (c1 : CallL A) (a : A) (c2 : CallC B) (b : B) : Prop :=
    match c1 in CallL A, c2 in CallC B return A -> B -> Prop with
    | LCall t _ _ _ m, CCall _ _ cm _ => fun '(v, sm) '(w, cm') =>
        vrel j v (unsigned w) /\ vtyped t v /\ mrelb j (of_sstate sm) cm' /\ aids_ok (of_sstate sm) /\
        read_byte_raw_mem (mem_of (of_sstate sm)) 0 = None /\ fs_of (of_sstate sm) = fs_of m /\
        (forall b, accessible cm' b = accessible cm b)
    end a b.

  Definition RCp : prerel CallL CallC := fun A B c1 c2 => exists j, cpre j c1 c2.
  Definition RCq : postrel CallL CallC := fun A B c1 a c2 b => forall j, cpre j c1 c2 -> cpost j c1 a c2 b.
End Calls.

(** ** Small facts *)
Section Facts.
  Context {Pa : Params}.
  Existing Instance MemoryModelPrimitivesV.

  Lemma u64_small z : 0 <= z < 2 ^ 64 -> unsigned (u64 z) = z.
  Proof. intros H. unfold u64. rewrite unsigned_repr_norm. unfold norm. apply Z.mod_small. exact H. Qed.

  (** Integers are kept zero-extended in registers; their relation does not depend on the view. *)
  Lemma vrel_u64_int j j' t v z : is_int t = true -> vtyped t v -> vrel j v z -> vrel j' v (unsigned (u64 z)).
  Proof.
    intros Hi Hty H. unfold is_int in Hi. destruct (int_bits t) as [z0|] eqn:Hb; [|discriminate].
    pose proof Hb as Hb'. apply int_bits_eq in Hb' as (w & _ & -> & Hw).
    apply (vtyped_int _ _ Hb) in Hty.
    destruct v as [b| |]; try exact H. destruct b; cbn in Hty; try contradiction; try exact H.
    subst. cbn [vrel] in H |- *. subst z. pose proof (unsigned_range_w x).
    assert (2 ^ Zpos w <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia).
    rewrite u64_small by lia. reflexivity.
  Qed.

  Lemma vrel_u64 j t v z : (forall a b, j a = Some b -> 0 <= b /\ b + 8 <= 2 ^ 64) ->
    is_word t = true -> vtyped t v -> vrel j v z -> vrel j v (unsigned (u64 z)).
  Proof.
    intros Hr Hw Hty H. unfold is_word in Hw. apply orb_true_iff in Hw as [Hw|Hw]; [eapply vrel_u64_int; eauto|].
    apply is_ptr_eq in Hw. subst t. cbn in Hty.
    destruct v as [b| |]; [|contradiction|contradiction].
    destruct b; cbn [vrel] in H |- *; cbn in Hty; try contradiction; try exact I.
    - rewrite u64_small; [exact H|]. unfold pimg in H. destruct (_ =? 0).
      + injection H as <-. lia.
      + destruct (Hr _ _ H). lia.
    - subst z. pose proof (unsigned_range_w x).
      assert (2 ^ Zpos sz <= 2 ^ 64) by (apply Z.pow_le_mono_r; [lia|]; destruct Hty as [<-|[<-|[<-|[<-|[]]]]]; lia).
      rewrite u64_small by lia. reflexivity.
  Qed.

  Lemma same_ty_sym a b : same_ty a b = same_ty b a.
  Proof.
    unfold same_ty. destruct (int_bits a), (int_bits b); try reflexivity; [apply Z.eqb_sym|].
    now rewrite (andb_comm (is_i1 a)), (andb_comm (is_ptr a)).
  Qed.

  Lemma same_tys_nth : forall ts us k a b, same_tys ts us = true -> nth_error ts k = Some a ->
    nth_error us k = Some b -> same_ty a b = true.
  Proof.
    induction ts as [|t ts IH]; intros [|u us] k a b H Ha Hb; destruct k; cbn in *; try discriminate.
    - apply andb_true_iff in H as [H _]. congruence.
    - apply andb_true_iff in H as [_ H]. eauto.
  Qed.

  Lemma tail_anns anns : forallb (fun a : annotation dtyp => match a with ANN_tail _ => true | _ => false end) anns = true ->
    ann_fun_attributes anns = [] /\ ann_ret_attributes anns = [].
  Proof.
    induction anns as [|a anns IH]; cbn; auto. destruct a; try discriminate. cbn. auto.
  Qed.

  Lemma xinv_call objs sp spc j0 fs0 cm1 fr j s cm m' cm' :
    xinv objs sp spc j0 fs0 cm1 fr j s cm -> mrelb j m' cm' -> aids_ok m' -> read_byte_raw_mem (mem_of m') 0 = None ->
    fs_of m' = fs_of (l_mem s) -> (forall b, accessible cm' b = accessible cm b) ->
    xinv objs sp spc j0 fs0 cm1 fr j {| l_env := l_env s; l_mem := m' |} cm'.
  Proof.
    intros [] Hm Hai Hz Hf Ha. constructor; cbn [l_mem]; auto.
    - intros b. rewrite Ha. auto.
    - rewrite Hf. auto.
  Qed.

  Lemma inv_mem' T D lty vr j s s' ne st st' bs : inv T D lty vr j s ne st bs -> l_env s' = l_env s ->
    s_regs st' = s_regs st -> mrel j (l_mem s') (s_mem st') -> inv T D lty vr j s' ne st' bs.
  Proof. intros [IR IT ID IW IM] El Er Hm. constructor; rewrite ?El, ?Er; auto. Qed.

  Lemma lm_gread_some (g : global_env) x v : Maps.lookup x g = Some v -> lm_gread (E := CallL +' CgE) g x ≅ Ret v.
  Proof. intros H. unfold lm_gread, handle_global. rewrite H. unfold ITree.map. now rewrite bind_ret_l. Qed.
End Facts.

Lemma eval_callnode T e fc objs sp d k l ne st fn as_ zs :
  PositiveMap.find k (d_nodes d) = Some (mkNode (SCall fn) as_ I64) ->
  opt_all (map (fun a => PositiveMap.find a ne) as_) = Some zs ->
  eval_nodes T e fc objs sp d (k :: l) ne st ≅
    ITree.bind (trigger (CCall fn (map u64 zs) (s_mem st) (sp - fsz e fc)))
      (fun '(r, m') => eval_nodes T e fc objs sp d l (PositiveMap.add k (unsigned r) ne) (mkSt (s_regs st) m')).
Proof.
  intros H1 H2. rewrite eval_nodes_cons by exact H1. unfold eval_node. cbn [n_op n_args n_ty].
  rewrite H2. cbn [of_opt]. rewrite bind_ret_l, !bind_bind. apply eqit_bind; [reflexivity|].
  intros [r m']. rewrite bind_ret_l. reflexivity.
Qed.

(** ** [call] against the DAG *)
Section CallSim.
  Context {Pa : Params}.
  Existing Instance MemoryModelPrimitivesV.
  Context (tbl : IntMap (definition dtyp (cfg dtyp))) (sites : list (function_id * list dtyp)).
  Context (T : TargetData) (e : env) (fc : fname) (objs : list fobj) (sp : Z) (D : sdag (opc T)).
  Context (g : global_env) (lty : list (raw_id * dtyp)) (vr : list (raw_id * vreg)).
  Context {R1 : Type} (RR : R1 -> ((bid * SDagSem.sstate) + (i64 * cmem))%type -> Prop).
  Hypothesis vr_inj : forall x y r, lookup_raw x vr = Some r -> lookup_raw y vr = Some r -> x = y.
  Context (funs : list (raw_id * fname)).
  Context (spc : Z) (j0 : Z -> option Z) (fs0 : Framestack) (cm1 : cmem) (entry : bool).
  Hypothesis Hspc : spc = sp - fsz e fc.
  Hypothesis Hspc_top : spc <= stk_top e.

  Abbreviation RC := (RCp e tbl funs sites).
  Abbreviation RC' := (RCq e tbl funs sites).
  Abbreviation BR := (brefines RC RC' RR).
  Abbreviation TG := (TGT T e fc objs sp D).
  Abbreviation INV := (inv T D lty vr).
  Abbreviation X := (xinv objs sp spc j0 fs0 cm1).
  Abbreviation FR := (frs objs entry).
  Abbreviation POS := (pos T D).
  Abbreviation REACH := (reach T D).
  Abbreviation SUB := (sub T D).

  Definition argf (s : lstate) : (texp dtyp * list param_attr) -> itree (CallL +' CgE) (dtyp * dvalue) :=
    fun '((t, op), attrs) =>
      match attrs with
      | [] => v <- lm_exp g s (Some t) op ;; Ret (t, v)
      | _ => raise "LMach: unsupported argument attributes"
      end.

  Lemma lm_instr_call iid t f args anns md s :
    lm_instr g ((iid, INSTR_Call (t, f) args anns []), md) s =
    (vs <- map_monad (argf s) args ;;
     match intrinsic_exp f with
     | Some _ => raise "LMach: unsupported intrinsic"
     | None =>
       fv <- lm_exp g s None f ;;
       '(v, sm) <- trigger (LCall t (anns_cconv anns) fv vs (l_mem s)) ;;
       '(m, res) <- run_mem (check_call_return (ann_fun_attributes anns) (ann_ret_attributes anns)
                              (metadata_range md) "Call" t (List.map snd vs) (inr v)) (of_sstate sm) ;;
       match res with
       | inl _ => raise "LMach: unwinding call"
       | inr rv =>
           match iid with
           | IVoid _ => Ret {| l_env := l_env s; l_mem := m |}
           | IId id => Ret (lm_lwrite id rv {| l_env := l_env s; l_mem := m |})
           end
       end
     end).
  Proof. destruct iid; reflexivity. Qed.

  Lemma operands_sim : forall args j s ne st bs bs' ns rem (k : list (dtyp * dvalue) -> itree (CallL +' CgE) R1),
    operands vr bs (map (fun '((t, ex), _) => (wbits t, ex)) args) = OK (bs', ns) ->
    forallb (fun '((ta, ea), attrs) => is_word ta && op_is lty ta ea &&
                                       match attrs with [] => true | _ => false end) args = true ->
    INV j s ne st bs -> POS bs rem -> REACH bs' -> SUB bs' ->
    (forall vs zs ne' rem', POS bs' rem' ->
       opt_all (map (fun a => PositiveMap.find a ne') ns) = Some zs ->
       Forall2 (fun a z => vrel j (snd a) z) vs zs ->
       Forall2 (fun a (x : texp dtyp * list param_attr) =>
                  fst a = fst (fst x) /\ is_word (fst (fst x)) = true /\ vtyped (fst (fst x)) (snd a)) vs args ->
       (forall k, (k < b_next bs)%positive -> PositiveMap.find k ne' = PositiveMap.find k ne) ->
       INV j s ne' st bs' -> BR (k vs) (TG rem' ne' st)) ->
    BR (ITree.bind (map_monad (argf s) args) k) (TG rem ne st).
  Proof.
    induction args as [|[[ta ea] attrs] args IH]; intros j s ne st bs bs' ns rem k Hops Hsup I Hp Hr Hs K.
    - cbn in Hops. apply ok_inj in Hops. injection Hops as <- <-.
      cbn [map_monad ret Monad_itree]. unfold brefines. rewrite bind_ret_l.
      apply (K [] [] ne rem); auto.
    - cbn [forallb] in Hsup. apply andb_true_iff in Hsup as [Ha Hsup].
      destruct attrs; [|rewrite andb_false_r in Ha; discriminate].
      rewrite andb_true_r in Ha. apply andb_true_iff in Ha as [Hw Hop].
      cbn [map operands] in Hops.
      apply res_bind_ok in Hops as ([bsa na] & H1 & Hops).
      apply res_bind_ok in Hops as ([bsb nsb] & H2 & Hops). apply ok_inj in Hops. injection Hops as <- <-.
      pose proof (i_wf I) as W.
      pose proof (@operand_grows T vr bs bsa _ ea na W H1) as Ga. pose proof (proj2 (proj2 (proj2 Ga)) W) as Wa.
      pose proof (@operands_grows T vr bsa _ bsb nsb Wa H2) as Gb.
      cbn [map_monad bind ret Monad_itree argf]. unfold brefines. rewrite !bind_bind.
      eapply operand_sim; eauto.
      { eapply grows_reach; eauto. }
      { eapply grows_sub; eauto. }
      intros v z ne1 rem1 Hp1 Hz1 Hv1 Ht1 Hlt1 _ Hk1 I1.
      unfold brefines. rewrite bind_ret_l, bind_bind.
      eapply IH; eauto.
      intros vs zs ne' rem' Hp' Hzs Hvs Hts Hk' I'.
      unfold brefines. rewrite bind_ret_l. apply (K ((ta, v) :: vs) (z :: zs) ne' rem'); auto.
      + cbn [map opt_all]. rewrite Hk', Hz1 by exact Hlt1. rewrite Hzs. reflexivity.
      + intros k0 Hk0. rewrite Hk', Hk1; auto. destruct Ga as (_ & _ & Hle & _). lia.
  Qed.

  Lemma args_rel j vs zs (args : list (texp dtyp * list param_attr)) :
    (forall a b, j a = Some b -> 0 <= b /\ b + 8 <= 2 ^ 64) ->
    Forall2 (fun a z => vrel j (snd a) z) vs zs ->
    Forall2 (fun a (x : texp dtyp * list param_attr) =>
               fst a = fst (fst x) /\ is_word (fst (fst x)) = true /\ vtyped (fst (fst x)) (snd a)) vs args ->
    Forall2 (fun a w => vrel j (snd a) (unsigned w)) vs (map u64 zs).
  Proof.
    intros Hr H. revert args. induction H as [|a z vs zs Hv _ IH]; intros args Ht; cbn; constructor.
    - inversion Ht as [|? x ? ? (_ & Hw & Hty)]; subst. eapply vrel_u64; eauto.
    - inversion Ht; subst. eauto.
  Qed.

  Context (defs : list (raw_id * nat)) (rets : list (function_id * dtyp)).
  (** Every callee the DAG names is a global that the table resolves to its definition. *)
  Hypothesis Hg : forall f fn n, lookup_raw f funs = Some fn -> arity_of defs f = Some n ->
    exists fv, Maps.lookup f g = Some fv /\
      forall df, lm_lookup fv tbl = Some df -> dc_name (df_prototype df) = f /\ List.length (df_args df) = n /\
        find_ty rets f = Some (ret_ty df).

  Lemma build_instr_call bs nobj iid t f args anns md :
    build_instr funs vr bs nobj ((iid, INSTR_Call (t, EXP_Ident (ID_Global f)) args anns []), md) =
    match lookup_raw f funs with
    | Some fn =>
        do '(s, ns) <- operands vr bs (map (fun '((t, e), _) => (wbits t, e)) args);
        let '(s, n) := emit s (mkNode (opc := opc T) (SCall fn) ns I64) in
        match iid with
        | IId x => do s <- def_local vr s x n; OK (s, nobj)
        | IVoid _ => OK (s, nobj)
        end
    | None => Error "build: unknown callee"
    end.
  Proof. destruct iid; reflexivity. Qed.

  Lemma call_sim2 iid t f args anns md en :
    sup_instr defs rets lty en ((iid, INSTR_Call (t, EXP_Ident (ID_Global f)) args anns []), md) = true ->
    defs_typed lty ((iid, INSTR_Call (t, EXP_Ident (ID_Global f)) args anns []), md) ->
    same_tys (map (fun '((t, _), _) => t) args) (param_tys sites f) = true ->
    isim2 RC RC' T e fc objs sp D g lty vr RR funs spc j0 fs0 cm1 entry
      ((iid, INSTR_Call (t, EXP_Ident (ID_Global f)) args anns []), md).
  Proof.
    intros Hsup Hdt Hst j s ne st bs bs' nobj nobj' rem K1 Hbi _ I HX Hp Hr Hs K.
    assert (Hsup' : sup_instr defs rets lty en ((IVoid 0%Z, INSTR_Call (t, EXP_Ident (ID_Global f)) args anns []), md) = true)
      by (destruct iid; exact Hsup). clear Hsup. rename Hsup' into Hsup.
    cbn in Hsup. repeat rewrite andb_true_iff in Hsup.
    destruct Hsup as [[[[[Hit Hrt] _] Har] Hargs] Hanns].
    destruct (find_ty rets f) as [rt|] eqn:Hft; [|discriminate].
    pose proof Hit as Hti. unfold is_int in Hti. destruct (int_bits t) as [z0|] eqn:Hb0; [|discriminate].
    pose proof Hb0 as Hw. apply int_bits_eq in Hw as (wi & _ & -> & _).
    destruct (arity_of defs f) as [n|] eqn:Hn; [|discriminate]. apply Nat.eqb_eq in Har.
    rewrite build_instr_call in Hbi.
    destruct (lookup_raw f funs) as [fn|] eqn:Hfn; [|unfold Error in Hbi; discriminate].
    apply res_bind_ok in Hbi as ([bs1 ns] & Hops & Hbi).
    edestruct Hg as (fv & Hfv & Hdf); [exact Hfn|exact Hn|].
    destruct (tail_anns anns Hanns) as [Ha1 Ha2].
    set (nd := mkNode (SCall fn) ns I64) in *.
    pose proof (i_wf I) as W.
    pose proof (@operands_grows T vr bs _ bs1 ns W Hops) as G1.
    pose proof (proj2 (proj2 (proj2 G1)) W) as W1.
    assert (Ge : grows T (fst (emit bs1 nd)) bs' /\ nobj' = nobj).
    { destruct iid as [x|x]; cbn -[emit def_local] in Hbi.
      - apply res_bind_ok in Hbi as (bs2 & Hdl & Hbi). apply ok_inj in Hbi. injection Hbi as <- <-.
        split; auto. eapply def_local_grows; [|exact Hdl]. apply emit_wf; auto.
      - apply ok_inj in Hbi. injection Hbi as <- <-. split; auto. apply grows_refl. }
    destruct Ge as [Ge ->].
    assert (Hr1 : REACH (fst (emit bs1 nd))) by (eapply grows_reach; eauto).
    assert (Hs1 : SUB (fst (emit bs1 nd))) by (eapply grows_sub; eauto).
    rewrite lm_instr_call. unfold brefines. rewrite bind_bind.
    eapply operands_sim; eauto.
    { eapply grows_reach; [apply grows_emit; exact W1|exact Hr1]. }
    { eapply grows_sub; [apply grows_emit; exact W1|exact Hs1]. }
    intros vs zs ne' rem' Hp' Hzs Hvs Hts Hk' I'.
    destruct (intrinsic_exp _); [apply br_raise_l|].
    cbn [lm_exp]. unfold brefines. rewrite bind_bind, lm_gread_some by exact Hfv. rewrite bind_ret_l.
    destruct (emit_step Hp' Hr1) as (rem'' & -> & Hp'').
    destruct (sub_emit W1 Hs1) as [_ Hnd].
    unfold TGT. erewrite eval_callnode; [|exact Hnd|exact Hzs]. rewrite !bind_bind.
    assert (Hpre : cpre e tbl funs sites j (LCall t (anns_cconv anns) fv vs (l_mem s))
                     (CCall fn (map u64 zs) (s_mem st) (sp - fsz e fc))).
    { pose proof HX as [Xd Xr _ _ Xm Xai Xz Xa Xg _ _ _].
      cbn. split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]]; auto.
      - intros df Hl. destruct (Hdf df Hl) as (E1 & E2 & E3). split; [|split; [|split; [|split]]].
        + now rewrite E1.
        + rewrite E2, Har. symmetry. now apply Forall2_length in Hts.
        + intros k0 ta a Hpt Ha. rewrite E1 in Hpt.
          destruct (Forall2_nth_l _ _ _ Hts _ _ Ha) as (x & Hx & _ & _ & Hty).
          assert (Hk : nth_error (map (fun '((t, _), _) => t) args) k0 = Some (fst (fst x))).
          { rewrite (map_nth_error _ _ _ Hx). now destruct x as [[? ?] ?]. }
          eapply vtyped_same; [|exact Hty]. rewrite same_ty_sym. eapply same_tys_nth; eauto.
        + exact Hit.
        + rewrite Hft in E3. injection E3 as <-. exact Hrt.
      - eapply args_rel; eauto.
      - intros b Hb. rewrite Xa in Hb. apply Xg in Hb. lia.
      - lia. }
    eapply ruttc_bind with (RR := fun a b => RC' (LCall t (anns_cconv anns) fv vs (l_mem s)) a
                                                 (CCall fn (map u64 zs) (s_mem st) (sp - fsz e fc)) b).
    { apply ruttc_trigger.
      - apply sum_prerel_inl. exists j. exact Hpre.
      - intros a b Hab. apply sum_postrel_inv in Hab. exact Hab. }
    intros [v sm] [w cm'] Hq. destruct (Hq j Hpre) as (Hv & Hi & Hm & Hai & Hz & Hf & Hacc).
    rewrite Ha1, Ha2.
    eapply ruttc_eutt_l.
    { erewrite run_mem_eutt; [|apply call_return_nil]. rewrite !bind_ret_l. reflexivity. }
    cbn beta iota.
    set (s1 := {| l_env := l_env s; l_mem := of_sstate sm |}).
    set (st1 := mkSt (s_regs st) cm').
    set (rv := value_metadata_range (metadata_range md) t v).
    apply (vtyped_int _ _ Hb0) in Hi.
    assert (Hpz : pz v rv) by (apply (range_int wi); exact Hi).
    assert (I1 : INV j s1 (PositiveMap.add (b_next bs1) (unsigned w) ne') st1 (fst (emit bs1 nd))).
    { eapply inv_mem'; [apply inv_emit; exact I'|reflexivity|reflexivity|]. now apply mrelb_mrel. }
    assert (X1 : X (FR nobj) j s1 (s_mem st1)) by (eapply xinv_call; eauto).
    destruct iid as [x|x].
    - cbn -[emit def_local] in Hbi.
      apply res_bind_ok in Hbi as (bs2 & Hdl & Hbi). apply ok_inj in Hbi. injection Hbi as <-.
      rewrite bind_ret_l.
      eapply def_local_sim2 with (v := rv); eauto.
      + apply PositiveMap.gss.
      + eapply pz_vrel; eauto.
      + cbn. lia.
      + left. unfold node_ty. rewrite Hnd. reflexivity.
      + intros ty Hty. rewrite (Hdt x t ltac:(now left)) in Hty.
        injection Hty as <-. apply (vtyped_int _ _ Hb0). eapply pz_intv; eauto.
      + intros r ne2 rem2 _ Hp2 I2. apply (K j); auto using jincl_refl.
        eapply xinv_mem; [|exact X1]. reflexivity.
    - rewrite (surjective_pairing (emit bs1 nd)) in Hbi. apply ok_inj in Hbi. injection Hbi as <-.
      rewrite bind_ret_l. apply (K j); auto using jincl_refl.
  Qed.
End CallSim.
