(** * Correctness of [build]: one function activation.

    [lm_call] on a defined function against [sd_fun] on the function [build] made of it:
    VeLLVM's prologue ([MemPush], the empty varargs object) against [enter] and [bind_params],
    the block loops by [ruttc_iter] over [block_sim2], VeLLVM's epilogue ([MemPop]) against
    [unmark_objs].  Each caller view [j] is handled separately and [ruttc_inter] intersects
    them into [RCq]. *)

From Stdlib Require Import ZArith List String Bool PArith Lia.
From Stdlib Require Import FSets.FMapPositive.
From ITree Require Import ITree Eq HeterogeneousRelations Events.State Events.StateFacts.
From ExtLib Require Import Structures.Maps Structures.Monads Core.RelDec.
From Vellvm Require Import
  Utils Syntax Params EOU VellvmIntegers Operations
  Semantics.LLVMEvents Semantics.DynamicValues Semantics.Attributes Semantics.MemoryBytes
  Semantics.Denotation Semantics.InterpretationStack
  Interfaces.Memory Implementations.Memory Handlers.
From Vellvm Require Import Numeric.Integers Utils.rutt_cutoff.
From Vellvm Require Syntax.ScopeTheory.
From Vellvm.Codegen Require Import Lib.Res Lib.Lists Lib.Refine Lib.RuttcFacts Sem.Events Sem.Word
  Sem.CMem Sem.FunSem IR.SDag IR.SDagSem Target.Desc Source.Supported Source.LMach ISel.Build
  ISel.BuildOperand ISel.BuildBlock ISel.BuildMem ISel.BuildLoadStore ISel.BuildFrame ISel.BuildCall
  ISel.BuildSide.
Import ListNotations ITreeNotations.
Import ITree.Eq.Eqit.
Local Open Scope itree_scope.
Local Open Scope Z_scope.


(** ** Small facts *)
Lemma combine_varargs_eq {A B} : forall (l1 : list A) (l2 : list B), List.length l1 = List.length l2 ->
  combine_lists_varargs l1 l2 = ret (combine l1 l2, []).
Proof.
  induction l1 as [|x l1 IH]; intros [|y l2] H; cbn in H; try discriminate; [reflexivity|].
  cbn [combine_lists_varargs]. rewrite IH by lia. reflexivity.
Qed.

Lemma find_block_some {T} (bks : list (LLVMAst.block T)) b :
  In b (map blk_id bks) -> exists bk, find_block bks b = Some bk.
Proof.
  intros H. apply in_map_iff in H as (bk & <- & Hin). unfold find_block.
  destruct (find _ bks) as [bk'|] eqn:E; [eauto|].
  exfalso. eapply find_none in E; [|exact Hin]. cbv beta in E.
  match type of E with (if ?c then _ else _) = _ => destruct c as [|n]; [discriminate|] end.
  apply n. reflexivity.
Qed.

Lemma bid_of_in blks b x : bid_of blks b = OK x -> In b (map fst blks).
Proof.
  unfold bid_of. destruct (lookup_raw b blks) as [y|] eqn:E; [|discriminate]. intros _.
  apply lookup_raw_in in E. now apply (in_map fst) in E.
Qed.

(** What [supported] says about one definition beyond [BuildSide]. *)
Lemma sup_def p df : supported p = true -> In df (m_definitions p) ->
  dc_attrs (df_prototype df) = [] /\ fst (dc_param_attrs (df_prototype df)) = [] /\
  (forall a, In a (snd (dc_param_attrs (df_prototype df))) -> a = []) /\
  (forall b, In b (CFG.blks (df_instrs df)) -> mem_raw (init (df_instrs df)) (succs b) = false).
Proof.
  intros Hs Hin. unfold supported in Hs. andb.
  match goal with H : forallb _ (m_definitions p) = true |- _ =>
    rewrite forallb_forall in H; specialize (H df Hin) end.
  andb. cbn [forallb] in *. andb.
  split; [destruct (dc_attrs (df_prototype df)); [reflexivity|discriminate]|].
  split; [destruct (fst (dc_param_attrs (df_prototype df))); [reflexivity|discriminate]|]. split.
  { intros a Ha. match goal with H : forallb _ (snd _) = true |- _ => rewrite forallb_forall in H; specialize (H a Ha) end.
    destruct a; [reflexivity|discriminate]. }
  intros b Hb. unfold sup_cfg in *. andb.
  destruct (filter (fun p0 => mem_raw (init (df_instrs df)) (succs p0)) (CFG.blks (df_instrs df))) eqn:E;
    [|discriminate].
  destruct (mem_raw _ (succs b)) eqn:E2; [|reflexivity].
  assert (Hf : In b (filter (fun p0 => mem_raw (init (df_instrs df)) (succs p0)) (CFG.blks (df_instrs df))))
    by (apply filter_In; auto). rewrite E in Hf. contradiction.
Qed.

(** ** Every supported instruction simulates *)
Section Instrs.
  Context {Pa : Params}.
  Existing Instance MemoryModelPrimitivesV.
  Hypothesis sz_b8 : alloc_size_dtyp (DTYPE_B 8) = 1%N.
  Hypothesis sz_int : forall t w, int_bits t = Some w -> store_size_dtyp t = Z.to_N (w / 8).
  Hypothesis prov_single : forall pr pr' : provenance,
    access_allowed (provenance_to_prov pr) (provenance_to_allocation_id pr') = true -> pr = pr'.
  Hypothesis sz_ptr : store_size_dtyp (DTYPE_Base DTYPE_Pointer) = 8%N.
  Context (tbl : IntMap (definition dtyp (cfg dtyp))) (sites : list (function_id * list dtyp)).
  Context (T : TargetData) (e : env) (fc : fname) (objs : list fobj) (sp : Z) (D : sdag (opc T)).
  Context (g : global_env) (lty : list (raw_id * dtyp)) (vr : list (raw_id * vreg)).
  Context {R1 : Type} (RR : R1 -> ((bid * SDagSem.sstate) + (i64 * cmem))%type -> Prop).
  Hypothesis vr_inj : forall x y r, lookup_raw x vr = Some r -> lookup_raw y vr = Some r -> x = y.
  Context (funs : list (raw_id * fname)).
  Context (spc : Z) (j0 : Z -> option Z) (fs0 : Framestack) (cm1 : cmem).
  Hypothesis Hspc : spc = sp - fsz e fc.
  Hypothesis Hspc_top : spc <= stk_top e.
  Context (defs : list (raw_id * nat)) (rets : list (function_id * dtyp)).
  Hypothesis Hg : forall f fn n, lookup_raw f funs = Some fn -> arity_of defs f = Some n ->
    exists fv, Maps.lookup f g = Some fv /\
      forall df, lm_lookup fv tbl = Some df -> dc_name (df_prototype df) = f /\ List.length (df_args df) = n /\
        find_ty rets f = Some (ret_ty df).

  Lemma isim2_of_sup en i :
    sup_instr defs rets lty en i = true -> defs_typed lty i ->
    (forall iid t f args anns md, i = ((iid, INSTR_Call (t, EXP_Ident (ID_Global f)) args anns []), md) ->
       same_tys (map (fun '((t, _), _) => t) args) (param_tys sites f) = true) ->
    isim2 (RCp e tbl funs sites) (RCq e tbl funs sites) T e fc objs sp D g lty vr RR funs spc j0 fs0 cm1 en i.
  Proof.
    intros Hs Hd Hc. destruct i as [[iid ins] md].
    destruct ins as [msg|op|[tf fx] args anns obs|t anns|t [tp px] anns|[tv v] [tp px] anns| | | | |].
    - destruct iid; [discriminate|]. apply comment_sim2.
    - destruct iid as [x|x]; [|discriminate]. destruct op; try discriminate.
      + eapply binop_sim2; eauto.
      + eapply icmp_sim2; eauto.
      + destruct conv; try discriminate. eapply conv_sim2; eauto.
    - assert (Hs' : sup_instr defs rets lty en ((IVoid 0%Z, INSTR_Call (tf, fx) args anns obs), md) = true)
        by (destruct iid; exact Hs).
      destruct fx; try (destruct iid; discriminate). destruct id as [f|f]; [|destruct iid; discriminate].
      destruct obs; [|destruct iid; discriminate].
      eapply call_sim2; eauto.
    - destruct iid as [x|x]; [|discriminate]. eapply alloca_sim2; eauto.
    - destruct iid as [x|x]; [|discriminate]. eapply load_sim2; eauto.
    - destruct iid as [x|x]; [discriminate|]. eapply store_sim2; eauto.
    - destruct iid; discriminate.
    - destruct iid; discriminate.
    - destruct iid; discriminate.
    - destruct iid; discriminate.
    - destruct iid; discriminate.
  Qed.
End Instrs.

(** ** A block returns only its own successors *)
Section Guard.
  Context {Pa : Params}.
  Existing Instance MemoryModelPrimitivesV.
  Abbreviation LE := (CallL +' CgE).

  Lemma bind_raise {A B} msg (k : A -> itree LE B) : ITree.bind (raise msg) k ≅ raise msg.
  Proof. unfold raise, trigger_cast'. rewrite bind_bind. apply eqit_bind; [reflexivity|]. intros []. Qed.

  Lemma bind_raiseUB {A B} msg (k : A -> itree LE B) : ITree.bind (raiseUB msg) k ≅ raiseUB msg.
  Proof. unfold raiseUB, trigger_cast'. rewrite bind_bind. apply eqit_bind; [reflexivity|]. intros []. Qed.

  Definition tguard (b : LLVMAst.block dtyp) (x : lstate * (block_id + dvalue)) : itree LE (lstate * (block_id + dvalue)) :=
    match snd x with
    | inl t => if mem_raw t (succs b) then Ret x else raise "LMach: not a successor"
    | inr _ => Ret x
    end.

  Lemma mem_raw_hd a l : mem_raw a (a :: l) = true.
  Proof. unfold mem_raw. cbn. now rewrite (proj2 (raw_eqb_eq a a) eq_refl). Qed.

  Lemma mem_raw_snd a b : mem_raw b [a; b] = true.
  Proof. unfold mem_raw. cbn. rewrite (proj2 (raw_eqb_eq b b) eq_refl). apply orb_true_r. Qed.

  Lemma lm_block_guard {R} g b from s (K : lstate * (block_id + dvalue) -> itree LE R) :
    ITree.bind (lm_block g b from s) K ≈ ITree.bind (lm_block g b from s) (fun x => ITree.bind (tguard b x) K).
  Proof.
    unfold lm_block. rewrite !bind_bind. apply eutt_eq_bind; intros s1. rewrite !bind_bind.
    apply eutt_eq_bind; intros s2. rewrite !bind_bind.
    unfold tguard, succs. destruct (blk_term b) as [[tid tm] md].
    destruct tm; cbn [lm_term]; try (rewrite !bind_raise; reflexivity).
    - destruct v as [t ex]. rewrite !bind_bind. apply eutt_eq_bind; intros dv. rewrite !bind_ret_l. cbn. now rewrite bind_ret_l.
    - destruct v as [t ex]. rewrite !bind_bind. apply eutt_eq_bind; intros v.
      repeat match goal with |- context [match ?x with _ => _ end] => destruct x end;
        rewrite ?bind_raise, ?bind_raiseUB; try reflexivity; rewrite !bind_ret_l; cbn [snd];
        rewrite ?mem_raw_hd, ?mem_raw_snd; now rewrite bind_ret_l.
    - rewrite !bind_ret_l. cbn [snd]. now rewrite mem_raw_hd, bind_ret_l.
  Qed.
End Guard.

(** ** Parameters *)
Lemma bind_params_spec ps : forall ws r0, List.length ps = List.length ws ->
  exists regs, bind_params ps ws r0 = Some regs /\
    (forall r, ~ In r ps -> PositiveMap.find r regs = PositiveMap.find r r0) /\
    (NoDup ps -> forall k r w, nth_error ps k = Some r -> nth_error ws k = Some w ->
       PositiveMap.find r regs = Some (unsigned w)).
Proof.
  induction ps as [|q ps IH]; intros [|w ws] r0 H; cbn in H; try discriminate.
  - exists r0. split; [reflexivity|]. split; [auto|]. intros _ [|k]; discriminate.
  - destruct (IH ws (PositiveMap.add q (unsigned w) r0) ltac:(lia)) as (regs & E & Hout & Hin).
    exists regs. cbn [bind_params]. split; [exact E|]. split.
    + intros r Hr. rewrite Hout by (intros H'; apply Hr; now right).
      rewrite PositiveMap.gso; [reflexivity|]. intros ->. apply Hr. now left.
    + intros Hnd [|k] r w' Hr Hw; cbn in Hr, Hw.
      * injection Hr as <-. injection Hw as <-. inversion Hnd; subst.
        rewrite Hout by assumption. apply PositiveMap.gss.
      * inversion Hnd; subst. eapply Hin; eauto.
Qed.

Lemma nodup_params (xs : list raw_id) (ps : list vreg) vr :
  NoDup xs -> List.length ps = List.length xs ->
  (forall k x, nth_error xs k = Some x -> exists r, nth_error ps k = Some r /\ lookup_raw x vr = Some r) ->
  (forall x y r, lookup_raw x vr = Some r -> lookup_raw y vr = Some r -> x = y) ->
  NoDup ps.
Proof.
  intros Hnd Hl Hk Hinj. apply NoDup_nth_error. intros i i' Hi E.
  rewrite Hl in Hi. destruct (nth_error xs i) as [x|] eqn:Ex; [|apply nth_error_None in Ex; lia].
  destruct (Hk i x Ex) as (r & Hr & Hx). rewrite Hr in E.
  destruct (nth_error xs i') as [x'|] eqn:Ex'.
  - destruct (Hk i' x' Ex') as (r' & Hr' & Hx'). rewrite Hr' in E. injection E as <-.
    rewrite (Hinj _ _ _ Hx Hx') in Ex. apply (proj1 (NoDup_nth_error xs) Hnd); [exact Hi|congruence].
  - apply nth_error_None in Ex'. rewrite <- Hl in Ex'. apply nth_error_None in Ex'. congruence.
Qed.

Section Env.
  Context {Pa : Params}.

  Lemma env_args (xs : list raw_id) : forall (vals : list (dtyp * dvalue)) x v,
    Maps.lookup x (List.fold_right (fun '(x, dv) => Maps.add x dv) (Maps.empty : local_env)
                     (List.map (fun '(x, (_, v)) => (x, v)) (combine xs vals))) = Some v ->
    exists k a, nth_error xs k = Some x /\ nth_error vals k = Some a /\ snd a = v.
  Proof.
    induction xs as [|y xs IH]; intros [|[t w] vals] x v H; cbn [combine List.map List.fold_right] in H;
      try (cbn in H; discriminate). unfold local_env in H.
    destruct (RawIDOrd.eq_dec y x) as [<-|Hne].
    - rewrite rm_lookup_add_eq in H. injection H as <-. exists O, (t, w). auto.
    - rewrite rm_lookup_add_neq in H by exact Hne. destruct (IH vals x v H) as (k & a & H1 & H2 & H3).
      exists (S k), a. auto.
  Qed.
End Env.

(** ** Generic [brefines] steps *)
Section BrMisc.
  Context {Pa : Params} {D1 D2 : Type -> Type} (RC : prerel D1 D2) (RC' : postrel D1 D2).

  Lemma br_oom_r {R1 R2 A} (RR : R1 -> R2 -> Prop) msg (t : itree (D1 +' CgE) R1) (k : A -> itree (D2 +' CgE) R2) :
    brefines RC RC' RR t (ITree.bind (oom msg) k).
  Proof. unfold oom, cg_abort, brefines. rewrite bind_bind. apply ruttc_trigger_cutr. repeat constructor. Qed.

  Lemma br_raise_l0 {R1 R2} (RR : R1 -> R2 -> Prop) msg t : brefines RC RC' RR (raise msg) t.
  Proof.
    eapply ruttc_eutt_l with (t2 := ITree.bind (raise msg) (fun x => Ret x)); [rewrite bind_ret_r; reflexivity|].
    apply br_raise_l.
  Qed.

  Lemma br_bind_l {R1 R2 S} (RR : R1 -> R2 -> Prop) (RT : S -> R2 -> Prop) t1 (k1 : S -> itree (D1 +' CgE) R1) t2 :
    brefines RC RC' RT t1 t2 -> (forall a b, RT a b -> brefines RC RC' RR (k1 a) (Ret b)) ->
    brefines RC RC' RR (ITree.bind t1 k1) t2.
  Proof.
    intros H K. eapply ruttc_eutt_r with (t2 := ITree.bind t2 (fun x => Ret x)); [rewrite bind_ret_r; reflexivity|].
    eapply ruttc_bind; [exact H|]. exact K.
  Qed.

  Lemma br_bind_r_ret {R1 R2 S} (RR : R1 -> R2 -> Prop) (t : itree (D1 +' CgE) R1) (u : itree (D2 +' CgE) S)
    (k : S -> itree (D2 +' CgE) R2) (f : S -> R2) :
    (forall b, k b ≅ Ret (f b)) -> brefines RC RC' (fun a b => RR a (f b)) t u ->
    brefines RC RC' RR t (ITree.bind u k).
  Proof.
    intros Hk H. eapply ruttc_eutt_l with (t2 := ITree.bind t (fun x => Ret x)); [rewrite bind_ret_r; reflexivity|].
    eapply ruttc_bind; [exact H|]. intros a b Hab. rewrite Hk. now apply ruttc_ret.
  Qed.
End BrMisc.

Lemma cl_dec {Pa : Params} {A} (e : (CallL +' CgE) A) : sum_pred1 FF1 TT1 A e \/ ~ sum_pred1 FF1 TT1 A e.
Proof.
  destruct e as [c|c].
  - right. intros H. apply sum_pred1_inv in H. exact H.
  - left. constructor. exact I.
Qed.

Lemma cr_dec {Pa : Params} {B} (e : (CallC +' CgE) B) : sum_pred1 FF1 cut_oom B e \/ ~ sum_pred1 FF1 cut_oom B e.
Proof.
  destruct e as [c|c].
  - right. intros H. apply sum_pred1_inv in H. exact H.
  - destruct c.
    + right. intros H. apply sum_pred1_inv in H. inversion H.
    + left. repeat constructor.
    + right. intros H. apply sum_pred1_inv in H. inversion H.
Qed.

Section FunSim.
  Context {Pa : Params}.
  Existing Instance MemoryModelPrimitivesV.
  Hypothesis sz_b8 : alloc_size_dtyp (DTYPE_B 8) = 1%N.
  Hypothesis sz_int : forall t w, int_bits t = Some w -> store_size_dtyp t = Z.to_N (w / 8).
  Hypothesis prov_single : forall pr pr' : provenance,
    access_allowed (provenance_to_prov pr) (provenance_to_allocation_id pr') = true -> pr = pr'.
  Hypothesis sz_ptr : store_size_dtyp (DTYPE_Base DTYPE_Pointer) = 8%N.
  Hypothesis sz_empty : store_size_dtyp (DTYPE_Struct true []) = 0%N.
  Context (T : TargetData) (e : env) (p : CFG.mcfg dtyp) (sdp : sprog (opc T)) (nm : names).
  Hypothesis Hbuild : @build (opc T) p = OK (sdp, nm).
  Hypothesis Hlim : 0 <= stk_limit e.
  Hypothesis Htop : stk_top e <= @max_unsigned 64.
  Hypothesis Hfsz : forall fn f, PositiveMap.find fn sdp = Some f -> 0 <= objs_size (sf_objs f) <= fsz e fn.
  Context (g : global_env) (tbl : IntMap (definition dtyp (cfg dtyp))).
  (** The call table holds the program's definitions; each callee name is a global that the
      table resolves to the definition of that name and arity. *)
  Hypothesis Htbl : forall fv df, lm_lookup fv tbl = Some df -> In df (m_definitions p).
  Hypothesis Hg : forall f fn n, lookup_raw f (funs_of p) = Some fn -> arity_of (defs_of p) f = Some n ->
    exists fv, Maps.lookup f g = Some fv /\
      forall df, lm_lookup fv tbl = Some df -> dc_name (df_prototype df) = f /\ List.length (df_args df) = n /\
        find_ty (rets_of p) f = Some (ret_ty df).

  Abbreviation RC := (RCp e tbl (funs_of p) (call_sites p)).
  Abbreviation RC' := (RCq e tbl (funs_of p) (call_sites p)).

  (** The block loop invariant: the current and previous block, registers, types, constant
      copies for the edge, the activation invariant ([frs] is non-empty only at the entry). *)
  Definition II (vr : list (raw_id * vreg)) (blks : list (raw_id * bid)) (lty : list (raw_id * dtyp))
      (consts : list (bid * vreg * Z)) (init : block_id) (objs : list fobj) (sp spc : Z)
      (j0 : Z -> option Z) (fs0 : Framestack) (cm1 : cmem)
      (x : (block_id * block_id) * lstate) (y : (bid * bid) * SDagSem.sstate) : Prop :=
    exists j', bid_of blks (snd (fst x)) = OK (snd (fst y)) /\ bid_of blks (fst (fst x)) = OK (fst (fst y)) /\
      regs_ok vr j' (l_env (snd x)) (s_regs (snd y)) /\ typed_ok lty (l_env (snd x)) /\
      (snd (fst x) = init \/ cregs consts (fst (fst y)) (s_regs (snd y))) /\
      xinv objs sp spc j0 fs0 cm1 (frs objs (raw_eqb (snd (fst x)) init) 0) j' (snd x) (s_mem (snd y)).

  Definition FIN (rt : dtyp) (objs : list fobj) (sp spc : Z) (j0 : Z -> option Z) (fs0 : Framestack) (cm1 : cmem)
      (s' : lstate) (dv : dvalue) (o : i64 * cmem) : Prop :=
    exists j' st' x, o = (u64 x, unmark_objs objs sp (s_mem st')) /\ vrel j' dv x /\ vtyped rt dv /\
      xinv objs sp spc j0 fs0 cm1 (frs objs false 0) j' s' (s_mem st').

  Lemma fun_sim_j j t cc fv args m f ws cm sp :
    cpre e tbl (funs_of p) (call_sites p) j (LCall t cc fv args m) (CCall f ws cm sp) ->
    brefines RC RC' (fun a b => cpost j (LCall t cc fv args m) a (CCall f ws cm sp) b)
      (lm_call g tbl (LCall t cc fv args m)) (sd_fun T e sdp f ws cm sp).
  Proof.
    intros (Hcal & Hargs & Hm & Hdisj & Hai & Hrng & Hz0 & Hacc & Hsp).
    unfold lm_call. apply br_lift_l. intros _ _.
    destruct (lm_lookup fv tbl) as [df|] eqn:Hdf; [|apply br_raise_l0].
    destruct (Hcal df eq_refl) as (Hcf & Hlen & Hty & Hit & Hrt).
    assert (Hin : In df (m_definitions p)) by (eapply Htbl; exact Hdf).
    destruct (build_ok_funs _ _ _ Hbuild) as [Hs Hall].
    destruct (Hall df Hin) as (fn & sf & nms & Hfn & Hsf & Hbf).
    change (@lookup_raw fname (dc_name (df_prototype df)) (funs_of p) = Some fn) in Hfn.
    rewrite Hcf in Hfn. injection Hfn as <-.
    destruct (sup_def p df Hs Hin) as (Hda & Hra & Haa & Hnoinit).
    pose proof (build_objs p df sf nms Hbf) as Hobjs. fold o8 in Hobjs.
    set (n := count_allocas (df_instrs df)) in Hobjs.
    assert (Hfz : 0 <= objs_size (sf_objs sf) <= fsz e f) by (eapply Hfsz; exact Hsf). rewrite Hobjs, objs_size_rep in Hfz.
    destruct (build_params p df sf nms Hs Hin Hbf) as (Hnd & Hlp & Hprm).
    pose proof (Forall2_length Hargs) as Hlw.
    eapply br_bind_l with (RT := fun (x : dvalue * state) o =>
      cpost j (LCall t cc fv args m) (fst x, to_sstate (snd x)) (CCall f ws cm sp) o).
    2:{ intros [v m'] o H. now apply ruttc_ret. }
    (* target prologue *)
    unfold sd_fun. rewrite Hsf. cbn [of_opt]. unfold brefines. rewrite bind_ret_l.
    unfold enter. destruct (sp - fsz e f <? stk_limit e) eqn:Hov; [apply br_oom_r|].
    apply Z.ltb_ge in Hov. rewrite bind_ret_l.
    destruct (bind_params_spec (sf_params sf) ws (PositiveMap.empty _) ltac:(lia)) as (regs & Hbp & _ & Hreg).
    rewrite Hbp. cbn [of_opt]. rewrite bind_ret_l.
    set (cm1 := mark_objs (sf_objs sf) sp cm).
    (* source prologue *)
    unfold lm_fun. destruct (dc_param_attrs (df_prototype df)) as [ra aa] eqn:Hpa.
    cbn [fst snd] in Hra, Haa. subst ra.
    cbn beta iota zeta.
    apply br_lift_l. intros _ _.
    eapply ruttc_eutt_l.
    { rewrite (run_mem_eutt _ (args_attrs_nil _ _ _ Haa)), bind_ret_l. reflexivity. }
    cbn beta iota.
    rewrite (combine_varargs_eq (df_args df) args Hlen).
    apply br_lift_l. intros [bs vs] Hc. cbn in Hc. injection Hc as <- <-.
    cbn [List.map].
    apply br_lm_mem. intros [m1 []] H1. destruct (mexec_push H1) as (M1 & F1 & P1). cbn [fst] in M1, F1, P1.
    apply br_lm_mem. intros [m2 va] H2. destruct (mexec_alloca0 sz_empty _ H2) as (M2 & F2 & P2 & pa & Hva).
    cbn [fst snd] in M2, F2, P2, Hva. subst va.
    apply br_lm_mem. intros [m3 []] H3. pose proof (mexec_store0 _ _ H3 eq_refl) as E3. cbn [fst] in E3. subst m3.
    cbn beta iota.
    set (l0 := List.fold_right _ _ _).
    assert (Hmx : @max_unsigned 64 < 2 ^ 64) by (vm_compute; reflexivity).
    assert (Hsc : sp - fsz e f <= stk_top e) by lia.
    assert (Hb_sp : forall a b, j a = Some b -> sp <= b).
    { intros a b Ha. destruct (Hm a b Ha) as (mb0 & aid0 & Hr0 & Hblk & _).
      destruct (Hblk a mb0 Hr0) as [_ [Hac _]]. rewrite Z.sub_diag, Z.add_0_r in Hac. now apply Hacc. }
    assert (X0 : xinv (sf_objs sf) sp (sp - fsz e f) j (fs_of m) cm1 (frs (sf_objs sf) true 0) j
                   {| l_env := l0; l_mem := m2 |} cm1).
    { constructor; cbn [l_mem].
      - exact Hdisj.
      - exact Hrng.
      - apply jincl_refl.
      - exact Hb_sp.
      - intros a b Ha. destruct (Hm a b Ha) as (mb0 & aid0 & Hr0 & Hblk & Ho).
        exists mb0, aid0. rewrite M2, M1. split; [exact Hr0|]. split; [|exact Ho].
        intros k mb Hk. destruct (Hblk k mb Hk) as [Hrg [Hac (mb' & aid & Hr & Hbits)]]. split; [exact Hrg|].
        assert (Hle : sp <= b + (k - a)) by (apply Hacc; exact Hac).
        split; [unfold cm1; rewrite Hobjs, mark_objs_acc, Hac; reflexivity|].
        exists mb', aid. rewrite M2, M1. split; [exact Hr|].
        unfold cm1. rewrite Hobjs, mark_objs_byte by lia. exact Hbits.
      - apply (@aids_step _ m); [right; rewrite P2, P1; reflexivity| |exact Hai].
        intros k mb aid Hk. right. exists k, mb. unfold rdm in *. rewrite M2, M1 in Hk. exact Hk.
      - rewrite M2, M1. exact Hz0.
      - reflexivity.
      - intros b. unfold cm1. rewrite Hobjs, mark_objs_acc. destruct (accessible cm b) eqn:Ea; rewrite ?orb_true_l, ?orb_false_l.
        + intros _. specialize (Hacc b Ea). lia.
        + unfold inrb. intros H. apply andb_true_iff in H as [Hl1 Hl2]. apply Z.leb_le in Hl1. lia.
      - intros k Hk. rewrite Hobjs, repeat_length in Hk. unfold objaddr. rewrite Hobjs, fo_off_rep by exact Hk.
        split; [reflexivity|]. split; [lia|]. split; [lia|].
        intros i Hi. unfold cm1. rewrite Hobjs, mark_objs_acc. unfold inrb. apply orb_true_iff. right.
        apply andb_true_iff. split; [apply Z.leb_le|apply Z.ltb_lt]; lia.
      - intros k (_ & _ & Hk) a b Ha. left. rewrite Hobjs, repeat_length in Hk. unfold objaddr.
        rewrite Hobjs, fo_off_rep by exact Hk. specialize (Hb_sp a b Ha). lia.
      - exists []. split; [rewrite F2, F1; reflexivity|intros p0 []]. }
    assert (Hvr : forall x y r, lookup_raw x (vr_of df) = Some r -> lookup_raw y (vr_of df) = Some r -> x = y)
      by apply number_lookup_inj.
    assert (Hpnd : NoDup (sf_params sf))
      by (eapply nodup_params; [exact Hnd|exact Hlp|exact Hprm|exact Hvr]).
    assert (IR0 : regs_ok (vr_of df) j l0 regs).
    { intros x v r Hl Hr. destruct (env_args _ _ _ Hl) as (k & a & Hk & Ha & <-).
      destruct (Hprm k x Hk) as (r' & Hr' & Hx). pose proof (Logic.eq_trans (Logic.eq_sym Hx) Hr) as Er. injection Er as <-.
      destruct (Forall2_nth_l _ _ _ Hargs _ _ Ha) as (w & Hw & Hv). exists (unsigned w). split; [eapply Hreg; eauto|exact Hv]. }
    assert (IT0 : typed_ok (lty_of p df) l0).
    { intros x v ty Hl Hty'. destruct (env_args _ _ _ Hl) as (k & a & Hk & Ha & <-).
      eapply Hty; [eapply build_param_tys; eauto|exact Ha]. }
    destruct (build_blocks p df sf nms Hs Hin Hbf) as (consts & Hcnd & Hcfr & Hblk).
    assert (Hbid : forall a b x, bid_of (blks_of df) a = OK x -> bid_of (blks_of df) b = OK x -> a = b)
      by apply bid_of_inj.
    pose proof (build_entry p df sf nms Hbf) as Hent.
    eapply br_bind_l with (RT := fun (x : lstate * dvalue) o =>
      FIN (ret_ty df) (sf_objs sf) sp (sp - fsz e f) j (fs_of m) cm1 (fst x) (snd x) o).
    { unfold lm_cfg.
      eapply br_bind_l with (RT := fun (x : lstate * ((block_id * block_id) + dvalue)) o =>
        exists dv, snd x = inr dv /\ FIN (ret_ty df) (sf_objs sf) sp (sp - fsz e f) j (fs_of m) cm1 (fst x) dv o).
      2:{ intros [s' [?|dv]] o (dv' & E & H); cbn in E; [discriminate|]. injection E as <-. now apply ruttc_ret. }
      unfold lm_ocfg, run_cfg.
      eapply ruttc_iter with (II := II (vr_of df) (blks_of df) (lty_of p df) consts (init (df_instrs df))
                                      (sf_objs sf) sp (sp - fsz e f) j (fs_of m) cm1).
      2:{ exists j. cbn [fst snd l_env s_regs s_mem]. split; [exact Hent|]. split; [exact Hent|].
          split; [exact IR0|]. split; [exact IT0|]. split; [now left|].
          rewrite (proj2 (raw_eqb_eq _ _) eq_refl). exact X0. }
      intros [[from src] s] [[pred cur] st] (j' & Hsrc & Hfrom & IR & IT & Hc & X). cbn [fst snd] in *.
      cbn beta iota.
      assert (Hsin : In src (map blk_id (blks (df_instrs df)))).
      { assert (H : In src (map fst (blks_of df))) by (eapply bid_of_in; exact Hsrc).
        unfold blks_of in H. now rewrite number_fst in H. }
      destruct (find_block_some _ _ Hsin) as (bk & Hfb).
      destruct (ocfg_map_in df src bk) as [Hbk Hid]; [rewrite ScopeTheory.ocfg_map_find_block; exact Hfb|].
      rewrite ScopeTheory.ocfg_map_find_block, Hfb.
      destruct (Hblk bk Hbk) as (cur' & sb & phis & nobj & nobj' & Hcur & Hsb & Hbb & Hph & Hen & Hnen).
      rewrite Hid, Hsrc in Hcur. injection Hcur as <-.
      destruct (build_sup p df sf nms Hs Hin Hbf bk Hbk) as [Hst Hins].
      eapply ruttc_eutt_l; [apply lm_block_guard|].
      eapply br_bind_r_ret with (f := fun r : (bid * SDagSem.sstate) + (i64 * cmem) =>
        match r with inl (nxt, st') => inl (cur, nxt, st') | inr x => inr x end).
      { intros [[nxt st'']|x]; reflexivity. }
      eapply block_sim2 with (f := sf) (entry := raw_eqb (blk_id bk) (init (df_instrs df))) (consts := consts)
        (vr_inj := Hvr) (bid_inj := Hbid) (consts_nd := Hcnd) (consts_fresh := Hcfr).
      + exact Hbb.
      + rewrite Hid. exact Hsrc.
      + exact Hsb.
      + exact Hph.
      + exact Hfrom.
      + exact IR.
      + exact IT.
      + destruct Hc as [Hc|Hc]; [left|right; exact Hc]. exact (proj1 (proj2 (Hen (eq_trans Hid Hc)))).
      + eapply xinv_fr; [|exact X]. intros k (Hk1 & Hk2 & Hk3). rewrite Hid in Hk1.
        split; [exact Hk1|]. split; [lia|exact Hk3].
      + destruct (RawIDOrd.eq_dec (blk_id bk) (init (df_instrs df))) as [E|E].
        * left. destruct (Hen E) as (-> & _ & ->). rewrite Hobjs, repeat_length. lia.
        * right. exact (Hnen E).
      + exact Hst.
      + apply Forall_forall. intros i Hi'. destruct (Hins i Hi') as (Hsi & Hdt & Hcl).
        eapply isim2_of_sup; eauto.
      + intros j2 s2 st2 r o J2 X2 IR2 IT2 C2 TR.
        destruct TR as [(dv & x & -> & -> & Hv & Hi) | (tb & x & -> & Hx & ->)].
        * cbn [tguard snd]. unfold brefines. rewrite bind_ret_l. cbn beta iota. apply ruttc_ret.
          constructor. exists dv. split; [reflexivity|]. exists j2, st2, x. split; [reflexivity|].
          split; [exact Hv|]. split; [exact Hi|].
          eapply xinv_fr; [|exact X2]. intros k (Hk & _); discriminate.
        * cbn [tguard snd]. destruct (mem_raw tb (succs bk)) eqn:Hmr; [|apply br_raise_l].
          unfold brefines. rewrite bind_ret_l. cbn beta iota. apply ruttc_ret. constructor.
          assert (Hne : raw_eqb tb (init (df_instrs df)) = false).
          { destruct (raw_eqb tb _) eqn:E; [|reflexivity]. apply raw_eqb_eq in E. subst tb.
            rewrite (Hnoinit bk Hbk) in Hmr. discriminate. }
          exists j2. cbn [fst snd]. rewrite Hne. split; [exact Hx|]. split; [exact Hsrc|].
          split; [exact IR2|]. split; [exact IT2|]. split; [right; exact C2|].
          eapply xinv_fr; [|exact X2]. intros k (Hk & _); discriminate. }
    (* epilogue *)
    intros [s' rv] o (j' & st' & x & -> & Hv & Hi & X'). cbn [fst snd] in *. cbn beta iota.
    destruct (x_frame X') as (fr & Hfs & Hfrm).
    apply br_lm_mem. intros [m4 []] H4. destruct (mexec_pop _ Hfs H4) as (F4 & M4 & P4). cbn [fst] in F4, M4, P4.
    eapply ruttc_eutt_l.
    { rewrite Hda. rewrite (run_mem_eutt _ (call_return_nil _ _ _ _ _)), bind_ret_l. reflexivity. }
    cbn beta iota. apply ruttc_ret.
    assert (Evm : forall dt, value_metadata_range None dt rv = rv) by (intros; destruct rv as [[]| |]; reflexivity).
    unfold cpost. cbn beta iota. cbn [fst snd]. rewrite Evm, of_to_sstate.
    assert (Hvt : vtyped t rv) by (eapply vtyped_same; [exact Hrt|exact Hi]).
    split; [|split; [exact Hvt|split; [|split; [|split; [|split]]]]].
    - eapply vrel_u64_int; [exact Hit|exact Hvt|exact Hv].
    - intros a b Ha.
      assert (Ha' : j' a = Some b) by (eapply (x_incl X'); exact Ha).
      assert (Hb : sp <= b) by (eapply (x_j0 X'); exact Ha).
      destruct (x_mem X' a Ha') as (mb0 & aid0 & Hr0 & HBL & Ho).
      assert (Hsub : forall k mb, read_byte_raw_mem (mem_of m4) k = Some (mb, aid0) ->
                       read_byte_raw_mem (mem_of (l_mem s')) k = Some (mb, aid0))
        by (intros k mb; rewrite M4; apply free_frame_sub).
      exists mb0, aid0. split; [|split].
      + rewrite M4, free_frame_out; [exact Hr0|]. intros p0 Hp0. eapply Hfrm; eauto.
      + intros k mb Hk. pose proof (Hsub k mb Hk) as Hk'.
        destruct (HBL k mb Hk') as [Hrg [Hac' (mb' & aid & Hrd & Hbits)]]. split; [exact Hrg|].
        split.
        * rewrite Hobjs, unmark_objs_acc, Hac'. unfold inrb.
          replace (b + (k - a) <? sp) with false by (symmetry; apply Z.ltb_ge; lia). now rewrite andb_false_r.
        * exists mb', aid. rewrite Hk' in Hrd. injection Hrd as <- <-. split; [exact Hk|].
          rewrite Hobjs, unmark_objs_byte. exact Hbits.
      + intros a' b' mb Hb' Hr'. apply (Ho a' b' mb); [eapply (x_incl X'); exact Hb'|exact (Hsub _ _ Hr')].
    - apply (@aids_step _ (l_mem s')); [left; exact P4| |exact (x_aids X')].
      intros k mb aid Hk. right. exists k, mb. unfold rdm in *. rewrite M4 in Hk. eapply free_frame_sub. exact Hk.
    - rewrite M4. apply free_frame_none. exact (x_zero X').
    - exact F4.
    - intros b. rewrite Hobjs, unmark_objs_acc, (x_acc X'). unfold cm1. rewrite Hobjs, mark_objs_acc.
      destruct (accessible cm b) eqn:Ea; rewrite ?orb_true_l, ?orb_false_l, ?andb_true_l.
      + specialize (Hacc b Ea). unfold inrb.
        replace (b <? sp) with false by (symmetry; apply Z.ltb_ge; lia). now rewrite andb_false_r.
      + destruct (inrb _ _ b); reflexivity.
  Qed.

  Lemma fun_sim2 t cc fv args m f ws cm sp :
    RC (LCall t cc fv args m) (CCall f ws cm sp) ->
    brefines RC RC' (fun a b => RC' (LCall t cc fv args m) a (CCall f ws cm sp) b)
      (lm_call g tbl (LCall t cc fv args m)) (sd_fun T e sdp f ws cm sp).
  Proof.
    intros [j0 Hpre].
    set (I := {j | cpre e tbl (funs_of p) (call_sites p) j (LCall t cc fv args m) (CCall f ws cm sp)}).
    unfold brefines.
    eapply ruttc_weaken with
      (RR := fun a b => forall i : I, cpost (proj1_sig i) (LCall t cc fv args m) a (CCall f ws cm sp) b);
      [intros ? ? H; exact H|intros ? ? H; exact H|intros ? ? ? ? H; exact H|intros ? ? ? ? ? ? H; exact H| |].
    - intros a b H. unfold RCq. intros j Hj. exact (H (exist _ j Hj)).
    - apply (ruttc_inter _ _ _ _ (fun (i : I) a b => cpost (proj1_sig i) (LCall t cc fv args m) a (CCall f ws cm sp) b)
               (fun A e => cl_dec e) (fun B e => cr_dec e) (exist _ j0 Hpre)).
      intros [j Hj]. apply fun_sim_j. exact Hj.
  Qed.
End FunSim.
