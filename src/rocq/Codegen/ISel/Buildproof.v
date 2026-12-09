(** * Correctness of [build]: the program.

    [lm_prog] runs VeLLVM's initialisation prefix [lm_init] under [bot_to_cg], then [mrec]s
    [lm_call] from the entry; [sd_prog] [mrec]s [sd_fun] from [CCall main].  The prefix emits
    only aborts, which the [build] link cuts, and terminates ([fin]); on success the global
    environment holds each defined function at a distinct, allocated, non-null address.  The
    two [mrec]s are related by [ruttc_mrec] with [RCp]/[RCq] ([BuildCall.v]) and the function
    layer. *)

From Stdlib Require Import ZArith List String Bool PArith Lia.
From Stdlib Require Import FSets.FMapPositive.
From Coinduction Require Import all.
From ITree Require Import ITree Eq Events.State Events.StateFacts InterpFacts HeterogeneousRelations.
From ExtLib Require Import Structures.Maps Structures.Monads.
From Vellvm Require Import
  Utils Syntax Params EOU VellvmIntegers Operations
  Semantics.LLVMEvents Semantics.DynamicValues Semantics.Attributes Semantics.MemoryBytes
  Semantics.Denotation Semantics.InterpretationStack Semantics.TopLevel
  Semantics.IntrinsicsDefinitions Semantics.Libraries
  Interfaces.Memory Implementations.Memory Handlers.
From Vellvm Require Import Numeric.Integers Utils.rutt_cutoff.
From Vellvm Require Theory.I2F.Refinement.
From Vellvm.Codegen Require Import Lib.Res Lib.Refine Sem.Events Sem.Word Sem.CMem Sem.FunSem
  IR.SDag IR.SDagSem Target.Desc Source.Supported Source.LMach Source.AdequacyDefs
  Source.AdequacyInit Correctness.TopDefs ISel.Build ISel.BuildOperand ISel.BuildBlock ISel.BuildMem
  ISel.BuildFrame ISel.BuildCall ISel.BuildFun ISel.BuildSide.
Import ListNotations ITreeNotations.
Local Open Scope itree_scope.

(** ** Terminating trees of aborts *)
Section Fin.
  Context {Pa : Params}.
  Existing Instance MemoryModelPrimitivesV.

  (** Every [CgE] event has an empty answer type: such a tree either returns or aborts. *)
  Definition fin {A} (Q : A -> Prop) (t : itree CgE A) : Prop :=
    (exists r, t ≈ Ret r /\ Q r) \/ (exists T (e : CgE T) k, t ≈ Vis e k).

  #[global] Instance fin_Proper {A} (Q : A -> Prop) : Proper (eutt Logic.eq ==> iff) (fin Q).
  Proof.
    intros t u E. unfold fin. split; (intros [(r & H & Hq) | (T & e & k & H)]; [left | right]).
    all: try (exists r; split; [|exact Hq]); try (exists T, e, k); rewrite <- H; [symmetry|..]; auto.
    all: now rewrite E.
  Qed.

  Lemma fin_ret {A} (Q : A -> Prop) r : Q r -> fin Q (Ret r).
  Proof. intros H. left. eauto. Qed.

  Lemma fin_vis {A T} (Q : A -> Prop) (e : CgE T) k : fin Q (Vis e k).
  Proof. right. eauto. Qed.

  Lemma fin_bind {A B} (P : A -> Prop) (Q : B -> Prop) t (k : A -> itree CgE B) :
    fin P t -> (forall a, P a -> fin Q (k a)) -> fin Q (ITree.bind t k).
  Proof.
    intros [(r & E & Hr) | (T & e & k' & E)] H; rewrite E.
    - rewrite Eqit.bind_ret_l. auto.
    - rewrite Eqit.bind_vis. apply fin_vis.
  Qed.

  (** A terminating prefix of aborts, against any target, when every left event is cut. *)
  Lemma fin_ruttc {A R1 R2} cr (RE : prerel CgE CgE) RA (RR : R1 -> R2 -> Prop) (Q : A -> Prop) t k u :
    fin Q t -> (forall a, Q a -> ruttc TT1 cr RE RA RR (k a) u) ->
    ruttc TT1 cr RE RA RR (ITree.bind t k) u.
  Proof.
    intros [(r & E & Hr) | (T & e & k' & E)] H.
    - eapply ruttc_eutt_l; [rewrite E, Eqit.bind_ret_l; reflexivity|]. auto.
    - eapply ruttc_eutt_l; [rewrite E, Eqit.bind_vis; reflexivity|].
      step. cbn. now apply EqCutL.
  Qed.

  (** *** On [MCFGbot], through [bot_to_cg] *)
  Definition fsafe {A} (Q : A -> Prop) (X : MCFGbot A) : Prop := fin Q (interp bot_to_cg X).

  #[global] Instance fsafe_Proper {A} (Q : A -> Prop) : Proper (eutt Logic.eq ==> iff) (fsafe Q).
  Proof. intros X Y E. unfold fsafe. now rewrite E. Qed.

  Lemma fsafe_ret {A} (Q : A -> Prop) a : Q a -> fsafe Q (Ret a).
  Proof. intros H. unfold fsafe. rewrite interp_ret. now apply fin_ret. Qed.

  Lemma fsafe_bind {A B} (P : A -> Prop) (Q : B -> Prop) X k :
    fsafe P X -> (forall a, P a -> fsafe Q (k a)) -> fsafe Q (X >>= k).
  Proof. unfold fsafe. intros H1 H2. rewrite interp_bind. eapply fin_bind; eauto. Qed.

  Lemma fsafe_abort {A B} (Q : B -> Prop) (e : MCFGEbot A) (k : A -> MCFGbot B) (e' : CgE A) :
    bot_to_cg e = trigger e' -> fsafe Q (Vis e k).
  Proof.
    intros He. unfold fsafe. rewrite interp_vis, He. unfold trigger. rewrite Eqit.bind_vis. apply fin_vis.
  Qed.

  Lemma fsafe_raise {A B} (Q : B -> Prop) msg (k : A -> MCFGbot B) : fsafe Q (raise msg >>= k).
  Proof.
    unfold raise, trigger_cast', trigger. rewrite !Eqit.bind_bind, Eqit.bind_vis.
    eapply fsafe_abort. reflexivity.
  Qed.

  Lemma fsafe_mem {T} (x : memM T) σ : fsafe (fun r => mexec x σ = Some r) (memM_interp (E := MCFGEbot) x σ).
  Proof.
    revert σ; induction x as [x | msg | msg | msg | k IH | σ' k IH | c k IH]; intros σ; cbn [memM_interp mexec].
    - now apply fsafe_ret.
    - unfold raiseOOM, trigger_cast', trigger. rewrite Eqit.bind_vis. eapply fsafe_abort. reflexivity.
    - unfold raiseUB, trigger_cast', trigger. rewrite Eqit.bind_vis. eapply fsafe_abort. reflexivity.
    - unfold raise, trigger_cast', trigger. rewrite Eqit.bind_vis. eapply fsafe_abort. reflexivity.
    - apply IH.
    - apply IH.
    - destruct c; cbn; try apply IH.
      unfold fresh_provenance. cbn. rewrite Eqit.bind_ret_l. apply IH.
  Qed.

  (** *** On [MCFGtop], through [interp_mcfg] *)
  Definition hfsafe {A} (Q : FusedS * A -> Prop) (X : MCFGtop A) (s : FusedS) : Prop :=
    fsafe Q (interp_mcfg X s).

  #[global] Instance hfsafe_Proper {A} (Q : FusedS * A -> Prop) : Proper (eutt Logic.eq ==> Logic.eq ==> iff) (hfsafe Q).
  Proof. intros X Y E s ? <-. unfold hfsafe, interp_mcfg, interp_intrinsics. now rewrite E. Qed.

  Lemma hfsafe_ret {A} (Q : FusedS * A -> Prop) a s : Q (s, a) -> hfsafe Q (Ret a) s.
  Proof.
    intros H. unfold hfsafe, interp_mcfg, interp_intrinsics. rewrite interp_ret, interp_state_ret.
    now apply fsafe_ret.
  Qed.

  Lemma hfsafe_bind {A B} (P : FusedS * A -> Prop) (Q : FusedS * B -> Prop) X k s :
    hfsafe P X s -> (forall s' a, P (s', a) -> hfsafe Q (k a) s') -> hfsafe Q (X >>= k) s.
  Proof.
    unfold hfsafe. intros H1 H2. rewrite interp_mcfg_bind. eapply fsafe_bind; [apply H1 |].
    intros [s' a] Ha. now apply H2.
  Qed.

  Lemma hfsafe_raise {A} (Q : FusedS * A -> Prop) msg s : hfsafe Q (raise msg) s.
  Proof.
    unfold hfsafe, raise, trigger_cast', trigger.
    change (interp_mcfg ?X s) with (interp_state interp_vellvm_h (interp ih X) s).
    rewrite interp_bind, interp_vis, interp_state_bind, interp_state_bind. cbn.
    unfold F_trigger, trigger. rewrite interp_state_vis. vh. cbn. unfold trigger.
    rewrite !Eqit.bind_bind, Eqit.bind_vis. eapply fsafe_abort. reflexivity.
  Qed.

  Lemma hfsafe_raise_bind {A B} (Q : FusedS * B -> Prop) msg (k : A -> MCFGtop B) s :
    hfsafe Q (raise msg >>= k) s.
  Proof. eapply hfsafe_bind with (P := fun _ => False); [apply hfsafe_raise | contradiction]. Qed.

  Lemma hfsafe_gread Q x s : (forall v, RM.find x (snd (snd s)) = Some v -> Q (s, v)) -> hfsafe Q (gread x) s.
  Proof.
    intros H. unfold hfsafe, gread, trigger. rewrite interp_mcfg_ev by reflexivity.
    destruct s as [m [ls g]]. vh. cbn. unfold handle_global_debug. cbn.
    destruct (RM.find x g) eqn:E; cbn.
    - rewrite !Eqit.bind_ret_l. cbn. apply fsafe_ret. now apply H.
    - rewrite !Eqit.bind_bind. apply fsafe_raise.
  Qed.

  Lemma hfsafe_gwrite Q x v s :
    Q ((fst s, (fst (snd s), Maps.add x v (snd (snd s)))), tt) -> hfsafe Q (gwrite x v) s.
  Proof.
    intros H. unfold hfsafe, gwrite, trigger. rewrite interp_mcfg_ev by reflexivity.
    destruct s as [m [ls g]]. vh. cbn. unfold handle_global_debug. cbn.
    rewrite !Eqit.bind_ret_l. cbn. now apply fsafe_ret.
  Qed.

  Lemma hfsafe_alloca Q t n a s :
    (forall r, mexec (handle_memoryM (Alloca t n a)) (fst s) = Some r -> Q ((fst r, snd s), snd r)) ->
    hfsafe Q (alloca t n a) s.
  Proof.
    intros H. unfold hfsafe, alloca, trigger. rewrite interp_mcfg_ev by reflexivity.
    destruct s as [m rest]. vh. cbn. unfold handle_memory.
    eapply fsafe_bind; [apply fsafe_mem |]. intros [m' v] Hm. apply fsafe_ret. exact (H _ Hm).
  Qed.
End Fin.

(** ** The prefix: globals are distinct, allocated, non-null addresses *)
Section Init.
  Context {Pa : Params}.
  Existing Instance MemoryModelPrimitivesV.
  Hypothesis sz_b8 : alloc_size_dtyp (DTYPE_B 8) = 1%N.
  Hypothesis sz_ptr : store_size_dtyp (DTYPE_Base DTYPE_Pointer) = 8%N.

  Lemma pad_to_ge al n : (n <= pad_to al n)%N.
  Proof. unfold pad_to. lia. Qed.

  Lemma nkwa_gt {A} (m : IntMap A) al a : IM.In a m -> (a < next_key_with_alignment m al)%Z.
  Proof.
    intros H. pose proof (next_key_correct m a H) as Hn. unfold IntMaps.next_key in Hn.
    unfold next_key_with_alignment.
    destruct (IM_greatest_key m) as [k|] eqn:E.
    - pose proof (pad_to_ge al (1 + Z.to_N k)) as P. apply N2Z.inj_le in P.
      rewrite N2Z.inj_add in P. destruct (Z.le_gt_cases 0 k).
      + rewrite Z2N.id in P by lia. lia.
      + lia.
    - apply IM_greatest_key_none in E. destruct H as [v Hv]. now apply E in Hv.
  Qed.

  Lemma nkwa_pos {A} (m : IntMap A) al : (0 < next_key_with_alignment m al)%Z.
  Proof.
    unfold next_key_with_alignment.
    destruct (IM_greatest_key m); [pose proof (pad_to_ge al (1 + Z.to_N z)) as P | pose proof (pad_to_ge al 1) as P];
      apply N2Z.inj_le in P; rewrite ?N2Z.inj_add in P; lia.
  Qed.

  (** Every global is an allocated, non-null pointer; distinct names, distinct addresses; every
      allocated byte carries the id of an allocation made so far. *)
  Definition ginv (s : FusedS) : Prop :=
    rdm (fst s) 0 = None /\
    (forall f v, RM.find f (snd (snd s)) = Some v ->
       exists a, v = DVALUE_Base (DVALUE_Pointer a) /\ rdm (fst s) (ptr_to_int a) <> None) /\
    (forall f f' a a', RM.find f (snd (snd s)) = Some (DVALUE_Base (DVALUE_Pointer a)) ->
       RM.find f' (snd (snd s)) = Some (DVALUE_Base (DVALUE_Pointer a')) -> ptr_to_int a = ptr_to_int a' -> f = f') /\
    aids_ok (fst s).

  Lemma rdm_in σ k : rdm σ k <> None -> IM.In k (mem_of σ).
  Proof. unfold rdm, read_byte_raw_mem. intros H. apply IP.F.in_find_iff. exact H. Qed.

  (** One allocation: a fresh non-null address above every allocated byte, now allocated. *)
  Definition fresh (s0 : FusedS) (sx : FusedS * dvalue) : Prop :=
    snd (fst sx) = snd s0 /\ exists a, snd sx = DVALUE_Base (DVALUE_Pointer a) /\
      (0 < ptr_to_int a)%Z /\ (forall k, rdm (fst s0) k <> None -> (k < ptr_to_int a)%Z) /\
      rdm (fst (fst sx)) (ptr_to_int a) <> None /\
      (forall k, rdm (fst s0) k <> None -> rdm (fst (fst sx)) k <> None) /\
      rdm (fst (fst sx)) 0 = rdm (fst s0) 0 /\
      (aids_ok (fst s0) -> aids_ok (fst (fst sx))).

  Lemma hfsafe_alloca_ptr s : hfsafe (fresh s) (alloca (DTYPE_Base DTYPE_Pointer) 1 None) s.
  Proof.
    apply hfsafe_alloca. intros r Hr.
    destruct (mexec_alloca (n := 8%nat) sz_b8 (DTYPE_Base DTYPE_Pointer) None (fst s) ltac:(cbn; tauto) sz_ptr
                ltac:(reflexivity) Hr) as (p & al' & ptrs & Hp & Ha & _ & Hst & Hrd & _ & _).
    change (Z.of_nat 8) with 8%Z in Hrd.
    split; [reflexivity|]. exists p. cbn [fst snd]. split; [exact Hp|].
    pose proof (nkwa_pos (mem_of (fst s)) al') as Hpos. rewrite <- Ha in Hpos.
    assert (Hlt : forall k, rdm (fst s) k <> None -> (k < ptr_to_int p)%Z).
    { intros k Hk. rewrite Ha. apply nkwa_gt, rdm_in, Hk. }
    split; [exact Hpos|]. split; [exact Hlt|]. split; [|split; [|split]].
    - rewrite Hrd. replace ((ptr_to_int p <=? ptr_to_int p)%Z && (ptr_to_int p <? ptr_to_int p + 8)%Z) with true
        by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia). discriminate.
    - intros k Hk. rewrite Hrd. pose proof (Hlt k Hk).
      replace ((ptr_to_int p <=? k)%Z && _) with false by (symmetry; apply andb_false_iff; left; apply Z.leb_gt; lia).
      exact Hk.
    - rewrite Hrd. replace ((ptr_to_int p <=? 0)%Z && _) with false by (symmetry; apply andb_false_iff; left; apply Z.leb_gt; lia).
      reflexivity.
    - intros HA. eapply aids_step; [right; exact Hst| |exact HA].
      intros k mb aid Hk. change (rdm (fst r) k = Some (mb, aid)) in Hk. rewrite Hrd in Hk.
      destruct (_ && _); [injection Hk as _ <-; left; rewrite Hst; reflexivity|].
      right. eauto.
  Qed.

  Lemma hfsafe_alloc_decls' N ds s : ginv s -> dom_in (snd (snd s)) N -> incl (map dc_name ds) N ->
    hfsafe (fun sx => ginv (fst sx) /\ dom_in (snd (snd (fst sx))) N) (allocate_declarations ds) s.
  Proof.
    revert s; induction ds as [| d ds IH]; intros s Hg Hd Hi; unfold allocate_declarations; cbn [loop_monad].
    - now apply hfsafe_ret.
    - eapply hfsafe_bind with (P := fun sx => ginv (fst sx) /\ dom_in (snd (snd (fst sx))) N).
      + unfold allocate_declaration. destruct (is_intrinsic _); [now apply hfsafe_ret |].
        eapply hfsafe_bind; [apply hfsafe_alloca_ptr |].
        intros s' v (Hs & a & Hv & Hpos & Hlt & Ha & Hold & H0 & HA). cbn [snd] in Hv. subst v. apply hfsafe_gwrite.
        destruct Hg as (G0 & G1 & G2 & G3). cbn [fst snd] in *. rewrite Hs.
        split; [split; [|split; [|split]]|].
        * cbn [fst]. rewrite H0. exact G0.
        * intros f w. cbn -[RM.find RM.add]. rewrite RMF.F.add_o. destruct RawIDOrd.eq_dec as [_ | _].
          -- intros [= <-]. eauto.
          -- intros Hw. destruct (G1 f w Hw) as (b & -> & Hb). eauto.
        * intros f f' b b'. cbn -[RM.find RM.add]. rewrite !RMF.F.add_o.
          destruct (RawIDOrd.eq_dec (dc_name d) f) as [<- | Hf];
            destruct (RawIDOrd.eq_dec (dc_name d) f') as [<- | Hf']; auto.
          -- intros [= <-] Hb' E. destruct (G1 _ _ Hb') as (c & [= <-] & Hc). apply Hlt in Hc. lia.
          -- intros Hb [= <-] E. destruct (G1 _ _ Hb) as (c & [= <-] & Hc). apply Hlt in Hc. lia.
          -- apply G2.
        * exact (HA G3).
        * intros f w. cbn -[RM.find RM.add] in *. rewrite RMF.F.add_o.
          destruct RawIDOrd.eq_dec as [<- | _].
          -- intros _. apply Hi. now left.
          -- apply Hd.
      + intros s' u [Hg' Hd']. apply IH; auto. intros f Hf. apply Hi. now right.
  Qed.

  Lemma hfsafe_build p s : supported p = true -> snd (snd s) = Maps.empty -> rdm (fst s) 0 = None -> aids_ok (fst s) ->
    hfsafe (fun sx => ginv (fst sx) /\ dom_in (snd (snd (fst sx))) (dnames p)) (build_global_environment p) s.
  Proof.
    intros Hs Hg H0 HA. apply supported_globals in Hs as (Hgl & Hd & Hb).
    unfold build_global_environment. rewrite Hgl, Hd, Hb. cbn.
    eapply hfsafe_bind; [apply hfsafe_alloc_decls' |].
    - split; [exact H0|]. rewrite Hg. split; [|split; [|exact HA]];
        intros f; cbn -[RM.find RM.empty]; intros ?; rewrite RMF.F.empty_o; discriminate.
    - rewrite Hg. intros f v. cbn -[RM.find RM.empty]. now rewrite RMF.F.empty_o.
    - unfold dnames. rewrite map_map. apply incl_refl.
    - intros s' u H. cbn. rewrite !Eqit.bind_ret_l. now apply hfsafe_ret.
  Qed.

  Lemma hfsafe_aof l s :
    hfsafe (fun '(s', r) => s' = s /\ map snd r = l /\ at_addr (snd (snd s)) r) (map_monad aof l) s.
  Proof.
    induction l as [| df l IH]; cbn [map_monad].
    - apply hfsafe_ret. repeat split; auto. intros ? ? [].
    - eapply hfsafe_bind with (P := fun '(s', r) => s' = s /\ snd r = df /\ at_addr (snd (snd s)) [r]).
      + unfold aof, address_one_function. cbn. rewrite Eqit.bind_bind.
        eapply hfsafe_bind; [apply hfsafe_gread with (Q := fun '(s', v) => s' = s /\ RM.find (dc_name (df_prototype df)) (snd (snd s)) = Some v); auto |].
        intros s' v [-> Hv].
        destruct v; cbn; try apply hfsafe_raise_bind;
          match goal with |- context [match ?b with _ => _ end] => destruct b end; cbn; try apply hfsafe_raise_bind.
        rewrite Eqit.bind_ret_l. apply hfsafe_ret. repeat split.
        intros z df' [[= <- <-] | []]. eauto.
      + intros s' [z df'] (-> & Hdf & Ha). cbn in Hdf. subst df'.
        eapply hfsafe_bind; [apply IH |]. intros s' r (-> & Hr & Hr').
        apply hfsafe_ret. repeat split; cbn; [now f_equal |].
        intros z' df' [E | Hin]; [apply Ha; now left | now apply Hr'].
  Qed.

  Lemma hfsafe_init p entry s : supported p = true -> snd (snd s) = Maps.empty -> rdm (fst s) 0 = None ->
    aids_ok (fst s) ->
    hfsafe (fun sx => Qinit p entry sx /\ ginv (fst sx)) (lm_init p entry) s.
  Proof.
    intros Hs Hg H0 HA. pose proof (supported_globals p Hs) as (_ & Hd & _). unfold lm_init.
    eapply hfsafe_bind; [now apply hfsafe_build |]. intros s1 u [Hgi Hdom].
    eapply hfsafe_bind; [apply hfsafe_aof |]. intros s2 defns (-> & Hm & Ha).
    rewrite Hd. cbn. rewrite Eqit.bind_ret_l.
    eapply hfsafe_bind; [apply hfsafe_gread with (Q := fun '(s', v) => s' = s1 /\ RM.find entry (snd (snd s1)) = Some v); auto |].
    intros s' addr [-> He]. apply hfsafe_ret. cbn. auto.
  Qed.
End Init.

(** ** What the prefix gives the function layer *)
Section Table.
  Context {Pa : Params}.
  Existing Instance MemoryModelPrimitivesV.

  Lemma nodup_map_in {A B} (h : A -> B) l x y : NoDup (map h l) -> In x l -> In y l -> h x = h y -> x = y.
  Proof.
    induction l as [|a l IH]; cbn; intros N Hx Hy E; [contradiction|]. inversion N as [|? ? Ha N']; subst.
    destruct Hx as [<-|Hx], Hy as [<-|Hy]; auto.
    - exfalso. apply Ha. rewrite E. now apply in_map.
    - exfalso. apply Ha. rewrite <- E. now apply in_map.
  Qed.

  Context (p : CFG.mcfg dtyp) (entry : function_id) (s : FusedS)
    (defns : list (Z * definition dtyp (cfg dtyp))) (addr : dvalue).
  Hypothesis HQ : Qinit p entry (s, (defns, addr)).
  Hypothesis HG : ginv s.

  Lemma lookup_name f fv df : RM.find f (snd (snd s)) = Some fv ->
    lm_lookup fv (IP.of_list defns) = Some df -> dc_name (df_prototype df) = f.
  Proof.
    intros Hf Hl. destruct HG as (_ & G1 & G2 & _). destruct (G1 _ _ Hf) as (a & -> & _).
    cbn in Hl. apply lookup_of_list_in in Hl.
    destruct HQ as (_ & Ha & _). destruct (Ha _ _ Hl) as (a' & Hf' & E).
    exact (G2 _ _ _ _ Hf' Hf E).
  Qed.

  Lemma table_g : supported p = true ->
    forall f fn n, lookup_raw f (funs_of p) = Some fn -> arity_of (defs_of p) f = Some n ->
    exists fv, Maps.lookup f (snd (snd s)) = Some fv /\
      forall df, lm_lookup fv (IP.of_list defns) = Some df -> dc_name (df_prototype df) = f /\ List.length (df_args df) = n /\
        find_ty (rets_of p) f = Some (ret_ty df).
  Proof.
    intros Hs f fn n _ Hn. destruct (arity_of_def _ _ _ Hn) as (df0 & Hin & Hname & Hlen).
    pose proof HQ as (Hm & Ha & _).
    rewrite <- Hm in Hin. apply in_map_iff in Hin as ([z df0'] & E & Hin). cbn in E. subst df0'.
    destruct (Ha _ _ Hin) as (a & Hf & _). rewrite Hname in Hf.
    exists (DVALUE_Base (DVALUE_Pointer a)). split; [exact Hf|].
    intros df Hl. assert (En : dc_name (df_prototype df) = f) by (eapply lookup_name; eauto). split; [exact En|].
    assert (Hd : In df (m_definitions p)) by (eapply lm_lookup_in; eauto).
    split; [|rewrite <- En; now apply rets_of_def].
    enough (df = df0) as -> by exact Hlen.
    apply (nodup_map_in (fun d => dc_name (df_prototype d)) (m_definitions p)); auto.
    - now apply names_nodup.
    - rewrite <- Hm. now apply (in_map snd) in Hin.
    - cbn. congruence.
  Qed.
End Table.

Lemma int_ops_int t es y u : In (y, u) (int_ops t es) -> is_int u = true.
Proof.
  unfold int_ops. destruct (is_int t) eqn:E; [|intros []]. intros H. apply in_flat_map in H as (e & _ & H).
  repeat match type of H with In _ (match ?x with _ => _ end) => destruct x end;
    try contradiction; destruct H as [H|[]]; injection H as _ <-; exact E.
Qed.

Lemma int_uses_int c y u : In (y, u) (int_uses c) -> is_int u = true.
Proof.
  unfold int_uses. intros H. apply in_flat_map in H as (b & _ & H).
  apply in_app_or in H as [H|H]; [|apply in_app_or in H as [H|H]].
  - apply in_flat_map in H as ([[x [fl t args]] md] & _ & H). eapply int_ops_int; eauto.
  - apply in_flat_map in H as ([[iid i] md] & _ & H).
    repeat match type of H with In _ (match ?x with _ => _ end) => destruct x end;
      try contradiction; try (eapply int_ops_int; eassumption).
    apply in_flat_map in H as ([[t e] attrs] & _ & H). eapply int_ops_int; eauto.
  - repeat match type of H with In _ (match ?x with _ => _ end) => destruct x end;
      try contradiction; eapply int_ops_int; eassumption.
Qed.

(** Call-site parameter types are words. *)
Lemma param_word {opc} p sdp nm f k t : @build opc p = OK (sdp, nm) ->
  nth_error (param_tys (call_sites p) f) k = Some t -> is_word t = true.
Proof.
  intros Hb Ht. destruct (build_ok_funs _ _ _ Hb) as [Hs Hfun].
  unfold param_tys in Ht. destruct (find _ _) as [[f' ts]|] eqn:Hf; [|destruct k; discriminate].
  apply find_some in Hf as [Hin _]. unfold call_sites in Hin. apply in_app_or in Hin as [Hin|Hin].
  2:{ apply in_map_iff in Hin as (d & E & _). injection E as _ <-. unfold infer_tys in Ht. cbv zeta in Ht.
      apply nth_error_In, in_map_iff in Ht as (x & <- & _).
      destruct (find_ty _ x) as [t|] eqn:E; [|reflexivity]. rewrite find_ty_lookup in E. apply lookup_raw_in in E.
      unfold is_word. now rewrite (int_uses_int _ _ _ E). }
  unfold real_sites in Hin.
  apply in_flat_map in Hin as (d & Hd & Hin). apply in_flat_map in Hin as (b & Hbk & Hin).
  apply in_flat_map in Hin as ([[iid ins] md] & Hi & Hin).
  destruct (Hfun d Hd) as (fn & sf & nms & _ & _ & Hbf).
  destruct (build_sup _ _ _ _ Hs Hd Hbf b Hbk) as [_ Hsup].
  destruct (Hsup _ Hi) as [Hsi _]. clear Hsup.
  destruct ins; try contradiction. destruct fn0 as [tc fe].
  destruct fe; try contradiction. destruct id; try contradiction.
  destruct Hin as [E|[]]. injection E as <- <-.
  assert (Hsi' : sup_instr (defs_of p) (rets_of p) (lty_of p d) (raw_eqb (blk_id b) (init (df_instrs d)))
                   (IVoid 0%Z, INSTR_Call (tc, EXP_Ident (ID_Global id)) args anns obs, md) = true)
    by (destruct iid; exact Hsi). clear Hsi.
  destruct obs; [|discriminate]. cbn in Hsi'. repeat rewrite andb_true_iff in Hsi'.
  destruct Hsi' as [[_ Hargs] _].
  apply nth_error_In in Ht. apply in_map_iff in Ht as ([[ta ea] attrs] & <- & Hin).
  rewrite forallb_forall in Hargs. specialize (Hargs _ Hin). cbn in Hargs.
  now repeat rewrite andb_true_iff in Hargs.
Qed.

(** The entry function has at most 8 parameters, hence at most 8 arguments. *)
Lemma entry_len8 {A} p entry main (args : list A) : supported p = true -> fname_of p entry = Some main ->
  entry_arity_ok p entry args = true -> (List.length args <= 8)%nat.
Proof.
  intros Hs Hm Har. destruct (fname_of_def _ _ _ Hm) as (df & Hdf & En).
  rewrite <- (entry_arity_ok_sound p args Har df Hdf En). exact (supported_args8 p df Hs Hdf).
Qed.

(** ** The entry arguments *)
Section Args.
  Context {Pa : Params}.

  Lemma ion_cases a : int_or_null a ->
    (exists w (x : @bit_int w), a = (DTYPE_Base (DTYPE_I w), DVALUE_Base (DVALUE_I w x)) /\ In w [8; 16; 32; 64]%positive) \/
    (exists q, a = (DTYPE_Base DTYPE_Pointer, DVALUE_Base (DVALUE_Pointer q)) /\ ptr_to_int q = 0%Z).
  Proof.
    destruct a as [ta va]. unfold int_or_null. intros H.
    repeat (match goal with H : context [match ?x with _ => _ end] |- _ => destruct x; try contradiction end).
    all: first [destruct H as [-> Hw]; left; do 2 eexists; split; [reflexivity|exact Hw]
               | right; eexists; split; [reflexivity|assumption]].
  Qed.

  Lemma ion_typed a : int_or_null a ->
    pv (snd a) /\ forall t, is_int t = true -> same_ty t (fst a) = true -> vtyped t (snd a).
  Proof.
    intros H. destruct (ion_cases a H) as [(w & x & -> & Hw) | (q & -> & Hq)]; cbn [fst snd]; split.
    - exact Hw.
    - intros t _ Hs. eapply vtyped_same; [exact Hs|].
      destruct Hw as [<-|[<-|[<-|[<-|[]]]]]; reflexivity.
    - now left.
    - intros t Ht Hs. unfold is_int in Ht. unfold same_ty in Hs.
      destruct (int_bits t); discriminate.
  Qed.

  Lemma ion_vrel a : int_or_null a -> vrel (fun _ => Datatypes.None) (snd a) (unsigned (arg_word a)).
  Proof.
    intros H. destruct (ion_cases a H) as [(w & x & -> & Hw) | (q & -> & Hq)]; cbn [snd arg_word vrel].
    - change (repr (unsigned x)) with (u64 (unsigned x)). pose proof (unsigned_range_w x).
      assert (2 ^ Zpos w <= 2 ^ 64)%Z by (apply Z.pow_le_mono_r; [lia|]; destruct Hw as [<-|[<-|[<-|[<-|[]]]]]; lia).
      rewrite u64_small by lia. reflexivity.
    - unfold pimg. rewrite Hq. reflexivity.
  Qed.
End Args.

(** ** The program *)
Section Prog.
  Context {Pa : Params}.
  Existing Instance MemoryModelPrimitivesV.
  Hypothesis sz_b8 : alloc_size_dtyp (DTYPE_B 8) = 1%N.
  Hypothesis sz_int : forall t w, int_bits t = Some w -> store_size_dtyp t = Z.to_N (w / 8).
  Hypothesis sz_ptr : store_size_dtyp (DTYPE_Base DTYPE_Pointer) = 8%N.
  Hypothesis sz_empty : store_size_dtyp (DTYPE_Struct true []) = 0%N.
  Hypothesis prov_single : forall pr pr' : provenance,
    access_allowed (provenance_to_prov pr) (provenance_to_allocation_id pr') = true -> pr = pr'.
  Context (T : TargetData).

  Theorem build_correct (e : env) p entry rt args sdp nm main :
    @build (opc T) p = OK (sdp, nm) -> fname_of p entry = Some main ->
    Forall int_or_null args ->
    entry_arity_ok p entry args = true -> entry_tys_ok p entry args = true -> entry_ret_ok p entry rt = true ->
    (0 <= stk_limit e <= stk_top e)%Z -> (stk_top e <= @max_unsigned 64)%Z ->
    (forall fn f, PositiveMap.find fn sdp = Some f -> (0 <= objs_size (sf_objs f) <= fsz e fn)%Z) ->
    ruttc (@TT1 CgE) cut_oom FF4 FF6
      (fun (x : dvalue * state) (y : i64 * cmem) => vrel_ret (fst x) (unsigned (fst y)))
      (lm_prog rt p entry args)
      (sd_prog T e sdp _ (CCall main (map arg_word args) cmem_empty (stk_top e))).
  Proof.
    intros Hb Hm Hargs Har Hty Hret [Hlim Hlt] Htop Hfsz.
    destruct (entry_ret_ok_sound _ _ _ Hret) as [Hri Hrd].
    destruct (build_ok_funs _ _ _ Hb) as [Hs _].
    unfold lm_prog.
    eapply fin_ruttc with (Q := fun sx => Qinit p entry sx /\ ginv (fst sx)).
    { apply hfsafe_init; auto. intros k mb aid Hk. discriminate Hk. }
    intros [[m [ls g]] [defns addr]] [HQ HG]. cbn beta iota.
    set (tbl := IP.of_list defns).
    set (j0 := fun _ : Z => @Datatypes.None Z).
    assert (Hpre : cpre e tbl (funs_of p) (call_sites p) j0 (LCall rt CC_Ccc addr args m)
                     (CCall main (map arg_word args) cmem_empty (stk_top e))).
    { pose proof HQ as (_ & _ & He & _). cbn [snd] in He.
      unfold cpre. split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]].
      - intros df Hl.
        assert (En : dc_name (df_prototype df) = entry) by (eapply lookup_name; eauto).
        assert (Hd : In df (m_definitions p)) by (eapply lm_lookup_in; eauto).
        unfold callee_ok. rewrite En. split; [exact Hm|]. split; [eapply entry_arity_ok_sound; eauto|].
        split; [|split; [exact Hri|exact (Hrd df Hd En)]].
        intros k t a Hk Ha.
        assert (Hw : is_word t = true) by (eapply param_word; eauto).
        assert (Hio : int_or_null a) by (rewrite Forall_forall in Hargs; eapply Hargs, nth_error_In; eauto).
        destruct (ion_typed a Hio) as [Hpv Hint].
        unfold is_word in Hw. apply orb_true_iff in Hw as [Hw|Hw].
        + apply Hint; [exact Hw|]. eapply entry_tys_ok_sound; eauto.
        + apply is_ptr_eq in Hw. subst t. exact Hpv.
      - clear -Hargs. induction Hargs; constructor; auto. now apply ion_vrel.
      - intros a b Hj. discriminate.
      - intros a a' b b' Hj. discriminate.
      - exact (proj2 (proj2 (proj2 HG))).
      - intros a b Hj. discriminate.
      - exact (proj1 HG).
      - intros b Hb'. unfold accessible in Hb'. cbn in Hb'. destruct (zkey b); discriminate.
      - lia. }
    eapply ruttc_eutt_r; [apply eq_sub_eutt, Eqit.bind_ret_r|].
    eapply ruttc_bind.
    - unfold sd_prog, link.
      apply (ruttc_mrec (@TT1 CgE) cut_oom FF4 FF6 (RCp e tbl (funs_of p) (call_sites p)) (RCq e tbl (funs_of p) (call_sites p))).
      + intros A B [t cc fv vs mm] [f ws cm sp] Hc.
        assert (Htbl : forall fv' df, lm_lookup fv' tbl = Some df -> In df (m_definitions p))
          by (intros fv' df; eapply lm_lookup_in; eauto).
        pose proof (table_g HQ HG Hs) as Hg.
        eapply fun_sim2; eauto.
      + exists j0. exact Hpre.
    - intros [v sm] [w cm'] Hq. apply ruttc_ret. cbn.
      destruct (Hq j0 Hpre) as (Hv & Hi & _).
      unfold is_int in Hri. destruct (int_bits rt) as [zr|] eqn:Hb0; [|discriminate].
      pose proof Hb0 as Hb1. apply int_bits_eq in Hb1 as (wr & _ & -> & _). apply (vtyped_int _ _ Hb0) in Hi.
      destruct v as [[]| |]; cbn in Hv, Hi |- *; tauto.
  Qed.
End Prog.
