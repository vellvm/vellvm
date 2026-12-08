(** * [Source/Adequacy.v], the initialisation prefix.

    [denote_vellvm] starts with [build_global_environment], the addresses of
    the definitions and of the library functions, and [gread entry]; [lm_prog]
    runs the same prefix ([lm_init]) under [bot_to_cg].  The prefix emits only
    aborts, so the two agree ([hsafe]); on success the global environment
    holds exactly the defined functions, each at the address the table
    records, which gives [callee_ok] for every defined name. *)

From Stdlib Require Import ZArith List String Program Bool.
From Coinduction Require Import all.
From ITree Require Import ITree Eq Events.State Events.StateFacts InterpFacts TranslateFacts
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
  Source.Supported Source.AdequacyDefs Source.AdequacyExp.
Import ListNotations ITreeNotations.
Local Open Scope itree_scope.

(** ** What [supported] says about the module's globals *)
Section Sup.
  Lemma flat_map_nil {A B} (f : A -> list B) l : (forall x, In x l -> f x = []) -> flat_map f l = [].
  Proof. induction l; cbn; intros H; auto. rewrite H by auto. apply IHl. auto. Qed.

  Lemma op_is_nba lty t e : op_is lty t e = true -> exp_block_addresses e = [].
  Proof. destruct e; cbn; intros H; try discriminate; reflexivity. Qed.

  Ltac nba := repeat match goal with
    | H : (_ && _) = true |- _ => apply andb_prop in H; destruct H
    | H : op_is _ _ ?e = true |- _ => rewrite (op_is_nba _ _ _ H); clear H
    end.

  Lemma sup_instr_nba defs lty entry i :
    sup_instr defs lty entry i = true -> (let '(_, i, _) := i in instr_block_addresses i) = [].
  Proof.
    destruct i as [[[x | x] ins] md]; destruct ins; cbn; intros H; try discriminate; try reflexivity;
      repeat match goal with
      | H : match ?x with _ => _ end = true |- _ => destruct x; try discriminate
      | |- match ?x with _ => _ end = _ => destruct x
      end; cbn; nba; cbn; rewrite ?app_nil_r; auto;
      try (apply flat_map_nil; intros [? ?] Hin; apply in_map_iff in Hin as [[[? ?] ?] [<- Hin]];
           match goal with H : forallb _ _ = true |- _ => rewrite forallb_forall in H; specialize (H _ Hin) end;
           cbn in *; nba; auto).
  Qed.

  Lemma sup_term_nba lty bids t : sup_term lty bids t = true -> term_block_addresses t = [].
  Proof.
    destruct t as [[? ?] | | [? ?] ? ? | | | | | | ]; cbn; intros H; try discriminate; try reflexivity;
      cbn; nba; cbn; reflexivity.
  Qed.

  Lemma sup_cfg_nba defs ptys args c : sup_cfg defs ptys args c = true -> flat_map (@block_block_addresses dtyp) (blks c) = [].
  Proof.
    unfold sup_cfg. intros H. apply andb_prop in H as [_ H]. rewrite forallb_forall in H.
    apply flat_map_nil. intros b Hb. specialize (H b Hb). repeat rewrite andb_true_iff in H.
    destruct H as [[[_ Hi] Ht] Hp]. unfold block_block_addresses.
    rewrite (flat_map_nil (fun '(_, i, _) => instr_block_addresses i)).
    2:{ intros i Hin. rewrite forallb_forall in Hi. specialize (Hi i Hin). now apply sup_instr_nba in Hi. }
    rewrite flat_map_nil.
    2:{ intros [[x [? t args0]] ?] Hin. rewrite forallb_forall in Hp. specialize (Hp _ Hin). cbn in Hp.
        repeat rewrite andb_true_iff in Hp. destruct Hp as [[_ Ha] _]. rewrite forallb_forall in Ha.
        apply flat_map_nil. intros [q e] He. specialize (Ha _ He). cbn in Ha.
        apply andb_prop in Ha as [_ Ha]. now apply op_is_nba in Ha. }
    destruct (blk_term b) as [[? t] ?]. cbn. now apply sup_term_nba in Ht.
  Qed.

  Lemma supported_globals p : supported p = true ->
    m_globals p = [] /\ m_declarations p = [] /\ mcfg_block_addresses p = [].
  Proof.
    unfold supported. intros H. nba.
    destruct (m_globals p) eqn:Eg; [| discriminate]. destruct (m_declarations p) eqn:Ed; [| discriminate].
    repeat split. unfold mcfg_block_addresses. rewrite Eg. cbn. apply flat_map_nil. intros d Hd.
    rewrite forallb_forall in H0. specialize (H0 d Hd). apply andb_prop in H0 as [_ H0].
    now apply sup_cfg_nba in H0.
  Qed.
End Sup.

(** ** Trees that emit only aborts
    [bsafe Q X]: every event of [X] is a cut, so [X] and its image under
    [bot_to_cg] are related with equal results, which satisfy [Q]. *)
Section Safe.
  Context {Pa : Params}.
  Existing Instance MemoryModelPrimitivesV.

  Definition bsafe {A} (Q : A -> Prop) (X : MCFGbot A) : Prop :=
    ruttc cutV FF1 FF4 FF6 (fun a b => a = b /\ Q a) X (interp bot_to_cg X).

  #[global] Instance bsafe_Proper {A} (Q : A -> Prop) : Proper (eutt eq ==> iff) (bsafe Q).
  Proof. intros X Y E. unfold bsafe. now rewrite E. Qed.

  Lemma bsafe_ret {A} (Q : A -> Prop) a : Q a -> bsafe Q (Ret a).
  Proof. intros H. unfold bsafe. rewrite interp_ret. now apply ruttc_ret. Qed.

  Lemma bsafe_bind {A B} (P : A -> Prop) (Q : B -> Prop) X k :
    bsafe P X -> (forall a, P a -> bsafe Q (k a)) -> bsafe Q (X >>= k).
  Proof.
    unfold bsafe. intros H1 H2. rewrite interp_bind. eapply ruttc_bind; [apply H1 |].
    intros a ? [<- Ha]. now apply H2.
  Qed.

  Lemma bsafe_mono {A} (P Q : A -> Prop) X : (forall a, P a -> Q a) -> bsafe P X -> bsafe Q X.
  Proof. unfold bsafe. intros H. apply ruttc_weaken; auto. intros ? ? [<- ?]; auto. Qed.

  Lemma bsafe_vis_cut {A B} (Q : A -> Prop) (e : MCFGEbot B) k : @cutV _ B e -> bsafe Q (Vis e k).
  Proof. intros He. unfold bsafe. step. cbn. now apply EqCutL. Qed.

  Lemma bsafe_raise {A B} (Q : B -> Prop) msg (k : A -> MCFGbot B) : bsafe Q (raise msg >>= k).
  Proof. unfold raise, trigger_cast', trigger. rewrite !Eqit.bind_bind, Eqit.bind_vis. apply bsafe_vis_cut. constructor. Qed.

  Lemma bsafe_mem {T} (x : memM T) σ : bsafe (fun _ => True) (memM_interp (E := MCFGEbot) x σ).
  Proof.
    revert σ; induction x as [x | msg | msg | msg | k IH | σ' k IH | c k IH]; intros σ; cbn [memM_interp].
    - now apply bsafe_ret.
    - unfold raiseOOM, trigger_cast', trigger. rewrite Eqit.bind_vis. apply bsafe_vis_cut. constructor.
    - unfold raiseUB, trigger_cast', trigger. rewrite Eqit.bind_vis. apply bsafe_vis_cut. constructor.
    - unfold raise, trigger_cast', trigger. rewrite Eqit.bind_vis. apply bsafe_vis_cut. constructor.
    - apply IH.
    - apply IH.
    - destruct c; cbn; try apply IH.
      unfold fresh_provenance. cbn. rewrite Eqit.bind_ret_l. apply IH.
  Qed.

  (** The same, for a [MCFGtop] tree run through [interp_mcfg]. *)
  Definition hsafe {A} (Q : FusedS * A -> Prop) (X : MCFGtop A) (s : FusedS) : Prop :=
    bsafe Q (interp_mcfg X s).

  Lemma interp_mcfg_bind {A B} (X : MCFGtop A) (k : A -> MCFGtop B) s :
    interp_mcfg (X >>= k) s ≅ interp_mcfg X s >>= fun sa => interp_mcfg (k (snd sa)) (fst sa).
  Proof. unfold interp_mcfg, interp_intrinsics. now rewrite interp_bind, interp_state_bind. Qed.

  #[global] Instance hsafe_Proper {A} (Q : FusedS * A -> Prop) : Proper (eutt eq ==> eq ==> iff) (hsafe Q).
  Proof. intros X Y E s ? <-. unfold hsafe, interp_mcfg, interp_intrinsics. now rewrite E. Qed.

  Lemma hsafe_ret {A} (Q : FusedS * A -> Prop) a s : Q (s, a) -> hsafe Q (Ret a) s.
  Proof.
    intros H. unfold hsafe, interp_mcfg, interp_intrinsics. rewrite interp_ret, interp_state_ret.
    now apply bsafe_ret.
  Qed.

  Lemma hsafe_bind {A B} (P : FusedS * A -> Prop) (Q : FusedS * B -> Prop) X k s :
    hsafe P X s -> (forall s' a, P (s', a) -> hsafe Q (k a) s') -> hsafe Q (X >>= k) s.
  Proof.
    unfold hsafe. intros H1 H2. rewrite interp_mcfg_bind. eapply bsafe_bind; [apply H1 |].
    intros [s' a] Ha. now apply H2.
  Qed.

  Lemma hsafe_mono {A} (P Q : FusedS * A -> Prop) X s :
    (forall a, P a -> Q a) -> hsafe P X s -> hsafe Q X s.
  Proof. apply bsafe_mono. Qed.

  Lemma hsafe_raise {A} (Q : FusedS * A -> Prop) msg s : hsafe Q (raise msg) s.
  Proof.
    unfold hsafe, raise, trigger_cast', trigger.
    change (interp_mcfg ?X s) with (interp_state interp_vellvm_h (interp ih X) s).
    rewrite interp_bind, interp_vis, interp_state_bind, interp_state_bind. cbn.
    unfold F_trigger, trigger. rewrite interp_state_vis. vh. cbn. unfold trigger.
    rewrite !Eqit.bind_bind, Eqit.bind_vis. apply bsafe_vis_cut. constructor.
  Qed.

  Lemma interp_mcfg_ev {T} (e : MCFGEtop T) s :
    ih e = ITree.trigger e -> interp_mcfg (Vis e (fun x => Ret x)) s ≈ interp_vellvm_h e s.
  Proof.
    intros He. change (interp_mcfg (Vis e (fun x => Ret x)) s) with
      (interp_state interp_vellvm_h (interp ih (ITree.trigger e)) s).
    now rewrite interp_trigger, He, interp_state_trigger.
  Qed.

  Lemma hsafe_gread Q x s : (forall v, RM.find x (snd (snd s)) = Some v -> Q (s, v)) -> hsafe Q (gread x) s.
  Proof.
    intros H. unfold hsafe, gread, trigger. rewrite interp_mcfg_ev by reflexivity.
    destruct s as [m [ls g]]. vh. cbn. unfold handle_global_debug. cbn.
    destruct (RM.find x g) eqn:E; cbn.
    - rewrite !Eqit.bind_ret_l. cbn. apply bsafe_ret. now apply H.
    - rewrite !Eqit.bind_bind. apply bsafe_raise.
  Qed.

  Lemma hsafe_gwrite Q x v s :
    Q ((fst s, (fst (snd s), Maps.add x v (snd (snd s)))), tt) -> hsafe Q (gwrite x v) s.
  Proof.
    intros H. unfold hsafe, gwrite, trigger. rewrite interp_mcfg_ev by reflexivity.
    destruct s as [m [ls g]]. vh. cbn. unfold handle_global_debug. cbn.
    rewrite !Eqit.bind_ret_l. cbn. now apply bsafe_ret.
  Qed.

  Lemma hsafe_alloca Q t n a s :
    (forall m' v, Q ((m', snd s), v)) -> hsafe Q (alloca t n a) s.
  Proof.
    intros H. unfold hsafe, alloca, trigger. rewrite interp_mcfg_ev by reflexivity.
    destruct s as [m rest]. vh. cbn. unfold handle_memory.
    eapply bsafe_bind; [apply bsafe_mem |]. intros [m' v] _. now apply bsafe_ret.
  Qed.
End Safe.

(** ** The prefix *)
Section Init.
  Context {Pa : Params}.
  Existing Instance MemoryModelPrimitivesV.

  Definition dnames (p : CFG.mcfg dtyp) : list function_id :=
    map (fun d => dc_name (df_prototype d)) (m_definitions p).

  (** Every global is one of [N]. *)
  Definition dom_in (g : global_env) (N : list function_id) : Prop :=
    forall f v, RM.find f g = Some v -> In f N.

  Lemma hsafe_raise_bind {A B} (Q : FusedS * B -> Prop) msg (k : A -> MCFGtop B) s :
    hsafe Q (raise msg >>= k) s.
  Proof. eapply hsafe_bind with (P := fun _ => False); [apply hsafe_raise | contradiction]. Qed.

  Lemma hsafe_alloc_decls N ds s : dom_in (snd (snd s)) N -> incl (map dc_name ds) N ->
    hsafe (fun sx => dom_in (snd (snd (fst sx))) N) (allocate_declarations ds) s.
  Proof.
    revert s; induction ds as [| d ds IH]; intros s Hd Hi; unfold allocate_declarations; cbn [loop_monad].
    - now apply hsafe_ret.
    - eapply hsafe_bind with (P := fun sx => dom_in (snd (snd (fst sx))) N).
      + unfold allocate_declaration. destruct (is_intrinsic _); [now apply hsafe_ret |].
        eapply hsafe_bind; [apply hsafe_alloca with (Q := fun sx => snd (fst sx) = snd s); auto |].
        intros s' v Hs. apply hsafe_gwrite. intros f w. cbn -[RM.find RM.add] in *. rewrite RMF.F.add_o.
        destruct RawIDOrd.eq_dec as [<- | _].
        * intros _. apply Hi. now left.
        * rewrite Hs. apply Hd.
      + intros s' u H. apply IH; auto. intros f Hf. apply Hi. now right.
  Qed.

  Lemma hsafe_build p s : supported p = true -> snd (snd s) = Maps.empty ->
    hsafe (fun sx => dom_in (snd (snd (fst sx))) (dnames p)) (build_global_environment p) s.
  Proof.
    intros Hs Hg. apply supported_globals in Hs as (Hgl & Hd & Hb).
    unfold build_global_environment. rewrite Hgl, Hd, Hb. cbn.
    eapply hsafe_bind; [apply hsafe_alloc_decls |].
    - rewrite Hg. intros f v. cbn -[RM.find RM.empty]. now rewrite RMF.F.empty_o.
    - unfold dnames. rewrite map_map. apply incl_refl.
    - intros s' u H. cbn. rewrite !Eqit.bind_ret_l. now apply hsafe_ret.
  Qed.

  Definition aof (df : definition dtyp (cfg dtyp)) : MCFGtop (Z * definition dtyp (cfg dtyp)) :=
    '(z, _) <- address_one_function df ;; Ret (z, df).

  (** Each definition sits at a pointer the global environment holds under its name. *)
  Definition at_addr (g : global_env) (defns : list (Z * definition dtyp (cfg dtyp))) : Prop :=
    forall z df, In (z, df) defns ->
      exists a, RM.find (dc_name (df_prototype df)) g = Some (DVALUE_Base (DVALUE_Pointer a)) /\ ptr_to_int a = z.

  Lemma hsafe_aof l s :
    hsafe (fun '(s', r) => s' = s /\ map snd r = l /\ at_addr (snd (snd s)) r) (map_monad aof l) s.
  Proof.
    induction l as [| df l IH]; cbn [map_monad].
    - apply hsafe_ret. repeat split; auto. intros ? ? [].
    - eapply hsafe_bind with (P := fun '(s', r) => s' = s /\ snd r = df /\ at_addr (snd (snd s)) [r]).
      + unfold aof, address_one_function. cbn. rewrite Eqit.bind_bind.
        eapply hsafe_bind; [apply hsafe_gread with (Q := fun '(s', v) => s' = s /\ RM.find (dc_name (df_prototype df)) (snd (snd s)) = Some v); auto |].
        intros s' v [-> Hv].
        destruct v; cbn; try apply hsafe_raise_bind;
          match goal with |- context [match ?b with _ => _ end] => destruct b end; cbn; try apply hsafe_raise_bind.
        rewrite Eqit.bind_ret_l. apply hsafe_ret. repeat split.
        intros z df' [[= <- <-] | []]. eauto.
      + intros s' [z df'] (-> & Hdf & Ha). cbn in Hdf. subst df'.
        eapply hsafe_bind; [apply IH |]. intros s' r (-> & Hr & Hr').
        apply hsafe_ret. repeat split; cbn; [now f_equal |].
        intros z' df' [E | Hin]; [apply Ha; now left | now apply Hr'].
  Qed.

  (** What the prefix establishes about its final state [s] and results. *)
  Definition Qinit (p : CFG.mcfg dtyp) (entry : function_id)
    : FusedS * (list (Z * definition dtyp (cfg dtyp)) * dvalue) -> Prop :=
    fun '(s, (defns, addr)) =>
      map snd defns = m_definitions p /\ at_addr (snd (snd s)) defns /\
      RM.find entry (snd (snd s)) = Some addr /\ dom_in (snd (snd s)) (dnames p).

  Lemma hsafe_init p entry s : supported p = true -> snd (snd s) = Maps.empty ->
    hsafe (Qinit p entry) (lm_init p entry) s.
  Proof.
    intros Hs Hg. pose proof (supported_globals p Hs) as (_ & Hd & _). unfold lm_init.
    eapply hsafe_bind; [now apply hsafe_build |]. intros s1 u Hdom.
    eapply hsafe_bind; [apply hsafe_aof |]. intros s2 defns (-> & Hm & Ha).
    rewrite Hd. cbn. rewrite Eqit.bind_ret_l.
    eapply hsafe_bind; [apply hsafe_gread with (Q := fun '(s', v) => s' = s1 /\ RM.find entry (snd (snd s1)) = Some v); auto |].
    intros s' addr [-> He]. apply hsafe_ret. cbn. auto.
  Qed.
End Init.

(** ** The definition table *)
Section Table.
  Context {Pa : Params}.

  Lemma lookup_of_list_map {A B} (f : A -> B) (l : list (Z * A)) k :
    lookup k (IP.of_list (map (fun '(z, a) => (z, f a)) l)) = option_map f (lookup k (IP.of_list l)).
  Proof.
    unfold lookup, IP.of_list in *.
    induction l as [| [z a] l IH]; cbn [fold_right map]; unfold IP.uncurry; cbn [fst snd]; [reflexivity |].
    rewrite !IP.F.add_o. destruct IP.F.eq_dec; auto.
  Qed.

  Lemma lookup_of_list_in {A} (l : list (Z * A)) k a : lookup k (IP.of_list l) = Some a -> In (k, a) l.
  Proof.
    unfold lookup, IP.of_list in *.
    induction l as [| [z b] l IH]; cbn [fold_right map In]; unfold IP.uncurry; cbn [fst snd].
    - now rewrite IP.F.empty_o.
    - rewrite IP.F.add_o. destruct IP.F.eq_dec as [<- | _]; [intros [= <-]; now left | right; auto].
  Qed.

  Lemma in_lookup_of_list {A} (l : list (Z * A)) k a : In (k, a) l -> lookup k (IP.of_list l) <> None.
  Proof.
    unfold lookup, IP.of_list in *.
    induction l as [| [z b] l IH]; cbn [fold_right map In]; unfold IP.uncurry; cbn [fst snd]; [easy |].
    rewrite IP.F.add_o. destruct IP.F.eq_dec; [easy |]. intros [[= -> ->] | Hin]; [easy | auto].
  Qed.

  Existing Instance MemoryModelPrimitivesV.

  (** Every defined name holds a callee the table resolves. *)
  Lemma callee_ok_names p entry s defns addr fn :
    Qinit p entry (s, (defns, addr)) -> In fn (dnames p) ->
    forall v, RM.find fn (snd (snd s)) = Some v -> callee_ok (IP.of_list defns) v.
  Proof.
    intros (Hm & Ha & _ & _) Hfn v Hv u _. unfold dnames in Hfn. rewrite <- Hm, map_map in Hfn.
    apply in_map_iff in Hfn as [[z df] [<- Hin]]. destruct (Ha z df Hin) as (a & Hf & <-).
    cbn [snd] in Hv. rewrite Hv in Hf. injection Hf as ->. cbn. now apply in_lookup_of_list with df.
  Qed.

  Lemma callee_ok_entry p entry s defns addr :
    Qinit p entry (s, (defns, addr)) -> callee_ok (IP.of_list defns) addr.
  Proof.
    intros HQ. pose proof HQ as (_ & _ & He & Hdom). eapply callee_ok_names; eauto.
  Qed.

  Lemma lm_lookup_in p entry s defns addr fv df :
    Qinit p entry (s, (defns, addr)) -> lm_lookup fv (IP.of_list defns) = Some df -> In df (m_definitions p).
  Proof.
    intros (Hm & _) Hl. rewrite <- Hm. destruct fv as [[] | |]; try discriminate.
    apply lookup_of_list_in in Hl. now apply in_map with (f := snd) in Hl.
  Qed.

  Lemma lookup_defn_table defns fv :
    lookup_defn fv (IP.of_list (map (fun '(z, df) => (z, denote_function df)) defns)) =
      option_map denote_function (lm_lookup fv (IP.of_list defns)).
  Proof. destruct fv as [[] | |]; try reflexivity. apply lookup_of_list_map. Qed.
End Table.

(** ** [denote_vellvm] runs [lm_init] first *)
Section Split.
  Context {Pa : Params}.
  Existing Instance MemoryModelPrimitivesV.

  Definition den_tbl (defns : list (Z * definition dtyp (cfg dtyp))) : list (Z * function_denotation) :=
    map (fun '(z, df) => (z, denote_function df)) defns.

  Lemma raise_bind_eutt {A B} msg (k k' : A -> MCFGtop B) : raise msg >>= k ≈ raise msg >>= k'.
  Proof. unfold raise. now rewrite !cast_bind. Qed.

  Lemma map_monad_aof l :
    map_monad address_one_function l ≈ ITree.map den_tbl (map_monad aof l).
  Proof.
    induction l as [| df l IH]; cbn [map_monad]; cbn.
    - unfold ITree.map. now rewrite Eqit.bind_ret_l.
    - unfold ITree.map, aof, address_one_function. cbn. rewrite !Eqit.bind_bind.
      apply eutt_bind_eutt with (UU := eq); [reflexivity |]. intros v ? <-.
      destruct v; cbn; rewrite ?Eqit.bind_bind; try apply raise_bind_eutt;
        match goal with |- context [match ?b with _ => _ end] => destruct b end;
        cbn; rewrite ?Eqit.bind_bind; try apply raise_bind_eutt.
      rewrite !Eqit.bind_ret_l, IH. unfold ITree.map. rewrite !Eqit.bind_bind.
      apply eutt_bind_eutt with (UU := eq); [reflexivity |]. intros bs ? <-.
      now rewrite !Eqit.bind_ret_l.
  Qed.

  (** The rest of [denote_vellvm] after the prefix. *)
  Definition vellvm_k (args : list (dtyp * dvalue)) : list (Z * definition dtyp (cfg dtyp)) * dvalue -> MCFGtop dvalue :=
    fun '(defns, addr) =>
      rv <- denote_mcfg (IP.of_list (den_tbl defns)) (DTYPE_I 64) addr args ;;
      match rv with
      | inl exc => raiseLLVM exc
      | inr rv => Ret rv
      end.

  Lemma denote_vellvm_split p entry args : m_declarations p = [] ->
    denote_vellvm (DTYPE_I 64) entry args p ≈ lm_init p entry >>= vellvm_k args.
  Proof.
    intros Hd. unfold denote_vellvm, lm_init. rewrite Hd. cbn.
    rewrite !Eqit.bind_bind. symmetry. rewrite !Eqit.bind_bind. symmetry.
    repeat (apply eutt_bind_eutt with (UU := eq); [reflexivity | intros ? ? <-]).
    rewrite map_monad_aof. unfold ITree.map. rewrite Eqit.bind_bind. symmetry. rewrite Eqit.bind_bind. symmetry.
    apply eutt_bind_eutt with (UU := eq); [reflexivity |]. intros defns ? <-.
    rewrite !Eqit.bind_ret_l, app_nil_r. symmetry. rewrite Eqit.bind_bind. symmetry.
    apply eutt_bind_eutt with (UU := eq); [reflexivity |]. intros addr ? <-.
    symmetry. rewrite Eqit.bind_ret_l. reflexivity.
  Qed.

  (** The prefix against its [bot_to_cg] image. *)
  Lemma init_sim {B C} p entry s0 (K : _ -> MCFGtop B) (K' : _ -> itree CgE C) RR :
    supported p = true -> snd (snd s0) = Maps.empty ->
    (forall s r, Qinit p entry (s, r) -> ruttc cutV FF1 FF4 FF6 RR (interp_mcfg (K r) s) (K' (s, r))) ->
    ruttc cutV FF1 FF4 FF6 RR (interp_mcfg (lm_init p entry >>= K) s0)
      (interp bot_to_cg (interp_mcfg (lm_init p entry) s0) >>= K').
  Proof.
    intros Hs Hg HK. rewrite interp_mcfg_bind. eapply ruttc_bind; [now apply hsafe_init |].
    intros [s r] ? [<- HQ]. now apply HK.
  Qed.
End Split.
