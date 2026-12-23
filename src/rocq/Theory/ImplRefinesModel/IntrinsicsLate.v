(** * The intrinsics of the memory, for the implementation

    The copies and the fills, the conversions between pointers and
    integers, and [free]: the implementation's computation against
    the model's, at the angel's world (AngelWorld.v). *)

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
  Theory.ImplRefinesModel.MemoryEventsLate.

Import ListNotations.

Existing Instance MemoryModelStateV.
Existing Instance MemoryModelPrimitivesV.

Section IntrinsicsLate.
  Context {Pa : Params}.
  Context {PL : ProvenanceLaws (P := PROV)}.

  (** ** Copying and filling

      The two pointers of a copy are resolved before it runs.  A
      pointer that may not access what is at its address makes the
      source fail when it gets to it: at the read for the source of the
      copy, at the write, after the read, for its destination.  The
      read changes nothing ([reads]), so the destination is still dead
      at the write. *)

  Abbreviation byte_okw w :=
    (fun b' b : memory_byte => byte_refine (ptr_relK w) b' b /\ memory_byte_wf b).

  Lemma resolve_addr bind tb σ' p :
    ptr_to_int (fst (resolve bind tb σ' p)) = ptr_to_int p.
  Proof.
    unfold resolve, resolve_to. destruct (prov_keys (ptr_provenance p)); [reflexivity |].
    destruct (object_at σ' (ptr_to_int p)) as [[pr o] |]; [| reflexivity].
    destruct (forallb _ _); cbn [fst]; [apply with_prov_spec | reflexivity].
  Qed.

  Lemma resolve_nobind tb σ' p : snd (resolve false tb σ' p) = tb.
  Proof.
    unfold resolve, resolve_to. destruct (prov_keys (ptr_provenance p)); [reflexivity |].
    destruct (object_at σ' (ptr_to_int p)) as [[pr o] |]; [| reflexivity].
    destruct (forallb _ _); reflexivity.
  Qed.

  Lemma reads_Read_byte p : reads (fun _ => True) (Read_byte p).
  Proof.
    unfold Read_byte, read_byte_raw. cbn. intros σ.
    destruct (read_byte_raw_mem _ _) as [[b aid] |]; cbn; [| exact I].
    unfold check_access. destruct (access_allowed _ _); cbn; [| exact I].
    intros σ0. destruct (lookup_alloc _ _) as [r |]; [destruct (ar_kind r) |]; cbn; exact I.
  Qed.

  Lemma reads_map_monad_acc {A B} (f : A -> memM B) l :
    (forall a, reads (fun _ => True) (f a)) ->
    reads (fun r => length r = length l) (map_monad_acc f l).
  Proof.
    intros Hf. unfold map_monad_acc.
    assert (G : forall l acc,
               reads (fun r => length r = (length acc + length l)%nat)
                 ((fix loop acc l := match l with
                                     | [] => ret (rev_append acc [])
                                     | a :: l' => b <- f a;; loop (b :: acc) l'
                                     end) acc l)).
    { induction l0 as [| a l0 IH]; intros acc; cbn.
      - rewrite rev_append_rev, length_app, length_rev. cbn. lia.
      - eapply reads_bind; [apply Hf |]. intros b _.
        eapply reads_mono; [| apply IH]. cbn. intros r E. lia. }
    exact (G l []).
  Qed.

  Lemma reads_read_bytes p n : (0 < n)%N -> reads (fun bs => bs <> []) (read_bytes p n).
  Proof.
    intros POS. unfold read_bytes.
    eapply reads_bind with (Q := fun l : list ptr => l <> []).
    - apply reads_lift. intros l E.
      destruct (@consecutive_head _ p n l POS E) as (p0 & rest & -> & _). discriminate.
    - intros l NE. eapply reads_mono; [| apply reads_map_monad_acc, reads_Read_byte].
      cbn. intros r E. destruct l; [contradiction |]. destruct r; [discriminate E | discriminate].
  Qed.

  Lemma reads_read_bytes_any p n : reads (fun _ => True) (read_bytes p n).
  Proof.
    unfold read_bytes. eapply reads_bind with (Q := fun _ => True).
    - apply reads_lift. auto.
    - intros l _. eapply reads_mono; [| apply reads_map_monad_acc, reads_Read_byte]. auto.
  Qed.

  Lemma fill_late (Z P : Prop) w σ' tb σ qd pd bs' bs :
    SRa w σ' σ -> ptr_to_int qd = ptr_to_int pd -> Forall2 (byte_okw w) bs' bs ->
    (Z /\ bs = []) \/ (ptr_acc qd pd /\ P) \/ (dead σ pd /\ bs <> []) ->
    late_rel (fun s1 tb' (_ : unit) s2 (_ : unit) => SRa w s1 s2 /\ tb' = tb /\ (Z \/ P))
      (write_bytes qd bs') σ' tb (write_bytes pd bs) σ.
  Proof.
    intros HS A F [[HZ ->] | [[ACC HP] | [D NE]]].
    - inversion F; subst. rewrite !write_bytes_nil. apply LR_ret. auto.
    - eapply late_rel_mono;
        [| eapply lock_late with (RS := SRa w);
           [intros; eapply SRa_choices; eauto | apply lk_write_bytes; eassumption | exact HS]].
      intros σ1 tb2 [] σ2 [] (HS1 & -> & _). auto.
    - destruct bs as [| b bs]; [contradiction |].
      apply write_bytes_dead; [exact A | exact D | exact (Forall2_length_N F)].
  Qed.

  (** ** The handlers of the copies

      The port of Theory/MemIntrinsicsMonotone.v to the world and to
      the implementation: the target's pointers are resolved first. *)

  Definition batw (w : answers) (t : dtyp_base) (b' b : dvalue_base) : Prop :=
    dvalue_refine_at (ptr_relK w) (DTYPE_Base t) (DVALUE_Base b') (DVALUE_Base b).

  Lemma vat_basew w t v' v :
    dvalue_refine_at (ptr_relK w) (DTYPE_Base t) v' v ->
    exists b' b, v' = DVALUE_Base b' /\ v = DVALUE_Base b /\ batw w t b' b.
  Proof.
    intros H. pose proof H as (_ & T' & T).
    inversion T'; subst; inversion T; subst; do 2 eexists; repeat split; try reflexivity; apply H.
  Qed.

  Lemma bat_ptrw w d' d :
    batw w DTYPE_Pointer d' d ->
    (d = DVALUE_Poison /\ (d' = DVALUE_Poison \/ exists p', d' = DVALUE_Pointer p'))
    \/ (exists p' p, d' = DVALUE_Pointer p' /\ d = DVALUE_Pointer p /\ ptr_relK w p' p).
  Proof.
    intros (R & T' & _). inversion R as [| ? ? Hb | |]; subst.
    - left. split; [reflexivity |].
      inversion T' as [dv t Hb _ | | |]; subst; [| now left].
      destruct d'; cbn in Hb; try discriminate; [right; eauto | now left].
    - destruct Hb; try (left; split; [reflexivity |]);
        try (inversion T' as [dv t Hb' _ | | |]; subst; [| now left];
             destruct b'; cbn in Hb'; try discriminate; [right; eauto | now left]).
      + right. eauto.
      + inversion T' as [dv t Hb' _ | | |]; subst. discriminate.
      + inversion T' as [dv t Hb' _ | | |]; subst. discriminate.
      + inversion T' as [dv t Hb' _ | | |]; subst. discriminate.
      + inversion T' as [dv t Hb' _ | | |]; subst. discriminate.
      + inversion T' as [dv t Hb' _ | | |]; subst. discriminate.
      + inversion T' as [dv t Hb' _ | | |]; subst. discriminate.
  Qed.

  Lemma bat_samew w t b' b :
    batw w t b' b -> t <> DTYPE_Pointer -> (forall sz, t <> DTYPE_B sz) ->
    b = DVALUE_Poison \/ b' = b.
  Proof.
    intros (R & T' & T) NP NB. inversion R as [| ? ? Hb | |]; subst; [now left |].
    destruct Hb; auto.
    - inversion T as [dv t0 Hb' _ | | |]; subst. destruct t; cbn in Hb'; try discriminate.
      contradiction.
    - inversion T as [dv t0 Hb' _ | | |]; subst. destruct t; cbn in Hb'; try discriminate.
      exfalso. eapply NB. reflexivity.
  Qed.

  Lemma bat_intw w sz b' b :
    batw w (DTYPE_I sz) b' b -> b' = DVALUE_Poison \/ exists x, b' = DVALUE_I sz x.
  Proof.
    intros (_ & T' & _). inversion T' as [dv t Hb _ | | |]; subst; [| now left].
    destruct b'; cbn in Hb; try discriminate; [| now left].
    apply Pos.eqb_eq in Hb; subst. right. eauto.
  Qed.

  (* the resolution of an operand, on base values *)
  Definition resolve_b (bind : bool) (tb : Candidates) (σ : State) (b : dvalue_base)
    : dvalue_base * Candidates :=
    match b with
    | DVALUE_Pointer p => (DVALUE_Pointer (fst (resolve bind tb σ p)), snd (resolve bind tb σ p))
    | _ => (b, tb)
    end.

  Lemma resolve_dv_b bind tb σ b :
    resolve_dv bind tb σ (DVALUE_Base b)
    = (DVALUE_Base (fst (resolve_b bind tb σ b)), snd (resolve_b bind tb σ b)).
  Proof. destruct b as [| | | p | | | |]; cbn; try reflexivity. destruct (resolve bind tb σ p); reflexivity. Qed.

  Lemma no_overlap_addrw (a' a b' b : ptr) n :
    ptr_to_int a' = ptr_to_int a -> ptr_to_int b' = ptr_to_int b ->
    no_overlap a' n b' n = no_overlap a n b n.
  Proof. intros Ha Hb. unfold no_overlap, overlaps; cbn. now rewrite Ha, Hb. Qed.

  Lemma transfer_late (Ps Pd : Prop) w (ov : bool) σ' tb σ qs ps qd pd n vol' vol :
    SRa w σ' σ ->
    ptr_to_int qs = ptr_to_int ps -> ptr_to_int qd = ptr_to_int pd ->
    n = 0%N \/ (ptr_acc qs ps /\ Ps) \/ dead σ ps ->
    (Ps -> n = 0%N \/ (ptr_acc qd pd /\ Pd) \/ dead σ pd) ->
    late_rel (fun s1 tb' (_ : unit) s2 (_ : unit) => SRa w s1 s2 /\ tb' = tb /\ (n = 0%N \/ Pd))
      ((if ov then memmove else memcpy) qs qd n vol') σ' tb
      ((if ov then memmove else memcpy) ps pd n vol) σ.
  Proof.
    intros HS As Ad Hs Hd.
    assert (M : late_rel (fun s1 tb' (_ : unit) s2 (_ : unit) =>
                            SRa w s1 s2 /\ tb' = tb /\ (n = 0%N \/ Pd))
                  (memS_bind (read_bytes qs n) (fun bs => write_bytes qd bs)) σ' tb
                  (memS_bind (read_bytes ps n) (fun bs => write_bytes pd bs)) σ).
    { destruct (N.eq_dec n 0) as [-> | NZ]; [refine (LR_ret _ tt σ' tb tt σ _); auto |].
      destruct Hs as [E | [[ACCs HPs] | Ds]]; [contradiction | | apply read_bytes_dead; auto; lia].
      destruct (Hd HPs) as [E | Hd']; [contradiction |].
      eapply late_rel_bind.
      - apply late_rel_reads with (Q1 := fun _ => True) (Q2 := fun bs => bs <> []);
          [apply reads_read_bytes_any | apply reads_read_bytes; lia |].
        eapply lock_late with (RS := SRa w);
          [intros; eapply SRa_choices; eauto | apply lk_read_bytes; exact ACCs | exact HS].
      - intros s1 tb1 bs' s2 bs ((HS1 & -> & F) & -> & _ & -> & _ & NE).
        eapply late_rel_mono;
          [| apply fill_late with (Z := False) (P := Pd);
             [exact HS1 | exact Ad | exact F |
              destruct Hd' as [C | Dd]; [right; left; exact C | right; right; split; assumption]]].
        intros ? ? [] ? [] (H1 & H2 & [[] | H3]). auto. }
    destruct ov; unfold memmove, memcpy; [exact M |].
    rewrite (@no_overlap_addrw _ _ _ _ n Ad As), As, Ad.
    destruct (_ || _); [exact M | apply LR_ub].
  Qed.

  Lemma handle_memtransfer_late w ov tl d' d s' s l' l v' v σ' tb σ :
    SRL w (σ', tb) σ ->
    batw w DTYPE_Pointer d' d -> batw w DTYPE_Pointer s' s ->
    tl <> DTYPE_Pointer -> (forall sz, tl <> DTYPE_B sz) -> batw w tl l' l ->
    batw w (DTYPE_I 1) v' v ->
    let bd := len_pos (DVALUE_Base l') in
    let rs := resolve_b bd tb σ' s' in
    let rd := resolve_b bd (snd rs) σ' d' in
    late_rel (fun s1 tb' (_ : unit) s2 (_ : unit) => SRL w (s1, tb') s2)
      (handle_memtransfer ov [fst rd; fst rs; l'; v']) σ' (snd rd)
      (handle_memtransfer ov [d; s; l; v]) σ.
  Proof.
    intros [HS OK] Hd Hs NP NB Hl Hv bd rs rd. cbn [fst snd] in HS, OK.
    destruct (bat_samew Hv) as [-> | ->]; [discriminate | discriminate | apply LR_err |].
    destruct v; try apply LR_err.
    destruct (bat_samew Hl NP NB) as [-> | ->]; [apply LR_ub |].
    destruct l; try apply LR_ub; try apply LR_err.
    all: destruct (bat_ptrw Hd) as [[-> Hd'] | (pd' & pd & -> & -> & Rd)];
      destruct (bat_ptrw Hs) as [[-> Hs'] | (ps' & ps & -> & -> & Rs)].
    all: try destruct Hd' as [-> | [? ->]]; try destruct Hs' as [-> | [? ->]].
    all: subst rd rs; cbn [resolve_b fst snd]; cbn [len_pos] in bd.
    (* the source's operands are both pointers *)
    all: try match goal with
         | Rd : ptr_relK _ ?pd' ?pd, Rs : ptr_relK _ ?ps' ?ps |- _ =>
             cbn -[memcpy memmove resolve];
             pose proof (resolve_addr bd tb σ' ps') as As;
             pose proof (resolve_addr bd (snd (resolve bd tb σ' ps')) σ' pd') as Ad;
             rewrite (proj1 Rs) in As; rewrite (proj1 Rd) in Ad;
             eapply late_rel_mono;
             [| eapply transfer_late with (Ps := table_ok w (snd (resolve bd tb σ' ps')))
                  (Pd := table_ok w (snd (resolve bd (snd (resolve bd tb σ' ps')) σ' pd')));
                [exact HS | exact As | exact Ad | |]];
             [ intros s1 tb1 [] s2 [] (HS1 & -> & [E | OK2]); split; cbn [fst snd]; try assumption;
               destruct bd eqn:EB; subst bd;
               [ exfalso; apply Z.ltb_lt in EB; cbn in EB; lia
               | rewrite !resolve_nobind; exact OK ]
             | destruct bd eqn:EB; subst bd;
               [ right; destruct (@resolve_spec _ _ w true tb σ' σ ps' ps HS OK Rs) as (_ & _ & [C | C]);
                 [left; exact C | right; exact C]
               | left; apply Z.ltb_ge in EB; cbn in EB; lia ]
             | intros OK1; destruct bd eqn:EB; subst bd;
               [ right;
                 destruct (@resolve_spec _ _ w true (snd (resolve true tb σ' ps')) σ' σ pd' pd HS OK1 Rd)
                   as (_ & _ & [C | C]); [left; exact C | right; exact C]
               | left; apply Z.ltb_ge in EB; cbn in EB; lia ] ]
         end.
    (* one of them is poison: nothing at length zero, undefined otherwise *)
    all: cbn -[memcpy memmove resolve];
      match goal with |- context [(?n =? 0)%N] => destruct (n =? 0)%N eqn:Z0 end;
      try apply LR_ub;
      apply N.eqb_eq in Z0;
      (assert (EB : bd = false) by (subst bd; apply Z.ltb_ge; cbn; lia));
      rewrite ?EB, ?Z0, ?transfer_zero, ?resolve_nobind;
      apply LR_ret; split; cbn [fst snd]; rewrite ?resolve_nobind; assumption.
  Qed.

  (** ** Filling *)

  Lemma repeatN_pos {X} n (x : X) : (0 < n)%N -> repeatN n x <> [].
  Proof.
    intros POS. replace n with (N.succ (N.pred n)) by lia.
    unfold repeatN. rewrite N.recursion_succ; try (repeat intro; subst; auto). discriminate.
  Qed.

  (* the destination and the length, once the byte is known *)
  Lemma memset_tail_late w szl d' d (b' b : memory_byte) l' l vol' vol σ' tb σ :
    SRL w (σ', tb) σ ->
    batw w DTYPE_Pointer d' d -> byte_okw w b' b -> batw w (DTYPE_I szl) l' l ->
    let rd := resolve_b (len_pos (DVALUE_Base l')) tb σ' d' in
    late_rel (fun s1 tb' (_ : unit) s2 (_ : unit) => SRL w (s1, tb') s2)
      (size <- match l' with
              | DVALUE_I _ len => ret (Z.to_N (unsigned len))
              | DVALUE_Poison => mub "memset with poison length."
              | _ => merr "Unsupported arguments to memset."
              end;;
       match fst rd with
       | DVALUE_Pointer dst => memset dst b' size vol'
       | DVALUE_Poison =>
           if (size =? 0)%N then ret tt
           else mub "memset with a poison destination and nonzero length."
       | _ => merr "Unsupported arguments to memset."
       end) σ' (snd rd)
      (size <- match l with
              | DVALUE_I _ len => ret (Z.to_N (unsigned len))
              | DVALUE_Poison => mub "memset with poison length."
              | _ => merr "Unsupported arguments to memset."
              end;;
       match d with
       | DVALUE_Pointer dst => memset dst b size vol
       | DVALUE_Poison =>
           if (size =? 0)%N then ret tt
           else mub "memset with a poison destination and nonzero length."
       | _ => merr "Unsupported arguments to memset."
       end) σ.
  Proof.
    intros [HS OK] Hd Hb Hl rd. cbn [fst snd] in HS, OK.
    destruct (bat_samew Hl) as [-> | ->]; [discriminate | discriminate | apply LR_ub |].
    destruct l; try apply LR_ub; try apply LR_err.
    set (bd := len_pos (DVALUE_Base (DVALUE_I sz x))) in *. cbn [len_pos] in bd.
    destruct (bat_ptrw Hd) as [[-> Hd'] | (pd' & pd & -> & -> & Rd)].
    - try destruct Hd' as [-> | [? ->]]; subst rd; cbn -[memset resolve];
        (destruct (_ =? 0)%N eqn:Z0; [| apply LR_ub]); apply N.eqb_eq in Z0;
        (assert (EB : bd = false) by (subst bd; apply Z.ltb_ge; cbn; lia));
        rewrite ?EB, ?Z0, ?memset_zero, ?resolve_nobind;
        apply LR_ret; split; cbn [fst snd]; rewrite ?resolve_nobind; assumption.
    - subst rd. cbn -[memset resolve]. unfold memset.
      pose proof (resolve_addr bd tb σ' pd') as Ad. rewrite (proj1 Rd) in Ad.
      eapply late_rel_mono;
        [| apply fill_late with (Z := bd = false) (P := table_ok w (snd (resolve bd tb σ' pd')));
           [exact HS | exact Ad | apply Forall2_repeatN; exact Hb |]].
      + intros s1 tb1 [] s2 [] (HS1 & -> & [E | OK1]); split; cbn [fst snd]; try assumption.
        rewrite E, resolve_nobind. exact OK.
      + destruct bd eqn:EB; subst bd.
        * right. apply Z.ltb_lt in EB. cbn in EB.
          destruct (@resolve_spec _ _ w true tb σ' σ pd' pd HS OK Rd) as (_ & _ & [C | C]);
            [left; exact C | right; split; [exact C | apply repeatN_pos; lia]].
        * left. split; [reflexivity |]. apply Z.ltb_ge in EB. cbn in EB.
          replace (Z.to_N (Integers.unsigned x)) with 0%N by lia. reflexivity.
  Qed.

  Lemma byte_okw_same w (b : memory_byte) : memory_byte_wf b -> byte_okw w b b.
  Proof. intros W. split; [apply bv_refine_refl; apply ptr_relK_refl | exact W]. Qed.

  Lemma handle_memset_late w szl d' d b' b l' l v' v σ' tb σ :
    SRL w (σ', tb) σ ->
    batw w DTYPE_Pointer d' d -> batw w (DTYPE_I 8) b' b -> batw w (DTYPE_I szl) l' l ->
    batw w (DTYPE_I 1) v' v ->
    let rd := resolve_b (len_pos (DVALUE_Base l')) tb σ' d' in
    late_rel (fun s1 tb' (_ : unit) s2 (_ : unit) => SRL w (s1, tb') s2)
      (handle_memset [fst rd; b'; l'; v']) σ' (snd rd) (handle_memset [d; b; l; v]) σ.
  Proof.
    intros HSL Hd Hb Hl Hv rd.
    destruct (bat_samew Hv) as [-> | ->]; [discriminate | discriminate | apply LR_err |].
    destruct v; try apply LR_err.
    unfold handle_memset.
    destruct (bat_samew Hb) as [-> | ->]; [discriminate | discriminate | |].
    - destruct (bat_intw Hb) as [-> | [y ->]]; cbn -[memset resolve_b len_pos].
      + eapply memset_tail_late; eauto. apply poison_byte_ok.
      + eapply memset_tail_late; eauto. split; [now apply byte_refine_poison | reflexivity].
    - destruct b; try apply LR_err;
        cbn -[memset Pos.eqb resolve_b len_pos];
        try (destruct (Pos.eqb _ _); [| apply LR_err]);
        cbn -[memset resolve_b len_pos]; eapply memset_tail_late; eauto;
        first [apply poison_byte_ok | now apply byte_okw_same].
  Qed.

  (** ** Rules for the conversions

      A conversion may ask the angel, so the world may grow under it;
      and the target may do alone what the source, whose operand is
      poison, does not do at all. *)

  Lemma ptr_relK_later w w' p' p : ext_ans w w' -> ptr_relK w p' p -> ptr_relK w' p' p.
  Proof. intros EX [A H]. split; [exact A | eapply prov_relK_mono; eauto]. Qed.

  Lemma postA_bind {X1 X2 Y1 Y2} w (RA : answers -> X1 -> X2 -> Prop)
    (RB : answers -> Y1 -> Y2 -> Prop) (m' : memM X1) σ' tb (m : memM X2) σ k' k :
    late_rel (late_postA w RA) m' σ' tb m σ ->
    (forall w1 σ1 tb1 σ2 x' x, ext_ans w w1 -> SRL w1 (σ1, tb1) σ2 -> RA w1 x' x ->
                          late_rel (late_postA w1 RB) (k' x') σ1 tb1 (k x) σ2) ->
    late_rel (late_postA w RB) (memS_bind m' k') σ' tb (memS_bind m k) σ.
  Proof.
    intros H K. eapply late_rel_bind; [exact H |].
    intros σ1 tb1 x' σ2 x (w1 & EX & S & R).
    eapply late_rel_mono; [| eapply K; eauto].
    intros ? ? ? ? ? (w2 & EX2 & S2 & R2). exists w2.
    split; [eapply ext_ans_trans; eauto | auto].
  Qed.

  Lemma late_map_monad {X1 X2 Y1 Y2} (RX : answers -> X1 -> X2 -> Prop)
    (RY : answers -> Y1 -> Y2 -> Prop) (f' : X1 -> memM Y1) (f : X2 -> memM Y2) :
    (forall w w' x' x, ext_ans w w' -> RX w x' x -> RX w' x' x) ->
    (forall w w' y' y, ext_ans w w' -> RY w y' y -> RY w' y' y) ->
    (forall w x' x σ' tb σ, SRL w (σ', tb) σ -> RX w x' x ->
                       late_rel (late_postA w RY) (f' x') σ' tb (f x) σ) ->
    forall l' l w σ' tb σ,
      Forall2 (RX w) l' l -> SRL w (σ', tb) σ ->
      late_rel (late_postA w (fun w' => Forall2 (RY w'))) (map_monad f' l') σ' tb (map_monad f l) σ.
  Proof.
    intros MX MY Hf l'. induction l' as [| x' l' IH]; intros l w σ' tb σ F S;
      inversion F; subst; cbn.
    - apply LR_ret. exists w. split; [apply ext_ans_refl |]. split; [exact S | constructor].
    - eapply postA_bind; [eapply Hf; eauto |].
      intros w1 σ1 tb1 σ2 r1' r1 EX1 S1 Ry.
      eapply postA_bind.
      { eapply IH; [| exact S1]. eapply Forall2_impl; [| eassumption].
        intros; eapply MX; eauto. }
      intros w2 σ3 tb3 σ4 ys' ys EX2 S2 Rys. apply LR_ret. exists w2.
      split; [apply ext_ans_refl |]. split; [exact S2 |].
      constructor; [eapply MY; eauto | exact Rys].
  Qed.

  (* the target asks alone *)
  Lemma Inttoptr_prov_tgt w σ' tb σ :
    SRL w (σ', tb) σ ->
    late_rel (fun σ1 tb1 (_ : prov) σ2 (_ : unit) => exists w', ext_ans w w' /\ SRL w' (σ1, tb1) σ2)
      Inttoptr_prov σ' tb (Mret tt) σ.
  Proof.
    intros H. unfold Inttoptr_prov, exposed_prov, Mexposed_prov. cbn.
    apply LR_ans_l. intros v Hv. cbn. apply LR_ret.
    destruct (key_total v) as [kv Hkv].
    destruct (@reserve_SRL _ _ w σ' tb σ v kv None H Hv Hkv) as [EX S]; [discriminate |].
    eexists. split; eassumption.
  Qed.

  (* the target exposes alone *)
  Lemma SRa_expose w p σ' σ aid r' :
    SRa w σ' σ -> alloc_of_ptr p (state_allocs σ') = Some (aid, r') ->
    SRa w (mkState (state_memory_stack σ') (state_provenance σ')
             (set_alloc aid (mkAllocRecord (ar_base r') (ar_size r') (ar_kind r') (ar_writable r')
                               (ar_alive r') true) (state_allocs σ'))) σ.
  Proof.
    intros [M F Hp A P U C5] E.
    unfold alloc_of_ptr in E. destruct (prov_allocation_id _) as [aid0 |]; [| discriminate E].
    unfold lookup_alloc in E.
    destruct (allocation_id_key aid0) as [k |] eqn:K; [| discriminate E].
    destruct (IM.find k (state_allocs σ')) as [r0 |] eqn:F0; inversion E; subst.
    constructor; cbn; auto; unfold set_alloc; rewrite K.
    - eapply IM_Refine_update; [exact F0 | | exact A].
      intros v Fv. pose proof (IM_Refine_lookup _ _ _ A k) as L. unfold lookup in L.
      rewrite F0, Fv in L. inversion L as [| ? ? (B & Sz & Kd & Wr & Al & _)]; subst.
      repeat split; auto.
    - eapply alloc_inv_keeps; [| exact C5]. intros k0 r Fk. rewrite IP.F.add_o in Fk.
      destruct (IP.F.eq_dec k k0) as [<- |]; [| eauto].
      injection Fk as <-. eexists. split; [exact F0 | reflexivity].
  Qed.

  Lemma tgt_Expose {X Y} w p (k : unit -> memM X) (m : memM Y) Φ σ' tb σ :
    SRa w σ' σ -> (forall σ'', SRa w σ'' σ -> late_rel Φ (k tt) σ'' tb m σ) ->
    late_rel Φ (x <- Expose p ;; k x) σ' tb m σ.
  Proof.
    intros H K. unfold Expose, get_allocs, app_allocs. cbn. apply LR_get_l.
    destruct (alloc_of_ptr p (state_allocs σ')) as [[aid r'] |] eqn:E; cbn; [| now apply K].
    apply LR_get_l, LR_put_l. apply K. eapply SRa_expose; eauto.
  Qed.

  (* the source exposes an object whose record in the target is exposed *)
  Lemma SRa_expose_src w σ1 σ aid o r :
    SRa w σ1 σ -> allocation_id_key aid = Some o -> IM.find o (state_allocs σ) = Some r ->
    (forall r1, IM.find o (state_allocs σ1) = Some r1 -> ar_exposed r1 = true) ->
    SRa w σ1 (mkState (state_memory_stack σ) (state_provenance σ)
                (set_alloc aid (mkAllocRecord (ar_base r) (ar_size r) (ar_kind r) (ar_writable r)
                                  (ar_alive r) true) (state_allocs σ))).
  Proof.
    intros [M F Hp [D L] P U C5] K Fr Ex. constructor; cbn; auto.
    unfold set_alloc. rewrite K. split.
    - intros k. unfold member in *. rewrite IP.F.add_b. unfold IP.F.eqb.
      destruct (IP.F.eq_dec o k) as [<- |]; cbn; [| apply D].
      rewrite D, IP.F.mem_find_b, Fr. tauto.
    - intros k e e' L1 L2. unfold lookup in *. rewrite IP.F.add_o in L2.
      destruct (IP.F.eq_dec o k) as [<- |]; [| eapply L; eauto].
      inversion L2; subst. destruct (L o e r L1 Fr) as (B & Sz & Kd & Wr & Al & _).
      repeat split; cbn; auto.
  Qed.

  (** [ptrtoint] exposes the object its pointer is based on, on both
      sides.  When the two pointers have the same provenance they
      expose the same object.  Otherwise the source's pointer is based
      on an object [o] and the target's has a variable among its
      members: the target's is then based on no object (a variable is
      the key of no record) and exposes nothing, and the variable was
      answered [o], which has stayed exposed in the target since. *)
  Lemma Expose_late w p' p σ' tb σ :
    SRL w (σ', tb) σ -> ptr_relK w p' p ->
    late_rel (fun s1 tb1 (_ : unit) s2 (_ : unit) => SRL w (s1, tb1) s2)
      (Expose p') σ' tb (Expose p) σ.
  Proof.
    intros [HS OK] [A HP]. cbn [fst snd] in HS, OK.
    unfold Expose, get_allocs, app_allocs. cbn.
    apply LR_get_r.
    destruct (alloc_of_ptr p (state_allocs σ)) as [[aid r] |] eqn:Es; cbn.
    2: { apply LR_get_l.
         destruct (alloc_of_ptr p' (state_allocs σ')) as [[aid' r'] |] eqn:Et; cbn.
         - apply LR_get_l, LR_put_l, LR_ret. split; [eapply SRa_expose; eauto | exact OK].
         - apply LR_ret. split; assumption. }
    (* the source exposes an object *)
    pose proof Es as Es0. unfold alloc_of_ptr in Es0.
    destruct (prov_allocation_id (ptr_provenance p)) as [aid0 |] eqn:PA; [| discriminate Es0].
    unfold lookup_alloc in Es0.
    destruct (allocation_id_key aid0) as [o |] eqn:Ko; [| discriminate Es0].
    destruct (IM.find o (state_allocs σ)) as [r0 |] eqn:Fo; inversion Es0; subst aid0 r0.
    clear Es0.
    destruct (@prov_aid_keys _ _ _ _ _ PA Ko) as [NWs Ks].
    (* the target has a record of the object too *)
    pose proof (IM_Refine_lookup _ _ _ (sa_allocs HS) o) as Lo. unfold lookup in Lo.
    rewrite Fo in Lo.
    destruct (IM.find o (state_allocs σ')) as [r' |] eqn:Fo'; inversion Lo as [| ? ? Rr]; subst.
    pose proof (sa_inv HS) as [J K M].
    apply LR_get_l.
    destruct HP as [E | (NW & [E | (NW' & (v & IN & Hv) & ST)])].
    - (* the same provenance *)
      assert (Et : alloc_of_ptr p' (state_allocs σ') = Some (aid, r')).
      { unfold alloc_of_ptr. rewrite E, PA. unfold lookup_alloc. rewrite Ko, Fo'. reflexivity. }
      rewrite Et. cbn. apply LR_get_l, LR_put_l, LR_get_r, LR_put_r, LR_ret.
      split; [| exact OK]. cbn [fst].
      eapply SRa_expose_src with (o := o); [eapply SRa_expose; eauto | exact Ko | exact Fo |].
      cbn. unfold set_alloc. rewrite Ko. intros r1 F1.
      rewrite IP.F.add_eq_o in F1 by reflexivity. injection F1 as <-. reflexivity.
    - rewrite Ks in E. discriminate E.
    - assert (EX : forall r1, IM.find o (state_allocs σ') = Some r1 -> ar_exposed r1 = true).
      { assert (F : Forall (stands w o) (prov_keys (ptr_provenance p')))
          by (apply ST; rewrite Ks; repeat constructor).
        rewrite Forall_forall in F. destruct (F v IN) as [-> | Hans].
        - rewrite (M o Hv) in Fo'. discriminate Fo'.
        - apply (K v o Hans). }
      destruct (alloc_of_ptr p' (state_allocs σ')) as [[aid' r''] |] eqn:Et; cbn.
      + exfalso. unfold alloc_of_ptr in Et.
        destruct (prov_allocation_id (ptr_provenance p')) as [aid1 |] eqn:PA'; [| discriminate Et].
        unfold lookup_alloc in Et.
        destruct (allocation_id_key aid1) as [k' |] eqn:K'; [| discriminate Et].
        destruct (@prov_aid_keys _ _ _ _ _ PA' K') as [_ Ks']. rewrite Ks' in IN.
        destruct IN as [<- | []]. rewrite (M k' Hv) in Et. discriminate Et.
      + apply LR_get_r, LR_put_r, LR_ret. split; [| exact OK]. cbn [fst].
        eapply SRa_expose_src; eauto.
  Qed.

  (** ** [free]

      The model finds the block to free by the provenance of the
      pointer; the implementation, before the event, binds the pointer
      to the block at its address ([block_at]).  The two agree when the
      heap object a pointer is based on is the block found at the
      object's base address ([heap_wf]).  That is a property of one
      state of the model; it follows from the invariant of the model's
      memory ([mem_inv_heap_wf], Theory/ImplRefinesModel/HeapObject.v), which the state
      relation of C36 asks of the target ([SRLi], below). *)

  (* the provenance that [block_at] gives is the object's *)
  Lemma block_at_prov σ z pr o aid :
    block_at σ z = Some (pr, o) -> allocation_id_key aid = Some o ->
    pr = allocation_id_to_prov aid.
  Proof.
    intros B K. rewrite <- (key_to_prov_key _ K). unfold block_at, object_at in B.
    destruct (read_byte_raw_mem (state_mem σ) z) as [[b aidb] |].
    - destruct (allocation_id_key aidb) as [kb |] eqn:Kb; cbn in B.
      + injection B as <- <-. symmetry. now apply key_to_prov_key.
      + destruct (empty_heap_block_at z (state_allocs σ)); cbn in B; [| discriminate B].
        now injection B as <- <-.
    - cbn in B. destruct (empty_heap_block_at z (state_allocs σ)); cbn in B; [| discriminate B].
      now injection B as <- <-.
  Qed.

  Lemma resolve_to_addr bind tb ob p : ptr_to_int (fst (resolve_to bind tb ob p)) = ptr_to_int p.
  Proof.
    unfold resolve_to. destruct (prov_keys (ptr_provenance p)); [reflexivity |].
    destruct ob as [[pr o] |]; [| reflexivity].
    destruct (forallb _ _); cbn [fst]; [apply with_prov_spec | reflexivity].
  Qed.

  Lemma Free_late w p' p σ' tb σ :
    SRL w (σ', tb) σ -> heap_wf σ' -> ptr_relK w p' p ->
    late_rel (fun s1 tb1 (_ : unit) s2 (_ : unit) => SRL w (s1, tb1) s2)
      (Free (fst (resolve_to true tb (block_at σ' (ptr_to_int p')) p'))) σ'
      (snd (resolve_to true tb (block_at σ' (ptr_to_int p')) p'))
      (Free p) σ.
  Proof.
    intros [HS OK] WF [A HP]. cbn [fst snd] in HS, OK.
    set (R := resolve_to true tb (block_at σ' (ptr_to_int p')) p').
    unfold Free, get_allocs. cbn -[free_block]. apply LR_get_r.
    destruct (alloc_of_ptr p (state_allocs σ)) as [[aid r] |] eqn:Es; [| apply LR_ub].
    destruct (ar_kind r) eqn:Kd; try apply LR_ub.
    destruct (ptr_to_int p =? ar_base r)%Z eqn:Bs; [| apply LR_ub]. apply Z.eqb_eq in Bs.
    (* the object the source frees *)
    pose proof Es as Es0. unfold alloc_of_ptr in Es0.
    destruct (prov_allocation_id (ptr_provenance p)) as [aid0 |] eqn:PA; [| discriminate Es0].
    unfold lookup_alloc in Es0.
    destruct (allocation_id_key aid0) as [o |] eqn:Ko; [| discriminate Es0].
    destruct (IM.find o (state_allocs σ)) as [r0 |] eqn:Fo; inversion Es0; subst aid0 r0.
    clear Es0.
    destruct (@prov_aid_keys _ _ _ _ _ PA Ko) as [NWs Ks].
    pose proof (IM_Refine_lookup _ _ _ (sa_allocs HS) o) as Lo. unfold lookup in Lo.
    rewrite Fo in Lo.
    destruct (IM.find o (state_allocs σ')) as [r' |] eqn:Fo'; inversion Lo as [| ? ? Rr]; subst.
    destruct Rr as (Bq & Sz & Kd' & _).
    (* the block at its address is the object *)
    destruct (WF o r' Fo') as [prb Bl]; [congruence |].
    rewrite Bq, <- Bs, <- A in Bl.
    pose proof (@block_at_prov _ _ _ _ _ Bl Ko) as ->.
    assert (H1 : alloc_of_ptr (with_prov p' (allocation_id_to_prov aid)) (state_allocs σ')
                 = Some (aid, r')).
    { unfold alloc_of_ptr. rewrite (proj2 (with_prov_spec p' _)), (@aid_prov_aid _ _ _ _ Ko).
      unfold lookup_alloc. rewrite Ko, Fo'. reflexivity. }
    assert (Q : alloc_of_ptr (fst R) (state_allocs σ') = Some (aid, r')
                /\ ptr_to_int (fst R) = ptr_to_int p /\ table_ok w (snd R)).
    { split; [| split; [subst R; rewrite resolve_to_addr; exact A |]].
      - subst R. unfold resolve_to. rewrite Bl.
        destruct HP as [E | (NW & [E | (NW' & (v & IN & Hv) & ST)])].
        + rewrite E, Ks. cbn. unfold can_stand_for. rewrite Z.eqb_refl. cbn. exact H1.
        + rewrite Ks in E. discriminate E.
        + assert (F : Forall (stands w o) (prov_keys (ptr_provenance p')))
            by (apply ST; rewrite Ks; repeat constructor).
          destruct (prov_keys (ptr_provenance p')) as [| u us]; [destruct IN |].
          rewrite (@stands_can _ _ _ _ OK F). cbn [fst]. exact H1.
      - subst R. unfold resolve_to. rewrite Bl.
        destruct HP as [E | (NW & [E | (NW' & (v & IN & Hv) & ST)])].
        + rewrite E, Ks. cbn. unfold can_stand_for, narrow_candidates. rewrite Z.eqb_refl. cbn.
          exact OK.
        + rewrite Ks in E. discriminate E.
        + assert (F : Forall (stands w o) (prov_keys (ptr_provenance p')))
            by (apply ST; rewrite Ks; repeat constructor).
          destruct (prov_keys (ptr_provenance p')) as [| u us]; [destruct IN |].
          rewrite (@stands_can _ _ _ _ OK F). cbn [snd]. now apply narrow_keeps. }
    destruct Q as (Et & Aq & OK1).
    apply LR_get_l. rewrite Et. cbn -[free_block]. rewrite Kd', Kd.
    replace (ptr_to_int (fst R) =? ar_base r')%Z with true
      by (symmetry; apply Z.eqb_eq; congruence).
    eapply late_rel_mono;
      [| eapply lock_late with (RS := SRa w);
         [intros; eapply SRa_choices; eauto | | exact HS]].
    - intros s1 tb1 [] s2 [] (HS1 & -> & _). split; assumption.
    - eapply lock_bind; [apply lk_free_block; exact Aq |]. intros _ _ _.
      eapply lk_drop_alloc; eauto.
  Qed.

  Lemma handle_free_late w p' p σ' tb σ :
    SRL w (σ', tb) σ -> heap_wf σ' -> ptr_relK w p' p ->
    let R := if (ptr_to_int p' =? ptr_to_int null)%Z then (p', tb)
             else resolve_to true tb (block_at σ' (ptr_to_int p')) p' in
    late_rel (fun s1 tb1 (_ : unit) s2 (_ : unit) => SRL w (s1, tb1) s2)
      (handle_free [DVALUE_Pointer (fst R)]) σ' (snd R) (handle_free [DVALUE_Pointer p]) σ.
  Proof.
    intros HSL WF HP R. pose proof (proj1 HP) as A. subst R. cbn [handle_free].
    rewrite <- A. destruct (ptr_to_int p' =? ptr_to_int null)%Z eqn:N; cbn [fst snd].
    - rewrite N. apply LR_ret. exact HSL.
    - rewrite resolve_to_addr, N. now apply Free_late.
  Qed.

  (* the target computes, the source has its result *)
  Lemma late_tgt_lift {X Y} (c : EOU X) (y : Y) Φ σ' tb σ :
    ok c -> (forall a, c = raise_ret a -> Φ σ' tb a σ y) ->
    late_rel Φ (lift c) σ' tb (Mret y) σ.
  Proof.
    intros [U E] Hr. destruct c; cbn in *; try tauto;
      first [apply LR_oom | apply LR_ret; auto].
  Qed.

  Lemma late_lift_fmap {X1 X2 Y1 Y2} (R : X1 -> X2 -> Prop) (g' : X1 -> Y1) (g : X2 -> Y2)
    (c' : EOU X1) (c : EOU X2) (Φ : State -> Candidates -> Y1 -> State -> Y2 -> Prop) σ' tb σ :
    eou_rel R c' c -> (forall a' a, R a' a -> Φ σ' tb (g' a') σ (g a)) ->
    late_rel Φ (lift (g' <$> c')) σ' tb (lift (g <$> c)) σ.
  Proof.
    intros H K. destruct H; cbn;
      first [apply LR_ub | apply LR_err | apply LR_oom | apply LR_ret; auto].
  Qed.

  Lemma late_lift_same {X} (c : EOU X) (Φ : State -> Candidates -> X -> State -> X -> Prop) σ' tb σ :
    (forall a, Φ σ' tb a σ a) -> late_rel Φ (lift c) σ' tb (lift c) σ.
  Proof.
    intros K. destruct c; cbn;
      first [apply LR_ub | apply LR_err | apply LR_oom | apply LR_ret; auto].
  Qed.
End IntrinsicsLate.
