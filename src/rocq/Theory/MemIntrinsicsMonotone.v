(** * The memory intrinsics are monotone

    The handler of the intrinsics that touch the memory
    ([handle_intrinsicM]: [memcpy], [memmove], [memset], [malloc],
    [free] and the markers of a lifetime), on arguments that refine,
    each at the type the call passes it at.

    An intrinsic that reads the shape of an argument is defined at the
    types of its signature only ([mem_at_sig]), so the target's
    argument has the shape of its type where the source's is poison.
    One fact besides: at length zero nothing is read or written, which
    is what the target does at a pointer where the source, at poison
    and length zero, returns.  A marker of a lifetime fails on poison,
    so it is monotone in its argument; the marker on the literal
    [poison] does not reach the handler ([marker_of_poison]). *)

From Stdlib Require Import List ZArith String Lia Bool.

From ExtLib Require Import Structures.Monads Structures.Functor.

From ITree Require Import Basics.Basics Basics.HeterogeneousRelations.

From Vellvm Require Import
  Numeric
  Utils
  Syntax
  Semantics.VellvmIntegers
  Semantics.Interfaces.Params
  Semantics.EOU
  Semantics.DynamicValues
  Semantics.MemoryBytes
  Semantics.Operations
  Semantics.LLVMEvents
  Semantics.IntrinsicsDefinitions
  Semantics.Interfaces.Memory
  Semantics.Implementations.Memory
  Semantics.Handlers.Memory
  Theory.EOURel
  Theory.ValueRefinement
  Theory.MemoryBytesFacts
  Theory.BytesMonotone
  Theory.PointerRefinement
  Theory.I2F.I2FMemS
  Theory.MemRel.MemRel
  Theory.MemRel.MemRelModel
  Theory.MemoryMonotone
  Theory.DenotationRelations.

Import ListNotations.
Import MonadNotation.

Existing Instance MemoryModelStateV.
Existing Instance MemoryModelPrimitivesV.

Section MemIntrinsics.
  Context {Pa : Params}.

  Abbreviation RP := (@ptr_refine Pa).
  Abbreviation triple :=
    (mem_triple (A1 := ptr) (A2 := ptr) (angel_sem (Pa := Pa)) (angel_sem (Pa := Pa))).
  Abbreviation rel := (mem_rel (A1 := ptr) (A2 := ptr) (angel_sem (Pa := Pa)) (angel_sem (Pa := Pa))).
  Abbreviation byte_ok := (fun b' b : memory_byte => byte_refine RP b' b /\ memory_byte_wf b).

  (* two base values at a base type *)
  Definition bat (t : dtyp_base) (b' b : dvalue_base) : Prop :=
    vat RP (DTYPE_Base t) (DVALUE_Base b') (DVALUE_Base b).

  Lemma vat_base t v' v :
    vat RP (DTYPE_Base t) v' v -> exists b' b, v' = DVALUE_Base b' /\ v = DVALUE_Base b /\ bat t b' b.
  Proof.
    intros H. pose proof H as (_ & T' & T).
    inversion T'; subst; inversion T; subst; do 2 eexists; repeat split; try reflexivity; apply H.
  Qed.

  (* the shapes at a pointer type and at the integer types *)
  Lemma bat_ptr d' d :
    bat DTYPE_Pointer d' d ->
    (d = DVALUE_Poison /\ (d' = DVALUE_Poison \/ exists p', d' = DVALUE_Pointer p'))
    \/ (exists p' p, d' = DVALUE_Pointer p' /\ d = DVALUE_Pointer p /\ RP p' p).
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

  (* at a type that is not that of pointers or of byte values, the
     source is poison or the two are the same *)
  Lemma bat_same t b' b :
    bat t b' b -> t <> DTYPE_Pointer -> (forall sz, t <> DTYPE_B sz) ->
    b = DVALUE_Poison \/ b' = b.
  Proof.
    intros (R & T' & T) NP NB. inversion R as [| ? ? Hb | |]; subst; [now left |].
    destruct Hb; auto.
    - inversion T as [dv t0 Hb' _ | | |]; subst. destruct t; cbn in Hb'; try discriminate.
      contradiction.
    - inversion T as [dv t0 Hb' _ | | |]; subst. destruct t; cbn in Hb'; try discriminate.
      exfalso. eapply NB. reflexivity.
  Qed.

  Lemma post_eq_unit σ' σ : SR σ' σ -> post (@Logic.eq unit) σ' tt σ tt.
  Proof. now split. Qed.

  Lemma to_unit (m' m : memM unit) :
    triple SR m' m (post (fun _ _ : unit => True)) -> triple SR m' m (post Logic.eq).
  Proof.
    intros H. eapply mem_triple_mono; [| | exact H]; auto.
    intros ? [] ? [] [? _]. now split.
  Qed.

  (** *** Nothing is read or written at length zero *)

  Lemma read_bytes_zero p : read_bytes p 0%N = ret [].
  Proof. reflexivity. Qed.

  Lemma write_bytes_nil p : write_bytes p [] = ret tt.
  Proof. reflexivity. Qed.

  Lemma no_overlap_zero (a b : ptr) : no_overlap a 0%N b 0%N = true.
  Proof.
    unfold no_overlap, overlaps; cbn. apply negb_true_iff.
    destruct (_ <=? _)%Z eqn:A; cbn; [| reflexivity]. apply Z.leb_le in A. apply Z.leb_gt. lia.
  Qed.

  Lemma transfer_zero (ov : bool) src dst vol : (if ov then memmove else memcpy) src dst 0%N vol = ret tt.
  Proof.
    destruct ov; unfold memmove, memcpy; [reflexivity |]. now rewrite no_overlap_zero.
  Qed.

  (** *** Copying, on pointers that refine *)

  Lemma no_overlap_addr (a' a b' b : ptr) n :
    RP a' a -> RP b' b -> no_overlap a' n b' n = no_overlap a n b n.
  Proof.
    intros Ha Hb. unfold no_overlap, overlaps; cbn.
    now rewrite (ptr_refine_addr Ha), (ptr_refine_addr Hb).
  Qed.

  Lemma transfer_mono (ov : bool) src' src dst' dst size vol :
    RP src' src -> RP dst' dst ->
    triple SR ((if ov then memmove else memcpy) src' dst' size vol)
      ((if ov then memmove else memcpy) src dst size vol) (post Logic.eq).
  Proof.
    intros Hs Hd. apply to_unit.
    assert (M : triple SR (src_bytes <- read_bytes src' size;; write_bytes dst' src_bytes)
                  (src_bytes <- read_bytes src size;; write_bytes dst src_bytes)
                  (post (fun _ _ : unit => True))).
    { eapply mem_triple_bind; [now apply read_bytes_mono |].
      intros bs' bs σ' σ [Hσ F]. revert σ' σ Hσ. now apply write_bytes_mono. }
    destruct ov; unfold memmove, memcpy; [exact M |].
    rewrite (no_overlap_addr size Hd Hs), (ptr_refine_addr Hs), (ptr_refine_addr Hd).
    destruct (_ || _); [exact M | intros ? ? ?; apply MR_ub].
  Qed.

  Lemma handle_memtransfer_mono ov tl d' d s' s l' l v' v :
    bat DTYPE_Pointer d' d -> bat DTYPE_Pointer s' s ->
    tl <> DTYPE_Pointer -> (forall sz, tl <> DTYPE_B sz) -> bat tl l' l ->
    bat (DTYPE_I 1) v' v ->
    triple SR (handle_memtransfer ov [d'; s'; l'; v']) (handle_memtransfer ov [d; s; l; v])
      (post Logic.eq).
  Proof.
    intros Hd Hs NP NB Hl Hv.
    destruct (bat_same Hv) as [-> | ->]; [discriminate | discriminate | |].
    { intros ? ? ?. cbn. apply MR_err. }
    destruct v; try (intros ? ? ?; cbn; apply MR_err).
    destruct (bat_same Hl NP NB) as [-> | ->].
    { intros ? ? ?. cbn. apply MR_ub. }
    unfold handle_memtransfer.
    destruct l; try (intros ? ? ?; cbn; apply MR_ub); try (intros ? ? ?; cbn; apply MR_err).
    all: destruct (bat_ptr Hd) as [[-> Hd'] | (pd' & pd & -> & -> & Rd)];
      destruct (bat_ptr Hs) as [[-> Hs'] | (ps' & ps & -> & -> & Rs)];
      cbn -[memcpy memmove];
      try (now apply transfer_mono);
      (destruct (_ =? 0)%N eqn:Z; [| intros ? ? ?; apply MR_ub]; apply N.eqb_eq in Z;
       try destruct Hd' as [-> | [? ->]]; try destruct Hs' as [-> | [? ->]];
       cbn -[memcpy memmove]; rewrite ?Z, ?N.eqb_refl, ?transfer_zero;
       intros ? ? ?; apply MR_ret; now split).
  Qed.

  (** *** Filling *)

  Lemma bat_int sz b' b :
    bat (DTYPE_I sz) b' b -> b' = DVALUE_Poison \/ exists x, b' = DVALUE_I sz x.
  Proof.
    intros (_ & T' & _). inversion T' as [dv t Hb _ | | |]; subst; [| now left].
    destruct b'; cbn in Hb; try discriminate; [| now left].
    apply Pos.eqb_eq in Hb; subst. right. eauto.
  Qed.

  Lemma byte_ok_same (b : memory_byte) : memory_byte_wf b -> byte_ok b b.
  Proof. intros W. split; [apply bv_refine_refl; apply ptr_refine_refl | exact W]. Qed.

  Lemma memset_mono' dst' dst b' b len vol' vol :
    RP dst' dst -> byte_ok b' b ->
    triple SR (memset dst' b' len vol') (memset dst b len vol) (post Logic.eq).
  Proof.
    intros Hd Hb. apply to_unit. unfold memset. apply write_bytes_mono; [exact Hd |].
    now apply Forall2_repeatN.
  Qed.

  Lemma memset_zero dst b vol : memset dst b 0%N vol = ret tt.
  Proof. reflexivity. Qed.

  (* the destination and the length, once the byte is known *)
  Lemma memset_tail szl d' d (b' b : memory_byte) l' l vol' vol :
    bat DTYPE_Pointer d' d -> byte_ok b' b -> bat (DTYPE_I szl) l' l ->
    triple SR
      (size <- match l' with
              | DVALUE_I _ len => ret (Z.to_N (unsigned len))
              | DVALUE_Poison => mub "memset with poison length."
              | _ => merr "Unsupported arguments to memset."
              end;;
       match d' with
       | DVALUE_Pointer dst => memset dst b' size vol'
       | DVALUE_Poison =>
           if (size =? 0)%N then ret tt
           else mub "memset with a poison destination and nonzero length."
       | _ => merr "Unsupported arguments to memset."
       end)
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
       end)
      (post Logic.eq).
  Proof.
    intros Hd Hb Hl.
    destruct (bat_same Hl) as [-> | ->]; [discriminate | discriminate | |].
    { intros ? ? ?. cbn. apply MR_ub. }
    destruct l; try (intros ? ? ?; cbn; apply MR_ub); try (intros ? ? ?; cbn; apply MR_err).
    destruct (bat_ptr Hd) as [[-> Hd'] | (pd' & pd & -> & -> & Rd)]; cbn -[memset].
    - destruct (_ =? 0)%N eqn:Z; [| intros ? ? ?; apply MR_ub]. apply N.eqb_eq in Z.
      destruct Hd' as [-> | [? ->]]; cbn -[memset]; rewrite ?Z, ?memset_zero;
        intros ? ? ?; apply MR_ret; now split.
    - now apply memset_mono'.
  Qed.

  Lemma handle_memset_mono szl d' d b' b l' l v' v :
    bat DTYPE_Pointer d' d -> bat (DTYPE_I 8) b' b -> bat (DTYPE_I szl) l' l ->
    bat (DTYPE_I 1) v' v ->
    triple SR (handle_memset [d'; b'; l'; v']) (handle_memset [d; b; l; v]) (post Logic.eq).
  Proof.
    intros Hd Hb Hl Hv.
    destruct (bat_same Hv) as [-> | ->]; [discriminate | discriminate | |].
    { intros ? ? ?. cbn. apply MR_err. }
    destruct v; try (intros ? ? ?; cbn; apply MR_err).
    unfold handle_memset.
    destruct (bat_same Hb) as [-> | ->]; [discriminate | discriminate | |].
    - destruct (bat_int Hb) as [-> | [y ->]]; cbn -[memset].
      + eapply memset_tail; eauto. apply poison_byte_ok.
      + eapply memset_tail; eauto. split; [now apply byte_refine_poison | reflexivity].
    - destruct b; try (intros ? ? ?; cbn; apply MR_err);
        cbn -[memset Pos.eqb];
        try (destruct (Pos.eqb _ _); [| intros ? ? ?; cbn; apply MR_err]);
        cbn -[memset]; eapply memset_tail; eauto;
        first [apply poison_byte_ok | now apply byte_ok_same].
  Qed.

  (** *** The markers of a lifetime

      On poison the source fails. *)

  Lemma src_Set_lifetime_nil {X} (m' : memM X) Φ σ' σ alive p :
    ptr_provenance p = nil_prov -> rel Φ m' σ' (Set_lifetime alive p) σ.
  Proof.
    intros N. unfold Set_lifetime, get_allocs. cbn. apply MR_get_r.
    rewrite (alloc_of_ptr_nil _ _ N). apply MR_err.
  Qed.

  Lemma Set_lifetime_mono alive p' p :
    RP p' p -> triple SR (Set_lifetime alive p') (Set_lifetime alive p) (post Logic.eq).
  Proof.
    intros [A [N | E]].
    - intros σ' σ _. now apply src_Set_lifetime_nil.
    - rewrite (@ptr_ext _ _ _ A E). apply ls_triple_unit, ls_Set_lifetime.
  Qed.

  Lemma marker_mono alive d' d :
    bat DTYPE_Pointer d' d ->
    triple SR (handle_lifetime alive [d']) (handle_lifetime alive [d]) (post Logic.eq).
  Proof.
    intros Hd. destruct (bat_ptr Hd) as [[-> _] | (pd' & pd & -> & -> & Rd)].
    - intros ? ? ?. cbn. apply MR_err.
    - now apply Set_lifetime_mono.
  Qed.

  Lemma marker2_mono alive x' x d' d :
    bat DTYPE_Pointer d' d ->
    triple SR (handle_lifetime alive [x'; d']) (handle_lifetime alive [x; d]) (post Logic.eq).
  Proof.
    intros Hd. destruct (bat_ptr Hd) as [[-> _] | (pd' & pd & -> & -> & Rd)].
    - intros ? ? ?. destruct x; cbn; apply MR_err.
    - destruct x', x; apply Set_lifetime_mono; exact Rd.
  Qed.

  (** *** The handler *)

  Lemma to_base_cases (vs : list dvalue) :
    (exists s, map_monad dvalue_to_dvalue_base vs = raise_error s)
    \/ (exists bs, map_monad dvalue_to_dvalue_base vs = raise_ret bs
                   /\ vs = List.map DVALUE_Base bs).
  Proof.
    induction vs as [| v vs IH]; cbn; [right; exists []; auto |].
    destruct v; cbn; eauto.
    destruct IH as [[s ->] | (bs & -> & ->)]; cbn; eauto.
  Qed.

  Lemma targs_fst a' a : targs RP a' a -> List.map fst a' = List.map fst a.
  Proof. induction 1 as [| x y l l' [E _] _ IH]; cbn; congruence. Qed.

  Lemma targs_snd a' a :
    targs RP a' a -> Forall2 (dvalue_refine RP) (List.map snd a') (List.map snd a).
  Proof. induction 1 as [| x y l l' [_ V] _ IH]; cbn; constructor; auto. apply V. Qed.

  (* a source that fails once the arguments are converted *)
  Lemma src_conv_err {X Y} vs s (m' : memM X) Φ σ' σ :
    rel Φ m' σ' (a <- lift (map_monad dvalue_to_dvalue_base vs);; (merr s : memM Y)) σ.
  Proof. destruct (to_base_cases vs) as [[e ->] | (bs & -> & _)]; cbn; apply MR_err. Qed.

  Lemma ret_same t (x : dvalue) : ret_to RP t (inr x) (inr x).
  Proof. cbn. split; [apply dvalue_refine_refl, ptr_refine_refl | auto]. Qed.

  Ltac sig_inv SG :=
    do 60 (first
      [ discriminate SG
      | match type of SG with
        | context [List.map fst ?a] => is_var a; destruct a as [| [? ?] ?]; cbn in SG
        | context [match ?x with _ => _ end] => is_var x; destruct x; cbn in SG
        end
      | idtac ]).

  Ltac args_inv H :=
    unfold DenotationRelations.targs in H;
    repeat match goal with
      | H : Forall2 _ _ (_ :: _) |- _ =>
          let a := fresh "a" in let V := fresh "V" in
          inversion H as [| a ? ? ? V ?]; subst; clear H; destruct a as [? ?]; cbn in V;
          destruct V as [-> V]; apply vat_base in V as (? & ? & -> & -> & V)
      | H : Forall2 _ _ [] |- _ => inversion H; subst; clear H
      end.

  Ltac done_unit :=
    let σ' := fresh in let σ := fresh in
    intros [] [] σ' σ [? _]; apply MR_ret; split; [assumption | apply ret_same].

  Theorem handle_intrinsicM_mono t name args' args va' va :
    targs RP args' args ->
    triple SR (handle_intrinsicM (Intrinsic t name args' va'))
      (handle_intrinsicM (Intrinsic t name args va)) (post (ret_to RP t)).
  Proof.
    intros H. unfold handle_intrinsicM. cbn zeta.
    rewrite (targs_fst H).
    destruct (lookup_intrinsic name) as [[] |] eqn:L;
      try (intros ? ? ?; apply src_conv_err).
    - (* memcpy *)
      unfold mem_at_sig. destruct (sig_memtransfer _ _) eqn:SG;
        [| intros ? ? ?; apply src_conv_err].
      unfold sig_memtransfer in SG. sig_inv SG; args_inv H; cbn -[handle_memcpy];
        (eapply mem_triple_bind;
         [eapply handle_memtransfer_mono; eauto; discriminate | done_unit]).
    - (* memmove *)
      unfold mem_at_sig. destruct (sig_memtransfer _ _) eqn:SG;
        [| intros ? ? ?; apply src_conv_err].
      unfold sig_memtransfer in SG. sig_inv SG; args_inv H; cbn -[handle_memmove];
        (eapply mem_triple_bind;
         [eapply handle_memtransfer_mono; eauto; discriminate | done_unit]).
    - (* memset *)
      unfold mem_at_sig. destruct (sig_memset _ _) eqn:SG;
        [| intros ? ? ?; apply src_conv_err].
      unfold sig_memset in SG. sig_inv SG; args_inv H; cbn -[handle_memset];
        (eapply mem_triple_bind; [eapply handle_memset_mono; eauto | done_unit]).
    - (* malloc *)
      destruct (to_base_cases (List.map snd args)) as [[e E] | (bs & E & EM)];
        [intros ? ? ?; rewrite E; cbn; apply MR_err |].
      pose proof (targs_snd H) as F. rewrite EM in F. rewrite E.
      remember (List.map snd args') as vs' eqn:EV. clear EV EM E H.
      destruct bs as [| [] []]; try (intros ? ? ?; cbn; apply MR_err).
      all: cbn in F; inversion F as [| v' ? l' ? Hv Hl]; subst; inversion Hl; subst;
        inversion Hv as [| ? ? Hb | |]; subst;
        (apply base_refine_rigid in Hb; [| reflexivity]); subst;
        cbn -[handle_malloc];
        (eapply mem_triple_bind; [apply handle_malloc_mono |]);
        intros q' q σ' σ [Hσ ->]; apply MR_ret; split; [assumption | apply ret_same].
    - (* free *)
      destruct (to_base_cases (List.map snd args)) as [[e E] | (bs & E & EM)];
        [intros ? ? ?; rewrite E; cbn; apply MR_err |].
      pose proof (targs_snd H) as F. rewrite EM in F. rewrite E.
      remember (List.map snd args') as vs' eqn:EV. clear EV EM E H.
      destruct bs as [| [] []];
        try (intros ? ? ?; cbn; first [apply MR_err | apply MR_ub]).
      cbn in F; inversion F as [| v' ? l' ? Hv Hl]; subst; inversion Hl; subst;
        inversion Hv as [| ? ? Hb | |]; subst; inversion Hb; subst.
      cbn -[handle_free].
      eapply mem_triple_bind;
        [apply handle_free_mono; constructor; [apply base_refine_Pointer; assumption | constructor] | done_unit].
    - (* lifetime.start *)
      unfold mem_at_sig. destruct (sig_lifetime _ _) eqn:SG;
        [| intros ? ? ?; apply src_conv_err].
      unfold sig_lifetime in SG. sig_inv SG; args_inv H; cbn -[handle_lifetime];
        (eapply mem_triple_bind;
         [first [eapply marker_mono | eapply marker2_mono]; eassumption | done_unit]).
    - (* lifetime.end *)
      unfold mem_at_sig. destruct (sig_lifetime _ _) eqn:SG;
        [| intros ? ? ?; apply src_conv_err].
      unfold sig_lifetime in SG. sig_inv SG; args_inv H; cbn -[handle_lifetime];
        (eapply mem_triple_bind;
         [first [eapply marker_mono | eapply marker2_mono]; eassumption | done_unit]).
  Qed.

End MemIntrinsics.
