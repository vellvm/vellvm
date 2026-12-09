(** * Correctness of [build]: VeLLVM's memory operations, executed.

    [mexec] runs a [memM] computation as a partial function, mirroring [memM_interp];
    [br_memM] reduces a refinement goal about [memM_interp] to its successful runs. *)

From Stdlib Require Import ZArith List String Bool PArith Lia.
From ITree Require Import ITree Eq HeterogeneousRelations.
From ExtLib Require Import Structures.Maps Structures.Monads.
From Vellvm Require Import
  Utils Syntax Params EOU VellvmIntegers Operations
  Semantics.LLVMEvents Semantics.DynamicValues Semantics.MemoryBytes
  Interfaces.Memory Implementations.Memory Handlers.
From Vellvm Require Import Numeric.Integers Utils.rutt_cutoff.
From Vellvm.Codegen Require Import Lib.Lists Sem.Events Source.LMach ISel.BuildOperand
  ISel.BuildBlock.
Import ListNotations ITreeNotations.
Import ITree.Eq.Eqit.
Local Open Scope itree_scope.
Local Open Scope Z_scope.

Section Exec.
  Context {Pa : Params}.
  Existing Instance MemoryModelPrimitivesV.

  Fixpoint mexec {X} (m : memM X) (σ : state) {struct m} : option (state * X) :=
    match m with
    | Mret x => Some (σ, x)
    | Moom _ | Mub _ | Merr _ => None
    | Mget k => mexec (k σ) σ
    | Mput σ' k => mexec (k tt) σ'
    | Mchoose c k =>
        match c return (memCType c -> memM X) -> option (state * X) with
        | Cnext_key _ align => fun k =>
            mexec (k (next_key_with_alignment (Memory_stack_memory (state_memory_stack σ)) align)) σ
        | Cfresh_prov => fun k =>
            let p' := next_provenance (state_provenance σ) in
            mexec (k p') {| state_memory_stack := state_memory_stack σ; state_provenance := p' |}
        | Cexposed_prov => fun k => mexec (k None) σ
        end k
    end.

  Lemma mexec_bind {X Y} (m : memM X) (f : X -> memM Y) σ :
    mexec (memS_bind m f) σ = match mexec m σ with Some (σ', x) => mexec (f x) σ' | None => None end.
  Proof.
    revert σ. induction m as [| | | |k IH|σ0 k IH|c k IH]; intros σ; cbn; auto.
    destruct c; cbn; auto.
  Qed.

  Lemma mexec_bind_some {X Y} (m : memM X) (f : X -> memM Y) σ r :
    mexec (memS_bind m f) σ = Some r -> exists σ' x, mexec m σ = Some (σ', x) /\ mexec (f x) σ' = Some r.
  Proof.
    rewrite mexec_bind. destruct (mexec m σ) as [[σ' x]|]; [|discriminate]. eauto.
  Qed.

  Lemma mexec_lift {X} (x : EOU X) σ r : mexec (lift x) σ = Some r -> exists v, x = raise_ret v /\ r = (σ, v).
  Proof. destruct x; cbn; try discriminate. intros H; injection H as <-. eauto. Qed.

  Context {D2 : Type -> Type} (RC : prerel CallL D2) (RC' : postrel CallL D2).

  Lemma br_memM {R1 R2 X} (RR : R1 -> R2 -> Prop) (m : memM X) σ (K : state * X -> itree (CallL +' CgE) R1) t :
    (forall p, mexec m σ = Some p -> brefines RC RC' RR (K p) t) ->
    brefines RC RC' RR (ITree.bind (memM_interp (E := CallL +' CgE) m σ) K) t.
  Proof.
    revert σ. induction m as [| | | |k IH|σ0 k IH|c k IH]; intros σ H; cbn.
    - unfold brefines. cbn. rewrite bind_ret_l. now apply H.
    - apply br_raiseOOM_l.
    - apply br_raiseUB_l.
    - apply br_raise_l.
    - now apply IH.
    - now apply IH.
    - destruct c; cbn in *.
      + now apply IH.
      + unfold brefines. rewrite bind_bind. cbn. rewrite bind_ret_l. now apply IH.
      + now apply IH.
  Qed.

  Lemma br_lm_mem {R1 R2 X} (RR : R1 -> R2 -> Prop) (ev : MemoryE X) σ (K : state * X -> itree (CallL +' CgE) R1) t :
    (forall p, mexec (handle_memoryM ev) σ = Some p -> brefines RC RC' RR (K p) t) ->
    brefines RC RC' RR (ITree.bind (lm_mem (E := CallL +' CgE) ev σ) K) t.
  Proof. apply br_memM. Qed.
End Exec.

Import MonadNotation.
Local Open Scope monad_scope.

Lemma eou_map_monad_acc {A B} (f : A -> EOU B) l r :
  map_monad_acc f l = ret r -> Forall2 (fun a b => f a = ret b) l r.
Proof.
  unfold map_monad_acc.
  assert (H : forall l acc r, (fix loop acc l :=
                   match l with
                   | [] => ret (rev_append acc [])
                   | a::l' => b <- f a;; loop (b::acc) l'
                   end) acc l = ret r -> exists r', r = rev_append acc r' /\ Forall2 (fun a b => f a = ret b) l r').
  { induction l0 as [|a l0 IH]; intros acc r0 H; cbn in H.
    - injection H as <-. exists []. split; [reflexivity|constructor].
    - destruct (f a) as [| | |b] eqn:Hf; try discriminate. destruct (IH _ _ H) as (r' & -> & F).
      exists (b :: r'). split; [reflexivity|constructor; auto]. }
  intros Hl. destruct (H l [] r Hl) as (r' & -> & F). exact F.
Qed.

Lemma Nlength_h {A} (l : list A) : forall acc, N.length_h l acc = (acc + N.of_nat (length l))%N.
Proof. induction l as [|x l IH]; intros acc; cbn [N.length_h length]; [lia|]. rewrite IH. lia. Qed.

Lemma Nlength {A} (l : list A) : N.length l = N.of_nat (length l).
Proof. unfold N.length. rewrite Nlength_h. lia. Qed.

(** ** Consecutive pointers, reads and writes of bytes. *)
Section Bytes.
  Context {Pa : Params}.
  Existing Instance MemoryModelPrimitivesV.
  (** The sizes of the finite parameters ([PFin]); [Sizeof] leaves them abstract. *)
  Hypothesis sz_b8 : alloc_size_dtyp (DTYPE_B 8) = 1%N.

  Lemma pbo_spec (p q : ptr) ix : ptr_byte_offset p ix = ret q ->
    ptr_to_int q = ptr_to_int p + to_Z ix /\ ptr_provenance q = ptr_provenance p.
  Proof.
    unfold ptr_byte_offset. rewrite sz_b8. cbn [Z.of_N]. rewrite Z.mul_1_l.
    intros H. split; [exact (ptr_to_int_int_to_ptr _ _ H)|exact (int_to_ptr_provenance _ _ H)].
  Qed.

  Lemma consec_aux (p : ptr) k : forall s x ptrs,
    Forall2 (fun a b => from_Z (Z.of_N a) = ret b) (Nseq s k) x ->
    Forall2 (fun a b => ptr_byte_offset p a = ret b) x ptrs ->
    length ptrs = k /\ forall i q, nth_error ptrs i = Some q ->
      ptr_to_int q = ptr_to_int p + Z.of_N s + Z.of_nat i /\ ptr_provenance q = ptr_provenance p.
  Proof.
    induction k as [|k IH]; intros s x ptrs H1 H2; cbn [Nseq] in H1.
    - inversion H1; subst. inversion H2; subst. split; [reflexivity|]. intros [|i] q H; discriminate.
    - inversion H1 as [|a ix l x' Ha Hl]; subst. inversion H2 as [|ix' q l' ptrs' Hq Hl']; subst.
      destruct (IH _ _ _ Hl Hl') as [Hlen Hn]. split; [cbn; now rewrite <- Hlen|].
      apply from_Z_to_Z in Ha. apply pbo_spec in Hq as [Hq1 Hq2].
      intros [|i] q' H; cbn in H.
      + injection H as <-. rewrite Hq1, Ha. split; [lia|exact Hq2].
      + destruct (Hn i q' H) as [E1 E2]. rewrite E1, N2Z.inj_succ. split; [lia|exact E2].
  Qed.

  Lemma consec_spec (p : ptr) n ptrs : get_consecutive_ptrs p n = ret ptrs ->
    length ptrs = N.to_nat n /\ forall i q, nth_error ptrs i = Some q ->
      ptr_to_int q = ptr_to_int p + Z.of_nat i /\ ptr_provenance q = ptr_provenance p.
  Proof.
    unfold get_consecutive_ptrs, intptr_seq. rewrite seq_map_monad_acc_eq, N_to_nat_safe_eq.
    destruct (map_monad _ (Nseq 0 _)) as [| | |ixs] eqn:Hs; cbn; try discriminate.
    intros Hm. apply eou_map_monad_acc in Hm. apply map_monad_EOU_Forall2 in Hs.
    destruct (consec_aux p _ 0 Hs Hm) as [H1 H2]. split; auto.
    intros i q H. destruct (H2 i q H) as [E1 E2]. split; [lia|exact E2].
  Qed.

  Definition rdm (σ : state) (k : Z) : option byte := read_byte_raw_mem (mem_of σ) k.

  Lemma mexec_read_byte (p : ptr) σ r : mexec (Read_byte p) σ = Some r ->
    exists aid, rdm σ (ptr_to_int p) = Some (snd r, aid) /\
      access_allowed (ptr_provenance p) aid = true /\ fst r = σ.
  Proof.
    unfold Read_byte, read_byte_raw, rdm. cbn. unfold mem_of.
    destruct (read_byte_raw_mem _ _) as [[mb aid]|]; cbn; [|discriminate].
    destruct (access_allowed _ _) eqn:E; cbn; [|discriminate]. intros H; injection H as <-. eauto.
  Qed.

  Definition setb (σ : state) (k : Z) (b : byte) : state :=
    mkState (mkMemoryStack (set_byte_raw_mem (mem_of σ) k b) (fs_of σ) (Memory_stack_heap (state_memory_stack σ)))
      (state_provenance σ).

  Lemma mexec_write_byte (p : ptr) b σ r : mexec (Write_byte p b) σ = Some r ->
    exists mb aid, rdm σ (ptr_to_int p) = Some (mb, aid) /\ access_allowed (ptr_provenance p) aid = true /\
      r = (setb σ (ptr_to_int p) (b, aid), tt).
  Proof.
    unfold Write_byte, read_byte_raw, set_byte_raw, rdm. cbn. unfold mem_of.
    destruct (read_byte_raw_mem _ _) as [[mb aid]|]; cbn; [|discriminate].
    destruct (access_allowed _ _) eqn:E; cbn; [|discriminate]. intros H; injection H as <-. eauto.
  Qed.

  Lemma rdm_setb σ k b k' : rdm (setb σ k b) k' = if Z.eq_dec k' k then Some b else rdm σ k'.
  Proof.
    unfold rdm, setb, mem_of, read_byte_raw_mem, set_byte_raw_mem; cbn.
    destruct (Z.eq_dec k' k) as [->|Hne].
    - apply (lookup_add_eq k b).
    - apply (lookup_add_ineq k' k b); auto.
  Qed.

  Lemma mexec_read_loop (pr : Provenance.prov) ptrs : forall acc σ r,
    (forall q, In q ptrs -> ptr_provenance q = pr) ->
    mexec ((fix loop acc l := match l with
                              | [] => ret (rev_append acc [])
                              | a :: l' => b <- read_byte a;; loop (b :: acc) l'
                              end) acc ptrs) σ = Some r ->
    exists bs, r = (σ, rev_append acc bs) /\
      Forall2 (fun q mb => exists aid, rdm σ (ptr_to_int q) = Some (mb, aid) /\ access_allowed pr aid = true) ptrs bs.
  Proof.
    induction ptrs as [|q ptrs IH]; intros acc σ r Hpr H.
    - cbn in H. injection H as <-. exists []. auto.
    - change (mexec (memS_bind (Read_byte q) (fun b => (fix loop acc l := match l with
                              | [] => ret (rev_append acc [])
                              | a :: l' => b <- read_byte a;; loop (b :: acc) l'
                              end) (b :: acc) ptrs)) σ = Some r) in H.
      apply mexec_bind_some in H as (σ1 & mb & H1 & H2).
      destruct (mexec_read_byte _ _ H1) as (aid & Hr & Ha & Hs). cbn in Hr, Hs. subst σ1.
      rewrite (Hpr q (or_introl eq_refl)) in Ha.
      destruct (IH _ _ _ (fun q' Hq' => Hpr q' (or_intror Hq')) H2) as (bs & -> & F).
      exists (mb :: bs). split; [reflexivity|]. constructor; eauto.
  Qed.

  Lemma mexec_read_bytes (p : ptr) n σ r : mexec (read_bytes p n) σ = Some r ->
    fst r = σ /\ length (snd r) = N.to_nat n /\
    forall i, (i < N.to_nat n)%nat -> exists aid,
      rdm σ (ptr_to_int p + Z.of_nat i) = Some (nth i (snd r) poison_memory_byte, aid) /\
      access_allowed (ptr_provenance p) aid = true.
  Proof.
    unfold read_bytes. intros H. apply mexec_bind_some in H as (σ1 & ptrs & H1 & H2).
    apply mexec_lift in H1 as (v & Hv & Hr). injection Hr as <- <-.
    apply consec_spec in Hv as [Hl Hn].
    unfold map_monad_acc in H2. apply (mexec_read_loop (pr := ptr_provenance p)) in H2 as (bs & -> & F).
    2:{ intros q Hq. apply In_nth_error in Hq as (i & Hi). exact (proj2 (Hn i q Hi)). }
    cbn [rev_append fst snd].
    split; [reflexivity|]. rewrite <- (Forall2_length F). split; [exact Hl|].
    intros i Hi. destruct (nth_error ptrs i) as [q|] eqn:Hq; [|apply nth_error_None in Hq; lia].
    rewrite <- (proj1 (Hn i q Hq)).
    destruct (Forall2_nth_l _ _ _ F _ _ Hq) as (mb & Hmb & aid & Hr & Ha).
    rewrite (nth_error_nth _ _ _ Hmb). eauto.
  Qed.

  Lemma rdm_setb_ne σ k b k' : k' <> k -> rdm (setb σ k b) k' = rdm σ k'.
  Proof. intros H. rewrite rdm_setb. destruct (Z.eq_dec k' k); [contradiction|reflexivity]. Qed.

  Lemma mexec_write_zip pr ptrs : forall bytes a σ r, length bytes = length ptrs ->
    (forall i q, nth_error ptrs i = Some q -> ptr_to_int q = a + Z.of_nat i /\ ptr_provenance q = pr) ->
    mexec (loop_monad (fun '(q, b) => write_byte q b) (zip ptrs bytes)) σ = Some r ->
    fs_of (fst r) = fs_of σ /\ state_provenance (fst r) = state_provenance σ /\
    (forall k, ~ (a <= k < a + Z.of_nat (length ptrs)) -> rdm (fst r) k = rdm σ k) /\
    (forall i, (i < length ptrs)%nat -> exists mb aid,
       rdm σ (a + Z.of_nat i) = Some (mb, aid) /\ access_allowed pr aid = true /\
       rdm (fst r) (a + Z.of_nat i) = Some (nth i bytes poison_memory_byte, aid)).
  Proof.
    induction ptrs as [|q ptrs IH]; intros [|b bytes] a σ r Hl Ha H; cbn in Hl; try discriminate.
    - cbn in H. injection H as <-. cbn. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. intros i Hi; lia.
    - injection Hl as Hl.
      change (mexec (memS_bind (Write_byte q b) (fun _ => loop_monad (fun '(q, b) => write_byte q b) (zip ptrs bytes))) σ = Some r) in H.
      apply mexec_bind_some in H as (σ1 & u & H1 & H2).
      destruct (mexec_write_byte _ _ _ H1) as (mb & aid & Hr & Hacc & Hs). injection Hs as -> ->.
      destruct (Ha 0%nat q eq_refl) as [Hq Hqp]. rewrite Z.add_0_r in Hq. rewrite Hq, Hqp in *.
      assert (Ha' : forall i q', nth_error ptrs i = Some q' -> ptr_to_int q' = a + 1 + Z.of_nat i /\ ptr_provenance q' = pr)
        by (intros i q' H'; destruct (Ha (S i) q' H') as [E1 E2]; split; [lia|exact E2]).
      destruct (IH bytes (a + 1) _ _ Hl Ha' H2) as (F1 & F0 & F2 & F3).
      split; [exact F1|]. split; [exact F0|]. split.
      + intros k Hk. cbn [length] in Hk. rewrite F2 by lia. apply rdm_setb_ne. lia.
      + intros [|i] Hi; cbn [length] in Hi.
        * rewrite Z.add_0_r. exists mb, aid. split; [exact Hr|]. split; [exact Hacc|].
          rewrite F2 by lia. rewrite rdm_setb. destruct (Z.eq_dec a a); [reflexivity|contradiction].
        * destruct (F3 i ltac:(lia)) as (mb' & aid' & E0 & Ea & E1).
          replace (a + Z.of_nat (S i)) with (a + 1 + Z.of_nat i) by lia.
          exists mb', aid'. rewrite rdm_setb_ne in E0 by lia. auto.
  Qed.

  Lemma mexec_write_bytes (p : ptr) bytes σ r : mexec (write_bytes p bytes) σ = Some r ->
    fs_of (fst r) = fs_of σ /\ state_provenance (fst r) = state_provenance σ /\
    (forall k, ~ (ptr_to_int p <= k < ptr_to_int p + Z.of_nat (length bytes)) -> rdm (fst r) k = rdm σ k) /\
    (forall i, (i < length bytes)%nat -> exists mb aid,
       rdm σ (ptr_to_int p + Z.of_nat i) = Some (mb, aid) /\ access_allowed (ptr_provenance p) aid = true /\
       rdm (fst r) (ptr_to_int p + Z.of_nat i) = Some (nth i bytes poison_memory_byte, aid)).
  Proof.
    unfold write_bytes. intros H. apply mexec_bind_some in H as (σ1 & ptrs & H1 & H2).
    apply mexec_lift in H1 as (v & Hv & Hr). injection Hr as <- <-.
    apply consec_spec in Hv as [Hl Hn]. rewrite Nlength, Nnat.Nat2N.id in Hl.
    rewrite zip_acc_eq in H2. rewrite <- Hl.
    eapply mexec_write_zip; eauto.
  Qed.

  Lemma lookup_aaia {A} (l : list A) : forall a m k,
    lookup k (add_all_index_acc l a m) =
    if (a <=? k) && (k <? a + Z.of_nat (length l)) then nth_error l (Z.to_nat (k - a)) else lookup k m.
  Proof.
    induction l as [|x l IH]; intros a m k; cbn [add_all_index_acc length].
    - cbn [Z.of_nat]. destruct ((a <=? k) && (k <? a + 0)) eqn:E; auto. apply andb_true_iff in E as [E1 E2].
      apply Z.leb_le in E1. apply Z.ltb_lt in E2. lia.
    - rewrite IH. destruct (Z.eq_dec k a) as [->|Hne].
      + replace ((a + 1 <=? a) && _) with false by (symmetry; apply andb_false_iff; left; apply Z.leb_gt; lia).
        replace ((a <=? a) && _) with true by (symmetry; apply andb_true_iff; split; [apply Z.leb_le|apply Z.ltb_lt]; lia).
        rewrite Z.sub_diag. apply lookup_add_eq.
      + rewrite lookup_add_ineq by auto.
        destruct ((a + 1 <=? k) && (k <? a + 1 + Z.of_nat (length l))) eqn:E.
        * apply andb_true_iff in E as [E1 E2]. apply Z.leb_le in E1. apply Z.ltb_lt in E2.
          replace ((a <=? k) && _) with true by (symmetry; apply andb_true_iff; split; [apply Z.leb_le|apply Z.ltb_lt]; lia).
          replace (Z.to_nat (k - a)) with (S (Z.to_nat (k - (a + 1)))) by lia. reflexivity.
        * replace ((a <=? k) && (k <? a + Z.of_nat (S (length l)))) with false; auto.
          symmetry. apply andb_false_iff in E as [E|E]; apply andb_false_iff.
          -- apply Z.leb_gt in E. left. apply Z.leb_gt. lia.
          -- apply Z.ltb_ge in E. right. apply Z.ltb_ge. lia.
  Qed.

  Definition push_fr (fs : Framestack) (l : list ptr) : Framestack :=
    match fs with Snoc s f => Snoc s (l ++ f) | Singleton f => Singleton (l ++ f) end.

  Lemma add_all_to_frame_fs ptrs : forall ms,
    Memory_stack_frame_stack (add_all_to_frame ptrs ms) = push_fr (Memory_stack_frame_stack ms) (rev ptrs).
  Proof.
    induction ptrs as [|k ks IH]; intros [m fs h]; [destruct fs; reflexivity|].
    unfold add_all_to_frame in *. cbn [fold_left]. rewrite IH.
    destruct fs; cbn; now rewrite <- app_assoc.
  Qed.

  Lemma add_all_to_frame_mem ptrs : forall ms,
    Memory_stack_memory (add_all_to_frame ptrs ms) = Memory_stack_memory ms.
  Proof.
    induction ptrs as [|k ks IH]; intros ms; [reflexivity|].
    unfold add_all_to_frame in *. cbn [fold_left]. rewrite IH. destruct ms as [m [] h]; reflexivity.
  Qed.

  Local Arguments add_all_index_acc : simpl never.
  Lemma nth_error_const {A} (l : list A) x i : (forall y, In y l -> y = x) -> (i < length l)%nat ->
    nth_error l i = Some x.
  Proof.
    revert i; induction l as [|y l IH]; intros [|i] H Hi; cbn in Hi; try lia.
    - cbn. f_equal. apply H. now left.
    - cbn. apply IH; [intros z Hz; apply H; now right|lia].
  Qed.

  (** [alloca] of an [n]-byte type: a fresh address and provenance, [n] poison bytes of the
      new allocation, and the [n] byte pointers pushed on the current frame. *)
  Lemma mexec_alloca t al σ r n : In n [1; 2; 4; 8]%nat -> store_size_dtyp t = N.of_nat n ->
    dtyp_eqb t DTYPE_Void = false -> mexec (handle_memoryM (Alloca t 1 al)) σ = Some r ->
    let pr := next_provenance (state_provenance σ) in
    exists p al' ptrs, snd r = DVALUE_Base (DVALUE_Pointer p) /\
      ptr_to_int p = next_key_with_alignment (mem_of σ) al' /\
      ptr_provenance p = provenance_to_prov pr /\ state_provenance (fst r) = pr /\
      (forall k, rdm (fst r) k = if (ptr_to_int p <=? k) && (k <? ptr_to_int p + Z.of_nat n)
                                 then Some (poison_memory_byte, provenance_to_allocation_id pr) else rdm σ k) /\
      fs_of (fst r) = push_fr (fs_of σ) ptrs /\
      (forall q, In q ptrs -> ptr_to_int p <= ptr_to_int q < ptr_to_int p + Z.of_nat n).
  Proof.
    intros Hn Hs Hv H pr. cbn in H. apply mexec_bind_some in H as (σ1 & p & H1 & H2).
    cbn in H2. injection H2 as <-. cbn [fst snd].
    unfold allocate_dtyp in H1. rewrite Hv in H1.
    unfold generate_poison_bytes in H1. rewrite Hs in H1.
    destruct Hn as [<-|[<-|[<-|[<-|[]]]]].
    all: cbn -[get_consecutive_ptrs add_all_index_acc add_all_to_frame] in H1.
    all: apply mexec_bind_some in H1 as (σ2 & [p0 ptrs] & H1 & H2).
    all: apply mexec_bind_some in H1 as (σ3 & p1 & H3 & H4).
    all: apply mexec_lift in H3 as (v & Hv3 & Hr3); injection Hr3 as -> ->.
    all: apply mexec_bind_some in H4 as (σ4 & ptrs' & H5 & H6).
    all: apply mexec_lift in H5 as (v' & Hv5 & Hr5); injection Hr5 as -> ->.
    all: cbn in H6; injection H6; intros; subst.
    all: apply consec_spec in Hv5 as [Hl Hn].
    all: pose proof (ptr_to_int_int_to_ptr _ _ Hv3) as Ha.
    all: pose proof (int_to_ptr_provenance _ _ Hv3) as Hpp.
    all: rewrite allocation_id_to_prov_provenance_to_allocation_id in Hpp.
    all: cbn -[add_all_index_acc add_all_to_frame] in H2; injection H2 as <- <-.
    all: exists p0; eexists; exists (rev ptrs); split; [reflexivity|]; split; [exact Ha|]; split; [exact Hpp|].
    all: split; [reflexivity|]; split; [|split].
    1,4,7,10: intros k; unfold rdm, mem_of; cbn [state_memory_stack fst]; rewrite add_all_to_frame_mem;
      cbn [state_memory_stack Memory_stack_memory];
      unfold read_byte_raw_mem; change (IM.find k ?m) with (lookup k m);
      rewrite lookup_aaia; cbn [length].
    1-4: match goal with |- context [if ?c then _ else _] => destruct c eqn:E end; [|reflexivity].
    1-4: apply andb_true_iff in E as [E1 E2]; apply Z.leb_le in E1; apply Z.ltb_lt in E2.
    1-4: apply nth_error_const; [intros ? Hy; cbn in Hy; repeat destruct Hy as [<-|Hy]; first [reflexivity|contradiction]|].
    1-4: cbn [length Z.of_nat Pos.of_succ_nat Pos.succ] in *; lia.
    all: try (unfold fs_of; cbn -[add_all_to_frame]; rewrite add_all_to_frame_fs; reflexivity).
    all: intros q Hq; apply in_rev in Hq; apply In_nth_error in Hq as (i & Hi);
      pose proof (proj1 (nth_error_Some ptrs i) ltac:(congruence)) as Hli;
      rewrite (proj1 (Hn i q Hi)); cbn in Hl; lia.
  Qed.
End Bytes.

(** ** The allocation ids of the blocks. *)
Section Aids.
  Context {Pa : Params}.
  Existing Instance MemoryModelPrimitivesV.

  Definition prov_le (pr cur : provenance) : Prop := pr = cur \/ provenance_lt pr cur.

  Lemma prov_le_next pr cur : prov_le pr cur -> provenance_lt pr (next_provenance cur).
  Proof.
    intros [->|H]; [apply provenance_lt_next_provenance|].
    eapply provenance_lt_trans; [exact H|apply provenance_lt_next_provenance].
  Qed.

  (** [aids_ok] across a step that keeps the counter or takes the next one, where every byte
      afterwards has an id of the current counter or one that some byte had before. *)
  Lemma aids_step m m' :
    (state_provenance m' = state_provenance m \/ state_provenance m' = next_provenance (state_provenance m)) ->
    (forall k mb aid, rdm m' k = Some (mb, aid) ->
       aid = provenance_to_allocation_id (state_provenance m') \/ exists k' mb', rdm m k' = Some (mb', aid)) ->
    aids_ok m -> aids_ok m'.
  Proof.
    intros Hp Hb A k mb aid Hk. destruct (Hb k mb aid Hk) as [->|(k' & mb' & Hk')].
    - exists (state_provenance m'). split; [reflexivity|now left].
    - destruct (A k' mb' aid Hk') as (pr & -> & Hle). exists pr. split; [reflexivity|].
      destruct Hp as [E|E]; rewrite E; [exact Hle|right; now apply prov_le_next].
  Qed.

  (** The next allocation's id is fresh. *)
  Lemma aids_fresh m k mb : aids_ok m ->
    rdm m k <> Some (mb, provenance_to_allocation_id (next_provenance (state_provenance m))).
  Proof.
    intros A Hk. destruct (A k mb _ Hk) as (pr & E & Hle). apply provenance_to_allocation_id_inv in E.
    apply prov_le_next in Hle as Hlt. rewrite <- E in Hlt. exact (provenance_lt_nrefl _ Hlt).
  Qed.

  Lemma byte_rel0_eq m m' cm a b : byte_rel0 m cm a b -> rdm m' a = rdm m a -> byte_rel0 m' cm a b.
  Proof.
    intros [H1 (mb & aid & H2 & H3)] E. split; [exact H1|]. exists mb, aid. split; [|exact H3].
    change (rdm m' a = Some (mb, aid)). rewrite E. exact H2.
  Qed.

  Hypothesis prov_single : forall pr pr' : provenance,
    access_allowed (provenance_to_prov pr) (provenance_to_allocation_id pr') = true -> pr = pr'.

  (** An access through a pointer to block [a] reads bytes of that block only. *)
  Lemma block_bytes j m cm p za n : mrelb j m cm -> aids_ok m ->
    (exists pr, ptr_provenance p = provenance_to_prov pr) -> j (ptr_to_int p) = Some za -> (0 < n)%nat ->
    (forall i, (i < n)%nat -> exists mb aid, rdm m (ptr_to_int p + Z.of_nat i) = Some (mb, aid) /\
                                             access_allowed (ptr_provenance p) aid = true) ->
    exists aid0, forall i, (i < n)%nat -> Z.of_nat i < 8 /\
      byte_rel0 m cm (ptr_to_int p + Z.of_nat i) (za + Z.of_nat i) /\
      exists mb, rdm m (ptr_to_int p + Z.of_nat i) = Some (mb, aid0).
  Proof.
    intros M A [pr Hpr] Hj Hn Hb.
    destruct (M _ _ Hj) as (mb0 & aid0 & Hr0 & Hk & _). exists aid0.
    assert (Hid : forall i mb aid, (i < n)%nat -> rdm m (ptr_to_int p + Z.of_nat i) = Some (mb, aid) -> aid = aid0).
    { intros i mb aid Hi Hr. destruct (Hb i Hi) as (mb' & aid' & Hr' & Ha'). rewrite Hr in Hr'. injection Hr' as <- <-.
      destruct (Hb 0%nat Hn) as (mb1 & aid1 & Hr1 & Ha1). rewrite Z.add_0_r in Hr1. unfold rdm in Hr1.
      rewrite Hr0 in Hr1. injection Hr1 as <- <-.
      destruct (A _ _ _ Hr) as (pr1 & -> & _). destruct (A _ _ _ Hr0) as (pr0 & -> & _).
      rewrite Hpr in Ha', Ha1. apply prov_single in Ha', Ha1. congruence. }
    intros i Hi. destruct (Hb i Hi) as (mb & aid & Hr & _). pose proof (Hid i mb aid Hi Hr) as ->.
    destruct (Hk _ _ Hr) as [Hin Hrel]. split; [lia|]. split; [|eauto].
    replace (za + Z.of_nat i) with (za + (ptr_to_int p + Z.of_nat i - ptr_to_int p)) by lia. exact Hrel.
  Qed.
End Aids.
