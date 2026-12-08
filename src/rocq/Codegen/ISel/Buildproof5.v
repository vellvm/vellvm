(** * P2, continued: the pieces of a function activation outside its blocks.

    VeLLVM's prologue and epilogue ([MemPush], the empty varargs object, [MemPop]) and the
    attribute checks of the subset, executed; the target's [mark_objs]/[unmark_objs] on the
    frame objects that [build] lays out ([8] bytes each); list facts about [number]. *)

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
From Vellvm.Codegen Require Import Lib.Res Lib.Refine Sem.Events Sem.Word Sem.CMem
  Sem.FunSem IR.SDag IR.SDagSem Target.Desc Source.Supported Source.LMach ISel.Build
  ISel.Buildproof ISel.Buildproof2 ISel.Buildproof3.
Import ListNotations ITreeNotations.
Import ITree.Eq.Eqit.
Local Open Scope itree_scope.
Local Open Scope Z_scope.

(** ** VeLLVM's frame operations *)
Section Frame.
  Context {Pa : Params}.
  Existing Instance MemoryModelPrimitivesV.
  Hypothesis sz_empty : store_size_dtyp (DTYPE_Struct true []) = 0%N.

  Lemma mexec_push σ r : mexec (handle_memoryM MemPush) σ = Some r ->
    mem_of (fst r) = mem_of σ /\ fs_of (fst r) = Snoc (fs_of σ) [].
  Proof. cbn. intros H. injection H as <-. auto. Qed.

  Lemma mexec_alloca0 σ r : mexec (handle_memoryM (Alloca (DTYPE_Struct true []) 1 None)) σ = Some r ->
    mem_of (fst r) = mem_of σ /\ fs_of (fst r) = fs_of σ /\ exists p, snd r = DVALUE_Base (DVALUE_Pointer p).
  Proof.
    intros H. cbn in H. apply mexec_bind_some in H as (σ1 & p & H1 & H2).
    cbn in H2. injection H2 as <-. cbn [fst snd]. split; [|split; [|eauto]].
    all: unfold generate_poison_bytes in H1; rewrite sz_empty in H1; cbn in H1.
    all: apply mexec_bind_some in H1 as (σ2 & [p0 ptrs] & H1 & H2).
    all: apply mexec_bind_some in H1 as (σ3 & p1 & H3 & H4).
    all: apply mexec_lift in H3 as (v & Hv3 & Hr3); injection Hr3 as -> ->.
    all: cbn in H4; injection H4 as <- <- <-.
    all: cbn in H2; injection H2 as <- <-; reflexivity.
  Qed.

  Lemma mexec_store0 σ r p v : mexec (handle_memoryM (Store (DTYPE_Struct true []) p v)) σ = Some r ->
    v = canonicalize_agg (DTYPE_Struct true []) [] -> fst r = σ.
  Proof.
    intros H ->. cbn in H. destruct p as [[]| |]; try discriminate. cbn in H.
    unfold write_bytes in H. cbn in H. injection H as <-. reflexivity.
  Qed.

  Lemma mexec_pop σ fs0 f r : fs_of σ = Snoc fs0 f -> mexec (handle_memoryM MemPop) σ = Some r ->
    fs_of (fst r) = fs0 /\ mem_of (fst r) = free_frame_memory f (mem_of σ).
  Proof.
    unfold fs_of, mem_of. intros Hf H. cbn in H. rewrite Hf in H. cbn in H. rewrite Hf in H. cbn in H.
    injection H as <-. auto.
  Qed.

  Lemma free_frame_out f : forall m k, (forall p, In p f -> ptr_to_int p <> k) ->
    read_byte_raw_mem (free_frame_memory f m) k = read_byte_raw_mem m k.
  Proof.
    induction f as [|p f IH]; intros m k H; [reflexivity|].
    change (free_frame_memory (p :: f) m) with (free_frame_memory f (free_byte (ptr_to_int p) m)).
    rewrite IH by (intros q Hq; apply H; now right).
    unfold read_byte_raw_mem, free_byte, delete. change (IM.find k ?m) with (lookup k m). unfold lookup.
    rewrite IP.F.remove_neq_o; auto. intros E. apply (H p); auto. now left.
  Qed.

  Lemma free_frame_none f : forall m k, read_byte_raw_mem m k = None ->
    read_byte_raw_mem (free_frame_memory f m) k = None.
  Proof.
    induction f as [|p f IH]; intros m k H; [exact H|].
    change (free_frame_memory (p :: f) m) with (free_frame_memory f (free_byte (ptr_to_int p) m)). apply IH.
    unfold read_byte_raw_mem, free_byte, delete in *. change (IM.find k ?m) with (lookup k m) in *. unfold lookup in *.
    rewrite IP.F.remove_o. destruct IP.F.eq_dec; auto.
  Qed.
End Frame.

(** ** The attribute checks of the subset (all attribute lists empty) *)
Section Attrs.
  Context {Pa : Params}.
  Existing Instance MemoryModelPrimitivesV.
  Abbreviation ME := (MemoryE +' CallL +' CgE).

  Lemma apply_attrs_nil' msg t v : (apply_attrs (E := ME) [] msg t v) ≈ Ret v.
  Proof.
    unfold apply_attrs, apply_value_attrs.
    replace (value_attrs_poison [] t v) with v by (destruct v as [[]| |]; reflexivity).
    cbn. rewrite bind_ret_l. cbn. rewrite bind_ret_l. reflexivity.
  Qed.

  Lemma run_mem_eutt {X} (t : itree ME X) x m : t ≈ Ret x -> run_mem t m ≈ Ret (m, x).
  Proof. intros H. unfold run_mem. rewrite H. now rewrite interp_state_ret. Qed.

  Lemma args_attrs_nil attrss msg : forall args, (forall a, In a attrss -> a = []) ->
    apply_args_attrs (E := ME) attrss msg args ≈ Ret args.
  Proof.
    induction attrss as [|a attrss IH]; intros args H; induction args as [|[t v] args IHa];
      cbn [apply_args_attrs bind ret Monad_itree]; try reflexivity.
    - rewrite apply_attrs_nil', bind_ret_l, IHa, bind_ret_l. reflexivity.
    - rewrite (H a (or_introl eq_refl)), apply_attrs_nil', bind_ret_l.
      rewrite IH by (intros; apply H; now right). rewrite bind_ret_l. reflexivity.
  Qed.

  Lemma call_return_nil rng loc dt args v :
    check_call_return (E := ME) [] [] rng loc dt args (inr v) ≈ Ret (inr (value_metadata_range rng dt v)).
  Proof.
    unfold check_call_return, check_call_result. cbn [existsb EOU_to_itree bind ret Monad_itree].
    cbn [andb]. cbn -[apply_attrs]. rewrite bind_ret_l, apply_attrs_nil', bind_ret_l. reflexivity.
  Qed.
End Attrs.

(** ** The frame objects of [build]: [n] objects of [8] bytes *)
Definition o8 : fobj := {| fo_size := 8; fo_align := 8 |}.

Lemma zkey_inj' a b : zkey a = zkey b -> a = b.
Proof. destruct a, b; cbn; intros H; try discriminate; inversion H; auto. Qed.

Lemma poke_bytes_out l : forall bs a b, ~ (a <= b < a + Z.of_nat (length l)) ->
  PositiveMap.find (zkey b) (poke_bytes bs a l) = PositiveMap.find (zkey b) bs.
Proof.
  induction l as [|x l IH]; intros bs a b H; cbn [poke_bytes length] in *; auto.
  rewrite IH by lia. rewrite PositiveMap.gso; auto. intros E. apply zkey_inj' in E. lia.
Qed.

Lemma byte_poke_out' m a n x b : ~ (a <= b < a + Z.of_nat n) -> byte_at (poke m a n x) b = byte_at m b.
Proof.
  intros H. unfold byte_at, poke. cbn [cm_bytes]. rewrite poke_bytes_out; auto.
  now rewrite encode_le_length.
Qed.

Ltac zbool := repeat match goal with
  | H : (_ <=? _) = true |- _ => apply Z.leb_le in H
  | H : (_ <=? _) = false |- _ => apply Z.leb_gt in H
  | H : (_ <? _) = true |- _ => apply Z.ltb_lt in H
  | H : (_ <? _) = false |- _ => apply Z.ltb_ge in H
  end.

Ltac zcase := repeat match goal with
  | |- context [?x <=? ?y] => let E := fresh "E" in destruct (x <=? y) eqn:E
  | |- context [?x <? ?y] => let E := fresh "E" in destruct (x <? y) eqn:E
  end; cbn [andb orb negb]; auto; zbool; lia.

Definition inrb (lo hi b : Z) : bool := (lo <=? b) && (b <? hi).

Lemma acc_fold_add l : forall t b,
  PositiveMap.mem (zkey b) (fold_left (fun acc x => PositiveMap.add (zkey x) tt acc) l t) =
  PositiveMap.mem (zkey b) t || existsb (Z.eqb b) l.
Proof.
  induction l as [|x l IH]; intros t b; cbn [fold_left existsb]; [now rewrite orb_false_r|].
  rewrite IH. destruct (Z.eqb_spec b x) as [->|Hne].
  - rewrite !PositiveMap.mem_find, PositiveMap.gss. now rewrite orb_true_r.
  - rewrite !PositiveMap.mem_find, PositiveMap.gso; [reflexivity|].
    intros E. apply zkey_inj' in E. auto.
Qed.

Lemma acc_fold_remove l : forall (t : PositiveMap.t unit) b,
  PositiveMap.mem (zkey b) (fold_left (fun acc x => PositiveMap.remove (zkey x) acc) l t) =
  PositiveMap.mem (zkey b) t && negb (existsb (Z.eqb b) l).
Proof.
  induction l as [|x l IH]; intros t b; cbn [fold_left existsb]; [now rewrite andb_true_r|].
  rewrite IH. destruct (Z.eqb_spec b x) as [->|Hne].
  - rewrite !PositiveMap.mem_find, PositiveMap.grs. now rewrite !andb_false_l, andb_false_r.
  - rewrite !PositiveMap.mem_find, PositiveMap.gro; [reflexivity|].
    intros E. apply zkey_inj' in E. auto.
Qed.

Lemma existsb_range b a n : existsb (Z.eqb b) (range a n) = inrb a (a + Z.of_nat n) b.
Proof.
  unfold range, inrb. revert a. induction n as [|n IH]; intros a.
  - cbn. destruct (a <=? b) eqn:E1, (b <? a + 0) eqn:E2; auto; lia.
  - rewrite <- cons_seq, <- seq_shift, List.map_cons, List.map_map. cbn [existsb].
    replace (map (fun x => a + Z.of_nat (S x)) (seq 0 n)) with (map (fun x => (a + 1) + Z.of_nat x) (seq 0 n))
      by (apply map_ext; intros; lia).
    rewrite IH. destruct (Z.eqb_spec b (a + Z.of_nat 0)) as [E|E];
      destruct (a <=? b) eqn:E1, (b <? a + Z.of_nat (S n)) eqn:E2, (a + 1 <=? b) eqn:E3, (b <? a + 1 + Z.of_nat n) eqn:E4;
      cbn [orb andb]; auto; zbool; lia.
Qed.

Lemma acc_mark m a n b : accessible (mark m a n) b = accessible m b || inrb a (a + Z.of_nat n) b.
Proof. unfold accessible, mark. cbn [cm_acc]. now rewrite acc_fold_add, existsb_range. Qed.

Lemma acc_unmark m a n b : accessible (unmark m a n) b = accessible m b && negb (inrb a (a + Z.of_nat n) b).
Proof. unfold accessible, unmark. cbn [cm_acc]. now rewrite acc_fold_remove, existsb_range. Qed.

Lemma fo_offs_rep n : forall q, fo_offs (8 * q) (repeat o8 n) = map (fun i => 8 * (q + Z.of_nat i + 1)) (seq 0 n).
Proof.
  induction n as [|n IH]; intros q; [reflexivity|].
  cbn [repeat fo_offs]. replace (align_up (8 * q + fo_size o8) (fo_align o8)) with (8 * (q + 1)).
  - rewrite IH, <- cons_seq, <- seq_shift, List.map_cons, List.map_map. f_equal; [lia|]. apply map_ext. intros; lia.
  - unfold align_up, o8. cbn [fo_size fo_align]. rewrite (proj2 (Z.leb_gt 8 0)) by lia.
    replace ((8 * q + 8 + 8 - 1) / 8) with (q + 1); [lia|].
    replace (8 * q + 8 + 8 - 1) with ((q + 1) * 8 + 7) by lia. rewrite Z.div_add_l by lia. change (7 / 8) with 0. lia.
Qed.

Lemma fo_off_rep n k : (k < n)%nat -> fo_off (repeat o8 n) k = 8 * Z.of_nat (S k).
Proof.
  intros H. unfold fo_off. replace 0 with (8 * 0) by reflexivity. rewrite fo_offs_rep.
  assert (Hn : forall (f : nat -> Z) d, nth k (map f (seq 0 n)) d = f k).
  { intros f d. rewrite (nth_indep _ d (f 0%nat)) by (now rewrite List.length_map, length_seq).
    rewrite List.map_nth, seq_nth by auto. reflexivity. }
  rewrite Hn. lia.
Qed.

Lemma objs_size_rep n : objs_size (repeat o8 n) = 8 * Z.of_nat n.
Proof.
  unfold objs_size. replace 0 with (8 * 0) at 1 by reflexivity. rewrite fo_offs_rep.
  destruct n as [|n]; [reflexivity|].
  rewrite seq_S, List.map_app. cbn [List.map]. rewrite last_last. lia.
Qed.

Section Objs.
  Context (sp : Z).
  Abbreviation MF := (fun m '(o, off) => mark (poke m (sp - off) (obj_bytes o) 0) (sp - off) (obj_bytes o)).
  Abbreviation UF := (fun m '(o, off) => unmark m (sp - off) (obj_bytes o)).

  Lemma mark_rep n : forall q m b,
    accessible (fold_left MF (combine (repeat o8 n) (fo_offs (8 * q) (repeat o8 n))) m) b =
      accessible m b || inrb (sp - 8 * (q + Z.of_nat n)) (sp - 8 * q) b /\
    (sp - 8 * q <= b -> byte_at (fold_left MF (combine (repeat o8 n) (fo_offs (8 * q) (repeat o8 n))) m) b = byte_at m b).
  Proof.
    induction n as [|n IH]; intros q m b.
    - cbn [repeat fo_offs combine fold_left]. split; [|auto]. unfold inrb.
      destruct (_ <=? b) eqn:E1, (b <? _) eqn:E2; cbn [andb orb]; rewrite ?orb_false_r; auto; zbool; lia.
    - rewrite fo_offs_rep. cbn [repeat seq map combine fold_left]. rewrite <- seq_shift, List.map_map.
      replace (map (fun x => 8 * (q + Z.of_nat (S x) + 1)) (seq 0 n)) with (fo_offs (8 * (q + 1)) (repeat o8 n))
        by (rewrite fo_offs_rep; apply map_ext; intros; lia).
      destruct (IH (q + 1) (mark (poke m (sp - 8 * (q + Z.of_nat 0 + 1)) (obj_bytes o8) 0)
                     (sp - 8 * (q + Z.of_nat 0 + 1)) (obj_bytes o8)) b) as [A B]. split.
      + rewrite A, acc_mark. unfold accessible at 2, poke. cbn [cm_acc obj_bytes o8 fo_size Z.to_nat].
        fold (accessible m b). rewrite <- orb_assoc. f_equal. unfold inrb.
        zcase.
      + intros Hb. rewrite B by lia. unfold byte_at at 1, mark. cbn [cm_bytes]. fold (byte_at (poke m (sp - 8 * (q + Z.of_nat 0 + 1)) (obj_bytes o8) 0) b).
        apply byte_poke_out'. unfold obj_bytes, o8. cbn [fo_size]. change (Z.of_nat (Z.to_nat 8)) with 8. lia.
  Qed.

  Lemma unmark_rep n : forall q m b,
    accessible (fold_left UF (combine (repeat o8 n) (fo_offs (8 * q) (repeat o8 n))) m) b =
      accessible m b && negb (inrb (sp - 8 * (q + Z.of_nat n)) (sp - 8 * q) b) /\
    byte_at (fold_left UF (combine (repeat o8 n) (fo_offs (8 * q) (repeat o8 n))) m) b = byte_at m b.
  Proof.
    induction n as [|n IH]; intros q m b.
    - cbn [repeat fo_offs combine fold_left]. split; [|auto]. unfold inrb.
      destruct (_ <=? b) eqn:E1, (b <? _) eqn:E2; cbn [andb orb negb]; rewrite ?andb_true_r; auto; zbool; lia.
    - rewrite fo_offs_rep. cbn [repeat seq map combine fold_left]. rewrite <- seq_shift, List.map_map.
      replace (map (fun x => 8 * (q + Z.of_nat (S x) + 1)) (seq 0 n)) with (fo_offs (8 * (q + 1)) (repeat o8 n))
        by (rewrite fo_offs_rep; apply map_ext; intros; lia).
      destruct (IH (q + 1) (unmark m (sp - 8 * (q + Z.of_nat 0 + 1)) (obj_bytes o8)) b) as [A B]. split.
      + rewrite A, acc_unmark. cbn [obj_bytes o8 fo_size Z.to_nat]. rewrite <- andb_assoc. f_equal. unfold inrb.
        zcase.
      + rewrite B. reflexivity.
  Qed.

  Lemma mark_objs_acc n m b :
    accessible (mark_objs (repeat o8 n) sp m) b = accessible m b || inrb (sp - 8 * Z.of_nat n) sp b.
  Proof.
    unfold mark_objs. change (fo_offs 0 (repeat o8 n)) with (fo_offs (8 * 0) (repeat o8 n)).
    rewrite (proj1 (mark_rep n 0 m b)). f_equal. unfold inrb. do 2 f_equal; lia.
  Qed.

  Lemma mark_objs_byte n m b : sp <= b -> byte_at (mark_objs (repeat o8 n) sp m) b = byte_at m b.
  Proof.
    intros H. unfold mark_objs. change (fo_offs 0 (repeat o8 n)) with (fo_offs (8 * 0) (repeat o8 n)).
    apply (proj2 (mark_rep n 0 m b)). lia.
  Qed.

  Lemma unmark_objs_acc n m b :
    accessible (unmark_objs (repeat o8 n) sp m) b = accessible m b && negb (inrb (sp - 8 * Z.of_nat n) sp b).
  Proof.
    unfold unmark_objs. change (fo_offs 0 (repeat o8 n)) with (fo_offs (8 * 0) (repeat o8 n)).
    rewrite (proj1 (unmark_rep n 0 m b)). f_equal. unfold inrb. do 3 f_equal; lia.
  Qed.

  Lemma unmark_objs_byte n m b : byte_at (unmark_objs (repeat o8 n) sp m) b = byte_at m b.
  Proof.
    unfold unmark_objs. change (fo_offs 0 (repeat o8 n)) with (fo_offs (8 * 0) (repeat o8 n)).
    apply (proj2 (unmark_rep n 0 m b)).
  Qed.
End Objs.

(** ** The entry call's premises are sound *)
Lemma entry_arity_ok_sound {A} p entry (args : list A) : entry_arity_ok p entry args = true ->
  forall d, In d (m_definitions p) -> dc_name (df_prototype d) = entry -> List.length (df_args d) = List.length args.
Proof.
  intros H d Hd He. unfold entry_arity_ok in H. rewrite forallb_forall in H.
  specialize (H d Hd). rewrite He in H. destruct (raw_eqb entry entry) eqn:E.
  - now apply Nat.eqb_eq.
  - apply raw_eqb_neq in E. contradiction.
Qed.

Lemma entry_tys_ok_sound {A} p entry (args : list (dtyp * A)) : entry_tys_ok p entry args = true ->
  forall k t a, nth_error (param_tys (call_sites p) entry) k = Some t -> nth_error args k = Some a ->
    is_i64 t = true -> is_i64 (fst a) = true.
Proof.
  unfold entry_tys_ok. generalize (param_tys (call_sites p) entry). intros ts.
  revert args. induction ts as [|t ts IH]; intros [|a0 args] H k t' a Ht Ha Hi;
    destruct k; cbn in *; try discriminate.
  - injection Ht as ->. injection Ha as ->. rewrite Hi in H. cbn in H. now apply andb_true_iff in H as [? _].
  - apply andb_true_iff in H as [_ H]. eauto.
Qed.
