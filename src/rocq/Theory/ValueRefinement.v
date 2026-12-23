(** * The value relation: anything refines poison

    [dvalue_refine RP v' v]: the target [v'] refines the source [v].
    The target comes first, as in every refinement relation here.  The
    target is the source, except that it may have anything where the
    source has poison, and its pointers are related to the source's by
    [RP].

    [RP] is the relation on pointers, target first.  At [eq] this is
    the poison refinement of decision 8 (C6).  For the theorem that the
    interpreter refines the model (C36), [RP] is the clause for
    provenance, under the answers given to the angel so far.

    The relation is syntactic and has no types.  [dvalue_refine_at] is
    the relation at a type: both values are also values of that type. *)

From Stdlib Require Import List ZArith.

From Vellvm Require Import
  Utils
  Syntax
  Params
  DynamicValues
  MemoryBytes.

Import ListNotations.

Section ValueRefinement.
  Context {Pa : Params}.
  Variable RP : ptr -> ptr -> Prop.

  (** ** Bits and byte values *)

  (* Any bit refines a poison bit, a pointer bit included: poison may
     be replaced by any value of the type, a pointer among them, and
     the bytes that [store] writes must follow. *)
  Variant bit_refine : memory_bit -> memory_bit -> Prop :=
  | bit_refine_psn b' : bit_refine b' Bit_psn
  | bit_refine_ptr p' p idx : RP p' p -> bit_refine (Bit_ptr p' idx) (Bit_ptr p idx)
  | bit_refine_bit b : bit_refine (Bit_bit b) (Bit_bit b).

  (* Byte values are compared through their bits, whatever constructor
     represents them: bytes in memory need not be canonical, so a
     [BYTE_I] may refine a [BYTE_Mixed] and the other way round. *)
  Definition bv_refine {sz : positive} (bv' bv : dvalue_bv sz) : Prop :=
    Forall2 bit_refine (dvalue_bv_to_memory_bits bv') (dvalue_bv_to_memory_bits bv).

  (* A byte of memory.  Every byte of eight bits refines an
     uninitialized byte, which is [BYTE_Mixed] of eight poison bits. *)
  Definition byte_refine : memory_byte -> memory_byte -> Prop := @bv_refine 8.

  (** ** Values *)

  Variant base_refine : dvalue_base -> dvalue_base -> Prop :=
  | base_refine_Poison b' : base_refine b' DVALUE_Poison
  | base_refine_Pointer p' p : RP p' p -> base_refine (DVALUE_Pointer p') (DVALUE_Pointer p)
  | base_refine_I sz x : base_refine (DVALUE_I sz x) (DVALUE_I sz x)
  | base_refine_Iptr x : base_refine (DVALUE_Iptr x) (DVALUE_Iptr x)
  | base_refine_Double x : base_refine (DVALUE_Double x) (DVALUE_Double x)
  | base_refine_Float x : base_refine (DVALUE_Float x) (DVALUE_Float x)
  | base_refine_None : base_refine DVALUE_None DVALUE_None
  | base_refine_B sz bv' bv : bv_refine bv' bv -> base_refine (DVALUE_B sz bv') (DVALUE_B sz bv).

  (* Every value refines poison, an aggregate included: an aggregate
     whose fields are all poison is [DVALUE_Poison]. *)
  Unset Elimination Schemes.
  Inductive dvalue_refine : dvalue -> dvalue -> Prop :=
  | dvalue_refine_Poison v' : dvalue_refine v' (DVALUE_Base DVALUE_Poison)
  | dvalue_refine_Base b' b : base_refine b' b -> dvalue_refine (DVALUE_Base b') (DVALUE_Base b)
  | dvalue_refine_Struct p s' s :
    Forall2 dvalue_refine s' s -> dvalue_refine (DVALUE_Struct p s') (DVALUE_Struct p s)
  | dvalue_refine_Array v s' s :
    Forall2 dvalue_refine s' s -> dvalue_refine (DVALUE_Array v s') (DVALUE_Array v s).
  Set Elimination Schemes.

  (** ** The relation at a type *)

  Definition dvalue_refine_at (dt : dtyp) (v' v : dvalue) : Prop :=
    dvalue_refine v' v /\ dvalue_has_dtyp v' dt /\ dvalue_has_dtyp v dt.

  (** ** The induction principle *)

  Section Ind.
    Variable P : dvalue -> dvalue -> Prop.
    Hypothesis HP : forall v', P v' (DVALUE_Base DVALUE_Poison).
    Hypothesis HB : forall b' b, base_refine b' b -> P (DVALUE_Base b') (DVALUE_Base b).
    Hypothesis HS : forall p s' s,
        Forall2 dvalue_refine s' s -> Forall2 P s' s -> P (DVALUE_Struct p s') (DVALUE_Struct p s).
    Hypothesis HA : forall v s' s,
        Forall2 dvalue_refine s' s -> Forall2 P s' s -> P (DVALUE_Array v s') (DVALUE_Array v s).

    Fixpoint dvalue_refine_ind (v' v : dvalue) (H : dvalue_refine v' v) {struct H} : P v' v.
    Proof.
      destruct H as [v' | b' b H | p s' s F | a s' s F].
      - apply HP.
      - apply HB, H.
      - apply HS; [exact F |].
        induction F as [| x y l l' Hxy _ IH]; constructor; [apply dvalue_refine_ind, Hxy | exact IH].
      - apply HA; [exact F |].
        induction F as [| x y l l' Hxy _ IH]; constructor; [apply dvalue_refine_ind, Hxy | exact IH].
    Defined.
  End Ind.

  (** ** Poison is the top *)

  Lemma bits_refine_psn (bits : list memory_bit) :
    Forall2 bit_refine bits (repeat Bit_psn (length bits)).
  Proof. induction bits; cbn; constructor; [constructor | assumption]. Qed.

  (* every byte of eight bits refines an uninitialized byte *)
  Lemma byte_refine_poison (b : memory_byte) :
    length (dvalue_bv_to_memory_bits b) = 8%nat -> byte_refine b poison_memory_byte.
  Proof.
    intros H. unfold byte_refine, bv_refine, poison_memory_byte. cbn [dvalue_bv_to_memory_bits].
    rewrite <- H. apply bits_refine_psn.
  Qed.

  (* poison refines poison only *)
  Lemma base_refine_poison_inv b : base_refine DVALUE_Poison b -> b = DVALUE_Poison.
  Proof. intros H; inversion H; reflexivity. Qed.

  Lemma dvalue_refine_is_poison v' v :
    dvalue_refine v' v -> dvalue_is_poison v' = true -> dvalue_is_poison v = true.
  Proof.
    intros H Hp. apply dvalue_is_poison_true in Hp; subst.
    inversion H as [| b1 b2 Hle | |]; subst; [reflexivity |].
    now rewrite (base_refine_poison_inv Hle).
  Qed.

  (** ** Inversions *)

  (* a source that is not poison has the shape of the target *)
  Lemma dvalue_refine_not_poison v' v :
    dvalue_refine v' v -> dvalue_is_poison v = false ->
    match v with
    | DVALUE_Base b => exists b', v' = DVALUE_Base b' /\ base_refine b' b
    | DVALUE_Struct p s => exists s', v' = DVALUE_Struct p s' /\ Forall2 dvalue_refine s' s
    | DVALUE_Array a s => exists s', v' = DVALUE_Array a s' /\ Forall2 dvalue_refine s' s
    end.
  Proof.
    intros H Hp. destruct H; cbn in Hp; try discriminate; eauto.
  Qed.

  (* A base value with no poison, no pointer and no byte value in it is
     refined by itself only. *)
  Definition base_rigid (b : dvalue_base) : bool :=
    match b with
    | DVALUE_Poison | DVALUE_Pointer _ | DVALUE_B _ _ => false
    | _ => true
    end.

  Lemma base_refine_rigid b' b : base_refine b' b -> base_rigid b = true -> b' = b.
  Proof. intros []; cbn; (reflexivity || discriminate). Qed.

  Lemma dvalue_refine_rigid v' b :
    dvalue_refine v' (DVALUE_Base b) -> base_rigid b = true -> v' = DVALUE_Base b.
  Proof.
    intros H Hb. inversion H as [| b1 b2 Hle | |]; subst; [discriminate |].
    now rewrite (base_refine_rigid Hle Hb).
  Qed.

  (** ** Reflexivity, where the relation on pointers is reflexive *)

  Section Refl.
    Hypothesis RP_refl : forall p, RP p p.

    Lemma bit_refine_refl b : bit_refine b b.
    Proof. destruct b; constructor; auto. Qed.

    Lemma bits_refine_refl bits : Forall2 bit_refine bits bits.
    Proof. induction bits; constructor; auto using bit_refine_refl. Qed.

    Lemma bv_refine_refl {sz} (bv : dvalue_bv sz) : bv_refine bv bv.
    Proof. apply bits_refine_refl. Qed.

    Lemma base_refine_refl b : base_refine b b.
    Proof. destruct b; constructor; auto using bv_refine_refl. Qed.

    Lemma dvalue_refine_refl v : dvalue_refine v v.
    Proof.
      induction v as [b | p fields IH | a elts IH] using dvalue_ind.
      - apply dvalue_refine_Base, base_refine_refl.
      - apply dvalue_refine_Struct. induction IH; constructor; auto.
      - apply dvalue_refine_Array. induction IH; constructor; auto.
    Qed.

    Lemma dvalues_refine_refl vs : Forall2 dvalue_refine vs vs.
    Proof. induction vs; constructor; auto using dvalue_refine_refl. Qed.

    Lemma dvalue_refine_at_refl dt v : dvalue_has_dtyp v dt -> dvalue_refine_at dt v v.
    Proof. intros H. repeat split; auto using dvalue_refine_refl. Qed.
  End Refl.

  (** ** Transitivity, where the relation on pointers is transitive

      The source is last: [v3] refines [v2], which refines [v1]. *)

  Section Trans.
    Hypothesis RP_trans : forall p3 p2 p1, RP p3 p2 -> RP p2 p1 -> RP p3 p1.

    Lemma bit_refine_trans b3 b2 b1 : bit_refine b3 b2 -> bit_refine b2 b1 -> bit_refine b3 b1.
    Proof.
      intros H32 H21. destruct H21; [constructor | |]; inversion H32; subst; constructor; eauto.
    Qed.

    Lemma bits_refine_trans l3 l2 l1 :
      Forall2 bit_refine l3 l2 -> Forall2 bit_refine l2 l1 -> Forall2 bit_refine l3 l1.
    Proof.
      intros H; revert l1. induction H; intros l1 H'; inversion H'; subst; constructor;
        eauto using bit_refine_trans.
    Qed.

    Lemma bv_refine_trans {sz} (bv3 bv2 bv1 : dvalue_bv sz) :
      bv_refine bv3 bv2 -> bv_refine bv2 bv1 -> bv_refine bv3 bv1.
    Proof. apply bits_refine_trans. Qed.

    Lemma base_refine_trans b3 b2 b1 : base_refine b3 b2 -> base_refine b2 b1 -> base_refine b3 b1.
    Proof.
      intros H32 H21. destruct H21; [constructor | ..]; inversion H32; subst;
        repeat match goal with
          | H : existT _ _ _ = existT _ _ _ |- _ =>
              apply Eqdep_dec.inj_pair2_eq_dec in H; [| apply Pos.eq_dec]
          end; subst; constructor; eauto using bv_refine_trans.
    Qed.

    Lemma dvalue_refine_trans v3 v2 v1 : dvalue_refine v3 v2 -> dvalue_refine v2 v1 -> dvalue_refine v3 v1.
    Proof.
      intros H32 H21; revert v3 H32.
      induction H21 as [v2 | b2 b1 Hb | p s2 s1 F IH | a s2 s1 F IH] using dvalue_refine_ind;
        intros v3 H32.
      - constructor.
      - inversion H32 as [| b3 b2' Hb' | |]; subst.
        + apply base_refine_poison_inv in Hb; subst. constructor.
        + apply dvalue_refine_Base. eapply base_refine_trans; eassumption.
      - inversion H32 as [| | p' s3 s2' F' |]; subst. apply dvalue_refine_Struct.
        clear H32 F. revert s3 F'. induction IH; intros s3 F'; inversion F'; subst; constructor; auto.
      - inversion H32 as [| | | a' s3 s2' F']; subst. apply dvalue_refine_Array.
        clear H32 F. revert s3 F'. induction IH; intros s3 F'; inversion F'; subst; constructor; auto.
    Qed.

    Lemma dvalue_refine_at_trans dt v3 v2 v1 :
      dvalue_refine_at dt v3 v2 -> dvalue_refine_at dt v2 v1 -> dvalue_refine_at dt v3 v1.
    Proof.
      intros (H & T3 & _) (H' & _ & T1). repeat split; eauto using dvalue_refine_trans.
    Qed.
  End Trans.

End ValueRefinement.

(** ** A weaker relation on pointers

    The relations on values grow with the relation on pointers. *)
Section Sub.
  Context {Pa : Params}.
  Variables RP RP' : ptr -> ptr -> Prop.
  Hypothesis SUB : forall p' p, RP p' p -> RP' p' p.

  Lemma bit_refine_sub b' b : bit_refine RP b' b -> bit_refine RP' b' b.
  Proof. intros []; constructor; auto. Qed.

  Lemma bv_refine_sub {sz} (bv' bv : dvalue_bv sz) : bv_refine RP bv' bv -> bv_refine RP' bv' bv.
  Proof.
    unfold bv_refine. intros H. induction H; constructor; [now apply bit_refine_sub | assumption].
  Qed.

  Lemma base_refine_sub b' b : base_refine RP b' b -> base_refine RP' b' b.
  Proof. intros []; constructor; auto using @bv_refine_sub. Qed.

  Lemma dvalue_refine_sub v' v : dvalue_refine RP v' v -> dvalue_refine RP' v' v.
  Proof.
    intros H. eapply (@dvalue_refine_ind _ RP (dvalue_refine RP')); [| | | | exact H].
    - intros. constructor.
    - intros b' b Hb. constructor. now apply base_refine_sub.
    - intros p s' s _ IH. now constructor.
    - intros a s' s _ IH. now constructor.
  Qed.

  Lemma dvalue_refine_at_sub dt v' v : dvalue_refine_at RP dt v' v -> dvalue_refine_at RP' dt v' v.
  Proof. intros [H HT]. split; [now apply dvalue_refine_sub | exact HT]. Qed.
End Sub.
