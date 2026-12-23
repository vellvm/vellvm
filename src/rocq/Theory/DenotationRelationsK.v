(** The relations on events and answers, with no
    "same value".

    Theory/DenotationRelations.v says "the two answers are the same
    value" with an equality, in [ref_to], at an allocation and at an
    external call.  With a world the two sides do not have the same
    pointers.  What the proofs use of the equality is that the
    target's value refines the source's and is of the type if the
    source's is: [test_at].  So [ref_to] is [test_at] here, and the
    answers of an allocation and of an external call are related by
    it.  In the tree this is a change of that file in place; here the
    definitions that depend on [ref_to] are stated again, under their
    names, and the others are those of the file. *)

From Stdlib Require Import Program.Equality List String ZArith.

From CTree Require Import
  CTree Eq Eq.WSim Interp.Fold Interp.Recursion
  Interp.WSimInterp Interp.WSimTranslate Interp.WSimRec.

From ITree Require Import Basics.Basics.

From Vellvm Require Import
  Utils Syntax Params
  Semantics.DynamicValues Semantics.LLVMEvents Semantics.Handlers
  Semantics.Denotation Semantics.InterpretationStack
  Theory.Refinement.InterpRefinement Theory.ValueRefinement
  Theory.DenotationRelations.

Import ListNotations.

Section Relations.
  Context {Pa : Params}.
  Variable RP : ptr -> ptr -> Prop.
  (* the two pointers name one object (World.v) *)
  Variable RG : ptr -> ptr -> Prop.

  Abbreviation vref := (vref RP).
  Abbreviation vat := (vat RP).

  (* the target's value refines the source's, and is of the type if
     the source's is: an answer need not be of the type *)
  Definition ref_to (t : dtyp) : dvalue -> dvalue -> Prop := test_at RP t.

  Definition ref_opt (top : option dtyp) : dvalue -> dvalue -> Prop :=
    match top with
    | Some t => ref_to t
    | None => vref
    end.

  (* The pointer that names an object: what an allocation answers, what
     the table of globals holds, and what sealing asks.  The target's
     refines the source's, and where both are pointers they name one
     object. *)
  Definition gref (v' v : dvalue) : Prop :=
    ref_to (DTYPE_Base DTYPE_Pointer) v' v
    /\ forall p' p, v' = DVALUE_Base (DVALUE_Pointer p') -> v = DVALUE_Base (DVALUE_Pointer p) ->
               RG p' p.

  Definition ret_to (t : dtyp) : rel (exc + dvalue) (exc + dvalue) :=
    sum_rel vref (ref_to t).

  Definition ans_Call [A B] (e : CallE A) (f : CallE B) : A -> B -> Prop :=
    match e in CallE A, f in CallE B return A -> B -> Prop with
    | Call t _ _ _, Call _ _ _ _ => ret_to t
    end.

  (* what an external call answers: as any answer, at the type of the result *)
  Definition ans_ExternalCall {O} [A B]
    (e : ExternalCallE O A) (f : ExternalCallE O B) : A -> B -> Prop :=
    match e in ExternalCallE _ A, f in ExternalCallE _ B return A -> B -> Prop with
    | ExternalCall _ t _ _, ExternalCall _ _ _ _ =>
        fun a b => fst a = fst b /\ ref_to t (snd a) (snd b)
    | IO_stdout _, IO_stdout _ => fun _ _ => True
    | IO_stderr _, IO_stderr _ => fun _ _ => True
    | _, _ => fun _ _ => False
    end.

  Definition ans_Intrinsic [A B] (e : IntrinsicE A) (f : IntrinsicE B) : A -> B -> Prop :=
    match e in IntrinsicE A, f in IntrinsicE B return A -> B -> Prop with
    | Intrinsic t _ _ _, Intrinsic _ _ _ _ => ret_to t
    end.

  Definition ask_Global [A B] (e : GlobalE A) (f : GlobalE B) : Prop :=
    match e, f with
    | GlobalWrite x1 v1, GlobalWrite x2 v2 => x1 = x2 /\ gref v1 v2
    | GlobalRead x1, GlobalRead x2 => x1 = x2
    | _, _ => False
    end.

  Definition ans_Global [A B] (e : GlobalE A) (f : GlobalE B) : A -> B -> Prop :=
    match e in GlobalE A, f in GlobalE B return A -> B -> Prop with
    | GlobalWrite _ _, GlobalWrite _ _ => fun _ _ => True
    | GlobalRead _, GlobalRead _ => gref
    | _, _ => fun _ _ => False
    end.

  Definition ask_Local [A B] (e : LocalE A) (f : LocalE B) : Prop :=
    match e, f with
    | LocalWrite x1 t1 v1, LocalWrite x2 t2 v2 => x1 = x2 /\ t1 = t2 /\ ref_opt t1 v1 v2
    | LocalRead x1 t1, LocalRead x2 t2 => x1 = x2 /\ t1 = t2
    | _, _ => False
    end.

  Definition ans_Local [A B] (e : LocalE A) (f : LocalE B) : A -> B -> Prop :=
    match e in LocalE A, f in LocalE B return A -> B -> Prop with
    | LocalWrite _ _ _, LocalWrite _ _ _ => fun _ _ => True
    | LocalRead _ t, LocalRead _ _ => ref_opt t
    | _, _ => fun _ _ => False
    end.

  Definition ask_Stack [A B] (e : StackE A) (f : StackE B) : Prop :=
    match e, f with
    | StackPush a1, StackPush a2 =>
        Forall2 (fun a b => fst a = fst b /\ fst (snd a) = fst (snd b)
                            /\ ref_to (fst (snd a)) (snd (snd a)) (snd (snd b))) a1 a2
    | StackPop, StackPop => True
    | StackRaise x1, StackRaise x2 => vref x1 x2
    | StackGetExc, StackGetExc => True
    | _, _ => False
    end.

  Definition ask_Memory [A B] (e : MemoryE A) (f : MemoryE B) : Prop :=
    match e, f with
    | MemPush, MemPush => True
    | MemPop, MemPop => True
    | Alloca k1 t1 n1 al1, Alloca k2 t2 n2 al2 => k1 = k2 /\ t1 = t2 /\ n1 = n2 /\ al1 = al2
    | Load t1 a1, Load t2 a2 => t1 = t2 /\ vref a1 a2
    (* what is stored is of the type on the two sides: the denotation
       tests what it stores (notes/series-x-design-log.md, entry 14) *)
    | Store t1 a1 v1, Store t2 a2 v2 => t1 = t2 /\ vref a1 a2 /\ vat t1 v1 v2
    | Conv c1 tf1 v1 tt1, Conv c2 tf2 v2 tt2 =>
        c1 = c2 /\ tf1 = tf2 /\ vat tf1 v1 v2 /\ tt1 = tt2
    | InBounds t1 a1 vs1 r1, InBounds t2 a2 vs2 r2 =>
        t1 = t2 /\ vat (DTYPE_Base DTYPE_Pointer) r1 r2
        /\ ((vref a1 a2 /\ a2 <> DVALUE_Base DVALUE_Poison /\ vs1 = vs2)
            \/ r2 = DVALUE_Base DVALUE_Poison)
    (* a global is sealed through the pointer its allocation gave *)
    | Seal a1, Seal a2 => gref a1 a2
    | Callee a1, Callee a2 => vref a1 a2
    | _, _ => False
    end.

  (* an allocation answers an address on each side: the two are related *)
  Definition ans_Memory [A B] (e : MemoryE A) (f : MemoryE B) : A -> B -> Prop :=
    match e in MemoryE A, f in MemoryE B return A -> B -> Prop with
    | MemPush, MemPush => fun _ _ => True
    | MemPop, MemPop => fun _ _ => True
    | Alloca _ _ _ _, Alloca _ _ _ _ => gref
    | Load t _, Load _ _ => ref_to t
    | Store _ _ _, Store _ _ _ => fun _ _ => True
    | Conv _ _ _ t, Conv _ _ _ _ => ref_to t
    | InBounds _ _ _ _, InBounds _ _ _ _ => ref_to (DTYPE_Base DTYPE_Pointer)
    | Seal _, Seal _ => fun _ _ => True
    | Callee _, Callee _ => @Logic.eq Z
    | _, _ => fun _ _ => False
    end.

  Definition ask_top : forall [A B], MCFGEtop A -> MCFGEtop B -> Prop :=
    sum_ask (ask_ExternalCall RP Ro_top)
      (sum_ask (ask_Intrinsic RP)
         (sum_ask ask_Global
            (sum_ask (sum_ask ask_Local ask_Stack)
               (sum_ask ask_Memory
                  (sum_ask (@ask_any OOME)
                     (sum_ask (ask_Exc RP)
                        (sum_ask (@ask_any UBE) (@ask_any FailureE)))))))).

  Definition ans_top : forall [A B], MCFGEtop A -> MCFGEtop B -> A -> B -> Prop :=
    sum_rcv (@ans_ExternalCall unit)
      (sum_rcv ans_Intrinsic
         (sum_rcv ans_Global
            (sum_rcv (sum_rcv ans_Local (ans_Stack RP))
               (sum_rcv ans_Memory
                  (sum_rcv (@ans_none OOME OOME)
                     (sum_rcv (@ans_none _ _)
                        (sum_rcv (@ans_none UBE UBE)
                           (@ans_none FailureE FailureE)))))))).

  (** ** First facts *)

  Lemma vat_ref_to t v' v : vat t v' v -> ref_to t v' v.
  Proof. intros (R & T' & _). split; auto. Qed.

  Lemma ref_to_vref t v' v : ref_to t v' v -> vref v' v.
  Proof. now intros [H _]. Qed.

  (* where the source's answer is of the type, the two are related at it *)
  Lemma ref_to_vat t v' v : ref_to t v' v -> dvalue_has_dtyp v t -> vat t v' v.
  Proof. intros [R H] T. repeat split; auto. Qed.

  Lemma ref_to_test t v' v : ref_to t v' v -> test_at RP t v' v.
  Proof. auto. Qed.

  Lemma ref_opt_test top v' v : ref_opt top v' v -> test_opt RP top v' v.
  Proof. destruct top; auto. Qed.

  Lemma gref_ref_to v' v : gref v' v -> ref_to (DTYPE_Base DTYPE_Pointer) v' v.
  Proof. now intros [H _]. Qed.

  (* a global, at the type of pointers or at none *)
  Lemma gref_opt top v' v :
    match top with Some t => dtyp_eqb t (DTYPE_Base DTYPE_Pointer) = true | None => True end ->
    gref v' v -> ref_opt top v' v.
  Proof.
    intros U [H _]. destruct top as [t |]; [| exact (ref_to_vref H)].
    apply dtyp_eqb_eq in U. now subst.
  Qed.
End Relations.
