(** * The denotation is monotone: the relations

    The same program on both sides, in one model.  The target's values
    refine the source's ([dvalue_refine]): a value of the target may
    stand where the source has poison.  This file has the relations on
    events and their answers, family by family, over a relation [RP]
    on pointers and a relation [RG] that says two pointers name one
    object.  Theory/World.v gives the two at a world, and
    Theory/DenotationRules.v packages the relations of this file as
    the label relation of the simulation indexed by a world.

    No relation says "the two answers are the same value": with a
    world the two sides do not have the same pointers.  An answer of
    the target refines the source's and is of the type if the source's
    is ([ref_to]).

    Every relation has the target first. *)

From Stdlib Require Import Program.Equality List String ZArith.

From CTree Require Import
  CTree Eq Eq.WSim Interp.Fold Interp.Recursion
  Interp.WSimInterp Interp.WSimTranslate Interp.WSimRec.

From ITree Require Import Basics.Basics.

From Vellvm Require Import
  Utils Syntax Params
  Semantics.DynamicValues Semantics.LLVMEvents Semantics.Handlers
  Semantics.Denotation Semantics.InterpretationStack
  Theory.Refinement.InterpRefinement Theory.ValueRefinement.

Import ListNotations.

Section Relations.
  Context {Pa : Params}.

  (** ** Values

      [RP] relates the pointers.  It is not equality: where the source
      has poison at a pointer type, [freeze] gives it a pointer without
      provenance, and the target may have a pointer with provenance
      there.  What is asked of [RP] is stated where it is used; the
      clause for provenance of C36 is to be an instance. *)
  Variable RP : ptr -> ptr -> Prop.

  Definition vref : dvalue -> dvalue -> Prop := dvalue_refine RP.

  (* at a type: both sides are values of it *)
  Definition vat (t : dtyp) : dvalue -> dvalue -> Prop := dvalue_refine_at RP t.

  (** What the test of a value against a type ([assert_typed]) needs of
      the two values: the target's refines the source's, and is of the
      type if the source's is.  A literal has it that is not built in canonical form, where the
      source's may fail the test and the target's pass. *)
  Definition test_at (t : dtyp) (v' v : dvalue) : Prop :=
    vref v' v /\ (dvalue_has_dtyp v t -> dvalue_has_dtyp v' t).

  Definition test_opt (top : option dtyp) : dvalue -> dvalue -> Prop :=
    match top with
    | Some t => test_at t
    | None => vref
    end.

  (** The relation on the answers of events.  A simulation asks, for
      every answer of the target, a related answer of the source, so the
      relation on answers has to be total on the target's side, and
      [vat t] is not: an answer need not be of the type.  What is total
      (Theory/RefTotal.v): the target's value refines the source's, and
      is of the type if the source's is.  That is what the test of a
      value against a type ([assert_typed]) needs of the two values
      ([test_at]): where the source's passes the target's does, and the
      two are then related at the type. *)
  Definition ref_to (t : dtyp) : dvalue -> dvalue -> Prop := test_at t.

  Definition ref_opt (top : option dtyp) : dvalue -> dvalue -> Prop :=
    match top with
    | Some t => ref_to t
    | None => vref
    end.

  (** [RG] relates two pointers that name one object (Theory/World.v). *)
  Variable RG : ptr -> ptr -> Prop.

  (* The pointer that names an object: what an allocation answers, what
     the table of globals holds, and what sealing asks.  The target's
     refines the source's, and where both are pointers they name one
     object.  A global holds such a pointer: it is written with what an
     allocation answers, and [used_at] lets it be used at the type of
     pointers only, or at none. *)
  Definition gref (v' v : dvalue) : Prop :=
    ref_to (DTYPE_Base DTYPE_Pointer) v' v
    /\ forall p' p, v' = DVALUE_Base (DVALUE_Pointer p') -> v = DVALUE_Base (DVALUE_Pointer p) ->
               RG p' p.

  (** The result of an expression: at the type it is used at; an
      operation used at no type, at the type of its result. *)
  Definition exp_dtyp (top : option dtyp) (o : exp dtyp) : option dtyp :=
    match top with
    | Some t => Some t
    | None => op_dtyp o
    end.

  Definition res_at (ot : option dtyp) : dvalue -> dvalue -> Prop :=
    match ot with
    | Some t => vat t
    | None => vref
    end.

  (* the arguments of a call: each at the type it is passed at *)
  Definition targs : rel (list (dtyp * dvalue)) (list (dtyp * dvalue)) :=
    Forall2 (fun a b => fst a = fst b /\ vat (fst a) (snd a) (snd b)).

  (* what a call of result type [t] answers: an exception, or a value *)
  Definition ret_to (t : dtyp) : rel (exc + dvalue) (exc + dvalue) :=
    sum_rel vref (ref_to t).

  Definition optv : rel (option dvalue) (option dvalue) :=
    fun a b =>
      match a, b with
      | Some x, Some y => vref x y
      | None, None => True
      | _, _ => False
      end.

  (* the addresses of the variadic arguments of the two sides: each is
     what an allocation answers, so the two are related and need not be
     the same *)
  Definition optp : rel (option ptr) (option ptr) :=
    fun a b =>
      match a, b with
      | Some x, Some y => RP x y
      | None, None => True
      | _, _ => False
      end.

  (** ** Events and answers, family by family

      [ask_X e f]: the event [e] of the target and the event [f] of the
      source are the same question, on related values.  [ans_X e f x y]:
      [x] and [y] are related answers to them. *)

  Definition ask_Call [A B] (e : CallE A) (f : CallE B) : Prop :=
    match e, f with
    | Call t1 cc1 f1 a1, Call t2 cc2 f2 a2 =>
        t1 = t2 /\ cc1 = cc2 /\ vref f1 f2 /\ targs a1 a2
    end.

  Definition ans_Call [A B] (e : CallE A) (f : CallE B) : A -> B -> Prop :=
    match e in CallE A, f in CallE B return A -> B -> Prop with
    | Call t _ _ _, Call _ _ _ _ => ret_to t
    end.

  (* C26: an external call is asked on arguments that refine, at
     observations related by [Ro]. *)
  Definition ask_ExternalCall {O} (Ro : O -> O -> Prop) [A B]
    (e : ExternalCallE O A) (f : ExternalCallE O B) : Prop :=
    match e, f with
    | ExternalCall o1 t1 f1 a1, ExternalCall o2 t2 f2 a2 =>
        Ro o1 o2 /\ t1 = t2 /\ vref f1 f2 /\ targs a1 a2
    | IO_stdout s1, IO_stdout s2 => s1 = s2
    | IO_stderr s1, IO_stderr s2 => s1 = s2
    | _, _ => False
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

  (* The answer that is the same on both sides: after the
     interpretation, where the pointers of the two sides are related by
     [ptr_refine] and there is no world ([L_bot],
     Theory/ModelMonotone.v). *)
  Definition ans_ExternalCall_same {O} [A B]
    (e : ExternalCallE O A) (f : ExternalCallE O B) : A -> B -> Prop :=
    match e in ExternalCallE _ A, f in ExternalCallE _ B return A -> B -> Prop with
    | ExternalCall _ _ _ _, ExternalCall _ _ _ _ => Logic.eq
    | IO_stdout _, IO_stdout _ => fun _ _ => True
    | IO_stderr _, IO_stderr _ => fun _ _ => True
    | _, _ => fun _ _ => False
    end.

  Definition ask_Intrinsic [A B] (e : IntrinsicE A) (f : IntrinsicE B) : Prop :=
    match e, f with
    | Intrinsic t1 f1 a1 va1, Intrinsic t2 f2 a2 va2 =>
        t1 = t2 /\ f1 = f2 /\ targs a1 a2 /\ optp va1 va2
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

  (* A local is written and read at a type, or at none (the payload of
     a landingpad). *)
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

  Definition ans_Stack [A B] (e : StackE A) (f : StackE B) : A -> B -> Prop :=
    match e in StackE A, f in StackE B return A -> B -> Prop with
    | StackPush _, StackPush _ => fun _ _ => True
    | StackPop, StackPop => fun _ _ => True
    | StackRaise _, StackRaise _ => fun _ _ => True
    | StackGetExc, StackGetExc => optv
    | _, _ => fun _ _ => False
    end.

  (* The questions are those of [memE_refine] in the stage of the
     memory, at two result types, with the pointers related by [RP].
     A value that is converted is at the type of the event, and so is
     the address that a bounds check is handed, which it gives back;
     where the indices of a bounds check differ, the source's address is
     poison already. *)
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

  (* A value that the memory answers with is asked at its type: what is
     loaded is written to a local as it is, and what is converted and
     what a bounds check answers is tested by the denotation, on both
     sides.  An allocation answers an address on each side: the two
     name one object. *)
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

  Definition ask_Exc [A B] (e : LLVMExcE A) (f : LLVMExcE B) : Prop :=
    match e, f with
    | LLVMExc x1, LLVMExc x2 => vref x1 x2
    end.

  (** The events that carry no value: any two of the same family are
      related.  [OOME], [UBE], [LLVMExcE] and [FailureE] have no
      answer. *)
  Definition ask_any {E : Type -> Type} [A B] (e : E A) (f : E B) : Prop := True.
  Definition ans_none {E F : Type -> Type} [A B] (e : E A) (f : F B) : A -> B -> Prop :=
    fun _ _ => False.

  (** ** The signature of the denotation *)

  Definition Ro_top : unit -> unit -> Prop := fun _ _ => True.

  Definition ask_top : forall [A B], MCFGEtop A -> MCFGEtop B -> Prop :=
    sum_ask (ask_ExternalCall Ro_top)
      (sum_ask ask_Intrinsic
         (sum_ask ask_Global
            (sum_ask (sum_ask ask_Local ask_Stack)
               (sum_ask ask_Memory
                  (sum_ask (@ask_any OOME)
                     (sum_ask ask_Exc
                        (sum_ask (@ask_any UBE) (@ask_any FailureE)))))))).

  Definition ans_top : forall [A B], MCFGEtop A -> MCFGEtop B -> A -> B -> Prop :=
    sum_rcv (@ans_ExternalCall unit)
      (sum_rcv ans_Intrinsic
         (sum_rcv ans_Global
            (sum_rcv (sum_rcv ans_Local ans_Stack)
               (sum_rcv ans_Memory
                  (sum_rcv (@ans_none OOME OOME)
                     (sum_rcv (@ans_none _ _)
                        (sum_rcv (@ans_none UBE UBE)
                           (@ans_none FailureE FailureE)))))))).

  (** ** First facts *)

  Lemma vat_vref t v' v : vat t v' v -> vref v' v.
  Proof. now intros (R & _). Qed.

  Lemma res_at_vref ot v' v : res_at ot v' v -> vref v' v.
  Proof. destruct ot; [apply vat_vref | auto]. Qed.

  Lemma vat_ref_to t v' v : vat t v' v -> ref_to t v' v.
  Proof. intros (R & T' & _). split; auto. Qed.

  Lemma ref_to_vref t v' v : ref_to t v' v -> vref v' v.
  Proof. now intros [H _]. Qed.

  (* where the source's answer is of the type, the two are related at it *)
  Lemma ref_to_vat t v' v : ref_to t v' v -> dvalue_has_dtyp v t -> vat t v' v.
  Proof. intros [R H] T. repeat split; auto. Qed.

  Lemma ref_to_test t v' v : ref_to t v' v -> test_at t v' v.
  Proof. auto. Qed.

  Lemma ref_opt_test top v' v : ref_opt top v' v -> test_opt top v' v.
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

(** ** A weaker relation on pointers

    What is asked of two events, and what relates two results, grows
    with the relation on pointers.  With it a statement at a relation
    on pointers that depends on a world gives one at a relation that
    every world implies. *)
Section Sub.
  Context {Pa : Params}.
  Variables RP RP' : ptr -> ptr -> Prop.
  Hypothesis SUB : forall p' p, RP p' p -> RP' p' p.

  Lemma vref_sub v' v : vref RP v' v -> vref RP' v' v.
  Proof. now apply dvalue_refine_sub. Qed.

  Lemma vat_sub t v' v : vat RP t v' v -> vat RP' t v' v.
  Proof. now apply dvalue_refine_at_sub. Qed.

  Lemma ref_to_sub t v' v : ref_to RP t v' v -> ref_to RP' t v' v.
  Proof. intros [H HT]. split; [now apply vref_sub | exact HT]. Qed.

  Lemma targs_sub a' a : targs RP a' a -> targs RP' a' a.
  Proof.
    intros H. induction H as [| x y l l' [E V] _ IH]; constructor; [| exact IH].
    split; [exact E | now apply vat_sub].
  Qed.

  Lemma ask_ExternalCall_sub {O} (Ro : O -> O -> Prop) A B
    (e : ExternalCallE O A) (f : ExternalCallE O B) :
    ask_ExternalCall RP Ro e f -> ask_ExternalCall RP' Ro e f.
  Proof.
    destruct e, f; cbn; auto.
    intros (HO & HT & HF & HA). repeat split; auto using vref_sub, targs_sub.
  Qed.

  Lemma ask_Exc_sub A B (e : LLVMExcE A) (f : LLVMExcE B) : ask_Exc RP e f -> ask_Exc RP' e f.
  Proof. destruct e, f; cbn. apply vref_sub. Qed.
End Sub.
