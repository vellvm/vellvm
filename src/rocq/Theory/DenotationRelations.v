(** * The denotation is monotone: the relations

    The same program on both sides, in one model.  The target's values
    refine the source's ([dvalue_refine]): a value of the target may
    stand where the source has poison.  This file has the relations on
    events and their answers, packaged as label relations for [wsim], as
    [Theory/I2F/I2FRelations.v] does for the two models.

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

  (** The relation on the answers of events.  A simulation asks, for
      every answer of the target, a related answer of the source, so the
      relation on answers has to be total on the target's side, and
      [vat t] is not.  What is total: the two answers are related at the
      type, or they are the same value.  The second is for an answer
      that is not of the type: what the denotation computes from it is
      then the same on both sides, and where it tests the answer against
      the type ([assert_typed]) both sides fail. *)
  Definition ref_to (t : dtyp) (v' v : dvalue) : Prop :=
    vat t v' v \/ v' = v.

  Definition ref_opt (top : option dtyp) : dvalue -> dvalue -> Prop :=
    match top with
    | Some t => ref_to t
    | None => vref
    end.

  (** What the test of a value against a type ([assert_typed]) needs of
      the two values: the target's refines the source's, and is of the
      type if the source's is.  An answer has it ([ref_to_test]), and so
      has a literal that is not built in canonical form, where the
      source's may fail the test and the target's pass. *)
  Definition test_at (t : dtyp) (v' v : dvalue) : Prop :=
    vref v' v /\ (dvalue_has_dtyp v t -> dvalue_has_dtyp v' t).

  Definition test_opt (top : option dtyp) : dvalue -> dvalue -> Prop :=
    match top with
    | Some t => test_at t
    | None => vref
    end.

  (* A global holds an address: it is written with what an allocation
     answers, and [used_at] lets it be used at the type of pointers
     only, or at none. *)
  Definition gref : dvalue -> dvalue -> Prop := ref_to (DTYPE_Base DTYPE_Pointer).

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
     observations related by [Ro]; it is answered the same on both
     sides. *)
  Definition ask_ExternalCall {O} (Ro : O -> O -> Prop) [A B]
    (e : ExternalCallE O A) (f : ExternalCallE O B) : Prop :=
    match e, f with
    | ExternalCall o1 t1 f1 a1, ExternalCall o2 t2 f2 a2 =>
        Ro o1 o2 /\ t1 = t2 /\ vref f1 f2 /\ targs a1 a2
    | IO_stdout s1, IO_stdout s2 => s1 = s2
    | IO_stderr s1, IO_stderr s2 => s1 = s2
    | _, _ => False
    end.

  Definition ans_ExternalCall {O} [A B]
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
     poison already.  A value that is stored is at the type of the
     event, or is one value on both sides: the initial value of a
     global at a type that has no values is not at its type. *)
  Definition ask_Memory [A B] (e : MemoryE A) (f : MemoryE B) : Prop :=
    match e, f with
    | MemPush, MemPush => True
    | MemPop, MemPop => True
    | Alloca k1 t1 n1 al1, Alloca k2 t2 n2 al2 => k1 = k2 /\ t1 = t2 /\ n1 = n2 /\ al1 = al2
    | Load t1 a1, Load t2 a2 => t1 = t2 /\ vref a1 a2
    | Store t1 a1 v1, Store t2 a2 v2 => t1 = t2 /\ vref a1 a2 /\ ref_to t1 v1 v2
    | Conv c1 tf1 v1 tt1, Conv c2 tf2 v2 tt2 =>
        c1 = c2 /\ tf1 = tf2 /\ vat tf1 v1 v2 /\ tt1 = tt2
    | InBounds t1 a1 vs1 r1, InBounds t2 a2 vs2 r2 =>
        t1 = t2 /\ vat (DTYPE_Base DTYPE_Pointer) r1 r2
        /\ ((vref a1 a2 /\ a2 <> DVALUE_Base DVALUE_Poison /\ vs1 = vs2)
            \/ r2 = DVALUE_Base DVALUE_Poison)
    | Seal a1, Seal a2 => vref a1 a2
    | Callee a1, Callee a2 => vref a1 a2
    | _, _ => False
    end.

  (* A value that the memory answers with is asked at its type: what is
     loaded is written to a local as it is, and what is converted and
     what a bounds check answers is tested by the denotation, on both
     sides.  An allocation is answered the same on both sides: the two
     memories have the same objects at the same addresses. *)
  Definition ans_Memory [A B] (e : MemoryE A) (f : MemoryE B) : A -> B -> Prop :=
    match e in MemoryE A, f in MemoryE B return A -> B -> Prop with
    | MemPush, MemPush => fun _ _ => True
    | MemPop, MemPop => fun _ _ => True
    | Alloca _ _ _ _, Alloca _ _ _ _ => @Logic.eq dvalue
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

  (** ** The two signatures of the denotation *)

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

  Definition L_top {X Y} (RR : rel X Y) : lrel MCFGEtop MCFGEtop X Y :=
    ext_lrel ask_top ans_top RR.

  Definition L_cfg {X Y} (RR : rel X Y) : lrel CFGEtop CFGEtop X Y :=
    sum_lrel ask_Call ans_Call ask_top ans_top RR.

  (** ** The refinements: [refine_top] and [refine_cfg] at these labels *)
  Definition mono_top {X Y} (RR : rel X Y) (t : MCFGtop X) (s : MCFGtop Y) : Prop :=
    wsim (L_top RR) oom_top ub_top (@no_ang _) (@no_ang _) (Active t) (Active s).

  Definition mono_cfg {X Y} (RR : rel X Y) (t : CFGtop X) (s : CFGtop Y) : Prop :=
    wsim (L_cfg RR) (ext_oom oom_top) (ext_ub ub_top) (@no_ang _) (@no_ang _)
      (Active t) (Active s).

  (** ** First facts *)

  Lemma vat_ref_to t v' v : vat t v' v -> ref_to t v' v.
  Proof. now left. Qed.

  Lemma vat_vref t v' v : vat t v' v -> vref v' v.
  Proof. now intros (R & _). Qed.

  Lemma res_at_vref ot v' v : res_at ot v' v -> vref v' v.
  Proof. destruct ot; [apply vat_vref | auto]. Qed.

  (* a pointer is related to itself: the answer that the source gives
     for an answer of the target is the same answer *)
  Section Refl.
    Hypothesis RP_refl : forall p, RP p p.

    Lemma vref_refl v : vref v v.
    Proof. now apply dvalue_refine_refl. Qed.

    Lemma ref_to_refl t v : ref_to t v v.
    Proof. now right. Qed.

    Lemma ref_to_vref t v' v : ref_to t v' v -> vref v' v.
    Proof. intros [H | ->]; [exact (vat_vref H) | apply vref_refl]. Qed.

    (* where the source's answer is of the type, the two are related at it *)
    Lemma ref_to_vat t v' v : ref_to t v' v -> dvalue_has_dtyp v t -> vat t v' v.
    Proof.
      intros [H | ->] T; [exact H |]. repeat split; [apply vref_refl | exact T | exact T].
    Qed.

    Lemma ref_to_test t v' v : ref_to t v' v -> test_at t v' v.
    Proof.
      intros H. split; [exact (ref_to_vref H) |]. intros T. now destruct (ref_to_vat H T) as (_ & T' & _).
    Qed.

    Lemma ref_opt_test top v' v : ref_opt top v' v -> test_opt top v' v.
    Proof. destruct top; [apply ref_to_test | auto]. Qed.

    Lemma test_opt_refl top v : test_opt top v v.
    Proof. destruct top; [split; [apply vref_refl | auto] | apply vref_refl]. Qed.

    Lemma ref_opt_refl top v : ref_opt top v v.
    Proof. destruct top; [apply ref_to_refl | apply vref_refl]. Qed.

    Lemma gref_refl v : gref v v.
    Proof. apply ref_to_refl. Qed.
  End Refl.
End Relations.
