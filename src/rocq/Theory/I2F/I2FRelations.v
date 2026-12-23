(** * Infinite to finite: the relations

    The same program in the two models of [Implementations.ParamsV]: the
    infinite one ([ParamsInfinite], unbounded addresses) is the source,
    the finite one ([ParamsFinite]) the target.  The finite program
    refines the infinite one: it does what the infinite one does, until
    it runs out of memory.

    This file has the relations: values, events and their answers, at
    the three signatures of the semantics, packaged as label relations
    for the simulation indexed by a world ([wsimK], Theory/WSimK/), at
    the world [unit] ([wsim_unit]).  The refinement is

      wsim_unit L oom ub (target, finite) (source, infinite)

    with [oom] the [OOME] events of the target and [ub] the [UBE] events
    of the source.

    Every relation is written target first ([I2F_x fin inf]), as the
    simulation takes them: the relations on values, and those on events and
    answers. *)

From Stdlib Require Import Program.Equality List String ZArith.

From CTree Require Import
  CTree
  Eq
  Eq.WSim
  Interp.Fold
  Interp.Recursion
  Interp.WSimInterp
  Interp.WSimTranslate
  Interp.WSimRec.

From ITree Require Import
  Basics.Basics.

From Vellvm Require Import
  Utils
  Syntax
  Params
  Integers
  Implementations.DataLayout
  Implementations.Provenance
  Implementations.Pointer
  Implementations.IPtrInfinite
  Implementations.IPtrFinite
  Implementations.ParamsV
  Semantics.DynamicValues
  Semantics.LLVMEvents
  Semantics.Handlers
  Semantics.Denotation
  Semantics.InterpretationStack
  Theory.Refinement.InterpRefinement
  Theory.WSimK.WSimK Theory.WSimK.WSimKInterp Theory.WSimK.WSimKTranslate
  Theory.WSimK.WSimKRec Theory.WSimK.WSimKCatch.

From CTree Require Import
  Interp.WSimCatch.

Import ListNotations.

Section I2F.
  Variable dl : data_layout.

  Definition PInf : Params := ParamsInfinite dl.
  Definition PFin : Params := ParamsFinite dl.

  (** ** Values *)

  Definition I2F_Iptr : @iptr (@IPTR PFin) -> @iptr (@IPTR PInf) -> Prop :=
    fun i z => z = Integers.unsigned i.

  Definition I2F_Addr : @ptr _ (@PTR PFin) -> @ptr _ (@PTR PInf) -> Prop :=
    fun '(i, p') '(z, p) => I2F_Iptr i z /\ p = p'.

  Variant I2F_memory_bit : @memory_bit PFin -> @memory_bit PInf -> Prop :=
  | I2F_Bit_ptr p p' idx :
    I2F_Addr p' p ->
    I2F_memory_bit (@Bit_ptr PFin p' idx) (@Bit_ptr PInf p idx)
  | I2F_Bit_psn :
    I2F_memory_bit (@Bit_psn PFin) (@Bit_psn PInf)
  | I2F_Bit_bit b :
    I2F_memory_bit (@Bit_bit PFin b) (@Bit_bit PInf b).

  Variant I2F_dvalue_bv {sz} : @dvalue_bv PFin sz -> @dvalue_bv PInf sz -> Prop :=
  | I2F_BYTE_I i :
    I2F_dvalue_bv (BYTE_I i) (BYTE_I i)
  | I2F_BYTE_Pointer p p' n :
    I2F_Addr p' p ->
    I2F_dvalue_bv (@BYTE_Pointer PFin sz p' n) (@BYTE_Pointer PInf sz p n)
  | I2F_BYTE_Mixed bits bits' :
    Forall2 I2F_memory_bit bits' bits ->
    I2F_dvalue_bv (@BYTE_Mixed PFin sz bits') (@BYTE_Mixed PInf sz bits).

  Variant I2F_dvalue_base : @dvalue_base PFin -> @dvalue_base PInf -> Prop :=
  | I2F_dvalue_Pointer p p' :
    I2F_Addr p' p ->
    I2F_dvalue_base (@DVALUE_Pointer PFin p') (@DVALUE_Pointer PInf p)
  | I2F_dvalue_Int sz i :
    I2F_dvalue_base (DVALUE_I sz i) (DVALUE_I sz i)
  | I2F_dvalue_Ptr p p' :
    I2F_Iptr p' p ->
    I2F_dvalue_base (@DVALUE_Iptr PFin p') (@DVALUE_Iptr PInf p)
  | I2F_dvalue_Double d :
    I2F_dvalue_base (DVALUE_Double d) (DVALUE_Double d)
  | I2F_dvalue_Float f :
    I2F_dvalue_base (DVALUE_Float f) (DVALUE_Float f)
  | I2F_dvalue_Poison :
    I2F_dvalue_base (DVALUE_Poison) (DVALUE_Poison)
  | I2F_dvalue_None :
    I2F_dvalue_base DVALUE_None DVALUE_None
  | I2F_dvalue_B sz bv bv' :
    I2F_dvalue_bv bv' bv ->
    I2F_dvalue_base (@DVALUE_B PFin sz bv') (@DVALUE_B PInf sz bv).

  Unset Elimination Schemes.
  Inductive I2F_dvalue : @dvalue PFin -> @dvalue PInf -> Prop :=
  | I2F_dvalue_Base b b' :
    I2F_dvalue_base b' b ->
    I2F_dvalue (DVALUE_Base b') (DVALUE_Base b)
  | I2F_dvalue_Struct p s1 s2 :
    Forall2 I2F_dvalue s2 s1 ->
    I2F_dvalue (DVALUE_Struct p s2) (DVALUE_Struct p s1)
  | I2F_dvalue_Array v s1 s2 :
    Forall2 I2F_dvalue s2 s1 ->
    I2F_dvalue (DVALUE_Array v s2) (DVALUE_Array v s1).
  Set Elimination Schemes.

  (** The names the relations on events and answers use. *)
  Definition F2I_dvalue : rel (@dvalue PFin) (@dvalue PInf) := I2F_dvalue.

  Definition F2I_exc_dvalue : rel (@exc PFin + @dvalue PFin) (@exc PInf + @dvalue PInf) :=
    sum_rel F2I_dvalue F2I_dvalue.

  Definition F2I_targs :
    rel (list (dtyp * @dvalue PFin)) (list (dtyp * @dvalue PInf)) :=
    Forall2 (fun a b => fst a = fst b /\ F2I_dvalue (snd a) (snd b)).

  Definition F2I_Addr : rel (@ptr _ (@PTR PFin)) (@ptr _ (@PTR PInf)) := I2F_Addr.

  Definition opt_rel {A B} (R : rel A B) : rel (option A) (option B) :=
    fun a b =>
      match a, b with
      | Some x, Some y => R x y
      | None, None => True
      | _, _ => False
      end.

  (** ** Events and answers, family by family

      [ask_X e f]: the event [e] of the target and the event [f] of the
      source are the same question, on related values.  [ans_X e f x y]:
      [x] and [y] are related answers to them. *)

  Definition ask_Call [A B] (e : @CallE PFin A) (f : @CallE PInf B) : Prop :=
    match e, f with
    | Call t1 cc1 f1 args1, Call t2 cc2 f2 args2 =>
        t1 = t2 /\ cc1 = cc2 /\ F2I_dvalue f1 f2 /\ F2I_targs args1 args2
    end.

  Definition ans_Call [A B] (e : @CallE PFin A) (f : @CallE PInf B) : A -> B -> Prop :=
    match e in CallE A, f in CallE B return A -> B -> Prop with
    | Call _ _ _ _, Call _ _ _ _ => F2I_exc_dvalue
    end.

  (* [Ro] relates what the calls observe of the two states: nothing,
     before the states are interpreted ([Ro_top]). *)
  Definition ask_ExternalCall {O O'} (Ro : O -> O' -> Prop) [A B]
    (e : @ExternalCallE PFin O A) (f : @ExternalCallE PInf O' B) : Prop :=
    match e, f with
    | ExternalCall o1 t1 f1 args1, ExternalCall o2 t2 f2 args2 =>
        Ro o1 o2 /\ t1 = t2 /\ F2I_dvalue f1 f2 /\ F2I_targs args1 args2
    | IO_stdout s1, IO_stdout s2 => s1 = s2
    | IO_stderr s1, IO_stderr s2 => s1 = s2
    | _, _ => False
    end.

  Definition ans_ExternalCall {O O'} (Ro : O -> O' -> Prop) [A B]
    (e : @ExternalCallE PFin O A) (f : @ExternalCallE PInf O' B) : A -> B -> Prop :=
    match e in ExternalCallE _ A, f in ExternalCallE _ B return A -> B -> Prop with
    | ExternalCall _ _ _ _, ExternalCall _ _ _ _ =>
        fun a b => Ro (fst a) (fst b) /\ F2I_dvalue (snd a) (snd b)
    | IO_stdout _, IO_stdout _ => fun _ _ => True
    | IO_stderr _, IO_stderr _ => fun _ _ => True
    | _, _ => fun _ _ => False
    end.

  Definition Ro_top : unit -> unit -> Prop := fun _ _ => True.

  Definition ask_Intrinsic [A B]
    (e : @IntrinsicE PFin A) (f : @IntrinsicE PInf B) : Prop :=
    match e, f with
    | Intrinsic t1 f1 args1 va1, Intrinsic t2 f2 args2 va2 =>
        t1 = t2 /\ f1 = f2 /\ F2I_targs args1 args2 /\ opt_rel F2I_Addr va1 va2
    end.

  Definition ans_Intrinsic [A B]
    (e : @IntrinsicE PFin A) (f : @IntrinsicE PInf B) : A -> B -> Prop :=
    match e in IntrinsicE A, f in IntrinsicE B return A -> B -> Prop with
    | Intrinsic _ _ _ _, Intrinsic _ _ _ _ => F2I_exc_dvalue
    end.

  Definition ask_Global [A B] (e : @GlobalE PFin A) (f : @GlobalE PInf B) : Prop :=
    match e, f with
    | GlobalWrite x1 v1, GlobalWrite x2 v2 => x1 = x2 /\ F2I_dvalue v1 v2
    | GlobalRead x1, GlobalRead x2 => x1 = x2
    | _, _ => False
    end.

  Definition ans_Global [A B] (e : @GlobalE PFin A) (f : @GlobalE PInf B) : A -> B -> Prop :=
    match e in GlobalE A, f in GlobalE B return A -> B -> Prop with
    | GlobalWrite _ _, GlobalWrite _ _ => fun _ _ => True
    | GlobalRead _, GlobalRead _ => F2I_dvalue
    | _, _ => fun _ _ => False
    end.

  Definition ask_Local [A B] (e : @LocalE PFin A) (f : @LocalE PInf B) : Prop :=
    match e, f with
    | LocalWrite x1 t1 v1, LocalWrite x2 t2 v2 => x1 = x2 /\ t1 = t2 /\ F2I_dvalue v1 v2
    | LocalRead x1 t1, LocalRead x2 t2 => x1 = x2 /\ t1 = t2
    | _, _ => False
    end.

  Definition ans_Local [A B] (e : @LocalE PFin A) (f : @LocalE PInf B) : A -> B -> Prop :=
    match e in LocalE A, f in LocalE B return A -> B -> Prop with
    | LocalWrite _ _ _, LocalWrite _ _ _ => fun _ _ => True
    | LocalRead _ _, LocalRead _ _ => F2I_dvalue
    | _, _ => fun _ _ => False
    end.

  Definition ask_Stack [A B] (e : @StackE PFin A) (f : @StackE PInf B) : Prop :=
    match e, f with
    | StackPush args1, StackPush args2 =>
        Forall2 (fun a b => fst a = fst b /\ fst (snd a) = fst (snd b)
                            /\ F2I_dvalue (snd (snd a)) (snd (snd b))) args1 args2
    | StackPop, StackPop => True
    | StackRaise x1, StackRaise x2 => F2I_dvalue x1 x2
    | StackGetExc, StackGetExc => True
    | _, _ => False
    end.

  Definition ans_Stack [A B] (e : @StackE PFin A) (f : @StackE PInf B) : A -> B -> Prop :=
    match e in StackE A, f in StackE B return A -> B -> Prop with
    | StackPush _, StackPush _ => fun _ _ => True
    | StackPop, StackPop => fun _ _ => True
    | StackRaise _, StackRaise _ => fun _ _ => True
    | StackGetExc, StackGetExc => opt_rel F2I_dvalue
    | _, _ => fun _ _ => False
    end.

  Definition ask_Memory [A B] (e : @MemoryE PFin A) (f : @MemoryE PInf B) : Prop :=
    match e, f with
    | MemPush, MemPush => True
    | MemPop, MemPop => True
    | Alloca k1 t1 n1 al1, Alloca k2 t2 n2 al2 => k1 = k2 /\ t1 = t2 /\ n1 = n2 /\ al1 = al2
    | Load t1 a1, Load t2 a2 => t1 = t2 /\ F2I_dvalue a1 a2
    | Store t1 a1 v1, Store t2 a2 v2 =>
        t1 = t2 /\ F2I_dvalue a1 a2 /\ F2I_dvalue v1 v2
    | Conv cv1 tf1 v1 tt1, Conv cv2 tf2 v2 tt2 =>
        cv1 = cv2 /\ tf1 = tf2 /\ F2I_dvalue v1 v2 /\ tt1 = tt2
    | InBounds t1 a1 vs1 r1, InBounds t2 a2 vs2 r2 =>
        t1 = t2 /\ F2I_dvalue a1 a2 /\ Forall2 F2I_dvalue vs1 vs2 /\ F2I_dvalue r1 r2
    | Seal a1, Seal a2 => F2I_dvalue a1 a2
    | Callee a1, Callee a2 => F2I_dvalue a1 a2
    | _, _ => False
    end.

  Definition ans_Memory [A B] (e : @MemoryE PFin A) (f : @MemoryE PInf B) : A -> B -> Prop :=
    match e in MemoryE A, f in MemoryE B return A -> B -> Prop with
    | MemPush, MemPush => fun _ _ => True
    | MemPop, MemPop => fun _ _ => True
    | Alloca _ _ _ _, Alloca _ _ _ _ => F2I_dvalue
    | Load _ _, Load _ _ => F2I_dvalue
    | Store _ _ _, Store _ _ _ => fun _ _ => True
    | Conv _ _ _ _, Conv _ _ _ _ => F2I_dvalue
    | InBounds _ _ _ _, InBounds _ _ _ _ => F2I_dvalue
    | Seal _, Seal _ => fun _ _ => True
    | Callee _, Callee _ => @Logic.eq Z
    | _, _ => fun _ _ => False
    end.

  Definition ask_Exc [A B] (e : @LLVMExcE PFin A) (f : @LLVMExcE PInf B) : Prop :=
    match e, f with
    | LLVMExc x1, LLVMExc x2 => F2I_dvalue x1 x2
    end.

  (** The events that carry no value: any two of the same family are
      related.  [OOME], [UBE], [LLVMExcE] and [FailureE] have no answer. *)
  Definition ask_any {E : Type -> Type} [A B] (e : E A) (f : E B) : Prop := True.
  Definition ans_none {E F : Type -> Type} [A B] (e : E A) (f : F B) : A -> B -> Prop :=
    fun _ _ => False.

  (** ** What the external calls observe

      The two models are run with an observation each ([ExtObs]), and the
      observations of related states are to be related: [obs_rel]. *)
  Class ObsRel := {
      obsF : @ExtObs PFin;
      obsI : @ExtObs PInf;
      obs_rel : @obs PFin obsF -> @obs PInf obsI -> Prop
    }.
  #[local] Existing Instance obsF.
  #[local] Existing Instance obsI.

  Context {OR : ObsRel}.

  Abbreviation EbotF := (@MCFGEmodel PFin obsF).
  Abbreviation EbotI := (@MCFGEmodel PInf obsI).

  (** The angel of [inttoptr]: the same objects are exposed in the two
      models, and the angel gives the same answer. *)
  Definition ask_Prov [A B] (e : @ProvE PFin A) (f : @ProvE PInf B) : Prop :=
    match e, f with
    | ExposedProv ex1, ExposedProv ex2 => ex1 = ex2
    end.

  Definition ans_Prov [A B] (e : @ProvE PFin A) (f : @ProvE PInf B) : A -> B -> Prop :=
    match e in ProvE A, f in ProvE B return A -> B -> Prop with
    | ExposedProv _, ExposedProv _ => fun a b => proj1_sig a = proj1_sig b
    end.

  (** ** The three signatures *)

  Definition ask_bot : forall [A B], EbotF A -> EbotI B -> Prop :=
    sum_ask ask_Prov
      (sum_ask (ask_ExternalCall obs_rel)
         (sum_ask (@ask_any OOME)
            (sum_ask ask_Exc
               (sum_ask (@ask_any UBE) (@ask_any FailureE))))).

  Definition ans_bot : forall [A B], EbotF A -> EbotI B -> A -> B -> Prop :=
    sum_rcv ans_Prov
      (sum_rcv (ans_ExternalCall obs_rel)
         (sum_rcv (@ans_none OOME OOME)
            (sum_rcv (@ans_none _ _)
               (sum_rcv (@ans_none UBE UBE) (@ans_none FailureE FailureE))))).

  Definition ask_top : forall [A B], @MCFGEtop PFin A -> @MCFGEtop PInf B -> Prop :=
    sum_ask (ask_ExternalCall Ro_top)
      (sum_ask ask_Intrinsic
         (sum_ask ask_Global
            (sum_ask (sum_ask ask_Local ask_Stack)
               (sum_ask ask_Memory
                  (sum_ask (@ask_any OOME)
                     (sum_ask ask_Exc
                        (sum_ask (@ask_any UBE) (@ask_any FailureE)))))))).

  Definition ans_top : forall [A B], @MCFGEtop PFin A -> @MCFGEtop PInf B -> A -> B -> Prop :=
    sum_rcv (ans_ExternalCall Ro_top)
      (sum_rcv ans_Intrinsic
         (sum_rcv ans_Global
            (sum_rcv (sum_rcv ans_Local ans_Stack)
               (sum_rcv ans_Memory
                  (sum_rcv (@ans_none OOME OOME)
                     (sum_rcv (@ans_none _ _)
                        (sum_rcv (@ans_none UBE UBE)
                           (@ans_none FailureE FailureE)))))))).

  (** With calls: [CFGEtop] is [CallE +' MCFGEtop]. *)
  Definition L_bot {X Y} (RR : rel X Y) : lrel EbotF EbotI X Y :=
    {| RR := RR; Rask := ask_bot; Rrcv := ans_bot |}.

  Definition L_top {X Y} (RR : rel X Y) : lrel (@MCFGEtop PFin) (@MCFGEtop PInf) X Y :=
    ext_lrel ask_top ans_top RR.

  Definition L_cfg {X Y} (RR : rel X Y) : lrel (@CFGEtop PFin) (@CFGEtop PInf) X Y :=
    sum_lrel ask_Call ans_Call ask_top ans_top RR.

  (** ** The refinements

      The finite tree first: it is the target. *)
  Definition F2I_cfg {X Y} (RR : rel X Y)
    (t : @CFGtop PFin X) (s : @CFGtop PInf Y) : Prop :=
    wsim_unit (L_cfg RR) (ext_oom (@oom_top PFin)) (ext_ub (@ub_top PInf))
      (@no_ang _) (@no_ang _) (Active t) (Active s).

  Definition F2I_top {X Y} (RR : rel X Y)
    (t : @MCFGtop PFin X) (s : @MCFGtop PInf Y) : Prop :=
    wsim_unit (L_top RR) (@oom_top PFin) (@ub_top PInf)
      (@no_ang _) (@no_ang _) (Active t) (Active s).

  Definition F2I_bot {X Y} (RR : rel X Y)
    (t : @MCFGmodel PFin obsF X) (s : @MCFGmodel PInf obsI Y) : Prop :=
    wsim_unit (L_bot RR) (@oom_bot PFin obsF) (@ub_bot PInf obsI)
      (@ang_bot PFin obsF) (@ang_bot PInf obsI) (Active t) (Active s).

  (** ** The knot of the calls

      If the bodies of related calls are related, related trees with
      calls unfold to related trees. *)
  Theorem F2I_interp_mrecS
    (ctx1 : forall T, @CallE PFin T -> @CFGtop PFin T)
    (ctx2 : forall T, @CallE PInf T -> @CFGtop PInf T) :
    (forall A B (d : @CallE PFin A) (d' : @CallE PInf B),
        ask_Call d d' -> F2I_cfg (ans_Call d d') (ctx1 _ d) (ctx2 _ d')) ->
    forall X Y (RR : rel X Y) (t : @CFGtop PFin X) (s : @CFGtop PInf Y),
      F2I_cfg RR t s ->
      F2I_top RR (interp_mrecS ctx1 t) (interp_mrecS ctx2 s).
  Proof.
    intros HB X Y RR t s SIM. unfold F2I_top, F2I_cfg, wsim_unit in *.
    eapply wsimK_interp_mrecS
      with (L1 := unit_klrel (L_cfg RR))
           (oom1 := ext_oom (@oom_top PFin)) (ub1 := ext_ub (@ub_top PInf));
      unit_ord; [.. | exact SIM].
    - intros [] x y H. exact H.
    - intros [] Z Z' d [d' | f] H; [now exists d' | destruct H].
    - intros [] Z Z' e [d' | f] H; [destruct H | now exists f].
    - intros [] Z Z' e f x y []. split; intros H; exact H.
    - intros [] Z Z' d d' HA. exact (HB _ _ d d' HA).
    - intros Z d [].
    - intros Z e O. exact O.
    - intros Z d [].
    - intros Z e U. exact U.
  Qed.

  (** ** Embedding the events of expressions

      An expression makes no call: [withCall] renames its events, and
      the refinement is kept. *)
  Theorem F2I_withCall {X Y} (RR : rel X Y)
    (t : @MCFGtop PFin X) (s : @MCFGtop PInf Y) :
    F2I_top RR t s -> F2I_cfg RR (withCall t) (withCall s).
  Proof.
    intros SIM. unfold F2I_cfg, F2I_top, wsim_unit, withCall in *.
    eapply wsimK_translate with (L1 := unit_klrel (L_top RR)); [.. | exact SIM]; cbn; auto.
  Qed.

  (** ** Catching an unwind *)
  Ltac split_top e :=
    destruct e as [e | [e | [e | [[e | e] | [e | [e | [e | [e | e]]]]]]]].
  Ltac split_cfg e :=
    destruct e as [e | e]; [| split_top e].

  Theorem F2I_run_exc {X Y} (RR : rel X Y) (t : @CFGtop PFin X) (s : @CFGtop PInf Y) :
    F2I_cfg RR t s ->
    F2I_cfg (sum_rel F2I_dvalue RR) (run_exc t) (run_exc s).
  Proof.
    unfold F2I_cfg, wsim_unit. intros SIM.
    change (run_exc t) with (catch_ev (fun X => @exc_of_event PFin X) t).
    change (run_exc s) with (catch_ev (fun X => @exc_of_event PInf X) s).
    apply (@wsimK_catch_ev _ _ _ _ _ _ _ _ _ (@Logic.eq unit) (unit_klrel (L_cfg RR))
             (fun _ => sum_rel F2I_dvalue RR)); auto.
    - intros [] Z Z' e f HA. cbn in HA.
      split_cfg e; split_cfg f; cbn in HA; try contradiction; cbn; auto.
      destruct e, f. exact HA.
    - intros Z e O. split_cfg e; cbn in O; try contradiction; reflexivity.
    - intros Z e U. split_cfg e; cbn in U; try contradiction; reflexivity.
  Qed.

  (** ** Interpretation

      The two passes preserve the refinement when their handlers do.
      What is asked of the handlers is stated here; proving it is the
      work on the memory model and the intrinsics. *)

  (** The pass of the intrinsics. *)
  Definition F2I_intrinsics_handlers : Prop :=
    forall A B (e : @MCFGEtop PFin A) (f : @MCFGEtop PInf B),
      ask_top e f ->
      F2I_top (ans_top e f)
        (interp_intrinsics_h (Pa := PFin) DrawB e)
        (interp_intrinsics_h (Pa := PInf) DrawB f).

  Theorem F2I_interp_intrinsics {X Y} (RR : rel X Y)
    (t : @MCFGtop PFin X) (s : @MCFGtop PInf Y) :
    F2I_intrinsics_handlers ->
    F2I_top RR t s ->
    F2I_top RR (interp_intrinsics t) (interp_intrinsics s).
  Proof.
    unfold F2I_top, wsim_unit, interp_intrinsics. intros HH SIM.
    eapply wsimK_interp
      with (L1 := unit_klrel (L_top RR)) (oom1 := @oom_top PFin) (ub1 := @ub_top PInf);
      unit_ord; [| | | | exact SIM].
    - auto.
    - intros [] Z Z' e f HA. exact (HH _ _ e f HA).
    - intros Z e O. split_top e; try contradiction.
      apply ooms_vis; [exact I | auto].
    - intros Z e U. split_top e; try contradiction.
      all: apply reaches_ub_vis; exact I.
  Qed.

  (** The pass of the states, for a relation [Rs] on the states. *)
  Variable Rs : @FusedS PFin -> @FusedS PInf -> Prop.

  Definition res_rel2 {X Y} (RR : rel X Y) : rel (@Res PFin X) (@Res PInf Y) :=
    fun a b => Rs (fst a) (fst b) /\ RR (snd a) (snd b).

  Definition F2I_state_handlers : Prop :=
    forall A B (e : @MCFGEtop PFin A) (f : @MCFGEtop PInf B) σ σ',
      ask_top e f -> Rs σ σ' ->
      F2I_bot (res_rel2 (ans_top e f))
        (interp_vellvm_h (Pa := PFin) (Ob := obsF) e σ)
        (interp_vellvm_h (Pa := PInf) (Ob := obsI) f σ').

  Theorem F2I_interp_state {X Y} (RR : rel X Y)
    (t : @MCFGtop PFin X) (s : @MCFGtop PInf Y) σ σ' :
    F2I_state_handlers ->
    F2I_top RR t s -> Rs σ σ' ->
    F2I_bot (res_rel2 RR)
      (interp_state stepping_h t σ) (interp_state stepping_h s σ').
  Proof.
    unfold F2I_top, F2I_bot, wsim_unit, stepping_h. intros HH SIM HRs.
    eapply wsimK_interp_state
      with (L1 := unit_klrel (L_top RR)) (oom1 := @oom_top PFin) (ub1 := @ub_top PInf)
           (Rs := fun _ => Rs);
      unit_ord; [| | | | exact SIM | exact HRs].
    - intros [] x y σ1 σ2 HR HS. split; auto.
    - intros [] Z Z' e f σ1 σ2 HA HS. exact (HH _ _ e f σ1 σ2 HA HS).
    - intros Z e σ1 O. split_top e; try contradiction.
      cbn. unfold fused_trigger.
      change (ooms (@oom_bot PFin obsF) (@ang_bot PFin obsF)
                (WBisim.bindS
                   (Active (Vis (subevent Z e) (fun x => Ret x)
                            : ctree EbotF (@ModelB PFin) Z))
                   (fun r : Z => (Ret (σ1, r)
                               : ctree EbotF (@ModelB PFin) (@FusedS PFin * Z))))).
      apply ooms_bindS, ooms_vis; [exact I | auto].
    - intros Z e σ1 U. split_top e; try contradiction.
      all: cbn; unfold fused_trigger.
      all: change (reaches_ub (@ub_bot PInf obsI) (@ang_bot PInf obsI)
                (WBisim.bindS
                   (Active (Vis (subevent Z e) (fun x => Ret x)
                            : ctree EbotI (@ModelB PInf) Z))
                   (fun r : Z => (Ret (σ1, r)
                               : ctree EbotI (@ModelB PInf) (@FusedS PInf * Z))))).
      all: apply reaches_ub_bindS, reaches_ub_vis; exact I.
  Qed.

  (** Together: the model. *)
  Theorem F2I_interp_mcfg {X Y} (RR : rel X Y)
    (t : @MCFGtop PFin X) (s : @MCFGtop PInf Y) σ σ' :
    F2I_intrinsics_handlers -> F2I_state_handlers ->
    F2I_top RR t s -> Rs σ σ' ->
    F2I_bot (res_rel2 RR) (interp_mcfg t σ) (interp_mcfg s σ').
  Proof.
    intros HI HS SIM HRs. unfold interp_mcfg.
    apply F2I_interp_state; auto. now apply F2I_interp_intrinsics.
  Qed.

End I2F.
