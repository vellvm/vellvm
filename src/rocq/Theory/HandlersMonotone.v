(** * The model with the angel: the relation with no world

    The label relation on the events that are left after the
    interpretation ([L_bot]) and the simulation at it ([mono_bot]),
    with the pointers related by [ptr_refine]: what series V states
    its theorem in.  The proof that the handlers are monotone is at a
    world (Theory/HandlersMonotoneK.v); Theory/ModelMonotone.v gives
    it in [mono_bot], at the one world.

    An external call is asked on arguments that refine and on
    observations related by [Ro], and is answered the same on both
    sides (C26). *)

From Stdlib Require Import Program.Equality List String ZArith.

From ExtLib Require Import Structures.Maps.

From CTree Require Import
  CTree Eq Eq.WSim Interp.Fold Interp.Recursion Interp.WSimInterp Interp.WSimTranslate
  Interp.WSimRec.

From ITree Require Import Basics.Basics Basics.HeterogeneousRelations.

From Vellvm Require Import
  Utils Syntax Params EOU
  Interfaces.Memory Implementations.Memory
  Semantics.DynamicValues Semantics.LLVMEvents Semantics.Handlers
  Semantics.Denotation Semantics.InterpretationStack
  Theory.Refinement.InterpRefinement
  Theory.ValueRefinement Theory.PointerRefinement
  Theory.DenotationRelations Theory.IntrinsicsMonotone
  Theory.MemRel.MemRel Theory.MemRel.MemRelModel
  Theory.MemoryMonotone Theory.MemIntrinsicsMonotone.

Import ListNotations.

Existing Instance MemoryModelStateV.
Existing Instance MemoryModelPrimitivesV.

(* simplify the binds at the head of the two trees of a refinement *)
Ltac norm_tree :=
  repeat first [ etransitivity; [apply Equ.bind_bind |]
               | etransitivity; [apply Equ.bind_ret_l |]
               | etransitivity; [apply Equ.bind_vis |]
               | progress (cbn beta iota) ].

Section Handlers.
  Context {Pa : Params} {Ob : ExtObs}.

  Abbreviation RP := (@ptr_refine Pa).

  (** ** The events after interpretation *)

  (* C26: what an external call observes of the state is related by [Ro] *)
  Variable Ro : obs -> obs -> Prop.

  Definition ask_ext : forall [A B], MCFGEbot obs A -> MCFGEbot obs B -> Prop :=
    sum_ask (ask_ExternalCall RP Ro)
      (sum_ask (@ask_any OOME)
         (sum_ask (ask_Exc RP)
            (sum_ask (@ask_any UBE) (@ask_any FailureE)))).

  Definition ans_ext : forall [A B], MCFGEbot obs A -> MCFGEbot obs B -> A -> B -> Prop :=
    sum_rcv (ans_ExternalCall (O := obs))
      (sum_rcv (@ans_none OOME OOME)
         (sum_rcv (@ans_none _ _)
            (sum_rcv (@ans_none UBE UBE) (@ans_none FailureE FailureE)))).

  (* the event of the angel is no question: it is angelic on both sides
     ([ang_bot]) *)
  Definition ask_bot : forall [A B], MCFGEmodel A -> MCFGEmodel B -> Prop :=
    sum_ask (fun _ _ (_ : ProvE _) (_ : ProvE _) => False) ask_ext.

  Definition ans_bot : forall [A B], MCFGEmodel A -> MCFGEmodel B -> A -> B -> Prop :=
    sum_rcv (fun A B (_ : ProvE A) (_ : ProvE B) (_ : A) (_ : B) => False) ans_ext.

  Definition L_bot {X Y} (RR : rel X Y) : lrel MCFGEmodel MCFGEmodel X Y :=
    {| RR := RR; Rask := ask_bot; Rrcv := ans_bot |}.

  Definition mono_bot {X Y} (RR : rel X Y) (t : MCFGmodel X) (s : MCFGmodel Y) : Prop :=
    wsim (L_bot RR) oom_bot ub_bot ang_bot ang_bot (Active t) (Active s).

  (** ** Rules *)

  Lemma mono_bot_ret {X Y} (RR : rel X Y) x y : RR x y -> mono_bot RR (Ret x) (Ret y).
  Proof. intros HR. apply wsim_ret. exact HR. Qed.

  Lemma mono_bot_bind {X Y X' Y'} (SS : rel X Y) (RR : rel X' Y')
    (t : MCFGmodel X) (s : MCFGmodel Y) (k : X -> MCFGmodel X') (k' : Y -> MCFGmodel Y') :
    mono_bot SS t s -> (forall x y, SS x y -> mono_bot RR (k x) (k' y)) ->
    mono_bot RR (CTree.bind t k) (CTree.bind s k').
  Proof. intros HT HK. eapply wsim_bind with (SS := SS); [exact HK | exact HT]. Qed.

  Lemma pair_eta_let {S T} (p : S * T) : (let '(a, b) := p in (a, b)) = p.
  Proof. now destruct p. Qed.

  (** ** Memory and the intrinsics that use it

      Related computations of the memory monad give related trees of the
      model with the angel ([mem_rel_angel]). *)

  Definition st_ref {X Y} (RR : rel X Y) : rel (state * X) (state * Y) :=
    fun a b => SR (fst a) (fst b) /\ RR (snd a) (snd b).

  Lemma memM_mono {X Y} (RR : rel X Y) (m' : memM X) (m : memM Y) σ' σ :
    mem_rel (A1 := ptr) (A2 := ptr) angel_sem angel_sem
      (fun σ' x' σ x => SR σ' σ /\ RR x' x) m' σ' m σ ->
    mono_bot (st_ref RR)
      (memM_angel (E := MCFGEmodel) (B := ModelB) m' σ')
      (memM_angel (E := MCFGEmodel) (B := ModelB) m σ).
  Proof.
    intros H. unfold mono_bot.
    eapply mem_rel_angel with (Φ := fun σ' x' σ x => SR σ' σ /\ RR x' x);
      [| | | | | | | exact H]; cbn; auto; try (intros; exact I); try (intros ? []).
  Qed.

End Handlers.

