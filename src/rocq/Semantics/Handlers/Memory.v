(* begin hide *)
From Stdlib Require Import
  String
  Morphisms.

From ExtLib Require Import
  Structures.Maps
  Data.Map.FMapAList.

From ITree Require Import
  Basics.CategoryOps.

From CTree Require Import
  CTree
  Interp.Fold.

Import ITree.Basics.Basics.Monads.

From Vellvm Require Import
  Utils
  Syntax
  Params
  Semantics.LLVMEvents
  Semantics.DynamicValues
  Interfaces.Memory
  Implementations.Memory.
(* end hide *)

(** * Memory handler
    Interpretation of [MemoryE] events into a state monad over the
    memory model.
*)

Section withParams.
  Context {Pa : Params}.
  Context  {E B : Type -> Type} `{FailureE -< E} `{UBE -< E} `{OOME -< E}.
  Existing Instance MemoryModelPrimitivesV.
  
  Definition handle_memory {E B} (h : memM ~> stateT state (ctree E B))
    : MemoryE ~> stateT state (ctree E B) :=
    fun T e => h _ (handle_memoryM e).

  Definition fresh_provenance : stateT state (ctree E B) provenance :=
    fun σ => let p' := next_provenance σ.(state_provenance) in
          ret ({| state_memory_stack := σ.(state_memory_stack) ;
                 state_provenance := p' |} ,p').

  Definition pad_amount (align : N) (offset : N) :=
    ((align - (offset mod align)) mod align)%N.

  Definition pad_to (align : N) (sz : N) :=
    (sz + pad_amount align sz)%N.

  Definition next_key_with_alignment {A} (m : IntMap A) (align : N) : Z :=
    match IM_greatest_key m with
    | Some k => Z.of_N (pad_to align (1 + Z.to_N k))
    (* Never allocate at address 0: that is null's address, and no allocated
       object (function, global, alloca, heap block) may compare equal to
       null. *)
    | None => Z.of_N (pad_to align 1)
    end.

  Fixpoint memM_interp
    : memM ~> stateT state (ctree E B) :=
    fun T m σ => match m with
              | Mret x => ret (σ, x)
              | Moom s => raiseOOM s
              | Mub s => raiseUB s
              | Merr s => raise s
              | Mget   k => memM_interp (k σ) σ
              | Mput σ' k => memM_interp (k tt) σ'
              | Mchoose (Cnext_key _ align) k =>
                  memM_interp
                    (k (next_key_with_alignment σ.(state_memory_stack).(Memory_stack_memory) align))
                    σ
              | Mchoose Cfresh_prov k => '(σ',p) <- fresh_provenance σ ;; memM_interp (k p) σ'
              (* TODO deal with provenance *)                                                                                  | Mchoose Cexposed_prov k => memM_interp (k None) σ
              end
  .
 
(* TODO: Same signature for the model, but with [Mchoose] as real choices
   (branches for [Cnext_key] and [Cfresh_prov], an angelic event for
   [Cexposed_prov]); see notes/ctrees-port.md and notes/provenance.md.
   [memM_interp] above then becomes the executable scheduler. *)
  (*   Fixpoint memM_model *)
  (*   : memM ~> stateT state (ctree E B). *)
  (*   fun T m σ => match m with *)
  (*             | Mret x => ret (σ, x) *)
  (*             | Moom s => raiseOOM s *)
  (*             | Mub s => raiseUB s *)
  (*             | Merr s => raise s *)
  (*             | Mget   k => memM_interp (k σ) σ *)
  (*             | Mput σ' k => memM_interp k σ' *)
  (*             | Mnext_key k =>  *)
  (*             | Mfresh_prov k => *)
  (*             end *)
  (* . *)
  
  Definition handle_intrinsic {E B} (h : memM ~> stateT state (ctree E B))
    : IntrinsicE ~> stateT state (ctree E B) :=
    fun T e => h _ (handle_intrinsicM e).

End withParams.

Section PARAMS.
  Context {Pa : Params}.
  Existing Instance MemoryModelPrimitivesV.
  
  Variable (E F G B : Type -> Type).
  Context  `{FailureE -< G} `{UBE -< G} `{OOME -< G}.
  Abbreviation Effin := (E +' IntrinsicE +' MemoryE +' G).
  Abbreviation Effout := (E +' G).

  Definition E_trigger {M} : forall R, E R -> (stateT M (ctree Effout B) R) :=
    fun R e m => r <- trigger e ;; ret (m, r).

  Definition G_trigger {M} : forall R, G R -> (stateT M (ctree Effout B) R) :=
    fun R e m => r <- trigger e ;; ret (m, r).
  
  Definition interp_memory_h : Effin ~> stateT state (ctree Effout B) :=
    case_ E_trigger
      (case_ (handle_intrinsic memM_interp) (case_ (handle_memory memM_interp) G_trigger)).
  
  Definition interp_memory : ctree Effin B ~> stateT state (ctree Effout B) :=
    interp_state interp_memory_h.

End PARAMS.
