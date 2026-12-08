(** * Sail instruction monad ([iMon]) embedded into interaction trees.

    Functor over coq-sail's [ConcurrencyInterfaceV2] module types, which the generated
    RV64 and tiny-x86 models both instantiate. *)

From Stdlib Require Import String.
From ITree Require Import ITree Eq.Eqit.
Require SailStdpp.ConcurrencyInterfaceV2.

Local Open Scope string_scope.

(** Model-level errors: the only event besides the architectural outcomes. *)
Variant ErrorE : Type -> Type :=
| SailErr (msg : string) : ErrorE void.

Definition sfail {E A} `{ErrorE -< E} (msg : string) : itree E A :=
  vis (SailErr msg) (fun v : void => match v with end).

Module Embed (A : SailStdpp.ConcurrencyInterfaceV2.Arch)
             (I : SailStdpp.ConcurrencyInterfaceV2.InterfaceT A).

Section Embed.
  Context {eO : Type -> Type}.

  (** Failure, uncaught exceptions ([ExtraOutcome]) and nondeterminism are errors;
      every other outcome becomes a visible event. *)
  Fixpoint embed {R} (m : I.iMon eO R) : itree (ErrorE +' I.outcome eO) R :=
    match m with
    | I.Ret x => Ret x
    | I.Next o k =>
        let k' := fun x => embed (k x) in
        match o in I.outcome _ T return (T -> itree (ErrorE +' I.outcome eO) R) -> _ with
        | I.GenericFail msg => fun _ => sfail msg
        | I.ExtraOutcome _ => fun _ => sfail "uncaught exception"
        | I.Choose _ => fun _ => sfail "nondeterministic choice"
        | I.Discard => fun _ => sfail "discard"
        | o => fun k' => Vis (inr1 o) k'
        end k'
    end.

  Lemma embed_bind {R S} (m : I.iMon eO R) (f : R -> I.iMon eO S) :
    embed (I.iMon_bind m f) ≅ ITree.bind (embed m) (fun x => embed (f x)).
  Proof.
    induction m as [x | T o k IH]; cbn.
    - rewrite bind_ret_l. reflexivity.
    - destruct o; cbn; unfold sfail; rewrite ?bind_vis;
        apply eqit_Vis; intros; try (exact (IH _)); destruct u.
  Qed.
End Embed.

End Embed.
