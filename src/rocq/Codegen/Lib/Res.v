(** * Compile-time results: a string error or a value. *)

From Stdlib Require Import String List.
Import ListNotations.

Definition res (A : Type) := (string + A)%type.
Definition OK {A} (x : A) : res A := inr x.
Definition Error {A} (msg : string) : res A := inl msg.

Definition res_bind {A B} (r : res A) (f : A -> res B) : res B :=
  match r with inl e => inl e | inr x => f x end.

Declare Scope res_scope.
Notation "'do' x <- a ; b" := (res_bind a (fun x => b))
  (at level 200, x name, a at level 100, b at level 200) : res_scope.
Notation "'do' ' p <- a ; b" := (res_bind a (fun x => match x with p => b end))
  (at level 200, p pattern, a at level 100, b at level 200) : res_scope.
Open Scope res_scope.

Fixpoint res_map {A B} (f : A -> res B) (l : list A) : res (list B) :=
  match l with
  | [] => OK []
  | x :: l => do y <- f x; do ys <- res_map f l; OK (y :: ys)
  end.

Lemma res_bind_ok {A B} (r : res A) (f : A -> res B) y :
  res_bind r f = OK y -> exists x, r = OK x /\ f x = OK y.
Proof. destruct r; cbn; [discriminate | eauto]. Qed.

Lemma res_map_ok {A B} (f : A -> res B) l ys :
  res_map f l = OK ys -> Forall2 (fun x y => f x = OK y) l ys.
Proof.
  revert ys; induction l; cbn; intros ys H.
  - inversion H; constructor.
  - apply res_bind_ok in H as (y & Hy & H).
    apply res_bind_ok in H as (ys' & Hys & H). inversion H; subst; auto.
Qed.
