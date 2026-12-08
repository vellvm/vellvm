(** * The flat memory of every Codegen IR: bytes plus an accessibility set. *)

From Stdlib Require Import ZArith List.
From Stdlib Require Import FSets.FMapPositive MSets.MSetPositive.
From Vellvm Require Import Numeric.Integers.
From Vellvm.Codegen Require Import Sem.Word.
Import ListNotations.
Open Scope Z_scope.

(** Addresses are [Z]; maps are keyed through the bijection [zkey]. VeLLVM's [IntMap]
    is not used: its universe sits above [itree]'s, and [cmem] travels in call events. *)
Definition zkey (a : Z) : positive :=
  match a with Z0 => xH | Zpos p => xO p | Zneg p => xI p end.

(** [cmem] must live in [Set]: it travels in call events, whose universes VeLLVM fixes. *)
Record cmem : Set := { cm_bytes : PositiveMap.tree i8 (* absent = 0 *); cm_acc : PositiveMap.tree unit }.

Definition cmem_empty : cmem := {| cm_bytes := PositiveMap.empty _; cm_acc := PositiveMap.empty _ |}.

Definition byte_at (m : cmem) (a : Z) : i8 :=
  match PositiveMap.find (zkey a) (cm_bytes m) with Some b => b | None => zero end.

Definition accessible (m : cmem) (a : Z) : bool := PositiveMap.mem (zkey a) (cm_acc m).

Definition range (a : Z) (n : nat) : list Z := map (fun i => a + Z.of_nat i) (seq 0 n).

Definition all_acc (m : cmem) (a : Z) (n : nat) : bool := forallb (accessible m) (range a n).

Definition peek (m : cmem) (a : Z) (n : nat) : Z := decode_le (map (byte_at m) (range a n)).

Fixpoint poke_bytes (bs : PositiveMap.tree i8) (a : Z) (l : list i8) : PositiveMap.tree i8 :=
  match l with
  | [] => bs
  | b :: l => poke_bytes (PositiveMap.add (zkey a) b bs) (a + 1) l
  end.

Definition poke (m : cmem) (a : Z) (n : nat) (x : Z) : cmem :=
  {| cm_bytes := poke_bytes (cm_bytes m) a (encode_le n x); cm_acc := cm_acc m |}.

Definition load (m : cmem) (a : Z) (n : nat) : option Z :=
  if all_acc m a n then Some (peek m a n) else None.

Definition store (m : cmem) (a : Z) (n : nat) (x : Z) : option cmem :=
  if all_acc m a n then Some (poke m a n x) else None.

Definition mark (m : cmem) (a : Z) (n : nat) : cmem :=
  {| cm_bytes := cm_bytes m;
     cm_acc := fold_left (fun acc x => PositiveMap.add (zkey x) tt acc) (range a n) (cm_acc m) |}.

Definition unmark (m : cmem) (a : Z) (n : nat) : cmem :=
  {| cm_bytes := cm_bytes m;
     cm_acc := fold_left (fun acc x => PositiveMap.remove (zkey x) acc) (range a n) (cm_acc m) |}.
