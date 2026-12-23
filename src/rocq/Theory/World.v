(** * The world structure

    A world is what the relation between the two sides knows at a moment
    of the run and neither state holds: the answers given to the angel,
    a correspondence of allocation ids, the memories at the last call.
    [ext w w'] says that the run may go from [w] to [w'].  It is a
    preorder and nothing more: for a correspondence of ids it has the
    frame condition in it, so a world need not be a set of facts that
    grows. *)

From Stdlib Require Import List ZArith String.
From Vellvm Require Import
  Utils Syntax Params EOU DynamicValues MemoryBytes.
From Vellvm.Theory Require Import EOURel ValueRefinement BytesMonotone.

Section Worlds.
  Context {Pa : Params}.

  Record world : Type :=
    { W :> Type;
      ext : W -> W -> Prop;
      (* the target's pointer refines the source's *)
      RP : W -> ptr -> ptr -> Prop;
      (* the two pointers name one object: what an allocation answers
         on the two sides, and what the table of globals holds *)
      RG : W -> ptr -> ptr -> Prop }.

  Record world_laws (K : world) : Prop :=
    { ext_refl : forall w : K, ext K w w;
      ext_trans : forall w1 w2 w3 : K, ext K w1 w2 -> ext K w2 w3 -> ext K w1 w3;
      RP_mono : forall (w w' : K) p' p, ext K w w' -> RP K w p' p -> RP K w' p' p;
      RG_mono : forall (w w' : K) p' p, ext K w w' -> RG K w p' p -> RG K w' p' p;
      (* every pointer of the target names an object with one of the
         source, which it refines, in a later world *)
      RG_total : forall (w : K) p', exists w' p, ext K w w' /\ RG K w' p' p /\ RP K w' p' p;
      (* what the proofs on values ask of the relation on pointers, at each world *)
      RP_addr : forall (w : K) p' p, RP K w p' p -> ptr_to_int p' = ptr_to_int p;
      RP_int_to_ptr : forall (w : K) p' p z,
          RP K w p' p ->
          eou_rel (RP K w) (int_to_ptr z (ptr_provenance p')) (int_to_ptr z (ptr_provenance p));
      RP_bytes : forall (w : K) p' p dbs' dbs,
          RP K w p' p -> Forall2 (byte_refine (RP K w)) dbs' dbs ->
          valid_pointer_bytes p 0 (List.map (rebase_byte p) dbs) = raise_ret (NoPois true) ->
          eou_rel (RP K w) (int_to_ptr (ptr_to_int p') (bytes_prov p' dbs'))
                           (int_to_ptr (ptr_to_int p) (bytes_prov p dbs));
      RP_strip : forall (w : K) p,
          exists q, int_to_ptr (ptr_to_int p) nil_prov = raise_ret q /\ RP K w p q;
      RP_nil : forall (w : K) z,
          eou_rel (RP K w) (int_to_ptr z nil_prov) (int_to_ptr z nil_prov) }.

  (* a fixed relation is the structure with one world *)
  Definition one_world (R : ptr -> ptr -> Prop) : world :=
    {| W := unit; ext := fun _ _ => True; RP := fun _ => R; RG := fun _ => R |}.
End Worlds.

(* the laws are found by resolution *)
Existing Class world_laws.
