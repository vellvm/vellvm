(* begin hide *)
From Stdlib Require Import OrderedType OrderedTypeEx.

From Vellvm Require Import
  Utils
  Syntax.
(* end hide *)

Class Provenance :=
  {
    (* Types *)
    (* Morally:

     - Provenance is the base identifier for provenances;
     - AllocationId is the provenance associated with bytes /
       locations in memory
       + This could additionally allow for wildcard provenance for
         memory locations, for instance;
     - Prov is the provenance for a pointer;
       + May have wildcard provenance, or a set of provenances (e;g;,
         this pointer may be allowed to access several different blocks
         of memory, but not all);
     *)
    provenance : Set;
    allocationId : Set;
    prov : Set;

    wildcard_prov : prov;
    nil_prov : prov;

    (* Does the provenance [pr] allow access to [aid]?  The provenance of
       a pointer is a set of provenances of objects, and it allows the
       access when every member does: the empty set allows nothing, and
       neither does a set with the provenances of two objects. *)
    access_allowed : prov -> allocationId -> bool;

    (* The provenance of a pointer put together from the parts of two
       pointers: it admits what both admit. *)
    prov_join : prov -> prov -> prov;

    (* Does the first AllocationId have access to the second? *)
    aid_access_allowed : allocationId -> allocationId -> bool;

    (* Conversions *)
    allocation_id_to_prov : allocationId -> prov;
    provenance_to_allocation_id : provenance -> allocationId;
    provenance_to_prov : provenance -> prov;

    (* The key under which the memory keeps the record of an allocation;
       none for the wildcard. *)
    allocation_id_key : allocationId -> option Z;
    (* The allocation a pointer with this provenance is based on, when
       there is exactly one. *)
    prov_allocation_id : prov -> option allocationId;
    (* The keys of the members of the provenance of a pointer *)
    prov_keys : prov -> list Z;
    (* The provenance of the object whose record the memory keeps under
       this key *)
    key_to_prov : Z -> prov;

    (* provenance allocation *)
    initial_provenance : provenance;
    (* TODO: this field contains already in itself the deterministic instance, which is weird *)
    next_provenance : provenance -> provenance;

    eq_dec_provenance :
    forall (pr pr' : provenance),
      {pr = pr'} + {pr <> pr'};

    eq_dec_aid :
    forall (aid aid' : allocationId),
      {aid = aid'} + {aid <> aid'};

    (* Way easier to keep track of provenances in use if they're ordered;;; *)
    provenance_lt : provenance -> provenance -> Prop;
    
    show_prov : prov -> string;
    show_provenance : provenance -> string;
    show_allocation_id : allocationId -> string;
  }.

(* The key of the one object, or the one variable, that a provenance
   names, if any *)
Definition prov_key `{Provenance} (pr : prov) : option Z :=
  match prov_allocation_id pr with
  | Some aid => allocation_id_key aid
  | None => None
  end.

Class ProvenanceTheory {P : Provenance} : Prop :=
  {
   
    (* Lemmas *)
    aid_access_allowed_refl :
      forall aid, aid_access_allowed aid aid = true;

    access_allowed_refl :
      forall aid,
        access_allowed (allocation_id_to_prov aid) aid = true;

    allocation_id_to_prov_inv:
      forall aid aid',
        allocation_id_to_prov aid = allocation_id_to_prov aid' ->
        aid = aid';

    provenance_to_allocation_id_inv :
      forall pr pr',
        provenance_to_allocation_id pr = provenance_to_allocation_id pr' ->
        pr = pr';

    allocation_id_to_prov_provenance_to_allocation_id :
      forall pr,
        allocation_id_to_prov (provenance_to_allocation_id pr) = provenance_to_prov pr;

    (* No provenance is the provenance of no object: it is based on none,
       has no members and allows no access. *)
    prov_allocation_id_nil :
      prov_allocation_id nil_prov = None;

    prov_keys_nil :
      prov_keys nil_prov = [];

    access_allowed_nil :
      forall aid, access_allowed nil_prov aid = false;

    prov_join_idem :
      forall pr, prov_join pr pr = pr;

    (* [nil_prov] is absorbing: it admits nothing, and [prov_join] gives
       what both admit. *)
    prov_join_nil_absorb_l :
      forall pr, prov_join nil_prov pr = nil_prov;

    prov_join_nil_absorb_r :
      forall pr, prov_join pr nil_prov = nil_prov;

    (* Joining a provenance a second time changes nothing: the join over
       the bits of a byte is the join over the byte. *)
    prov_join_rep :
      forall a pr, prov_join a (prov_join a pr) = prov_join a pr;

    provenance_eq_dec_refl :
      forall (pr : provenance),
        true = (eq_dec_provenance pr pr);

    aid_eq_dec_refl :
      forall (aid : allocationId),
        true = (eq_dec_aid aid aid);

    access_allowed_Proper :
      Proper (eq ==> (fun aid aid' => true = (eq_dec_aid aid aid')) ==> eq) access_allowed;

    provenance_lt_trans : Transitive provenance_lt;

    provenance_lt_next_provenance :
      forall pr,
        provenance_lt pr (next_provenance pr);

    provenance_lt_nrefl :
      forall pr,
        ~ provenance_lt pr pr;

    provenance_lt_antisym : Antisymmetric provenance eq provenance_lt;

    next_provenance_neq :
      forall pr,
        pr <> next_provenance pr;

    (* [key_to_prov] is the provenance of the object with that key *)
    key_to_prov_key :
      forall aid k, allocation_id_key aid = Some k ->
               key_to_prov k = allocation_id_to_prov aid;
  }.


