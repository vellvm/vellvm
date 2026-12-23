(** * The laws of provenances that the proof uses

    The angel's world (AngelWorld.v) reads the provenance of a pointer
    as a set of keys: the wildcard, or the keys of the objects it may be
    based on.  [ProvenanceTheory] says little of that reading.  The laws
    below say it; they are the candidates for the interface, and they
    are proved here of [ProvenanceV]. *)

From Stdlib Require Import List ZArith Lia Bool.
From Vellvm Require Import
  Utils Syntax Semantics.Interfaces.Provenance Semantics.Implementations.Provenance.
Import ListNotations.

Class ProvenanceLaws {P : Provenance} : Type :=
  {
    (** *** The provenance of an object *)
    (* every object has a key, and the key names it *)
    pl_key_total : forall p : provenance,
      exists k, allocation_id_key (provenance_to_allocation_id p) = Some k;
    pl_key_inj : forall (p q : provenance) k,
      allocation_id_key (provenance_to_allocation_id p) = Some k ->
      allocation_id_key (provenance_to_allocation_id q) = Some k -> p = q;
    (* a pointer to an object has that object as its one member *)
    pl_prov_keys_one : forall (p : provenance) k,
      allocation_id_key (provenance_to_allocation_id p) = Some k ->
      prov_keys (provenance_to_prov p) = [k];
    pl_aid_prov_keys : forall aid o,
      allocation_id_key aid = Some o -> prov_keys (allocation_id_to_prov aid) = [o];

    (* a pointer based on one object has that object as its one member *)
    pl_prov_aid_keys : forall pr aid k,
      prov_allocation_id pr = Some aid -> allocation_id_key aid = Some k ->
      pr <> wildcard_prov /\ prov_keys pr = [k];

    (* and the provenance of an object is based on that object *)
    pl_aid_prov_aid : forall aid k,
      allocation_id_key aid = Some k -> prov_allocation_id (allocation_id_to_prov aid) = Some aid;

    (** *** The wildcard *)
    pl_wildcard_dec : forall pr : prov, {pr = wildcard_prov} + {pr <> wildcard_prov};
    pl_wildcard_keys : prov_keys wildcard_prov = [];
    pl_nil_not_wildcard : nil_prov <> wildcard_prov;
    pl_one_not_wildcard : forall p : provenance, provenance_to_prov p <> wildcard_prov;
    pl_aid_prov_not_wildcard : forall aid o,
      allocation_id_key aid = Some o -> allocation_id_to_prov aid <> wildcard_prov;

    (** *** Access, by the members *)
    (* an object may be accessed when every member is it, and there is one *)
    pl_access_keys : forall pr aid o,
      pr <> wildcard_prov -> allocation_id_key aid = Some o ->
      access_allowed pr aid
      = negb (Nat.eqb (length (prov_keys pr)) 0) && forallb (fun v => Z.eqb v o) (prov_keys pr);
    (* an id with no key is the wildcard's: every provenance with a
       member may access it *)
    pl_access_no_key : forall pr aid,
      pr <> wildcard_prov -> allocation_id_key aid = None ->
      access_allowed pr aid = negb (Nat.eqb (length (prov_keys pr)) 0);

    (** *** The join, by the members *)
    (* the wildcard asks nothing; otherwise the members of both, and none
       if either has none *)
    pl_join_wildcard_l : forall pr, prov_join wildcard_prov pr = pr;
    pl_join_wildcard_r : forall pr, prov_join pr wildcard_prov = pr;
    pl_join_not_wildcard : forall a b,
      a <> wildcard_prov -> b <> wildcard_prov -> prov_join a b <> wildcard_prov;
    pl_join_keys_none : forall a b,
      a <> wildcard_prov -> b <> wildcard_prov ->
      prov_keys a = [] \/ prov_keys b = [] -> prov_keys (prov_join a b) = [];
    pl_join_keys : forall a b k,
      a <> wildcard_prov -> b <> wildcard_prov -> prov_keys a <> [] -> prov_keys b <> [] ->
      In k (prov_keys (prov_join a b)) <-> In k (prov_keys a) \/ In k (prov_keys b);

    (** *** No provenance *)
    (* a provenance with no member is the wildcard or none: there is one
       provenance that is based on nothing *)
    pl_no_keys_nil : forall pr,
      pr <> wildcard_prov -> prov_keys pr = [] -> pr = nil_prov;
  }.

(** ** They hold of [ProvenanceV] *)

Lemma N_insert_In n k l : In n (N_insert k l) <-> n = k \/ In n l.
Proof.
  induction l as [| m l IH]; cbn; [intuition |].
  destruct (N.ltb_spec k m); [cbn; intuition |].
  destruct (N.eqb_spec k m); [subst; cbn; intuition |].
  cbn. rewrite IH. intuition.
Qed.

Lemma N_union_In n l l' : In n (N_union l l') <-> In n l \/ In n l'.
Proof.
  unfold N_union. induction l as [| m l IH]; cbn; [intuition |].
  rewrite N_insert_In, IH. intuition.
Qed.

Lemma forallb_keys a l :
  forallb (N.eqb a) l = forallb (fun v => Z.eqb v (Z.of_N a)) (List.map Z.of_N l).
Proof.
  induction l as [| x l IH]; cbn; [reflexivity |]. rewrite IH. f_equal.
  destruct (N.eqb_spec a x); [subst; now rewrite Z.eqb_refl |].
  symmetry. apply Z.eqb_neq. lia.
Qed.

#[export] Instance ProvenanceVLaws : @ProvenanceLaws ProvenanceV.
Proof.
  constructor.
  - intros p. exists (Z.of_N p). reflexivity.
  - cbn. intros p q k Hp Hq. inversion Hp. inversion Hq. lia.
  - cbn. intros p k E. inversion E. reflexivity.
  - cbn. intros [a |] o E; inversion E. reflexivity.
  - intros [[| n [|]] |] aid k E K; cbn in *; try discriminate E.
    inversion E; subst. cbn in K. inversion K. split; [discriminate | reflexivity].
  - intros [n |] k E; [reflexivity | discriminate E].
  - intros [l |]; [right; discriminate | now left].
  - reflexivity.
  - discriminate.
  - discriminate.
  - intros [a |] o E; [discriminate | discriminate E].
  - intros [l |] [a |] o NW E; try contradiction; try discriminate E.
    cbn in E. inversion E; subst. destruct l as [| x l]; [reflexivity |].
    cbn -[N.of_nat forallb]. rewrite forallb_keys.
    cbn [List.map length Nat.eqb negb andb].
    destruct (N.eqb_spec (N.of_nat (length (x :: l))) 0); [cbn in *; lia | reflexivity].
  - intros [l |] [a |] NW E; try contradiction; try discriminate E.
    destruct l; reflexivity.
  - intros pr. reflexivity.
  - intros [[| n l] |]; reflexivity.
  - intros [l |] [l' |] Ha Hb; try contradiction. cbn -[list_eq_dec N_union].
    destruct l; [discriminate |]. destruct l'; [discriminate |].
    destruct (list_eq_dec _ _ _); discriminate.
  - intros [l |] [l' |] Ha Hb H; try contradiction. cbn in H.
    destruct l as [| x l]; [reflexivity |]. destruct l' as [| y l']; [reflexivity |].
    destruct H as [H | H]; discriminate H.
  - intros [l |] [l' |] k Ha Hb NEa NEb; try contradiction.
    destruct l as [| x l]; [cbn in NEa; contradiction |].
    destruct l' as [| y l']; [cbn in NEb; contradiction |].
    cbn -[list_eq_dec N_union In List.map].
    destruct (list_eq_dec N.eq_dec (x :: l) (y :: l')) as [E | NE].
    + inversion E; subst. cbn [List.map In]. tauto.
    + cbn -[In N_union List.map].
      rewrite (in_map_iff Z.of_N (N_union _ _)). split.
      * intros (n & <- & IN). apply N_union_In in IN as [IN | IN]; [left | right];
          apply in_map_iff; exists n; (split; [reflexivity | exact IN]).
      * intros [IN | IN]; apply in_map_iff in IN as (n & <- & IN); exists n; (split; [reflexivity |]);
          apply N_union_In; auto.
  - intros [[| x l] |] NW E; [reflexivity | discriminate E | contradiction].
Qed.

(* the laws are found at the parameters of the semantics *)
From Vellvm Require Import Semantics.Interfaces.Params Semantics.Implementations.ParamsV.
Goal forall dl IP IPT, @ProvenanceLaws (@PROV (@ParamsV dl IP IPT)).
Proof. intros. exact _. Qed.
