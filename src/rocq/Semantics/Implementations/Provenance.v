From Vellvm Require Import
  Utils
  Syntax.

From Vellvm Require Import
  Interfaces.IPtr
  Interfaces.Provenance
  Integers
  VellvmIntegers.

(* TODO: look into how to use decidable equality more uniformaly and cleanly *)
Definition eq_dec_option [A]
  (dec : forall (a b : A), {a = b} + {a <> b}) :
  forall (a b : option A), {a = b} + {a <> b}.
Proof.
  refine (fun a b => match a,b with
                  | Some a, Some b =>
                      match dec a b with
                      | left e => _
                      | right ne => _
                      end
                  | None, None => left eq_refl
                  | _, _ => _
                  end).
  left; f_equal; exact e.
  right; intros abs; apply ne; inv abs; reflexivity. 
  right; intros abs; inv abs.
  right; intros abs; inv abs.
Defined. 

(* The provenance of a pointer is a set of provenances, kept as a list in
   increasing order, without repetition, so that equal sets are equal
   lists. *)
Fixpoint N_insert (n : N) (l : list N) : list N :=
  match l with
  | [] => [n]
  | m :: l' =>
      if N.ltb n m then n :: l
      else if N.eqb n m then l
      else m :: N_insert n l'
  end.

Definition N_union (l l' : list N) : list N := fold_right N_insert l' l.

Instance ProvenanceV : Provenance :=
  {|
    provenance := N ;
    allocationId := option N; (* None is wildcard *)
    (* TODO: Should probably make this an NSet, but it gives universe inconsistency with Module addr *)
    prov := option (list N); (* provenance *)

    wildcard_prov := None;
    nil_prov := Some [];

    (* Does the provenance set pr allow for access to aid?  Every member
       of the set must be the provenance of [aid], and there must be one. *)
    access_allowed pr aid :=
      match pr with
       | None => true (* Wildcard can access anything; *)
       | Some prset =>
           match aid with
           | None => true (* Wildcard, can be accessed by anything; *)
           | Some aid =>
               negb (N.eqb (N.of_nat (length prset)) 0) && forallb (N.eqb aid) prset
           end
       end;

    (* The wildcard asks nothing, so it leaves the other as it is; no
       provenance stays none. *)
    prov_join pr pr' :=
      match pr, pr' with
      | None, r | r, None => r
      | Some [], _ | _, Some [] => Some []
      | Some l, Some l' =>
          if list_eq_dec N.eq_dec l l' then pr else Some (N_union l l')
      end;

    aid_access_allowed pr aid :=
      match pr with
       | None => true
       | Some pr =>
           match aid with
           | None => true
           | Some aid =>
               N.eqb pr aid
           end
       end;

    allocation_id_to_prov aid := fmap (fun x => [x]) aid;

    provenance_to_allocation_id pr := Some pr;

    provenance_to_prov pr := Some [pr];

    allocation_id_key aid := option_map Z.of_N aid;
    prov_allocation_id pr :=
      match pr with
      | Some [n] => Some (Some n)
      | _ => None
      end;
    prov_keys pr :=
      match pr with
      | Some l => List.map Z.of_N l
      | None => []
      end;

    initial_provenance := 0%N;
    next_provenance pr := N.succ pr;

    eq_dec_provenance  := N.eq_dec ;
    eq_dec_aid := eq_dec_option N.eq_dec;

    provenance_lt := N.lt;
    
    (* Debug *)
    show_prov pr  := show pr;
    show_provenance pr := show pr;
    show_allocation_id aid := show aid;

  |}.

Instance ProvenanceVTheory : ProvenanceTheory.
Proof.
  constructor; auto.
  - intros; cbn; break_match; auto.
    now rewrite N.eqb_refl.
  - intros []; cbn; auto.
    cbn; now rewrite N.eqb_refl.
  - cbn; intros; repeat break_match_hyp; congruence.
  - cbn; intros; congruence.
  - intros [[| n l] |]; cbn -[list_eq_dec]; auto.
    destruct (list_eq_dec N.eq_dec (n :: l) (n :: l)); [reflexivity | congruence].
  - cbn; intros. 
    destruct N.eq_dec; auto; congruence.
  - intros aid; destruct (eq_dec_aid aid aid); auto; congruence.
  - intros x y H x0 y0 H0.
    subst.
    cbn.
    symmetry in H0.
    eapply proj_sumbool_true in H0.
    subst.
    reflexivity.
  - cbn; repeat intro; lia.
  - cbn; repeat intro; lia.
  - cbn; repeat intro; lia.
  - cbn; repeat intro; lia.
  - cbn; repeat intro; lia.
Qed.

