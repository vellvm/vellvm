(** * Lifting per-function refinements to linked programs, at every IR level, and relating a
    pass over a program (a map over its functions) to its per-function behaviour. *)

From Stdlib Require Import ZArith List String PArith Program.
From Stdlib Require Import FSets.FMapPositive.
From ITree Require Import ITree Eq HeterogeneousRelations.
From Vellvm Require Import Utils.rutt_cutoff.
From Vellvm.Codegen Require Import Lib.Res Lib.Refine Sem.Events Sem.Word Sem.CMem Sem.FunSem Target.Desc
  IR.SDag IR.SDagSem IR.MIR IR.MAbi IR.Asm.
Import ListNotations ITreeNotations.
Local Open Scope itree_scope.

(** ** Generic helpers *)

Lemma refines_mono {R1 R2} (RR RR' : R1 -> R2 -> Prop) t u :
  (forall a b, RR a b -> RR' a b) -> refines RR t u -> refines RR' t u.
Proof. intros H. apply ruttc_weaken; auto. Qed.

Lemma frefines_mono {D1 D2 R1 R2} RC RC' (RR RR' : R1 -> R2 -> Prop) t u :
  (forall a b, RR a b -> RR' a b) -> @frefines D1 D2 _ _ RC RC' RR t u -> frefines RC RC' RR' t u.
Proof. intros H. apply ruttc_weaken; auto. Qed.

Lemma lf_fail_bind_l {D1 D2 R1 R2 S} RC RC' (RR : R1 -> R2 -> Prop) msg
  (k : S -> itree (D1 +' CgE) R1) (t : itree (D2 +' CgE) R2) :
  @frefines D1 D2 _ _ RC RC' RR (ITree.bind (fail msg) k) t.
Proof.
  unfold fail, cg_abort, frefines. rewrite bind_bind. apply ruttc_trigger_cutl. now do 2 constructor.
Qed.

(** Look up the function, then run it: the shape of every program body. *)
Lemma lf_lookup {D1 D2 R1 R2 A1 A2} RC RC' (RR : R1 -> R2 -> Prop) msg1 msg2
  (o1 : option A1) (o2 : option A2) k1 k2 :
  (forall x1, o1 = Some x1 -> exists x2, o2 = Some x2 /\ @frefines D1 D2 _ _ RC RC' RR (k1 x1) (k2 x2)) ->
  frefines RC RC' RR (ITree.bind (of_opt msg1 o1) k1) (ITree.bind (of_opt msg2 o2) k2).
Proof.
  intros H. destruct o1 as [x1|]; [|apply lf_fail_bind_l].
  destruct (H x1 eq_refl) as (x2 & -> & Hk). cbn [of_opt]. unfold frefines. rewrite !bind_ret_l. exact Hk.
Qed.

(** ** Lifting through [mrec]: CallC to CallC, CallC to CallA, CallA to CallA *)
Lemma link_refines (b1 b2 : fbody) :
  (forall fn args m s, frefines_id (b1 fn args m s) (b2 fn args m s)) ->
  forall fn args m s, refines eq (link b1 _ (CCall fn args m s)) (link b2 _ (CCall fn args m s)).
Proof.
  intros H fn args m s. unfold link.
  eapply refines_mono; [|apply (frefines_mrec (@call_eq CallC) (@ans_eq CallC)); [|constructor]].
  - intros a b Hab. exact (ans_eq_inv _ _ _ _ _ Hab).
  - intros A B d1 d2 Hd. destruct Hd as [A d]. destruct d as [g vs m' s']. cbn.
    eapply frefines_mono; [|apply H]. intros a b <-. constructor.
Qed.

Section LinkAbi.
  Context (T : TargetData).
  Abbreviation regfile := (preg T -> i64).
  Abbreviation abody := (fname -> regfile -> cmem -> itree (CallA T +' CgE) (regfile * cmem)).

  Lemma link_abi_refines (b1 b2 : abody) :
    (forall fn rs m, frefines_id (b1 fn rs m) (b2 fn rs m)) ->
    forall fn rs m, refines eq (link_abi T b1 _ (AbiCall T fn rs m)) (link_abi T b2 _ (AbiCall T fn rs m)).
  Proof.
    intros H fn rs m. unfold link_abi.
    eapply refines_mono; [|apply (frefines_mrec (@call_eq (CallA T)) (@ans_eq (CallA T))); [|constructor]].
    - intros a b Hab. exact (ans_eq_inv _ _ _ _ _ Hab).
    - intros A B d1 d2 Hd. destruct Hd as [A d]. destruct d as [g rs' m']. cbn.
      eapply frefines_mono; [|apply H]. intros a b <-. constructor.
  Qed.

  Lemma link_c_abi (b1 : fbody) (b2 : abody) (RC : prerel CallC (CallA T)) (RC' : postrel CallC (CallA T)) :
    (forall fn args m s fn' rs m', RC _ _ (CCall fn args m s) (AbiCall T fn' rs m') ->
       frefines RC RC' (fun a b => RC' _ _ (CCall fn args m s) a (AbiCall T fn' rs m') b)
         (b1 fn args m s) (b2 fn' rs m')) ->
    forall A B c d, RC A B c d -> refines (fun a b => RC' A B c a d b) (link b1 A c) (link_abi T b2 B d).
  Proof. intros H. unfold link, link_abi. apply frefines_mrec. intros A B [] []. apply H. Qed.

  Lemma link_abi_abi (b1 b2 : abody) (RC : prerel (CallA T) (CallA T)) (RC' : postrel (CallA T) (CallA T)) :
    (forall fn rs m fn' rs' m', RC _ _ (AbiCall T fn rs m) (AbiCall T fn' rs' m') ->
       frefines RC RC' (fun a b => RC' _ _ (AbiCall T fn rs m) a (AbiCall T fn' rs' m') b)
         (b1 fn rs m) (b2 fn' rs' m')) ->
    forall A B c d, RC A B c d -> refines (fun a b => RC' A B c a d b) (link_abi T b1 A c) (link_abi T b2 B d).
  Proof. intros H. unfold link_abi. apply frefines_mrec. intros A B [] []. apply H. Qed.
End LinkAbi.

(** ** Program-level lifting at each IR *)

Section Programs.
  Context (T : TargetData) (e : env).
  Abbreviation mf := (mfun (opc T) (preg T)).

  Lemma sd_prog_refines (p1 p2 : sprog (opc T)) :
    (forall fn args m s, frefines_id (sd_fun T e p1 fn args m s) (sd_fun T e p2 fn args m s)) ->
    forall fn args m s, refines eq (sd_prog T e p1 _ (CCall fn args m s)) (sd_prog T e p2 _ (CCall fn args m s)).
  Proof. apply link_refines. Qed.

  Lemma mir_prog_refines {R1 R2} eqb1 eqb2 (p1 : mprog (opc T) R1) (p2 : mprog (opc T) R2) :
    (forall fn f1, PositiveMap.find fn p1 = Some f1 -> exists f2, PositiveMap.find fn p2 = Some f2 /\
       forall args m s, frefines_id (mir_fun T e eqb1 fn f1 args m s) (mir_fun T e eqb2 fn f2 args m s)) ->
    forall fn args m s,
      refines eq (mir_prog T e eqb1 p1 _ (CCall fn args m s)) (mir_prog T e eqb2 p2 _ (CCall fn args m s)).
  Proof.
    intros H. apply link_refines. intros fn args m s. apply lf_lookup.
    intros f1 Hf1. destruct (H _ _ Hf1) as (f2 & Hf2 & Hr). exists f2. split; [exact Hf2 | apply Hr].
  Qed.

  Lemma mir_abi_prog_refines {R} eqb (p1 : mprog (opc T) R) (p2 : PositiveMap.tree mf)
    (RC : prerel CallC (CallA T)) (RC' : postrel CallC (CallA T)) :
    (forall fn args m s fn' rs m' f1, RC _ _ (CCall fn args m s) (AbiCall T fn' rs m') ->
       PositiveMap.find fn p1 = Some f1 -> exists f2, PositiveMap.find fn' p2 = Some f2 /\
       frefines RC RC' (fun a b => RC' _ _ (CCall fn args m s) a (AbiCall T fn' rs m') b)
         (mir_fun T e eqb fn f1 args m s) (abi_fun T e fn' f2 rs m')) ->
    forall A B c d, RC A B c d -> refines (fun a b => RC' A B c a d b) (mir_prog T e eqb p1 A c) (abi_prog T e p2 B d).
  Proof.
    intros H. apply link_c_abi. intros fn args m s fn' rs m' HR. apply lf_lookup. eauto.
  Qed.

  Lemma abi_frm_prog_refines (p1 p2 : PositiveMap.tree mf)
    (RC : prerel (CallA T) (CallA T)) (RC' : postrel (CallA T) (CallA T)) :
    (forall fn rs m fn' rs' m' f1, RC _ _ (AbiCall T fn rs m) (AbiCall T fn' rs' m') ->
       PositiveMap.find fn p1 = Some f1 -> exists f2, PositiveMap.find fn' p2 = Some f2 /\
       frefines RC RC' (fun a b => RC' _ _ (AbiCall T fn rs m) a (AbiCall T fn' rs' m') b)
         (abi_fun T e fn f1 rs m) (frm_fun T e fn' f2 rs' m')) ->
    forall A B c d, RC A B c d -> refines (fun a b => RC' A B c a d b) (abi_prog T e p1 A c) (frm_prog T e p2 B d).
  Proof.
    intros H. apply link_abi_abi. intros fn rs m fn' rs' m' HR. apply lf_lookup. eauto.
  Qed.

  Lemma frm_asm_prog_refines (p : PositiveMap.tree mf) (ap : aprog (opc T) (preg T)) :
    (forall fn f, PositiveMap.find fn p = Some f -> exists a,
       option_map snd (find (fun '(g, _) => Pos.eqb fn g) (ap_funs ap)) = Some a /\
       forall rs m, frefines_id (frm_fun T e fn f rs m) (asm_fun T e fn a rs m)) ->
    forall fn rs m, refines eq (frm_prog T e p _ (AbiCall T fn rs m)) (asm_prog T e ap _ (AbiCall T fn rs m)).
  Proof.
    intros H. apply link_abi_refines. intros fn rs m. apply lf_lookup.
    intros f Hf. destruct (H _ _ Hf) as (a & Ha & Hr). exists a. split; [exact Ha | apply Hr].
  Qed.
End Programs.

(** ** Passes over programs *)

(** Pointwise partial map over a program. *)
Definition tmap {A B} (g : A -> option B) (p : PositiveMap.tree A) : PositiveMap.tree B :=
  PositiveMap._map2 (fun o (_ : option unit) => match o with Some a => g a | None => None end)
    p (PositiveMap.empty unit).

Lemma find_tmap {A B} (g : A -> option B) p i :
  PositiveMap.find i (tmap g p) = match PositiveMap.find i p with Some a => g a | None => None end.
Proof. unfold tmap. rewrite PositiveMap.gmap2 by reflexivity. reflexivity. Qed.

Definition res_opt {A} (r : res A) : option A := match r with inr x => Some x | inl _ => None end.

(** A pass written as [res_map] over the elements (as [compile_asm] is): a lookup in the result
    list finds exactly the transformed function. *)
Lemma res_map_find_list {A B} (g : A -> res B) (l : list (positive * A)) fs fn :
  res_map (fun '(k, x) => do y <- g x; OK (k, y)) l = OK fs ->
  match find (fun '(k, _) => Pos.eqb fn k) l with
  | Some (k, x) => exists y, g x = OK y /\ find (fun '(k, _) => Pos.eqb fn k) fs = Some (k, y)
  | None => find (fun '(k, _) => Pos.eqb fn k) fs = None
  end.
Proof.
  intros H. apply res_map_ok in H. induction H as [|[k x] y l fs Hy _ IH]; cbn; [reflexivity|].
  apply res_bind_ok in Hy as (y' & Hy' & E). inversion E; subst; clear E. cbn.
  destruct (Pos.eqb fn k); eauto.
Qed.

Lemma res_map_find {A B} (g : A -> res B) (p : PositiveMap.tree A) fs fn :
  res_map (fun '(k, x) => do y <- g x; OK (k, y)) (PositiveMap.elements p) = OK fs ->
  match PositiveMap.find fn p with
  | Some x => exists y, g x = OK y /\ find (fun '(k, _) => Pos.eqb fn k) fs = Some (fn, y)
  | None => find (fun '(k, _) => Pos.eqb fn k) fs = None
  end.
Proof.
  intros H. pose proof (res_map_find_list g _ _ fn H) as Hl.
  destruct (find (fun '(k, _) => Pos.eqb fn k) (PositiveMap.elements p)) as [[k x]|] eqn:Hf.
  - apply find_some in Hf as [Hin Hk]. apply Pos.eqb_eq in Hk; subst k.
    apply PositiveMap.elements_complete in Hin. now rewrite Hin.
  - destruct (PositiveMap.find fn p) as [x|] eqn:Hx; [|exact Hl].
    apply PositiveMap.elements_correct in Hx. eapply find_none in Hf; [|exact Hx].
    cbn in Hf. now rewrite Pos.eqb_refl in Hf.
Qed.
