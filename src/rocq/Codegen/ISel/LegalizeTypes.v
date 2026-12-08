(** * LegalizeTypes: promote every illegal integer type to [I64]. *)

From Stdlib Require Import ZArith List PArith.
From Stdlib Require Import FSets.FMapPositive.
From Vellvm.Codegen Require Import Sem.FunSem IR.SDag IR.SDagSem Target.Desc.
Import ListNotations.
Open Scope bool_scope.

Section LT.
  Context (T : TargetData).
  Abbreviation opc := (opc T).

  Definition promote (t : mvt) : mvt := if legal_ty T t then t else I64.

  Definition lt_node (n : snode opc) : snode opc := mkNode (n_op n) (n_args n) (promote (n_ty n)).

  Definition lt_dag (d : sdag opc) : sdag opc :=
    let ns := PositiveMap.map lt_node (d_nodes d) in
    match d_term d with
    | STBrCond c bt bf =>
        (* a condition of a legal type (an [i1] read back from another block) needs no mask *)
        if legal_ty T (node_ty T d c) then mkDag ns (d_order d) (STBrCond c bt bf) (d_next d) else
        let one := d_next d in let msk := Pos.succ one in
        mkDag (PositiveMap.add msk (mkNode (SBin SAnd) [c; one] I64)
                 (PositiveMap.add one (mkNode (SConst 1) [] I64) ns))
              (d_order d ++ [one; msk]) (STBrCond msk bt bf) (Pos.succ msk)
    | t => mkDag ns (d_order d) t (d_next d)
    end.

  Definition legalize_types (f : sfun opc) : sfun opc :=
    mkSFun (sf_params f) (PositiveMap.map promote (sf_vty f)) (sf_objs f) (sf_entry f)
      (PositiveMap.map (fun b => mkSBlock (sb_phis b) (lt_dag (sb_dag b))) (sf_blocks f)).

  Definition types_legal (f : sfun opc) : bool :=
    PositiveMap.fold (fun _ t acc => acc && legal_ty T t) (sf_vty f) true &&
    PositiveMap.fold (fun _ b acc =>
      acc && PositiveMap.fold (fun _ n acc => acc && legal_ty T (n_ty n)) (d_nodes (sb_dag b)) true)
      (sf_blocks f) true.
End LT.

(** Promotion-safety check: [legalize_types] preserves the semantics of functions passing it. *)
Section Check.
  Context (T : TargetData).
  Local Open Scope Z_scope.
  Definition ty_kept (t : mvt) : bool := legal_ty T t || mvt_eqb t I64.

  Definition fa_kept (d : sdag (opc T)) (n : snode (opc T)) : bool :=
    match n_args n with a :: _ => ty_kept (node_ty T d a) | [] => true end.

  (** Nodes whose semantics does not change when types are promoted. *)
  Definition safe_node (d : sdag (opc T)) (n : snode (opc T)) : bool :=
    match n_op n with
    | SConst c => ty_kept (n_ty n) || ((0 <=? c) && (c <? 2 ^ bits (n_ty n)))
    | SBin _ | SLoad => ty_kept (n_ty n)
    | SCast _ => ty_kept (n_ty n) && fa_kept d n
    | SSetcc _ | SStore => fa_kept d n
    | _ => true
    end.

  Definition is_bool (n : snode (opc T)) : bool :=
    match n_op n with SSetcc _ => true | SConst _ => mvt_eqb (n_ty n) I1 | _ => false end.

  Definition node_ok (d : sdag (opc T)) (i : nid) : bool :=
    Pos.ltb i (d_next d) &&
    match PositiveMap.find i (d_nodes d) with
    | Some n => forallb (fun a => Pos.ltb a (d_next d)) (n_args n) && safe_node d n
    | None => true end.

  Definition dag_ok (d : sdag (opc T)) : bool :=
    forallb (node_ok d) (d_order d) &&
    match d_term d with
    | STBrCond c _ _ => Pos.ltb c (d_next d) &&
        match PositiveMap.find c (d_nodes d) with Some n => is_bool n || legal_ty T (n_ty n) | None => false end
    | STBrCC _ a _ _ _ => Pos.ltb a (d_next d) && ty_kept (node_ty T d a)
    | _ => true
    end.

  Definition lt_ok (f : sfun (opc T)) : bool :=
    forallb (fun bb => dag_ok (sb_dag (snd bb))) (PositiveMap.elements (sf_blocks f)).

End Check.
