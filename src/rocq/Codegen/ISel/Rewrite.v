(** * A generic DAG rewriting engine (combine, legalize, select are instances). *)

From Stdlib Require Import ZArith List String Bool PArith.
From Stdlib Require Import FSets.FMapPositive MSets.MSetPositive.
From Vellvm.Codegen Require Import Sem.FunSem IR.SDag.
Import ListNotations.
Open Scope bool_scope.

Record rule opc := mkRule {
  r_name : string;
  r_fire : (nid -> option (snode opc)) -> nid -> snode opc -> option (list (snode opc) * snode opc) }.
Arguments mkRule {opc}. Arguments r_name {opc}. Arguments r_fire {opc}.

Record trule opc := mkTRule {
  t_fire : (nid -> option (snode opc)) -> nid -> sterm opc -> option (list (snode opc) * sterm opc) }.
Arguments mkTRule {opc}. Arguments t_fire {opc}.

Section Engine.
  Context {opc : Type}.

  Fixpoint fire (rs : list (rule opc)) look next n : option (list (snode opc) * snode opc) :=
    match rs with
    | [] => None
    | r :: rs => match r_fire r look next n with Some x => Some x | None => fire rs look next n end
    end.

  (** Aux nodes get the ids [next, next+1, ...]. *)
  Fixpoint add_aux (ns : PositiveMap.tree (snode opc)) (next : nid) (aux : list (snode opc))
    : PositiveMap.tree (snode opc) * nid * list nid :=
    match aux with
    | [] => (ns, next, [])
    | a :: aux =>
        let '(ns', next', ids) := add_aux (PositiveMap.add next a ns) (Pos.succ next) aux in
        (ns', next', next :: ids)
    end.

  (** Worklist over the evaluation order: a rewritten node is revisited after its aux nodes. *)
  Fixpoint rw_list (fuel : nat) (rs : list (rule opc)) (ns : PositiveMap.tree (snode opc)) (next : nid)
    (work done : list nid) : PositiveMap.tree (snode opc) * nid * list nid :=
    match fuel with
    | O => (ns, next, rev done ++ work)
    | S fuel =>
        match work with
        | [] => (ns, next, rev done)
        | i :: work =>
            match PositiveMap.find i ns with
            | None => rw_list fuel rs ns next work (i :: done)
            | Some n =>
                match fire rs (fun j => PositiveMap.find j ns) next n with
                | None => rw_list fuel rs ns next work (i :: done)
                | Some (aux, n') =>
                    let '(ns1, next1, ids) := add_aux ns next aux in
                    rw_list fuel rs (PositiveMap.add i n' ns1) next1 (ids ++ i :: work) done
                end
            end
        end
    end.

  Fixpoint rw_term (fuel : nat) (tr : trule opc) (d : sdag opc) : sdag opc :=
    match fuel with
    | O => d
    | S fuel =>
        match t_fire tr (fun j => PositiveMap.find j (d_nodes d)) (d_next d) (d_term d) with
        | None => d
        | Some (aux, t') =>
            let '(ns, next, ids) := add_aux (d_nodes d) (d_next d) aux in
            rw_term fuel tr (mkDag ns (d_order d ++ ids) t' next)
        end
    end.

  Definition rewrite_dag (fuel : nat) (rs : list (rule opc)) (tr : trule opc) (d : sdag opc) : sdag opc :=
    let d := rw_term fuel tr d in
    let '(ns, next, order) :=
      rw_list (fuel * S (List.length (d_order d))) rs (d_nodes d) (d_next d) (d_order d) [] in
    mkDag ns order (d_term d) next.

  (** Nodes that are total and effect-free; [sweep] may drop them when unused. *)
  Definition removable (pure_mach : opc -> bool) (n : snode opc) : bool :=
    match n_op n with
    | SConst _ | SFrameIndex _ | SBin _ | SSetcc _ | SCast _ => true
    | SMach o => pure_mach o
    | _ => false
    end.

  Definition sweep (pure_mach : opc -> bool) (d : sdag opc) : sdag opc :=
    let init := fold_left (fun s a => PositiveSet.add a s) (term_args (d_term d)) PositiveSet.empty in
    let '(_, kept) :=
      fold_left (fun '(live, kept) i =>
        match PositiveMap.find i (d_nodes d) with
        | Some n =>
            if PositiveSet.mem i live || negb (removable pure_mach n)
            then (fold_left (fun s a => PositiveSet.add a s) (n_args n) live, i :: kept)
            else (live, kept)
        | None => (live, kept)
        end) (rev (d_order d)) (init, []) in
    mkDag (fold_left (fun ns i => if existsb (Pos.eqb i) kept then ns else PositiveMap.remove i ns)
             (d_order d) (d_nodes d)) kept (d_term d) (d_next d).
End Engine.

Definition no_trule {opc} : trule opc := mkTRule (fun _ _ _ => None).
