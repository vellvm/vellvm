(** * Target-independent DAG combines. *)

From Stdlib Require Import ZArith List String Bool PArith.
From Vellvm.Codegen Require Import Sem.FunSem IR.SDag IR.SDagSem ISel.Rewrite.
Import ListNotations.
Open Scope bool_scope.
Open Scope Z_scope.

Section Combine.
  Context {opc : Type}.
  Abbreviation snode := (snode opc).

  Definition const_of (look : nid -> option snode) (i : nid) : option Z :=
    match look i with Some {| n_op := SConst c |} => Some c | _ => None end.

  (** Nodes that can be evaluated again at a later position with the same result. *)
  Definition dupable (n : snode) : bool :=
    match n_op n with
    | SConst _ | SFrameIndex _ | SCopyFromReg _ | SBin _ | SSetcc _ | SCast _ => true
    | _ => false
    end.

  Definition is_pureop (n : snode) : bool :=
    match n_op n with SBin _ | SSetcc _ | SCast _ => true | _ => false end.

  (** Fold a pure node whose operands are all constants. *)
  Definition r_fold : rule opc := mkRule "fold" (fun look _ n =>
    if is_pureop n then
      match opt_all (map (const_of look) (n_args n)) with
      | Some cs =>
          let tya := match n_args n with
                     | a :: _ => match look a with Some x => n_ty x | None => I64 end
                     | [] => I64 end in
          match sd_pure tya n cs with
          | Some v => Some ([], mkNode (SConst v) [] (n_ty n))
          | None => None
          end
      | None => None
      end
    else None).

  (** Replace [n] by a copy of operand [x], retyped to [n]'s type. *)
  Definition copy_of (look : nid -> option snode) (n : snode) (x : nid) : option (list snode * snode) :=
    match look x with
    | Some nx => if dupable nx && mvt_eqb (n_ty nx) (n_ty n)
                 then Some ([], nx) else None
    | None => None
    end.

  Definition r_ident : rule opc := mkRule "identity" (fun look _ n =>
    match n_op n, n_args n with
    | SBin o, [x; y] =>
        match o, const_of look y with
        | (SAdd | SSub | SOr | SXor | SShl | SSrl | SSra), Some 0 => copy_of look n x
        | SMul, Some 1 => copy_of look n x
        | (SMul | SAnd), Some 0 => Some ([], mkNode (SConst 0) [] (n_ty n))
        | SAnd, Some 1 =>
            match look x with
            | Some ({| n_op := SSetcc c; n_args := xa |}) => Some ([], mkNode (SSetcc c) xa (n_ty n))
            | _ => None
            end
        | _, _ => None
        end
    | SCast _, [x] =>
        match look x with
        | Some nx => if mvt_eqb (n_ty nx) (n_ty n) then copy_of look n x else None
        | None => None
        end
    | _, _ => None
    end).

  (** Constants to the right of commutative operators. *)
  Definition r_commute : rule opc := mkRule "commute" (fun look _ n =>
    match n_op n, n_args n with
    | SBin (SAdd | SMul | SAnd | SOr | SXor), [x; y] =>
        match const_of look x, const_of look y with
        | Some _, None => Some ([], mkNode (n_op n) [y; x] (n_ty n))
        | _, _ => None
        end
    | _, _ => None
    end).

  Definition combine_rules : list (rule opc) := [r_fold; r_ident; r_commute].

  Definition combine (pure_mach : opc -> bool) (d : sdag opc) : sdag opc :=
    sweep pure_mach (rewrite_dag 8 combine_rules no_trule d).
End Combine.
