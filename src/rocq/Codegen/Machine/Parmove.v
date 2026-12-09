(** * Sequentialising a parallel move (Hack--Goos, Theorem 16). Pairs are [(dst, src)]. *)

From Stdlib Require Import List Bool.
Import ListNotations.

Section Parmove.
  Context {R : Type} (eqb : R -> R -> bool).

  Definition is_src (ms : list (R * R)) (r : R) : bool := existsb (fun '(_, s) => eqb r s) ms.

  Fixpoint remove_dst (d : R) (ms : list (R * R)) : list (R * R) :=
    match ms with
    | [] => []
    | (d', s) :: ms => if eqb d d' then ms else (d', s) :: remove_dst d ms
    end.

  Fixpoint pm_loop (fuel : nat) (tmp : R) (ms : list (R * R)) (out : list (R * R)) : list (R * R) :=
    match fuel with
    | O => rev out
    | S fuel =>
        let ms := filter (fun '(d, s) => negb (eqb d s)) ms in
        match ms with
        | [] => rev out
        | (d0, _) :: _ =>
            match find (fun '(d, _) => negb (is_src ms d)) ms with
            | Some (d, s) => pm_loop fuel tmp (remove_dst d ms) ((d, s) :: out)
            | None =>
                pm_loop fuel tmp (map (fun '(d, s) => (d, if eqb s d0 then tmp else s)) ms) ((tmp, d0) :: out)
            end
        end
    end.

  Definition parmove (tmp : R) (ms : list (R * R)) : list (R * R) :=
    pm_loop (S (2 * length ms)) tmp ms [].
End Parmove.
