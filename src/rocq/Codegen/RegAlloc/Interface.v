(** * The register-allocator interface: every instance carries its correctness proofs. *)

From Stdlib Require Import ZArith List PArith.
From Stdlib Require Import FSets.FMapPositive MSets.MSetPositive.
From Vellvm.Codegen Require Import Lib.Res Lib.Refine Sem.FunSem IR.MIR Target.Desc
  Analysis.Dom Analysis.Live Analysis.SSA.
Import ListNotations.

Section Interface.
  Context (T : TargetData).
  Abbreviation mf := (mfun (opc T) vreg).

  Definition wf_mssa (f : mf) : Prop := check_mssa f = OK tt.

  (** [v] is defined by instruction [i] of block [b]. *)
  Definition defines (f : mf) (b : bid) (i : nat) (v : vreg) : Prop :=
    exists blk ins, block_of f b = Some blk /\ nth_error (mb_body blk) i = Some ins /\ In v (instr_defs ins).

  Definition defined (f : mf) (v : vreg) : Prop :=
    In v (mf_params f) \/ (exists b i, defines f b i v) \/ (exists b, PositiveSet.In v (phidefs f b)).

  Definition inj_on (s : vreg -> preg T) (S : vset) : Prop :=
    forall u v, PositiveSet.In u S -> PositiveSet.In v S -> s u = s v -> u = v.

  Definition valid_coloring (f : mf) (s : vreg -> preg T) : Prop :=
    exists L, liveness f = OK L /\
      (forall v, defined f v -> In (s v) (alloc_regs T)) /\
      (forall b i v u, defines f b i v -> PositiveSet.In u (live_after L f b i) -> u <> v -> s u <> s v) /\
      (forall b, inj_on s (PositiveSet.union (sget (l_in L) b) (phidefs f b))) /\
      inj_on s (PositiveSet.union (set_of (mf_params f)) (sget (l_in L) (mf_entry f))).

  Definition mir_v (e : env) := mir_fun T e (R := vreg) Pos.eqb.

  Class RegAllocator := {
    ra_spill : mf -> res mf;
    ra_color : mf -> res (vreg -> preg T);
    ra_spill_wf : forall f f', wf_mssa f -> ra_spill f = OK f' -> wf_mssa f';
    ra_spill_sound : forall e name f f' args m sp, wf_mssa f -> ra_spill f = OK f' ->
      frefines_id (mir_v e name f args m sp) (mir_v e name f' args m sp);
    ra_color_sound : forall f s, wf_mssa f -> ra_color f = OK s -> valid_coloring f s }.
End Interface.
