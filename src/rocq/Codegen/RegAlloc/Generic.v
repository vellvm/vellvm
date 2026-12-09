(** * Register allocation = spilling, then a colouring applied to the function. *)

From Vellvm.Codegen Require Import Lib.Res Sem.FunSem IR.MIR Target.Desc RegAlloc.Interface.

Definition apply_coloring {T : TargetData} (s : vreg -> preg T) (f : mfun (opc T) vreg)
  : mfun (opc T) (preg T) := map_fun s f.

Definition regalloc_with {T : TargetData}
  (spill : mfun (opc T) vreg -> res (mfun (opc T) vreg))
  (color : mfun (opc T) vreg -> res (vreg -> preg T)) (f : mfun (opc T) vreg)
  : res (mfun (opc T) (preg T)) :=
  do f1 <- spill f; do s <- color f1; OK (apply_coloring s f1).

Definition regalloc {T : TargetData} `{RegAllocator T} : mfun (opc T) vreg -> res (mfun (opc T) (preg T)) :=
  regalloc_with (ra_spill T) (ra_color T).
