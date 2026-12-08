(** * LegalizeOps: target rules, then the legality test. *)

From Stdlib Require Import String.
From Vellvm.Codegen Require Import Lib.Res IR.SDag ISel.Rewrite Target.Desc.

Definition legalize_ops (T : TargetData) (d : sdag (opc T)) : res (sdag (opc T)) :=
  let d' := sweep (pure_mach T) (rewrite_dag 8 (lops_rules T) (lops_term T) d) in
  if ops_legal T d' then OK d' else Error "cannot legalize".
