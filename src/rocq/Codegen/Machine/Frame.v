(** * Frame lowering: prologue with stack-limit check, callee-saved saves, slot and object
    addressing relative to [sp], epilogue at every return.
    Layout (FunSem): frame top = incoming [sp]; objects, then spill slots, then the save area
    (return address first) lie below it; the new [sp] is [top - frame_need]. *)

From Stdlib Require Import ZArith List String Bool PArith.
From Stdlib Require Import FSets.FMapPositive.
From Vellvm.Codegen Require Import Lib.Res Sem.FunSem IR.MIR Target.Desc.
Import ListNotations.
Open Scope Z_scope.

Section Frame.
  Context (T : TargetData) (limit : Z).
  Abbreviation mi := (minstr (opc T) (preg T)).
  Abbreviation mf := (mfun (opc T) (preg T)).

  Definition defined_regs (f : mf) : list (preg T) :=
    flat_map (fun '(_, b) => flat_map instr_defs (mb_body b)) (fun_blocks f).

  (** The registers to save: [ra], then the callee-saved ones the function writes. *)
  Definition saved_regs (f : mf) : list (preg T) :=
    let ds := defined_regs f in
    ra T :: filter (fun r => existsb (preg_eqb T r) ds) (callee_saved T).

  Definition frame_size (f : mf) : Z :=
    frame_need (mf_objs f) (mf_nslots f) (List.length (saved_regs f)).

  Definition imm (o : option (opc T)) : res (opc T) :=
    match o with Some o => OK o | None => Error "frame offset out of immediate range" end.

  Definition ld_at (d : preg T) (off : Z) : res mi := do o <- imm (mk_ld T off); OK (MLoad o d (sp T)).
  Definition sd_at (s : preg T) (off : Z) : res mi := do o <- imm (mk_sd T off); OK (MStore o s (sp T)).

  Definition lower_instr (f : mf) (F : Z) (i : mi) : res mi :=
    match i with
    | MSlotLoad d k => ld_at d (F - slot_off (mf_objs f) k)
    | MSlotStore s k => sd_at s (F - slot_off (mf_objs f) k)
    | MFrameAddr d k => do o <- imm (mk_addi T (F - fo_off (mf_objs f) k)); OK (MOp o d [sp T])
    | MCall _ _ _ => Error "MCall after call lowering"
    | i => OK i
    end.

  Definition saves (f : mf) (F : Z) : res (list mi) :=
    res_map (fun '(j, r) => sd_at r (F - save_off (mf_objs f) (mf_nslots f) j))
            (combine (seq 0 (List.length (saved_regs f))) (saved_regs f)).

  Definition restores (f : mf) (F : Z) : res (list mi) :=
    res_map (fun '(j, r) => ld_at r (F - save_off (mf_objs f) (mf_nslots f) j))
            (combine (seq 0 (List.length (saved_regs f))) (saved_regs f)).
  (** [sd zero] over every 8-byte word of every object: [enter] zeroes the objects at every
      level up to [MAbi], so the frame must as well. *)
  Definition zero_objs (f : mf) (F : Z) : res (list mi) :=
    res_map (fun off => sd_at (zero T) off)
      (flat_map (fun '(o, off) => map (fun j => F - off + 8 * Z.of_nat j) (seq 0 (Z.to_nat (fo_size o / 8))))
                (combine (mf_objs f) (fo_offs 0 (mf_objs f)))).

  Definition objs_ok (f : mf) : bool :=
    forallb (fun o => (0 <? fo_size o) && (fo_size o mod 8 =? 0)) (mf_objs f).

  Definition max_bid (f : mf) : bid := fold_left Pos.max (map fst (fun_blocks f)) 1%positive.

  (** Returns the lowered function and its frame size (the [fsz] of the target [env]). *)
  Definition frame (f : mf) : res (mf * Z) :=
    let F := frame_size f in
    if 2032 <? F then Error "frame too large" else
    if negb (objs_ok f) then Error "object size not a positive multiple of 8" else
    do down <- imm (mk_addi T (- F));
    do keep <- imm (mk_addi T 0);
    do up <- imm (mk_addi T F);
    do sv <- saves f F;
    do zs <- zero_objs f F;
    do rs <- restores f F;
    do bs <- res_map (fun '(b, blk) =>
             do body <- res_map (lower_instr f F) (mb_body blk);
             match mb_term blk with
             | MRetP => OK (b, mkMBlock [] (body ++ rs ++ [MOp up (sp T) [sp T]]) MRetP)
             | MRet _ => Error "MRet after call lowering"
             | t => OK (b, mkMBlock [] body t)
             end) (fun_blocks f);
    let e := Pos.succ (max_bid f) in
    let k := Pos.succ e in
    let o := Pos.succ k in
    (* entry: check [sp - F <u limit] in [tmp1]/[tmp2]; [k] commits [sp], saves and continues;
       [o] runs out of stack *)
    let bs := (e, mkMBlock [] [MOp down (tmp1 T) [sp T]; MOp (mk_li T limit) (tmp2 T) []]
                            (MBr (mk_bltu T) [tmp1 T; tmp2 T] o k))
              :: (k, mkMBlock [] (MOp keep (sp T) [tmp1 T] :: zs ++ sv) (MJmp (mf_entry f)))
              :: (o, mkMBlock [] [] MOom) :: bs in
    OK (mkMFun [] (mf_objs f) (mf_nslots f) e
               (fold_left (fun m '(b, blk) => PositiveMap.add b blk m) bs (PositiveMap.empty _)), F).
End Frame.
