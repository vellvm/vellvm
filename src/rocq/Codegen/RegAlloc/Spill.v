(** * Spilling: store a spilled vreg to its slot after each definition, reload it before each use.
    Fresh vregs: [vname f b site j] lies above every vreg of [f], one per (block, site, position).
    Reloads of phi arguments sit at the end of the predecessor. Spilled vregs that are phi
    arguments get their slot initialised at function entry, so these reloads never read an unset
    slot (the predecessor reloads the arguments of every successor, taken or not). *)

From Stdlib Require Import List String Bool PArith NArith Arith.
From Stdlib Require Import FSets.FMapPositive MSets.MSetPositive.
From Vellvm.Codegen Require Import Lib.Res Sem.FunSem IR.MIR Target.Desc
  Analysis.Dom Analysis.Live.
Import ListNotations.
Open Scope bool_scope.

Fixpoint mapi {A B} (g : nat -> A -> B) (n : nat) (l : list A) : list B :=
  match l with [] => [] | x :: l => g n x :: mapi g (S n) l end.

Fixpoint index_of (v : positive) (l : list positive) : nat :=
  match l with [] => O | x :: l => if Pos.eqb x v then O else S (index_of v l) end.

Section Spill.
  Context {opc : Type}.
  Abbreviation mf := (mfun opc vreg).
  Abbreviation mi := (minstr opc vreg).

  Definition block_regs (blk : mblock opc vreg) : list vreg :=
    flat_map (fun '(d, args) => d :: map snd args) (mb_phis blk) ++
    flat_map (fun i => instr_defs i ++ instr_uses i) (mb_body blk) ++ term_uses (mb_term blk).

  Definition regs_list (f : mf) : list vreg :=
    mf_params f ++ flat_map (fun '(_, blk) => block_regs blk) (fun_blocks f).

  Definition vmax (f : mf) : positive := fold_left Pos.max (regs_list f) 1%positive.

  Definition instr_slots (i : mi) : list nat :=
    match i with MSlotLoad _ k | MSlotStore _ k => [k] | _ => [] end.

  (** First slot above every slot [f] uses. *)
  Definition sbase (f : mf) : nat :=
    fold_left Nat.max
      (map S (flat_map (fun '(_, blk) => flat_map instr_slots (mb_body blk)) (fun_blocks f)))
      (mf_nslots f).

  (** Cantor pairing in binary ([Cantor.to_nat] is unary: minutes on a 100-instruction block). *)
  Definition cpair (x y : N) : N := (y + (y + x) * N.succ (y + x) / 2)%N.

  (** Fresh vregs, injective in [(b, site, j)]. *)
  Definition vname (f : mf) (b : bid) (site j : nat) : vreg :=
    (vmax f + N.succ_pos (cpair (Npos b) (cpair (N.of_nat site) (N.of_nat j))))%positive.

  (** The junk register (initialises slots at entry). *)
  Definition jreg (f : mf) : vreg := Pos.succ (vmax f).

  Definition ld (rk : vreg * nat) : mi := MSlotLoad (fst rk) (snd rk).
  Definition st (rk : vreg * nat) : mi := MSlotStore (fst rk) (snd rk).

  Definition ren_uses (r : nat -> vreg -> vreg) (i : mi) : mi :=
    match i with
    | MOp o d ss => MOp o d (mapi r 0 ss) | MCopy d s => MCopy d (r 0 s)
    | MLoad o d b => MLoad o d (r 0 b) | MStore o s b => MStore o (r 0 s) (r 1 b)
    | MSlotStore s k => MSlotStore (r 0 s) k | MCall d g args => MCall d g (mapi r 0 args)
    | i => i
    end.

  Definition ren_term (r : nat -> vreg -> vreg) (t : mterm opc vreg) : mterm opc vreg :=
    match t with MRet x => MRet (r 0 x) | MBr o ss bt bf => MBr o (mapi r 0 ss) bt bf | t => t end.

  Definition uniq_succs (t : mterm opc vreg) : list bid :=
    match t with MJmp b => [b] | MBr _ _ bt bf => if Pos.eqb bt bf then [bt] else [bt; bf] | _ => [] end.

  Section SpillSet.
    Variables (S : PositiveSet.t) (f : mf).

    Definition spilled (v : vreg) : bool := PositiveSet.mem v S.
    Definition slot (v : vreg) : nat := sbase f + index_of v (PositiveSet.elements S).
    Definition is_entry (b : bid) : bool := Pos.eqb b (mf_entry f).

    (** Renaming of the uses at one site, and the reloads it needs. *)
    Definition rn (b : bid) (site : nat) (j : nat) (u : vreg) : vreg :=
      if spilled u then vname f b site j else u.
    Definition rl (b : bid) (site : nat) (us : list vreg) : list (vreg * nat) :=
      List.concat (mapi (fun j u => if spilled u then [(vname f b site j, slot u)] else []) 0 us).
    Definition reloads (b : bid) (site : nat) (us : list vreg) : list mi := map ld (rl b site us).
    Definition stores (ds : list vreg) : list mi :=
      map st (map (fun d => (d, slot d)) (filter spilled ds)).

    Definition spill_instr (b : bid) (site : nat) (i : mi) : list mi :=
      reloads b site (instr_uses i) ++ ren_uses (rn b site) i :: stores (instr_defs i).

    (** Phis of [b], arguments renamed ([i] = phi index, [j] = argument index). *)
    Definition spill_phis (b : bid) (phis : list (vreg * list (bid * vreg))) :=
      if is_entry b then phis else
      mapi (fun i '(d, args) => (d, mapi (fun j '(p, v) => (p, rn b i j v)) 0 args)) 0 phis.

    (** Reloads at the end of [p] for the phi arguments of successor [s]. *)
    Definition edge_loads (p s : bid) : list mi :=
      if is_entry s then [] else
      match PositiveMap.find s (mf_blocks f) with
      | None => []
      | Some blk =>
          map ld (List.concat (mapi (fun i '(_, args) =>
            List.concat (mapi (fun j '(q, v) =>
              if Pos.eqb q p && spilled v then [(vname f s i j, slot v)] else []) 0 args))
            0 (mb_phis blk)))
      end.

    (** Spilled vregs that are phi arguments: their slots are initialised at entry. *)
    Definition junk_set : list vreg :=
      filter spilled (flat_map (fun '(_, blk) => flat_map (fun '(_, args) => map snd args) (mb_phis blk))
                               (fun_blocks f)).

    Definition entry_prefix : list mi :=
      match junk_set with
      | [] => []
      | J => MFrameAddr (jreg f) 0 :: map st (map (fun v => (jreg f, slot v)) J)
      end ++ stores (mf_params f).

    Definition spill_block (b : bid) (blk : mblock opc vreg) : mblock opc vreg :=
      let np := List.length (mb_phis blk) in
      let nb := List.length (mb_body blk) in
      mkMBlock (spill_phis b (mb_phis blk))
        ((if is_entry b then entry_prefix else []) ++ stores (map fst (mb_phis blk)) ++
         List.concat (mapi (fun i ins => spill_instr b (np + i) ins) 0 (mb_body blk)) ++
         List.concat (map (edge_loads b) (uniq_succs (mb_term blk))) ++
         reloads b (np + nb) (term_uses (mb_term blk)))
        (ren_term (rn b (np + nb)) (mb_term blk)).

    Definition spill_set : mf :=
      mkMFun (mf_params f) (mf_objs f) (sbase f + PositiveSet.cardinal S) (mf_entry f)
             (PositiveMap.mapi spill_block (mf_blocks f)).
  End SpillSet.

  (** ** The heuristic: spill until the pressure fits. *)

  Definition pressure_points (f : mf) (L : live_info) : list vset :=
    PositiveSet.union (set_of (mf_params f)) (sget (l_in L) (mf_entry f)) ::
    flat_map (fun '(b, blk) =>
      PositiveSet.union (sget (l_in L) b) (phidefs f b) ::
      map (fun '(i, live) => PositiveSet.union live (set_of (instr_defs i)))
          (combine (mb_body blk) (live_afters L b blk))) (fun_blocks f).

  Definition best (pts : list vset) (cands : list vreg) : option vreg :=
    let cnt v := List.length (filter (PositiveSet.mem v) pts) in
    fold_left (fun acc v => match acc with
                            | Some u => if (cnt u <? cnt v)%nat then Some v else Some u
                            | None => Some v end) cands None.

  Fixpoint spill_loop (k : nat) (fuel : nat) (f0 : mf) (S : PositiveSet.t) : res mf :=
    let f := spill_set S f0 in
    do L <- liveness f;
    let mp := maxpressure f L in
    if (mp <=? k)%nat then OK f else
    match fuel with
    | O => Error "cannot lower register pressure"
    | Datatypes.S fuel =>
        let pts := pressure_points f L in
        match find (fun p => PositiveSet.cardinal p =? mp)%nat pts with
        | None => Error "cannot lower register pressure"
        | Some P =>
            let cands := filter (fun v => Pos.leb v (vmax f0) && negb (PositiveSet.mem v S))
                                (PositiveSet.elements P) in
            match best pts cands with
            | None => Error "cannot lower register pressure"
            | Some v => spill_loop k fuel f0 (PositiveSet.add v S)
            end
        end
    end.

  Lemma spill_loop_spec k fuel f0 S f' :
    spill_loop k fuel f0 S = OK f' -> exists S', f' = spill_set S' f0.
  Proof.
    revert S; induction fuel; intros S0 H; cbn [spill_loop] in H;
      destruct (liveness (spill_set S0 f0)) as [|L]; cbn [res_bind] in H; try discriminate;
      destruct (Nat.leb _ _); try (injection H; intros; subst; eauto; fail); try discriminate.
    destruct find; try discriminate. destruct best; try discriminate. eapply IHfuel; eauto.
  Qed.
End Spill.

Definition hg_spill (T : TargetData) (f : mfun (opc T) vreg) : res (mfun (opc T) vreg) :=
  spill_loop (List.length (alloc_regs T)) (PositiveSet.cardinal (all_vregs f)) f PositiveSet.empty.

Lemma hg_spill_spec T f f' : hg_spill T f = OK f' -> exists S, f' = spill_set S f.
Proof. apply spill_loop_spec. Qed.
