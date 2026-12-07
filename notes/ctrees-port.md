# Porting Vellvm from itrees to ctrees: plan

Goals: (1) use the choice nodes of ctrees to model the nondeterminism in the
LLVM IR semantics; (2) obtain the executable semantics as a ctrees refinement
of the model.

Status (2026-12-01, branch `ctrees`): steps 1–6 of "Order of work" are done
in the working tree and **not committed**. The semantics builds on ctrees,
the extracted interpreter runs, and its test output is identical to the
pre-port build. The theory (step 7) is not ported. See "Current state"
next; the sections after it are the original plan, kept as written, with
corrections marked "(Update)".

How this was produced: `Denotation.v`, `LLVMEvents.v`, `Operations/Freeze.v`,
`Handlers/Draw.v`, `Handlers/Memory.v`, `Interfaces/Memory.v`,
`InterpretationStack.v`, the end of `TopLevel.v` and `ml/extracted/Extract.v`
were read; other files were only grepped for itree uses. On the library side,
`Core/CTreeDefinitions.v`, `Core/Index.v`, `Interp/Fold.v`, `Interp/Refine.v`,
`Interp/Internalize.v` and the start of `Interp/ITree.v` were read from the
installed `rocq-ctree` 2.0-dev (pinned to `~/Code/ctrees#rocq9.3`);
`FoldCTree.v` and `FoldStateT.v` were only skimmed for statement names.

Related notes: `vellvm-optimization.md` ("Requirements on the ctrees
refactor"), `provenance.md`, `memory-model.md`,
`meeting-notes/testing-and-ctrees-20261008.md`.

## Current state

### What is done

- **Decisions 1–4 were taken as recommended**: a `DrawB` branch with a
  `Stuck` filter, open `E` and `B` in the smart constructors and handlers,
  `Guard` (`CTree.iter`) for block jumps (since changed to `Step`, see
  "Decision 3 revised" below), and `mrec` from the ctrees library
  (now installed; `RecursionFacts.v` still has one `Admitted`, which the
  definitions do not depend on).
- **Builds**: everything `Semantics.vo` depends on (`make interp`), plus
  extraction and the OCaml driver.
- **Tests**: `./vellvm -L libll -test-dir ../tests` gives 3819/3854 passed.
  The output is byte-identical (after normalising the test path) to the
  same run on the pre-port commit `954671fb`, built in a scratch worktree.
  The 35 failures are all "UB expected" cases under `tests/ub` and predate
  the port.
- **Performance was not measured.** The ctree run of the full suite took
  about 72 s wall; the baseline run was not timed.

### Where each thing lives

| Item | File | Notes |
|---|---|---|
| `trigger_cast`; re-export of the library's `interp_state` | `Utils/CTreeUtil.v` (new) | Exported by `Utils.v` in place of `ITreeUtil.v`, which stays for `rutt_cutoff.v` |
| `DrawB`, `draw`, `CFGtop`/`MCFGtop`/`MCFGbot`, `EOU_to_ctree` | `Semantics/LLVMEvents.v` | `DrawE` is gone from `CFGEtop`/`MCFGEtop`; trees are `ctree _ DrawB` |
| `draw_ok`, `draw_value`, `freeze` | `Semantics/Operations/Freeze.v` | The filter and the only `Br` in the denotation |
| `run_exc`, `exc_of_event`, `denote_mcfg` | `Semantics/Denotation.v` | Six-case `run_exc`; `LLVMExcE` is now the 8th summand |
| Event handlers | `Semantics/Handlers/{Global,Local,Stack,Intrinsics,Memory}.v` | Open in `E` and `B` |
| `draw_default` | `Semantics/Handlers/Draw.v` | The `Draw` scheduler; no longer an event handler |
| `MemB`, `key_ok`, `memM_model`, `mem_sched` | `Semantics/Handlers/Memory.v` | See "Memory choices" |
| `ModelB`, `MCFGbot`, `interp_mcfg` (model), `exec_sched`, `MCFGexec`, `interp_mcfg_exec` | `Semantics/InterpretationStack.v` | |
| `denote_gen`, `model_gen`, `interpreter_gen` | `Semantics/TopLevel.v` | |
| `default_dvalue_draw_ok` | `Theory/FreezeFacts.v` (new) | Universe-checked; nothing admitted. `Print Assumptions` lists only standard-library axioms (classical logic, functional extensionality, the real numbers) |
| `interp_mcfg_exec_refines` | `Theory/CTree/ExecRefinement.v` (new) | Compiles; in `_RocqProject`, listed before the unported itree theory |
| Driver | `ml/interpreter.ml`, `ml/debugger.ml`, `ml/test.ml`, `ml/extracted/Extract.v`, `Makefile` | The `[@@unboxed]` post-processing now targets `CTreeDefinitions` |

### Where the `Draw` choice is resolved

1. `draw_value dt` (`Freeze.v`) emits `Br (Draw dt)` over every `dvalue`,
   then `if draw_ok dt v then ret v else Stuck`. `draw_ok` requires `v` to
   be canonical at `dt`, well defined (no poison), and free of provenance
   (each pointer in it is the `nil_prov` pointer at its address, decided
   through `int_to_ptr` because `prov` has no decidable equality).
2. `Denotation.v` carries the branch unchanged; `run_exc` and `mrec` pass
   `Br` through.
3. `interp_mcfg` (`interp_intrinsics`, then the fused `interp_state`) only
   handles `Vis` nodes. Its result, `MCFGbot = ctree MCFGEbot DrawB`, still
   has every `Draw` branch. This is the model.
4. `interp_mcfg_exec t s := refine exec_sched (interp_mcfg t s)` resolves
   them, with `draw_default` for `Draw` branches, where `draw_default (Draw dt)` is
   `default_dvalue_of_dtyp dt`, or `Stuck` if the type has no default. The
   result is `MCFGexec = ctree MCFGEbot void1`.
5. `model_gen` stops after 3; `interpreter_gen`, which the driver runs,
   includes 4.

Consequences:

- The `draw_ok` filter sits after the `Br`, so it still runs in the
  executable. If the default failed it, the executable would be stuck. It
  never does: `default_dvalue_draw_ok` (`Theory/FreezeFacts.v`) proves
  `draw_ok dt v = true` when `default_dvalue_of_dtyp dt = raise_ret v`.
  The proof needed one new axiom in the `PITheory` interface,
  `null_provenance : ptr_provenance null = nil_prov` (true by `reflexivity`
  in `PITheoryV`). The lemma is about values only; it has not been lifted
  to a statement about trees (that `refine_draw (draw_value dt)` returns
  the default).
- The scheduler answers with a value or `Stuck`, never an event, because an
  event is not simulated by the branch. So a `freeze` at a type with no
  default no longer raises "Unimplemented default type"; the tree is stuck
  and the driver prints a message and reports `Failed`.
- Resolving the choice is a third pass over the tree. The old `fused_draw`
  did it inside the fused pass. Fusing it back with `fold_state` needs a
  lemma relating that to `refine`.

### Memory choices (added after the port)

The memory model's demonic choices are now branches too, in
`Handlers/Memory.v`:

- `MemB` has two branches. Each carries the part of the state its answers
  depend on, and its answer type is the set of acceptable answers, as a
  value with a proof:
  - `NextKey m size align : MemB {z | key_ok m size align z}`, where
    `key_ok` says `z` is positive (not null's address), aligned, and that
    no address in `[z, z + size)` is a key of the memory `m`;
  - `FreshProv cur : MemB {p | provenance_lt cur p}`.
- `memM_model` interprets `Mchoose (Cnext_key ..)` and `Mchoose Cfresh_prov`
  as these branches. After a `FreshProv` the state's `state_provenance`
  becomes the chosen one, so later choices are greater than all earlier
  ones. `Cexposed_prov` is still answered `None`: it is the angelic choice
  and belongs to the provenance work.
- `mem_sched` is the scheduler: the bump allocator's address
  (`next_key_with_alignment`, with `next_key_with_alignment_ok`) and
  `next_provenance`.
- `interp_mcfg` now uses `memM_model`, so the model is
  `MCFGbot = ctree MCFGEbot (DrawB +' MemB)` (`ModelB`, defined in
  `InterpretationStack.v`; `MCFGbot` moved there from `LLVMEvents.v`).
  `interp_mcfg_exec` is `refine exec_sched`, where `exec_sched` dispatches
  to `draw_default` and `mem_sched`. `refine_draw` is gone.
- `memM_interp`, the old deterministic interpretation, and its helper
  `fresh_provenance` were removed: nothing in the pipeline used them. The
  unported `Theory/I2F` files still mention `memM_interp` (13 places); its
  role there is now played by `refine mem_sched` over `memM_model`.

Design notes:

- This revises the "Looking ahead" section below, which said the memory
  choices could not be resolved by `refine` because the scheduler needs the
  state. Putting the relevant state in the branch label removes that
  obstacle for the demonic choices. The argument still stands for the
  angelic scheduler of `provenance.md` 6.6, which changes the state.
- Sigma-typed answers, unlike the `Stuck` filter used for `Draw`, cost
  nothing at run time (the proof is erased) and leave no "not stuck"
  obligation: the scheduler cannot be defined without the proof.
- Provenances are only chosen in increasing order. "Any unused id" would
  need the set of used ids in the state.
- A block of size 0 may be placed at any aligned non-null address, even
  inside a live block.
- The model may pick an address the finite pointer type cannot represent;
  `int_to_ptr` then raises OOM, as before.

Checked: the interpreter's test output is identical to the previous build
(3819/3854), and the perf suite times are unchanged (within 0.1 s per test).

### The refinement theorem

`Theory/CTree/ExecRefinement.v` proves
`interp_mcfg_exec t s ≲ interp_mcfg t s` from the library's
`refine_ctree_ssim` and `exec_sched_ssim` (the scheduler is simulated by
`branch c`, for the `Draw` and the memory branches alike). It says nothing about the executable not being stuck.

### Problems found

- **Universe checking in the ctrees library (fixed).** Several files under
  `Interp/` used to be compiled with `Unset Universe Checking` and could not
  be required in a universe-checked file. This was fixed in the library
  (`c8547a2`, "universe fixes"). The copies of the `stateT` instances and
  `interp_state` that worked around it are gone from `Utils/CTreeUtil.v`,
  which now re-exports `CTree.Interp.FoldStateT`, and `ExecRefinement.v`
  checks universes like every other file.
- **Finite maps and universes.** `Denotation.v` kept the table of function
  denotations in an `IntMap`. The standard library's finite maps (`FMapAVL`,
  `FMapList`, `FMapPositive`) are not universe polymorphic and share the
  universe of their elements through `FMapInterface`. The memory is an
  `IntMap` too, so the memory state ended up in a universe at least that of
  the trees. The library's `interp`/`refine` lemmas need the value a tree
  returns to be in the (smaller) universe of event answers, and after
  `interp_mcfg` that value contains the memory state. Result: `Denotation.v`
  and `ExecRefinement.v` each compiled, but could not be loaded together
  (`Cannot enforce Memory.MemoryModelState.u0 <= Refine.refine_ctree_ssim.u2`).
  Fixed by giving the function table its own binary trie (`fn_table` in
  `Denotation.v`). Rule to keep: do not put a type of trees in a
  standard-library finite map. To diagnose such a clash, dump the graph with
  `Print Universes "f.dot"` and search it for a path.
- **`CTreeNotations` and `MonadNotation`.** They declare `x <- t ;; k` at
  different levels and cannot both be imported. Theory files that import
  `MonadNotation` (through `Utils`) use the ExtLib notation and the
  qualified lemmas `Equ.bind_ret_l`, `Equ.bind_bind`, `Equ.bind_ret_r`
  (the unqualified names resolve to the itree lemmas).
- **Name clashes.** Importing `CTree` makes `br` an abbreviation, so it
  cannot be a binder (`TERM_Br_1 br` was renamed in `Denotation.v`), and it
  shadows `block`. `Syntax/Traversal.v` therefore requires the library
  without importing it and uses qualified names.
- **`case_` at `ctree E B`.** `case_` does not typecheck on handlers of type
  `E ~> ctree F B` (a universe subtyping failure on the un-eta-expanded
  functor); `interp_intrinsics_h` is written as an explicit `match`. The
  `stateT` handlers are unaffected.

### Theory ported so far

- `Theory/CTree/HasPost.v` (new): `t ⤳ Q`, every value `t` returns
  satisfies `Q`, defined as `t (≃[fun x y => x = y /\ Q x]) t`. Lemmas:
  `has_post_ret`, `_stuck`, `_bind`, `_bind_weak`, `_guard`, `_weaken`,
  `_trigger_cast`, `_iter_strong`, and `sbisim_post_bind(_eq)` (the
  continuations of a bind need only agree on the values that satisfy the
  postcondition).
- `Theory/CTree/IterS.v` (new): the lemmas the library lacks about
  `CTree.iterS`. `unfold_iterS`; `sbisim_iterS` (congruence, like the
  library's `sbisim_iter`); and `iterS_prefix`: if a loop body `F'`, at
  each index, either exits handing the index over or behaves like `F`, then
  `iterS F a ≃ x <- iterS F' a;; (carry on with iterS F, or return)`.
  These are plain coinductions: a `Step` on both sides is a coinductive
  step of strong bisimulation, which a `Guard` is not. (`HasPost.v` has the
  matching `has_post_iterS_strong`.)
- `Theory/Equational.v` (ported, same lemma names): equations that held up
  to `≅` or `≈` now hold up to `≅` (`equ eq`) or `≃` (strong bisimilarity).
  The phi, block, `denote_ocfg_nil` and `_unfold_not_in` equations are now
  `≅`. Renamed: `denote_ocfg_unfold_in_eq_itree` → `_in_equ`,
  `denote_ocfg_unfold_eq_itree` → `_equ` (they show the `Step`). Dropped:
  `denote_ocfg_unfold_in` (the form without the `Step` no longer holds up
  to `≃`), `denote_ocfg_unfold_in_euttge`,
  `denote_ocfg_unfold_not_in_eq_itree` (now the same as `_not_in`). New: `denote_ocfg_exits_not_in`,
  `denote_ocfg_body_no_exit`. `denote_ocfg_app` and `denote_ocfg_prefix`
  are instances of `iterS_prefix`.
- The handlers' structural lemmas (`interp_global_bind`, `_ret`, ...) are
  not restated: they are instances of the library's `interp_state_ret`,
  `_bind`, `_vis`, `_trigger` (`CTree.Interp.FoldStateT`), which now apply
  directly.

None of this uses an axiom beyond those of the standard library already in
use (`Print Assumptions` on `denote_ocfg_prefix` and
`interp_mcfg_exec_refines`).

### Decision 3 revised: `Step` on block jumps

`denote_ocfg_map` is now a `CTree.iterS`: a jump to a block is a `Step`.

- Why. A loop of `Guard`s that never emits an event has no transition, so
  it is the same tree as `Stuck` for every relation defined on
  transitions. Refinement between different programs (source and
  optimized) must tell "runs forever" from "has no behaviour", and from a
  target that stops on OOM; no clause added to the relation can recover a
  distinction the trees do not make.
- Cost. Strong bisimilarity now counts jumps, so merging blocks is not a
  strong bisimulation. The refinement used for program transformations
  must be weak in `Step` (ignore finite runs) and preserve divergence, as
  `eutt` did. The library has weak bisimulation (`Eq/WBisim.v`) but no weak
  simulation.
- Calls. `denote_mcfg` also puts a `Step` in front of the body of every
  internal call (the entry point included), because `mrec` ties its knot
  with `Guard`s: a recursion that runs forever without a block jump would
  otherwise be silent once its stack and memory events are interpreted.
  External calls are events already and get none.
- Left with `Guard`: the loops inside `mrec` and `run_exc` (they pass
  `Step`s through) and the loop of `puts`, which reads memory at each
  iteration.

### Refinement: decisions and open questions

Discussed after the `Equational.v` port, before touching `ruttc`.

**What refinement has to cover.**

- Infinite-to-finite: the same program in two models. Lockstep.
- Within a model (infinite, and finite), at each interpretation level:
  different programs, source and optimized. This replaces the notions of
  refinement dropped when `undef` was removed from the semantics. It must
  absorb merged blocks, removed jumps, removed or added allocations, and a
  value relation in which anything refines poison.
- The two must compose: an optimization proved in the infinite model,
  followed by infinite-to-finite, gives "finite target refines infinite
  source".

**Decided.**

- `ruttc` (`Utils/rutt_cutoff.v`) is not ported as it is. Its two cuts are
  the empty cases of the two kinds of choice (`provenance.md` 6.2):
  - the left cut (source UB relates to anything) is the empty angelic
    choice in the source;
  - the right cut (target OOM relates to anything) is the empty demonic
    choice in the target.
- Block jumps and internal calls are `Step`s (see "Decision 3 revised").
- One relation family, used at every level and in both models, with
  infinite-to-finite as an instance:
  - a heterogeneous label relation. The library's `lrel` (`Rask`, `Rrcv`,
    `RR`) covers events, answers and returned values, including "anything
    refines poison" and ignoring the final state in the returned value;
  - the two angel rules of `provenance.md` 6.4 (source angel: for all;
    target angel: prover picks), the one-sided moves inductive;
  - a cut for OOM in the target, as a rule of the relation;
  - weak in `Step` (finite runs are ignored) and divergence-preserving.
- UB is `angel void` at every level. Pure UB from the denotation (division
  by zero) exists before the memory handler and the angel only appears at
  the memory level; one shape for both means "`interp` is monotone" is
  proved once per handler.
- OOM stays a visible event, distinct from `Stuck`. Erasing it to `Stuck`
  (`oom_to_stuck fin ≲ inf`) would do for infinite-to-finite with plain
  `ssim`, where a stuck target refines everything. Within a model a target
  that stops must be justified, and then OOM has to remain
  distinguishable.
- Arithmetic OOM (`IPtrFinite`: `from_Z`, overflow of add and mul) is
  deterministic and the infinite side has nothing to match it with: it is
  handled by the cut.

**Open.**

- Allocation failure: decided, see "Allocation failure and ghost
  allocations" below (`malloc` excepted).
- The scheduler cannot fail today. `refine_ctree_ssim` needs
  `mem_sched c ≲ branch c`; an allocator that gives up while addresses are
  free would emit an OOM the branch does not have. Either the model's
  choice includes failure, or the scheduler is complete.
- `Stuck` in the source. A source angel is "for all": if one of its
  answers leads to a source `Stuck`, the target must have no behaviour
  either. So OOM-as-`Stuck` would only be safe on the target side. The
  infinite model's arithmetic (`IPZ`) raises no OOM; the rest of the
  infinite model has not been checked.
- Weak simulation. The library has weak bisimulation (`Eq/WBisim.v`) and
  no weak simulation, and nothing angelic or UB-aware. `cssim`
  (`Eq/CSSim.v`: the target is live whenever the source is) is the nearest
  thing to a liveness clause.
- Branch labels. `MemB` labels carry the memory, which differs between
  source and target. `Br` should not be a visible transition, in which
  case the labels need not match; to be checked against the library.

**Order proposed (not yet agreed).** (1) Settle allocation failure (done). (2) Define the relation
and prove it sound for `refines` (`provenance.md` 6.3). (3) Add `AngelE`
and `Cexposed_prov`, with UB as `angel void`. (4) Redo infinite-to-finite
against it.

### Allocation failure and ghost allocations

Decided: an allocation has the three outcomes (1) + (2) + (3*) below, and
a ghost has an arbitrary unreserved address (option 3 below), so two
never-accessed allocas may compare equal in the model. `malloc` is left
aside for now. The rest of the section is the analysis behind this.

**The three outcomes considered.** An allocation, demonically:
(1) succeeds at some free, aligned address; (2) fails with a visible OOM
and stops; (3) returns without allocating, and the program carries on.

**(3) cannot return poison.** A demonic choice in the source is the
prover's, and source UB is refined by anything. If the source may pick
"poison, no allocation", the prover picks it at any `alloca` that is later
stored through; the store is UB, so every program that uses stack memory is
refined by every target. The reading "that branch can be pruned"
(`memory-model.md`) needs the opposite of UB: using the pointer must have
*no behaviour* (`Stuck`). A stuck source branch cannot simulate a live
target, so the prover can only pick it when the pointer is never used.
Call this (3*): the allocation returns a *ghost* pointer.

**Effect on the relation.** All three are demonic branches: no new rule.

- (2) does not remove the OOM cut: a target allocation with no source
  counterpart (inlining, spills) and arithmetic OOM still need it. (2)
  buys two other things: the scheduler may fail, and a full finite memory
  is a branch with (2) left, not an empty branch.
- (3*) makes `Stuck` mean "no behaviour" in targets too: a target that
  picks a ghost and uses it is stuck, and that must be vacuously fine. So
  the liveness clause is about divergence only, not about stopping.
- (3*) needs a progress theorem for the executable ("the scheduler never
  picks a ghost and the executable is not stuck"), since stuck targets
  refine everything.

**Within one model.**

| Transformation | Justified by |
|---|---|
| Remove an unused `alloca` (the example of `memory-model.md`) | (3*): the source picks the ghost, memories agree |
| mem2reg, SROA | Two steps: rewrite loads and stores with the allocation still real, then remove the unused `alloca` by (3*) |
| Fold `%a == %b` to false for distinct allocas, then remove them | Fold with real addresses, then (3*) |
| Elide an unused allocation in a loop ("OOM becomes an infinite loop") | (3*): the source picks ghosts and diverges too |
| Add an allocation (inlining, spills) | The OOM cut |
| Reorder two allocations | (1): the source picks the target's addresses |
| Remove an `alloca` whose address is observed | Not justified, correctly |
| Merge allocas with disjoint lifetimes | None of the three; needs lifetime markers that release the address |

Within the finite model, arithmetic OOM in the source is deterministic, so
removing a dead computation that overflows is not a refinement, whatever
the options: optimizations are proved in the infinite model and
transferred.

**Between infinite and finite.**

- (1): the finite answer set is restricted to representable addresses; it
  is a subset of the infinite one, so the source picks the same address.
- (2): matched by the source picking (2), no cut. Necessary once (1) is
  restricted: otherwise a full memory is an empty branch, the model has no
  behaviour there and the executable's OOM is not a behaviour of the
  model. The infinite model must offer (2) as well.
- (3*): matched one for one.
- The cut is then needed for arithmetic OOM only.

**Ghost status as part of provenance.** It belongs in the allocation
record that a provenance id names (the table `provenance.md` calls for,
gap 3: base, size, liveness), not in the provenance value of the pointer.

| Record status | Meaning | Access through a pointer with this id |
|---|---|---|
| Live (base, size) | ordinary allocation | allowed if in bounds, else UB |
| Dead | freed, or lifetime ended | UB |
| Ghost | allocation that took no address | `Stuck` |

- Derived pointers need nothing: GEP and copies through memory keep the id.
- Load, store, `free` and `ptrtoint` go through the memory state, so one
  lookup decides between UB and `Stuck`.
- Lifetime markers are not accesses: on a ghost they only set the flag.
  (Otherwise an alloca with markers and no other use, which is what dead
  store elimination leaves behind, could never be a ghost.)
- `ptrtoint` on a ghost is `Stuck`, so a ghost id never enters the exposed
  set and `inttoptr` cannot pick it: no interaction with the angel.
- A ghost consumes a fresh id (`Cfresh_prov`) and writes no bytes. The
  executable scheduler never creates one.

**The address of a ghost.** `icmp`, the `nusw`/`nuw` checks of GEP,
`ptrtoaddr` and a load of stored pointer bytes at an integer type read the
address without the memory state, so they cannot see the record. Options:

1. Mark the pointer itself and make these operations `Stuck`. Strict. The
   pure operations live in `EOU`, which has no "no behaviour" outcome: it
   needs a fourth one, plumbed through `lift`.
2. Turn those operations into memory events. Planned for `inbounds`
   already; for `icmp` it is a larger change to `Denotation.v`.
3. Give the ghost an arbitrary valid address (non-null, aligned, chosen
   demonically) that is not reserved, so later allocations may overlap it.
   Pure operations are untouched; only memory accesses and `ptrtoint` are
   `Stuck`.

Decided: option 3. It is the cheapest, should justify the
same optimizations (an `alloca` whose only uses are comparisons is removed
by folding first), and can be tightened to option 1 without changing the
record. Its cost is in what the model promises the programmer: a
never-accessed `alloca` may be a ghost whose address equals another
allocation's, so `a == b` on two such allocas may be true in the model
(the alloca-equality territory that is open upstream).

**`malloc`.** Decided 2026-12-03, see "Heap allocation": placed, null,
or ghost.

**What this asks of the model.**

- An allocation record per provenance id, with status Live, Dead or
  Ghost; accesses and `ptrtoint` consult it (`Stuck` on a ghost).
  Done, see "The allocation record" and "Ghosts in the model".
- The placement choice answers one of: an address, failure, or a ghost
  address, and only addresses that exist. Done, see "Placement in the
  finite model".
- In the executable semantics `mem_sched` never answers "ghost". It
  answers "failure" exactly when the object's addresses do not exist at
  the bump allocator's address, so never in the infinite model. Done.
- A progress theorem for the executable semantics. Done for the memory
  handlers, not for whole programs: see "Progress of the memory handlers".

### The allocation record

`Implementations/Memory.v` keeps `state_allocs : IntMap AllocRecord` in the
memory state, keyed by allocation id (`allocation_id_key`, new field of the
provenance class, with `prov_allocation_id : prov -> option allocationId`).

    AllocRecord = { ar_base : Z; ar_size : N; ar_kind : AK_Stack | AK_Heap;
                    ar_writable : bool; ar_alive : bool }

A record is created by every allocation and dropped by `free` and by the
frame pop, so "no record" means Dead. What uses it:

| Feature | How | Where |
|---|---|---|
| `constant` globals | `Seal` event after the initializer is stored; a write to a sealed object is UB | `TopLevel.v` (`initialize_global`), `Write_byte` |
| `llvm.lifetime.start/end` | intrinsics set `ar_alive` (stack objects only) and reset the bytes to poison; a write outside the lifetime is UB | `IntrinsicsDefinitions.v`, `handle_lifetime`, `Set_lifetime` |
| `getelementptr inbounds` | `InBounds` event after the pure GEP: poison unless the base and every intermediate address lie in `[base, base + size]` of the object | `Denotation.v`, `Operations/Gep.v` (`gep_in_bounds`), `Object_bounds` |

The no-op definitions of `llvm.lifetime.*` in `libll/rust-intrinsics.ll` are
gone: the markers are built in now.

Limits of what is there:

- `inbounds` is not checked when the pointer has no record: a dead object,
  or a pointer with wildcard or nil provenance. The result is then left as
  the pure GEP computed it.
- A stack object is alive from its `alloca`. LangRef says an object that is
  the argument of some `lifetime.start` is dead until that call; knowing
  this needs static information about the function. `tests/ub/store.ll`
  (store before `lifetime.start`) fails for this reason.
- The record of a zero-size object is never dropped (nothing frees it by
  address).
- The record does not tell functions from data, so calling a data pointer
  is not caught (`tests/ub/call.ll`).
- A load from a dead stack object reads poison rather than being UB,
  which is what LangRef asks for.

Tests: 3842 of 3870 pass (it was 3819 of 3854 before the record). Of the
28 failures, 26 are the pointer and function attribute tests
(`call-ptr-attrs*.ll`, `call-fn-attrs.ll`: `readonly`, `readnone`,
`captures`, `nofree`, `noalias`, `initializes`, `writable`, `memory(...)`).
Those need a restriction attached to the pointer a callee receives, that
is derived provenance, not a property of the object. (One of them,
`writable` on a pointer to a constant, could be checked against the record
at the call.) The other two are the `store.ll` and `call.ll` cases above.

### Ghosts in the model

What was added for outcome (3*):

- `memS` has a constructor `Mstuck`, "no behaviour"; `memM_model` maps it
  to the tree `Stuck`.
- A new choice `Cplace size align`, answered by a `placement`
  (`Placed z | Ghost z | NoPlace`), and its branch
  `Place m size align : MemB {a | place_ok m size align a}`. A ghost's
  address must satisfy `key_ok m 0 align z`: not null, aligned, nothing
  reserved. `NoPlace` is always allowed: the allocation raises OOM, with
  the state unchanged but for the fresh provenance already taken. Only
  stack allocation uses `Place`; `malloc` still uses `NextKey`.
- The record has `ar_ghost`. A ghost has a record (with the bounds of the
  object it stands for) and a pointer, but no bytes and no entry in the
  frame.
- Where a ghost is `Stuck`:
  - load and store: an access through a ghost always fails the existing
    checks (no byte at the address, or a byte of another object), so the
    ghost is looked for only on those failure paths (`access_ub`). A
    successful access pays nothing.
  - `ptrtoint` and `free` (`not_ghost`, a new primitive).
- Where it is not: `icmp`, GEP (with `inbounds` checked against the
  record's bounds), `ptrtoaddr`, lifetime markers, accesses of size zero,
  storing and loading the pointer itself.
- Allocations in the bottom frame (globals, function addresses, the
  arguments of `main`) have static storage: kind `AK_Global`, placed with
  `NextKey`, never ghosts and never failing.
- So are stack objects of size 0, which need no memory. This matters
  because every call allocates one: `push_call_frame` puts the variadic
  arguments in a stack object, of size 0 when there are none. Without the
  exception every call could fail. A call that does pass variadic
  arguments may fail, and its ghost branch is `Stuck` at once (the object
  is written immediately).

Testing. `mem_sched` takes a `stack_sched`: `SS_place` is the executable
semantics; `SS_ghost` makes every alloca a ghost, at the bump allocator's
address, so the next real allocation lands on it; `SS_fail` makes every
alloca fail. All three are covered by `interp_mcfg_exec_refines`, which is
stated for any setting. The driver has `-ghost-allocas` and
`-fail-allocas`. The test harness has `ASSERT STUCK: <call>`,
`ASSERT OOM: <call>`, and the prefixes `ASSERT GHOST <assertion>` and
`ASSERT NOSTACK <assertion>`, which run an assertion under the ghost or
the failing scheduler. Tests: `tests/memory/ghost-alloca.ll` and
`tests/memory/alloca-fail.ll`, each function run under the ordinary
scheduler too.

Limits:

- The record of a ghost is never dropped, so a use after the function
  returns is `Stuck` where a real alloca gives UB. The UB is still there
  on the branch that places the object.
- A load of pointer bytes at an integer type does not see the ghost.

### Placement in the finite model

- `addr_ok z`: some pointer has address `z` (`int_to_ptr z` succeeds).
  Always true in the infinite model; the pointer width in the finite one.
- `place_ok` asks, of `Placed z` and of `Ghost z` alike, that the object's
  addresses exist, including the one past its end (`object_addr_ok`: the
  two ends, which is enough because addresses are an interval). That last
  address is asked for because LLVM objects do not wrap and `inbounds`
  reaches it.
- New laws: `from_Z_between` (`IPtrTheory`) and `int_to_ptr_between`
  (`PITheory`), the interval property, proved for `IPZ` and `IPBit sz`.
- `mem_sched` checks the two ends at the bump allocator's address and
  answers `NoPlace` if either does not exist. It does not look for room
  lower down, so it may fail while freed memory could hold the object.
- `interp_mcfg_exec_refines` still holds for every setting.

Not covered: `NextKey` (globals, size-0 stack objects) is not restricted
and has no failure answer. There the model may still pick an address that
does not exist and `int_to_ptr` raises OOM afterwards, as before. The heap
no longer uses it: see "Heap allocation".

Not proved: that after a `Placed` answer the allocation cannot raise OOM
(`int_to_ptr` and `get_consecutive_ptrs` succeed); `object_addr_ok_between`
is the lemma it needs. (Not needed for the progress theorem as proved:
OOM is a visible failure there, not a stuck state.)

### Data layout

Not part of the port, but done here because the finite model's pointer
width should come from it.

- `Implementations/DataLayout.v`: the layout as a record (pointer size,
  alignment and index size; alignment tables for integers, floats and
  vectors; aggregate alignment), LLVM's default, and the parser of the
  `target datalayout` string. Little-endian only: `E` is rejected, as is a
  malformed string. Other address spaces, mangling, native widths and
  stack alignment are read and ignored.
- `SizeofV dl` and `ParamsV dl` take the layout. `TopLevel.modules_layout`
  reads it off the program: the first module that declares one decides
  (the file under test, then what it is linked with), as in LLVM's linker;
  the driver warns under `-v` when another module disagrees.
- Layout now uses the ABI alignment (field offsets, tail padding, array
  stride), as LLVM does; it used the preferred alignment. The preferred
  alignment is only the default alignment of an `alloca`.
- A `load` or `store` with no `align` is checked against the ABI alignment
  of its type (LangRef). Three tests accessed packed fields or a `b128`
  without `align`; they now state it.
- In the test suite a file with no layout takes that of
  `libll/printf.ll` (arm64 macOS, `i64:64-i128:128`), which is why nothing
  else changed. Without `-L libll` it would get LLVM's default, where an
  `i64` is 4-byte aligned in a struct.
- Tests: `tests/datalayout/`, one file per layout.

Not done: big-endian; `Theory/MemoryBytesFacts.v` and `Theory/I2F/*`
(unported) still mention `max_preferred_dtyp_alignment`, now
`struct_alignment`, and `ParamsV` without a layout.

### The finite model, from the layout

- `IPBit sz` (`Implementations/IPtrFinite.v`) is the `IPtr` of `sz`-bit
  unsigned integers, with `IPBitTheory sz`. `IP64Bit` is `IPBit 64`.
- `ParamsFinite dl` uses `IPBit` at the layout's pointer index width;
  `ParamsInfinite dl` uses `IPZ`. `TopLevel.exec_params finite dl` picks
  one, and `interpreter` takes the flag: the finite model is executable.
- Driver: `-finite`. Harness: the prefix `ASSERT FINITE <assertion>`.
- Tests: `tests/datalayout/finite-p16.ll` (16-bit pointers: the last
  address, `inttoptr` and GEP past it, objects that do not fit).

Findings from running the whole suite with `-finite` (64-bit pointers):
seven more tests fail, all the same way. A GEP that steps below address 0
(`getelementptr i8, ptr null, i64 -1`) is out of memory in the finite
model. In LLVM it wraps to the top of the address space; in the infinite
model the address is the negative integer, which `ptrtoint` then reduces
modulo the width of the integer type. Two things to decide when the
refinement is redone:

- whether finite GEP wraps (then infinite and finite addresses are related
  modulo `2^width`, not equal) or stays OOM (covered by the OOM cut);
- `ptrtoint` in the infinite model ignores the pointer width: with 16-bit
  pointers address -1 converts to `2^64 - 1` at `i64`, where LLVM gives
  65535.

### Progress of the memory handlers

`Stuck` means "no behaviour", and a stuck target refines everything, so
the executable semantics must be shown never to get there through a ghost.
Proved for one event at a time; not yet for a whole program.

`Theory/MemoryProgress.v`, on the memory monad (no trees):

- `ghost_free σ`: no allocation record of `σ` is a ghost.
  `initial_state_ghost_free`.
- `safe Q σ m`: `m` run from `σ` never reaches `Mstuck` and ends in `Q`,
  whatever the answers to its choices, provided no placement is answered
  `Ghost`. OOM, UB and errors are allowed ends. `gsafe m`: from a
  ghost-free state, safe and ending ghost-free.
- `handle_memoryM_safe`, `handle_intrinsicM_safe`: `gsafe` of every
  `MemoryE` and `IntrinsicE` event (so of `memcpy`, `memmove`, `memset`,
  `malloc`, `free`, lifetimes and the rest).
- `mem_run ss m σ`: the monad run with the scheduler's answers
  (`mem_answer ss`, factored out of `mem_sched`), as a function to an
  outcome (`MO_ret`, `MO_oom`, `MO_ub`, `MO_err`, `MO_stuck`).
  `mem_run_memory_progress`, `mem_run_intrinsic_progress`: for
  `ss <> SS_ghost` and a ghost-free state the outcome is not `MO_stuck`
  and its state is ghost-free.

`Theory/CTree/MemoryExec.v`, the bridge to trees:

- `refine_memM_model`: `refine g (memM_model m σ) ≃ out_tree (mem_run ss
  m σ)` for any `g` that answers `MemB` as `mem_answer ss` does
  (`exec_sched ss` does: `exec_sched_mem`).
- `memory_event_progress`, `intrinsic_event_progress`: the scheduled tree
  of an event from a ghost-free state is the tree of an outcome that is
  not stuck.

The statement holds for `SS_place` and `SS_fail`, in both the finite and
the infinite model, and fails for `SS_ghost` as it should. No axioms
beyond those already used (`eq_rect_eq`; the handlers' closure also has
functional extensionality and the classical reals of the float library).

What a whole-program theorem still needs:

- Lifting through the fold `interp_mcfg_exec_fold` gives (see "Fusion
  of folds"; that step, `refine` through `interp_state`, is done): the
  handler is run at every memory event, with `ghost_free` as the
  invariant of the state. `interp_intrinsics` is still in the way. `has_post` (`Theory/CTree/
  HasPost.v`) carries invariants but says nothing about `Stuck`; a
  "not stuck" predicate on trees up to `≃` is the missing piece.
- The other source of `Stuck` in the executable: `freeze` at a type with
  no default value (`draw_default`). Since 2026-12-03 the denotation
  raises an error there instead of drawing; see "Whole-program
  progress". These two are the only places the
  semantics writes `Stuck` (`Handlers/Draw.v`, and `Mstuck` in
  `Handlers/Memory.v`).
- With both, the statement is: from the initial state,
  `interp_mcfg_exec SS_place` of a program with no such `freeze` has no
  reachable `Stuck`.

### Fusion of folds

In the ctrees library, `Interp/FoldStateT.v` (commit `f080dd9` on
`rocq9.3`, local, not pushed). A fold of a fold is a fold:

- `fold_fold_state`: `fold h2 g2 (fold_state h1 g1 t s) ≃ fold_state
  (fun e s => fold h2 g2 (h1 e s)) (fun c s => fold h2 g2 (g1 c s)) t s`.
- `fold_fold_ctree`: the same without a state.
- Instances `refine_interp_state`, `refine_interp`: resolving choices
  after interpreting events is interpreting with the resolved handler,
  resolving the tree's own choices on the way.

Strong bisimilarity, not `≅`: the left side has one more `Guard` under
each `Step`. The proof is by coinduction on the library's alternative
bisimulation `sb'` (`Eq/Alt/SBisim.v`), where a `Guard` is a coinductive
step, and comes back through `sbisim_sbisim'`; with the main definition
the `Guard` case does not go through. Only axiom: `eq_rect_eq`.

For Vellvm (`ExecRefinement.v`): `interp_mcfg_exec_fold`,
`interp_mcfg_exec ss t s ≃ fold_state (exec_h ss) (exec_g ss)
(interp_intrinsics t) s`, with `exec_h` the model's handler scheduled and
`exec_g` the scheduled `freeze` choice. So the whole-program progress
question is now about one fold: `memory_event_progress` is the memory
case of `exec_h`, the lifted `default_dvalue_draw_ok` is `exec_g`.

The lemmas are not about LLVM, so they live in the library. After a
change to `~/Code/ctrees`: commit there (the opam pin is `git+file`, it
installs the committed state), `opam update rocq-ctree && opam upgrade
rocq-ctree`, then delete every `.vo` under `src/rocq` and rebuild (the
makefile does not see that the library changed, and stale files fail
with "inconsistent assumptions").

### Heap allocation

Decided 2026-12-03: `malloc` has three outcomes, like `alloca`, but its
failure is a null return ("we need null return for C compatibility"), not
an out-of-memory event.

- Placed: as before, and now only at addresses that exist.
- `NoPlace`: `malloc` returns null and the program carries on. Always
  allowed in the model.
- Ghost: a non-null pointer, a record (`AK_Heap`, ghost), no bytes.

Why null is acceptable here when "unusable pointer" was rejected for
`alloca`: a program can check for null. The demonic null branch makes UB
only the programs that dereference unchecked, which are UB in C; a program
has no such defence against a failed `alloca`.

In the code:

- `Cplace` and the branch `Place` carry a `place_kind` (`PK_stack`,
  `PK_heap`). The model's constraint (`place_ok`) is the same for both;
  only a scheduler looks at the kind. `Malloc_bytes_with_pr` asks
  `place PK_heap` for every size, so `malloc(0)` may return null too.
- `Free` looks at the record first. A heap object with no bytes (a ghost,
  or a block of size 0) is not in the heap map: freeing it at its base
  drops the record, so a second `free` or a later use is UB as for a real
  block. Freeing a ghost is therefore not an access. Freeing a stack
  ghost is UB (it was `Stuck`), as freeing a stack object is.
  This also fixes `free(malloc(0))`, which was UB before.
- Access and `ptrtoint` through a heap ghost are `Stuck`, as for the
  stack.
- Scheduler settings: `SS_heap_ghost`, `SS_heap_fail` beside the three
  for the stack (`sched_for` reduces a setting and a kind to place, ghost
  or fail). The executable (`SS_place`) returns null only when the
  block's addresses do not exist at the bump allocator's address: never
  in the infinite model.
- Progress: `no_ghost_sched ss` (neither `SS_ghost` nor `SS_heap_ghost`)
  replaces `ss <> SS_ghost` in `MemoryProgress.v` and `MemoryExec.v`; the
  proofs are otherwise unchanged.
- Driver: `-ghost-mallocs`, `-fail-mallocs`. Harness: the prefixes
  `ASSERT HEAPGHOST` and `ASSERT NOHEAP`.
- Tests: `tests/memory/malloc-null.ll`, `tests/memory/malloc-ghost.ll`,
  and two functions in `tests/datalayout/finite-p16.ll` (null when the
  16-bit address space is used up).

What this justifies: removing an unused `malloc`/`free` pair with its
null check folded to "not null" (the ghost branch); a target whose
`malloc` returns null and takes the error path (the null branch).
Heap-to-stack promotion turns a possible null into a possible OOM event:
that is the OOM cut, not these outcomes.

Left as it was: the alignment of `malloc` is 8, hard-wired (LLVM takes
it from the target library info; it is not in the datalayout). `calloc`,
`realloc` and `aligned_alloc` are not modelled. `tests/ub/fill-ub-lines.py`
now fills the line of a prefixed assertion too (`ASSERT NOHEAP UB ?`).

**Known difference with C, to revisit: `malloc(0)` is not distinct.**
C11 7.22.3p1: `malloc(0)` returns null, or behaves "as if the size were
some nonzero value" except that the pointer must not be used for access;
and each allocation is disjoint from any other object. So a non-null
`malloc(0)` must differ from every other live allocation. Ours need not:

- in the model a placed block of size 0 only has to be non-null and
  aligned (`key_ok m 0 align z` constrains no byte);
- in the executable it always equals the next allocation, since a block
  with no bytes does not advance the bump allocator. Checked:
  `malloc(0) == malloc(0)` and `malloc(0) == malloc(4)` are both true.

Only pointer comparison is affected. `free(malloc(0))` is defined, a
second `free` is UB and an access is UB, as C says; and `free` goes by
the record, so freeing the size-0 block leaves a real block at the same
address alone.

Fix considered, not done (on hold with the other `malloc` changes, by
decision of 2026-12-03): a size-0 heap block reserves one address until
it is freed. The model's free-address check would use `max size 1`; the
work is that "reserved" and "has a byte" are the same thing in the
memory map today. Cheaper alternative: `malloc(0)` always returns null,
which C allows but real allocators mostly do not do. Size-0 `alloca` is
a different question (LLVM does not promise distinct addresses there)
and would be left alone.

Test counts: 4038/4066 in the infinite model (the same 28 failures);
with `-finite`, 41 failures: the 39 from before and two new assertions
of `finite-p16.ll` that hold in the infinite model only.

### Whole-program progress

Done 2026-12-03, for every program: the tree the driver runs has no
reachable `Stuck`.

    interpreter_progress finite dl ss args prog :
      no_ghost_sched ss ->
      nostuck ch_none (fun _ => True) (interpreter finite dl ss args prog)

(`Theory/CTree/DenotationProgress.v`; axioms: only the standard ones the
development already uses.) It says nothing about productivity: see the
first point below.

**The predicate** (`Theory/CTree/NoStuck.v`, ctrees library only):
`nostuck ch Q t`. Following `t` along the answers `ch` gives to its
choices (`ch : forall Y, B Y -> option Y`), no `Stuck` node is reached,
every choice has an answer, every returned value satisfies `Q`. Events
may be answered by anything. Coinductive in every constructor, `Guard`
included.

- It is about nodes, not transitions: a tree of `Guard`s forever
  satisfies it, and strong bisimilarity equates that tree with `Stuck`.
  So `nostuck` is invariant under `≅` but not under `≃`, and it says
  nothing about productivity. This is why the fusion law (`≃`) is not
  used below: the folds are done one after the other with a rule each.
  A transition-based statement needs "divergence goes through `Step`"
  as well; not attempted.
- Why not `has_post`: it is defined by bisimulation with itself, so
  `Stuck` has every postcondition. Why not complete simulation
  (`Eq/CSSim.v`): same transition-based issue, and no fold lemmas.
- Rules: `nostuck_bind` (and `bind_chain`, the up-to version, by tower
  induction), `nostuck_iter`, `nostuck_interp_mrec`, `nostuck_mrec`,
  `nostuck_fold_ctree`, `nostuck_fold_state` (with a state invariant;
  the scheduler must return the answer `ch` gives).

**For Vellvm** (`Theory/CTree/ExecProgress.v`):

- `ch_draw`: the default value of the type, if any. `ch_model ss`: that,
  and `mem_answer ss`. `ch_none`: the executable has no choice left.
- `draw_value_nostuck`: the lifted `default_dvalue_draw_ok` (the lemma
  that was deferred), for every type.
- `nostuck_memM_model`: from `safe` (`MemoryProgress.v`), by induction;
  replaces the `≃` bridge of `MemoryExec.v` for this purpose.
- `handler_nostuck`: every handler of `interp_vellvm_h`, with the
  invariant "no ghost in the memory".
- `interp_intrinsics_nostuck`: the pure-intrinsics pass.
- `interp_mcfg_exec_nostuck`: for `no_ghost_sched ss`, a ghost-free
  state and `nostuck ch_draw Q t`, the tree `interp_mcfg_exec ss t s` is
  `nostuck ch_none`, ends ghost-free and in `Q`.
- `interpreter_gen_nostuck`: the same from the initial state, for the
  tree the driver runs, given `nostuck ch_draw` of `denote_gen ...`.

**The denotation** (`Theory/CTree/DenotationProgress.v`):
`denote_gen_nostuck`, that `denote_gen ...` is `nostuck ch_draw` when the
tree building the entry point's arguments is (`build_main_args` is).

- A tactic (`ns_auto`) does every definition that is a combination of
  `bind`, events, errors, pure computations (`EOU_to_ctree`), `map_monad`
  / `loop_monad` and `draw_value`: `denote_exp` (by `exp_ind`),
  `denote_instr`, `denote_terminator`, the attribute and bundle checks,
  global initialisation.
- By hand: `freeze` (nested fixpoints, by `dvalue_ind`); `withCall`
  (`nostuck_translate`); `denote_ocfg_map` (`nostuck_iterS`); `run_exc`
  (`nostuck_iter` with the invariant "the tree still to run is
  `nostuck`"); `denote_mcfg` (`nostuck_mrec`).
- The function table: `good_den f` (never stuck, whatever it is called
  with) holds of `denote_function df` and of the library functions;
  `good_table` of the table built from them (`ns_map_monad_post`,
  `good_table_of_list`).
- Added to `NoStuck.v`: `nostuck_iterS`, `nostuck_translate`.

**`freeze` at a type with no default value** (`void`, `label`, `token`,
`metadata`, `x86_mmx`, opaque, and the floating-point kinds other than
`float` and `double`) was the one leaf that could be stuck. Decided
2026-12-03: `draw_value` raises an error there, before drawing
("freeze: the type has no value to give to poison"). So the theorem
needs no hypothesis on the program. This changes the model: those types
have no acceptable value, so `freeze` there was "no behaviour" and is now
an error. The first six are ill-typed for `freeze` anyway; the
floating-point kinds are "unimplemented". Test:
`tests/ll/freeze-no-default.ll`. `draw_default` in `Handlers/Draw.v`
still writes `Stuck` for such a type, but no tree of the denotation asks
it.

### Refinement: the definition

Started 2026-12-03. Decided: a behaviour-set definition is the reference
and a simulation is the proof technique; source UB is a predicate on
events for now (it becomes the empty source angel when `AngelE` exists);
the first theorem to redo against it is infinite-to-finite.

In the ctrees library, `theories/Eq/WSim.v` (`4be2e19`, local; it is not
about LLVM). Target `t` over events `E`, source `s` over `F`;
parameters: a label relation `L` (the library's `lrel`), `oom` on target
events, `ub` on source events.

- **Observations** `obs`: a finite or infinite sequence of visible labels
  (`ask`, `rcv`, `val`), ending nowhere (`ONil`) or in silent divergence
  (`ODiv`). `has_obs o s`: `τ` steps are skipped; `ODiv` needs `τ` steps
  forever.
- **Reference**: `tref t s := forall o, has_obs o t -> matches o s`.
  `matches o s`: the source reaches `ub` after silent steps (then nothing
  more is asked), or follows `o` label by label up to `L`, an `oom` label
  of the target ending the obligation, and diverges if `o` does. With
  `L := Leq` and empty cuts this is weak trace inclusion with divergence.
- **Simulation** `wsim`: a silent target step is answered by one or more
  silent source steps (coinductive) or by none (inductive, so a diverging
  target forces the source to diverge); a visible step by `τ*` and a
  related visible step (no trailing `τ*`: the next challenge absorbs
  them); plus the two cuts. "The source reaches `ub`" is an answer to
  each challenge, not a separate constructor: transitivity finds the UB
  only after the challenge is known, and deciding it beforehand would
  need excluded middle.
- **Proved**: `wsim_tref` (soundness); `ssim_wsim` (strong simulation is a
  special case, so `interp_mcfg_exec_refines` carries over); a target with
  no transition refines everything; `Ret x` does not refine `Stuck`;
  `spinS` does not refine `Ret y`.
- Branch nodes are not transitions in the library (labels are `τ`, `ask`,
  `rcv`, `val`), so the labels of `MemB` need not match and demonic choice
  needs no rule. This closes the "Branch labels" question above.
- **Preorder** (one event signature): `wsim_refl`; `wsim_trans`, by a
  nested induction on the two stutter derivations. It needs the cuts to
  agree with `L`: `L` reflects `oom` and preserves `ub`, and no event is
  both. An event that is both breaks transitivity for real (`t ⊑ s`
  because `s` reaches it, `s ⊑ r` because `s` asks it).
- **`bind`**: `wsim_bindS` / `wsim_bind`, prefixes related at any `SS`
  on returned values, continuations pointwise on `SS`.
- Helpers: `wsim_taus_r` (the source may start earlier), `wsim_taus_l`.
- Not done: congruence for `iter` /
  `mrec`, monotonicity of `interp`, the Vellvm instance (`L` with
  "anything refines poison", `ub := UBE`, `oom := OOME`), then
  infinite-to-finite.

### Refinement and interpretation: two findings (2026-12-03)

Found while planning "`interp` is monotone for `wsim`". Both are now
resolved; see "What was done" at the end of this section.

**1. Answers of events need "for all related answers".** `wsim` (like
the library's `ssim`) treats the answer to an event as a transition:
for every target answer `x` there is *some* source answer `y` with
`Rrcv x y` and related continuations. A handler pair returns one
particular related pair `(x, y)`, for instance target load gives 5,
source load gives poison. The continuations must then be related at that
pair, which "for some `y`" does not give. So at a waiting (`Passive`)
state the clause has to be: some related `y` exists, and the
continuations are related for *every* `y` with `Rrcv x y` (the shape of
`rutt`). With `Rrcv` functional (equality, or the finite-to-infinite
injection) the two coincide, so `ssim_wsim` survives for such `L`.

**2. Interpretation is not monotone for a relation that is weak in
`Step`.** Counterexample:

    t = Vis e; Step; Vis e; Step; ...
    s = Vis f;       Vis f;       ...

`t ⊑ s` in `wsim`: each `Step` of `t` is one stutter, and the stutter
count starts again after each matched event. Interpret both with
handlers that return without a transition. `interp` puts a `Guard`, not
a `Step`, after a handled event, so the target becomes `(Guard; Step)^ω`,
which diverges silently, and the source becomes `Guard^ω`, which has no
transition. A diverging target does not refine that source.

The cause is general: a matched visible event counts as progress before
interpretation and is erased by it. `eutt` on itrees does not have the
problem because `interp` there leaves a `Tau` per event and `Tau` is
progress. Lockstep proofs (the same tree with two handlers, or
infinite-to-finite) are not affected.

Options:

1. A hypothesis: every infinite path of the source has infinitely many
   `Step`s. True of Vellvm denotations (every loop goes through `iterS`
   or a call), but it has to be defined and proved, like `nostuck`.
2. A stronger relation in which matched events do not reset the stutter
   count (three nested fixpoints). The handlers' own stutters still
   reset per call, so handlers would have to be lockstep.
3. A `Step` after every interpreted event (in Vellvm: wrap the handlers,
   `x <- h e σ;; Step (Ret x)`; no library change). Then every handled
   event is a silent transition on both sides, monotonicity holds with
   no side condition, and its proof has no recursion through
   continuations. Cost: one node per event at run time, and `≃` counts
   handled events.

**What was done (option 3, 2026-12-03).**

- *Answers.* `wsF` has a third clause for `rcv` labels: the source
  reaches `ub`, or it can receive a related answer and the
  continuations are related for every related answer. `wsim_vis` is
  unchanged. `wsim_refl`, `wsim_trans` and `ssim_wsim` now assume that
  `L` relates an answer to at most one answer (`L_fun`); the bind rule
  does not. A waiting source never reaches `ub`
  (`reaches_ub_passive`), so between two waiting states the clause is
  just the "for all" part.
- *The bind rule up to a relation.* `wsF_bind` is stated for
  `bind_clo R0` (a bind of related prefixes, or `R0`) with the
  continuations related by one step of the simulation. `wsim_bindS` is
  the instance `R0 := wsim`. This is what a coinductive proof needs
  when the continuation goes back to the coinduction hypothesis.
- *Small tools* (`Eq/WSim.v`): `sub a b` (b has all the transitions of
  a) with `wsF_sub_l`, `wsF_sub_r`, used for the guards interpretation
  adds, since `Seq` is `equ` and does not ignore a `Guard`; `ooms`, a
  target that can only run out of memory, with `wsF_ooms` and
  `ooms_bindS`.
- *The theorem* (`Interp/WSimInterp.v`, new): `stepping h` is
  `x <- h e σ;; Step (Ret x)`, and

      wsim L1 oom1 ub1 t s -> Rs σ σ' ->
      wsim L2 oom2 ub2 (interp_state (stepping h1) t σ)
                       (interp_state (stepping h2) s σ')

  given: related returns give related results (`RR L1`, `Rs` to
  `RR L2`); on `Rask L1`-related events and `Rs`-related states the
  handlers are in `wsim` at `L2` with result relation "`Rs` on states
  and `Rrcv L1` on answers"; the handler of an `oom1` event is `ooms
  oom2`; the handler of a `ub1` event reaches `ub2`. The two sides may
  have different events, states and branch types. The proof is one
  coinduction on "interpretations of related trees, possibly inside
  two related handlers", with an inversion lemma for the transitions of
  `interp_state (stepping h) t σ` (`trans_interp_stepping_inv`: a
  value of `t`, a step of `t`, or a transition of the handler of an
  event `t` asks). Only axiom: `eq_rect_eq`.
- *Vellvm.* Both interpretation passes take the step:
  `interp_intrinsics` and `stepping_h` in `InterpretationStack.v`
  (local definitions for now; to be replaced by the library's
  `stepping` once the pin is updated). The progress and refinement
  theorems for the executable semantics are adapted
  (`stepping_nostuck`, `exec_h`). Tests unchanged: 28/4068 and
  41/4068 failures. Run time on `make perf`: 52.8 s against 44.0 s
  before, about 20% (two passes, one node each per event). If that
  matters, the intrinsics pass could keep a `Guard`, at the price of a
  separate argument for that pass.

**To revisit: option 1 instead of the `Step` (noted 2026-12-03).**
Given the 20% run-time cost, we may later drop the `Step` per event and
take the productivity option: a hypothesis that every infinite path of
the source has infinitely many `Step`s, defined and proved for Vellvm
denotations like `nostuck` (every loop goes through `iterS` or a call).
What that would change: the handlers go back to plain `interp_state`
(undo `stepping_h` and the wrap in `interp_intrinsics`); the
monotonicity theorem gets the productivity hypothesis on the source and
a different proof, since a handled event is then no longer a transition
(the inversion lemma recurses through continuations, and the
divergence argument uses productivity instead of the handler's step).
The answer clause, the bind rule up to a relation, `sub` and `ooms` do
not depend on the choice and stay. Not decided; option 3 is what is
implemented.

*Recursion is the same question (added 2026-12-03).* `mrecS` puts a
`Step` at every call, as `stepping` puts one after every event, and it
will cost run time too: one node per call, expected to be much less
than the 20% of the handlers (a call already asks many events), not
measured. The productivity option covers it with the same hypothesis:
if the body of every call asks a visible event or takes a `Step`
before it can call again, `mrec` with its `Guard` is enough, and the
congruence is proved from that hypothesis on the bodies. For Vellvm
that should hold because a call pushes a frame; to check that the push
is unconditional. So one productivity argument would remove both sets
of `Step`s, and the two should be revisited together. For now the
`Step` versions are kept: `stepping` in the handlers, `mrecS` for
`denote_mcfg`.

*The switch (done 2026-12-03).* `denote_mcfg` already took a `Step` at
every internal call, inside the body of the call. With `mrecS` that
`Step` is removed, so an internal call costs what it did; only an
external call takes one more. Measured: `make perf` totals 50.3 s,
against 52.8 s before (no cost, within noise); both test suites are
unchanged (28 and 41 failures of 4068). The handlers now use the
library's `stepping` and `stepping1`; the progress theory has
`nostuck_interp_mrecS`/`nostuck_mrecS`. The opam pin is at ctrees
`2bf3a67`.

**Angelic events (2026-12-03).** Added now, before anything else is
built on `wsim`, because a source-side angelic choice changes what the
source's answer to a target step is: not a path of silent steps but a
tree, one branch per answer. `WSim.v` and `WSimInterp.v` are rewritten
for it (ctrees, uncommitted at the time of writing).

- *Representation.* Angels are events picked out by predicates, `angt`
  on the target's events and `angs` on the source's, like `oom` and
  `ub`. PR #43 uses branch nodes; merging is for later.
- *Runs.* `srun ang P b s`: by silent steps, and under every answer to
  its angelic events, `s` reaches states in `P`. The boolean says
  whether a step was taken. An angelic event counts as a step, so an
  infinite sequence of angelic choices is progress.
- *The definition.* Each target step is answered by one `srun` of the
  source, and the clause says where it may end: at a state that can ask
  `ub`; for a silent step, at a related state if the source moved, or
  at a state where the simulation continues inductively (the stutter);
  for a visible step, at a state with a related visible step that is
  not angelic. A target angelic event is answered like a silent step,
  for one answer chosen after the source's run: source angels first and
  "for all", target angels "there exists". An angelic event is never
  matched as a visible step. The stutter now sits at the leaves of the
  run, so `wsF` is a nested inductive with its own induction principle
  (`wsF_ind'`).
- *What holds.* Reflexivity; transitivity (hypotheses as before, plus
  "a `ub` event is not angelic"); the bind rule, also up to a relation;
  `wsim_interp_state`, where the interpreted events are not angelic and
  the remaining ones may be, so handlers may ask angelic events.
  Without angelic events: soundness for `tref`, and `ssim` is included.
  Only axiom: `eq_rect_eq`.
- *Not done.* A reference definition with angels (a behaviour is then
  not a trace). No direct proof that with no angelic events the new
  definition equals the old one; soundness for `tref` in that case is
  the check we have. The `oom` cut does not apply to an angelic target
  event. Empty answer type: a source angelic event with no answer is
  refined by everything (the angel has failed), as in PR #43.
- *For Vellvm.* The plan is unchanged: `AngelE` is an event of the
  bottom signature, asked by the memory handler at `inttoptr`. That is
  the case the interpretation theorem covers.

#### Proof rules, loops and recursion (2026-12-03)

In the ctrees library, not yet in the opam pin (`Eq/WSim.v`,
`Interp/WSimInterp.v`, `Interp/WSimRec.v`). Only axiom: `eq_rect_eq`.

- *Proof rules* (`Section Rules`): `wsim_ret`, `wsim_step`,
  `wsim_step_l`/`_r` (a step on one side only), `wsim_guard_l`/`_r`,
  `wsim_br_l` (all branches of the target) and `wsim_br_r` (one of the
  source), `wsim_event`, `wsim_oom`, `wsim_ub_vis`, `wsim_ang_l`/`_r`.
  `wsim_bindS_gen` is the bind rule with continuations related up to
  the bind closure; it is what loops need.
- *Plain `interp`*: `wsim_interp`, for handlers wrapped by `stepping1`.
  It is `wsim_interp_state` at the state `unit`.
- *Loops.* `iter` has a `Guard` on its back edge and is **not**
  monotone: a body that steps and a body that does not are related, and
  their loops are a silent divergence and a tree with no transition.
  `iterS` (a `Step` on the back edge) is monotone: `wsim_iterS`.
- *Recursion.* `interp_mrec` has a `Guard` at each call and fails for
  the same reason. `interp_mrecS`/`mrecS` (new, `WSimRec.v`) take a
  `Step` at each call, and are monotone: `wsim_interp_mrecS`, and
  `wsim_mrecS` for the usual case where the label relation is a sum of
  a relation on calls and one on the other events. Bodies of related
  calls must be related, with answers related by the call relation.
  The events of the trees are not angelic there: recursion is tied
  before interpretation, where angels appear.

Consequences for Vellvm, not done yet:

- `denote_mcfg` used `mrec`; it now uses `mrecS` (done, see the option
  1 note above), as the congruence for `wsim` needs.
  The block loop already steps (`iterS`). `run_exc` is an `iter`, but
  one that follows the structure of its argument and keeps its steps;
  it needs its own lemma, in the style of `wsim_interp_mrecS`.
- `stepping_h` and the wrapper in `Handlers/Intrinsics.v` are the
  library's `stepping` and `stepping1` (done).
- The finite and infinite models differ by their `Params`, so
  infinite-to-finite relates two *different* denotations: it needs the
  congruence rules over the whole denotation (bind, `iterS`, `mrecS`,
  the event rules), then `wsim_interp` and `wsim_interp_state`.
- Removing an unused `alloca` is not an instance of
  `wsim_interp_state`: before interpretation the source has one more
  visible event than the target. It needs a relation stated after the
  memory events are interpreted, or a level-1 relation that lets an
  event be matched by nothing. Open.

#### The Vellvm instance, within one model (2026-12-03)

`Theory/CTree/InterpRefinement.v` and `Theory/CTree/CatchRefinement.v`.

- *The cuts.* `ub` is the `UBE` summand and `oom` the `OOME` summand, at
  each of the three signatures: `oom_cfg`/`ub_cfg` (`CFGEtop`, with
  calls), `oom_top`/`ub_top` (`MCFGEtop`), `oom_bot`/`ub_bot`
  (`MCFGEbot`). `FailureE` is an ordinary event.
- *The relations.* `refine_cfg RR`, `refine_top RR`, `refine_bot RR`:
  `wsim` with events and answers related by equality (`Lvrel`), returned
  values by `RR`, no angelic event. Source and target are in one model
  (one `Params`).
- *Monotonicity, bottom up.*
  - `run_exc_mono`: from `wsim_catch_ev`, the congruence of a generic
    `catch_ev sel` of which `run_exc` is an instance (proof in the
    style of `WSimRec.v`; the file has nothing about LLVM and is to
    move to the library).
  - `denote_mcfg_mono`: two tables of functions that define the same
    addresses with related bodies (`table_refine`) give related
    programs. Instance of `wsim_interp_mrecS`.
  - `interp_mcfg_mono`: both interpretation passes, from the same
    state; instances of `wsim_interp` and `wsim_interp_state`. The
    result relation is `res_rel RR`: the same final state and `RR` on
    the value.
  - `model_mono`: the composition. A refinement of the functions is a
    refinement of the models.
- *What it does not give yet.*
  - The states are equal and the events are related by equality, so a
    transformation that changes the memory events (removing an
    `alloca`, a dead store) is not an instance; that needs a relation
    on states in the second pass and is where ghosts come in.
  - "Anything refines poison" needs a relation on answers other than
    equality.
  - `fd_refine` asks for related bodies with equal results; nothing is
    proved yet about `denote_function` from a refinement of `cfg`s
    (bind, `run_exc_mono`, `iterS` for the blocks).
  - Infinite-to-finite: two `Params`, so a heterogeneous version of all
    of the above, with the relation between the values of the two
    models.
- A few lemmas in `InterpRefinement.v` (`Section Generic`:
  `wsim_Lvrel_refl`, `ooms_vis`, `reaches_ub_vis`, `wsim_RR_mono`) are
  not about LLVM IR either and are to move with `CatchRefinement.v`.

#### First examples (2026-12-03)

`Theory/CTree/RefinementExamples.v`, on top of two more general lemmas
in `InterpRefinement.v`: `denote_function_mono` (same prototype and
parameters, related bodies) and `table_refine_of_list`.

- *A removed jump.* Source: block `a` ends with `br b`, and `b` only
  returns. Target: `a` returns. Stated for any phis and code in `a` and
  any returned expression. Proved in both directions (`jump_removed`,
  `jump_added`), then for the two functions (`fn_jump_removed`), then
  for the models of two programs that differ by that function
  (`model_jump_removed`). This is the case the relation is weak for: a
  jump is a `Step`.
- *UB in the source.* A cfg whose entry block is `unreachable` is
  refined by every tree (`unreachable_refined`), by the `ub` cut.
- *How the proofs go.* Bring both denotations to a normal form with the
  monad laws (`norm`: `bind_bind`, `bind_ret_l`, `bind_step` under
  `setoid_rewrite`, and one unfolding lemma for the block loop), as
  equations up to `equ`; transport along them with `wsim_Seq_l`/`_r`;
  then the rules: `wsim_bind` with reflexivity on the common prefix,
  `wsim_step_l`/`_r` for the jump. About ten lines per theorem once
  the equations are there. `wsim` is not a `Proper` relation for
  `equ`, so one cannot rewrite under it; that instance is worth
  adding.
- *What the examples show about the definition.*
  - At the level of the denotation every memory, local and global
    event is visible. So the UB cut only applies when the source
    reaches UB by silent steps: `store; unreachable` is not refined by
    an arbitrary target there, though it would be after
    interpretation. Refinement before interpretation is the stricter
    one, and `model_mono` only goes down. Transformations that need UB
    to "travel back" over a store have to be proved after
    interpretation, or with a relation on events.
  - Renaming a local, or reordering two independent instructions, is
    not an instance either, for the same reason: `LocalWrite` events
    are compared by equality.
  - No negative example is proved in Vellvm; the library has
    `ret_not_tref_stuck` and `spinS_not_tref_ret`.

#### Infinite to finite, the frame (2026-12-03)

`Theory/CTree/I2FRelations.v`. The old development
(`Theory/I2F/*.v`, 8.5k lines on itrees with `ruttc`, no longer built)
is the guide; this is its `Refinement.v` redone for `wsim`.

- *Models.* `PInf := ParamsInfinite dl`, `PFin := ParamsFinite dl`, one
  data layout. The finite tree is the target, the infinite one the
  source: `wsim L oom ub fin inf`, with `oom` the `OOME` of the finite
  side and `ub` the `UBE` of the infinite side.
- *Values.* `I2F_Iptr`, `I2F_Addr`, `I2F_memory_bit`, `I2F_dvalue_bv`,
  `I2F_dvalue_base`, `I2F_dvalue`, as before (source first);
  `F2I_dvalue` and friends are the same, target first.
- *Events.* Per family `ask_X` (the same question on related values)
  and `ans_X` (related answers), written as plain matches; glued with
  the library's `sum_ask`/`sum_rcv` into `ask_top`/`ans_top`,
  `ask_bot`/`ans_bot`, and the label relations `L_cfg`, `L_top`,
  `L_bot`. `Draw` is a branch now, so it has no relation.
- *Refinements.* `F2I_cfg RR`, `F2I_top RR`, `F2I_bot RR`.
- *Proved* (instances of the library theorems, which were stated for
  two signatures from the start):
  - `F2I_interp_mrecS`: related bodies for related calls give related
    unfoldings;
  - `F2I_run_exc`;
  - `F2I_interp_intrinsics`, `F2I_interp_state`, `F2I_interp_mcfg`:
    the two passes, *given* that the handlers are related
    (`F2I_intrinsics_handlers`, `F2I_state_handlers`, the latter for a
    relation `Rs` on the fused states that is still a parameter).
- *What is left is the content of the old files.* In order:
  1. the denotation: `F2I_cfg` between the two denotations of one
     program (old `I2F_exp.v`, `I2F_attributes.v`,
     `I2F_denotation.v`); needs the lemmas on values (related
     arithmetic, conversions, `ptr_to_int`), then bind, `iterS`,
     `F2I_run_exc`, `F2I_interp_mrecS`;
  2. `Rs` and `F2I_state_handlers` (old `I2F_memS.v`, `I2F_memory.v`,
     `I2F_interp.v`): the memory model in the two models. The handler
     now makes demonic choices of addresses: the finite one chooses
     among fewer, which is the easy direction, and fails where the
     infinite one does not, which is the `oom` cut;
  3. `F2I_intrinsics_handlers`;
  4. the top level (old `I2F_toplevel.v`).
  Events that pass through a handler unchanged need, for every answer
  of the target, a related answer of the source: "every finite value
  is the image of an infinite one", a lemma on `I2F_dvalue` to prove
  first.

#### Infinite to finite, first facts and the control skeleton (2026-12-03)

- `Theory/CTree/I2FBasics.v`:
  - `I2F_dvalue_total`: every finite value is related to an infinite
    one (address `i` to `unsigned i`), through the levels of the value
    type. This is what an event that both sides ask needs for its
    answers.
  - `F2I_EOU RR`: pure computations, target first; they agree on a
    value and on an error, the source may be UB, the target may be OOM.
  - Rules at the signature of the denotation: `F2I_cfg_ret`, `_bind`,
    `_step`, `_vis`, `_trigger`, and `F2I_cfg_lift` (a related pair of
    pure computations embeds as related trees; this is where the two
    cuts are used).
- `Theory/CTree/I2FDenotation.v`, top down, each from its parts:
  `F2I_denote_code` (from the instructions), `F2I_denote_block` (from
  phis, code, terminator), `F2I_denote_ocfg_map` (the loop of the
  jumps, by `wsim_iterS`), `F2I_denote_cfg_map`.
- The leaves are where the old `I2F_exp.v` lemmas on values go; its
  `EOU`-level statements should carry over with `I2F_EOU` flipped to
  `F2I_EOU`.
- A practical point: the layout `dl` is an implicit argument of the
  relations when applied and explicit when not (`@F2I_dvalue dl`).

#### Infinite to finite, functions and the knot (2026-12-03)

In `Theory/CTree/I2FDenotation.v`:

- `F2I_event` (tactic `f2i_event`): one event on each side, related
  asks, an answer for every answer of the target.
- The call frame: `F2I_pop_call_frame`; `F2I_push_call_frame`, from
  `F2I_combine` (the parameters bound to related arguments) and the
  events `MemPush`, `StackPush`, the `alloca` and `store` of the
  variadic arguments.
- `F2I_denote_function`: a definition denotes related functions
  (`F2I_fd`: related arguments, results related by `F2I_exc_dvalue`),
  from its blocks. It uses `F2I_run_exc` and `F2I_denote_cfg_map`.
- `F2I_check_callee` (related function values are both null, both
  poison or neither; an address and its `unsigned` have the same
  `ptr_to_int`), `F2I_lookup_defn`, `F2I_table`, `F2I_table_of_list`,
  `F2I_call_body` (an external call is one event on each side).
- `F2I_denote_mcfg`, by `F2I_interp_mrecS`; `F2I_model` puts it under
  `F2I_interp_mcfg`.

What is still assumed, as named propositions in the statements:

- `F2I_canonicalize`: `canonicalize_agg` on related fields.
- `F2I_args_attrs`, `F2I_call_return`: the attributes on arguments
  and on the result.
- the blocks (`denote_block` for every block and predecessor), that
  is, the leaves.
- `F2I_intrinsics_handlers`, `F2I_state_handlers` with the relation
  `Rs` on states.

#### Infinite to finite, the leaves (2026-12-03)

- `Theory/CTree/I2FValues.v` (3.2k lines): the pure facts, in `EOU`,
  ported from `Theory/I2F/I2F_exp.v` and the pure part of
  `Refinement.v`. Source first (`I2F_EOU`), as before; `F2I_EOU_of`
  turns one into the other. The old proofs had drifted in four ways,
  each with one fix:
  - the finite address width is `ptr_index_bits dl`, not 64 (kept
    folded with `Arguments ptr_index_bits : simpl never`);
  - `max_preferred_dtyp_alignment` is `struct_alignment`, and
    `preferred_alignment` is `abi_alignment`;
  - `prod_rel` is itree's (the list library uses it);
  - `eq` must be `Logic.eq` (`Integers.eq` is in scope).
  `Theory/MemoryBytesFacts.v` builds again with the two renamings.
- `I2FAttributes.v`: the pure checks of attributes and metadata,
  ported from `I2F_attributes.v`, plus `assert_access_alignment` and
  `select_switch`.
- `I2FExp.v`: rules at the signature of expressions (`F2I_top_ret`,
  `_bind`, `_vis`, `_event`, `_lift`, `_raise`, `_map_monad`),
  `F2I_convert`, and `F2I_denote_exp` by induction on the expression.
- `I2FInstr.v`: the checks that read memory, `apply_attrs`,
  `F2I_apply_args_attrs`, `F2I_check_call_return`, operand bundles,
  call arguments, `F2I_denote_instr`, `F2I_denote_terminator`,
  `F2I_denote_phis`; then `F2I_denote_block_all` and
  `F2I_denote_function_all`: every definition denotes related
  functions.
- `F2I_withCall` (in `I2FRelations.v`): `withCall` (a `translate`)
  preserves the refinement. It is an instance of `wsim_translate`, new
  in the ctrees library (`Interp/WSimTranslate.v`): the transitions of
  a translated tree are those of the tree, renamed (`trans_tr`,
  `trans_tr_inv`), so `translate` is monotone for `wsim` when the
  relation on the renamed events is the one on the events (in both
  directions for the answers).
- `I2FFreeze.v`: `F2I_freeze_all`, the fact that `I2FExp.v` takes as
  the hypothesis `F2I_freeze`. `freeze` branches (`DrawB`):
  - the branch on both sides (`F2I_draw_value`): for each value the
    target draws (`wsim_br_l`), either it fails `draw_ok` and the
    target is stuck, or the source draws a related value
    (`F2I_dvalue_total`, `wsim_br_r`), which passes `draw_ok`;
  - `draw_ok` on related values (`I2F_draw_ok`): canonical form is the
    same on both sides (`I2F_dvalue_is_canonical`; related pointers
    are equal together, `I2F_Addr_eq`), and a finite value without
    provenance is related to an infinite one without
    (`I2F_dvalue_no_provenance`);
  - both sides test the default value of the type in the same way
    (`default_dvalue_plain`: it is a value or an error in every
    model);
  - the two loops of `freeze` are named (`freeze_fields`,
    `freeze_elts`), with unfolding equations that hold by conversion.
- So `F2I_denote_function_all` has no hypothesis left: every
  definition denotes related functions.
- `Print Assumptions F2I_denote_function_all`: no admitted fact; the
  axioms are the usual ones of the development.
- The old `Theory/I2F/*.v` files on interaction trees are now
  superseded up to `I2F_denotation.v`; `I2F_memory.v`, `I2F_memS.v`,
  `I2F_interp.v`, `I2F_toplevel.v` are the guide for the handlers.

#### Infinite to finite, the handlers and the program (2026-12-03)

The theorem: `F2I_model_gen` (`Theory/CTree/I2FTopLevel.v`). For every
program, entry point and related argument generators, the model in the
finite memory refines the model in the infinite one, with related final
states and results:

    F2I_top F2I_targs arg_gen arg_gen' ->
    F2I_bot (res_rel2 F2I_FusedS F2I_dvalue)
      (model_gen (Pa := PFin dl) ret_typ entry arg_gen prog)
      (model_gen (Pa := PInf dl) ret_typ entry arg_gen' prog)

`F2I_model_main` is the instance from `main` with the arguments of the
command line. `Print Assumptions`: no hypothesis, the usual axioms.
It is about the model (`interp_mcfg`, the choices kept), not about the
executable semantics (`interp_mcfg_exec`).

The pieces, in the order of the files:

- `I2FMemS.v`: `I2F_memS RS RR`, the relation on computations of the
  memory monad (source first), ported from `I2F_memS.v`. One new
  constructor: a target that is stuck is related to anything
  (`I2F_Mstuck_r`).
- `I2FMemory.v`: the memory model, ported from `I2F_memory.v`.
  `I2F_State` now also says that the allocation records are equal.
  Ends with `I2F_handle_memoryM` and `I2F_handle_intrinsicM`: for
  related events, related computations, at the answer relations of
  `I2FRelations.v`.
- `I2FInterp.v`:
  - `F2I_memM_model`: related computations give related trees. At a
    choice the target branches first (`wsim_br_l`) and the source takes
    the same value (`wsim_br_r`). That value is allowed in the source
    because the two memories have the same addresses (`I2F_key_ok`),
    every address is one of the infinite model (`addr_ok_inf`,
    `I2F_place_ok`), and the provenances are equal.
  - `I2F_FusedS` (`F2I_FusedS`, target first): related memory states,
    related frames (variables, pending exception, equal location),
    related stacks and globals.
  - one lemma per family: `F2I_fused_global`, `_local`, `_stack`,
    `_memory`, `_intrinsic`, `_trigger`; together
    `F2I_state_handlers_all`.
  - tactics `norm_l` / `norm_r`: simplify the binds at the head of one
    side (through `wsim_Seq_l` / `_r`, since `wsim` has no `Proper`
    instance for `equ`). They name the library's lemmas as
    `Equ.bind_bind` etc.: the bare names resolve to the monad laws.
- `I2FIntrinsics.v`: the pass of the intrinsics, ported from the first
  part of `I2F_interp.v`; `F2I_intrinsics_handlers_all`. `ans_top_total`:
  every answer to the target is related to an answer to the source.
- `I2FTopLevel.v`: the initial state, the global environment, the
  arguments of `main`, the table of functions, the library functions,
  `F2I_denote_vellvm`, and the theorem.

Two things that were not a transcription:

- Two `sum_rel` are in scope in these files: itree's inductive one and
  the library's, which computes. `F2I_exc_dvalue` is the second; a
  statement that means it must say `CTree.Utils.Utils.sum_rel`.
- The loop of `puts` is a `CTree.iter` (`Guard` between iterations),
  and `wsim_iterS` does not apply. New in the ctrees library
  (`Eq/WSim.v`, local commit `4074a9d`): `wsim_iter_event`. The loops
  of two bodies are related when, from related states, the bodies
  either are related with no way to go on (`ib_end`: the result
  relation is `sum_rel (fun _ _ => False) Rb`), or both ask related
  events and are related afterwards (`ib_event`). So no iteration is
  silent. The proof reuses `bind_clo` and `wsF_bind` of the bind rule;
  `wsF_event` is the event rule as one step of the simulation.
  In Vellvm, `F2I_i8_shape` puts `i8_str_index` in that form: its pure
  prefix fails, or it reaches the `Load`.

The old `Theory/I2F/*.v` files are now all superseded; they and
`Utils/rutt_cutoff.v` can be removed.

Within one model, still open: a relation on events and states for the
second pass, so that local and memory events need not match one for
one (dead stores, unused allocas).

### The `feat/angelic` pull request (ctrees #43), read 2026-12-03

`theories/Eq/ADSim.v`, one commit on top of `f080dd9`. No admits.

- Angelic choice is a **branch node**, not an event: the branching
  signature is split as `Dem +' Ang`. `provenance.md` 6.1 sketched a
  `Vis` event instead.
- One transition predicate `atrans s P`: some resolution of the demonic
  choices of `s` makes every resolution of its angelic choices take a
  transition in `P`. `trans` is the instance with `Ang := void1`.
- `adsim L t s` (same orientation as `ssim`): target angel, prover
  picks; source angel, for all. The table of `provenance.md` 6.2.
- UB needs no rule: the empty angelic branch is refined by everything,
  and refines only a source that is itself inevitably empty-angelic.
  `Stuck` (no `atrans`) refines everything.
- Proved: preorder, up-to `equ`, `bind`, the proof rules and inversions,
  `adsim_ssim` (it is `ssim` when there is no angel).
- It is **strong**: one transition against one. Nothing weak, no
  divergence clause, no `interp` / `iter` / `mrec` lemmas, no OOM cut,
  no reference definition.

Relation to `WSim.v`: complementary. `WSim` has what `ADSim` lacks (weak
in `Step`, divergence, the OOM cut, a reference definition) and lacks
the angel; its `ub` predicate is the empty source angel written as a
cut. The relation we want in the end is a weak, divergence-sensitive
`adsim` with an OOM cut.

Hazard: with the angel as a branch node, `≃` and `≲` read it as demonic,
so `Br` over an empty angelic type is `≃ Stuck`: UB and "no behaviour"
are identified by strong bisimilarity. The pull request says so (no
up-to-`sbisim`). Our equational theory is up to `≃`, and ghosts rely on
`Stuck` and UB being different. While UB is an event (as now), `≃` keeps
them apart.

### The first port: this branch stops here (2026-12-07)

Decided 2026-12-07: `ctrees` is the port and nothing more. It ends with
the infinite-to-finite proof; exposed provenance and the angel, derived
provenance, and the value relation are not on it.

- `provenance` (local): exposed provenance, the scheduler with
  candidates, UB as the empty angel, derived provenance stages 0 to 4.
- `value-refinement` (local, on top of `provenance` for now): the value
  relation V0 and V1. It does not need provenance and is to be rebased
  onto this branch.

What the port has: the semantics on ctrees; refinement (`wsim`, in the
ctrees library); progress of every program (`interpreter_progress`);
the denotation and the model monotone; infinite to finite; and **the
interpreter refines the model**, `interpreter_gen_refines`
(`ExecRefinement.v`): a strong simulation, one line from
`interp_mcfg_exec_refines`, with no angel since no choice here is
angelic.

Checked 2026-12-07 at this state against the ctrees library at
`5d8361a`: builds; tests 4040 of 4068 (the 28 known failures).

Also 2026-12-07: the proofs on interaction trees in `Theory/I2F` are
removed, and the ported ones moved there from `Theory/CTree`
(`Theory/I2F/I2F*.v`; older sections of these notes still say
`Theory/CTree/I2F*.v`). The directories of `Theory` are to be named for
what is proved about VIR, not for the library used. New:
`F2I_interpreter_gen` and `F2I_interpreter_main` (`I2FTopLevel.v`), the
finite interpreter refines the infinite model, by `ssim_wsim_trans`.
The build now has no error. The statement of the old development that
is not here: the finite interpreter against the infinite *interpreter*;
it would need "resolving the choices by related schedulers preserves
`wsim`", and is not planned.

`Theory/CTree` is gone (2026-12-07). To the ctrees library (`6895441`,
local): `IterS.v` as `Eq/IterSFacts.v`, `HasPost.v` as `Eq/HasPost.v`,
`NoStuck.v` as `Interp/NoStuck.v`, `CatchRefinement.v` as
`Interp/WSimCatch.v`; `has_post_trigger_cast` stays here, in
`Utils/CTreeUtil.v`. `Theory/Refinement`: `InterpRefinement.v`,
`ExecRefinement.v`, `MemoryExec.v`, `RefinementExamples.v`.
`Theory/Progress`: `MemoryProgress.v`, `DenotationProgress.v`,
`ExecProgress.v`. Older sections of these notes use the old paths.

Left before it is a release: push the ten local commits of the ctrees
library (`WSim` and the four files above); a list of what differs from `main` beyond the port (`malloc` may return
null or a ghost, placement may fail, sizes from the datalayout,
`freeze`).

### Where to pick up (2026-12-02)

State when paused. vellvm `ctrees`: committed through
`interp_mcfg_exec_fold` (`ExecRefinement.v`) and
`notes/ghost-allocations.md`. ctrees
`rocq9.3`: `f080dd9` (fusion of folds), local. Nothing pushed in vellvm.
`f080dd9` is on `origin` of ctrees (seen 2026-12-03); the `WSim.v`
commits are local.

Immediate goal, reached 2026-12-03: the whole-program progress theorem
(`interpreter_progress`, see "Whole-program progress"). Uncommitted at
that point: the `malloc` change, `NoStuck.v`, `ExecProgress.v`,
`DenotationProgress.v`, the `freeze` change. Left:

1. Decide when to push ctrees `f080dd9`; vellvm depends on it.
2. Done: `freeze` at a type with no default is an error in the
   denotation.
3. Done: `nostuck ch_draw` of the denotation, and `interpreter_progress`.
4. Move `Theory/CTree/NoStuck.v` to the ctrees library (it depends on
   nothing else), once it has stopped changing.

Then: back to the definition of refinement ("Refinement: decisions and
open questions", "Allocation failure and ghost allocations"). Open
there:

- the relation itself (lockstep infinite-to-finite; within one model at
  each level), and what replaces `ruttc` and `Theory/I2F/*`;
- finite GEP below address 0: wraps, or stays OOM;
- infinite `ptrtoint` ignores the pointer width;
- whether zero-size stack objects are always placed.

On hold by decision, not to be picked up unasked: the static pass for
initially dead allocas (`store.ll`); `AngelE` / `Cexposed_prov` (with the
provenance work); further changes to `malloc`, including the `malloc(0)`
distinctness difference with C recorded under "Heap allocation".

### What is left

- `Utils/rutt_cutoff.v` and `Theory/I2F/*` do not build and come after
  everything else in `_RocqProject`, so a plain `make` fails there. They
  are not to be ported as they are: see "Refinement: decisions and open
  questions". `Utils/Tactics.v`, `Utils/RelationsUtil.v` and the
  `map_monad_itree` section of `Utils/ListUtil.v` are itree-only and
  untouched.
- Angelic choice for `Cexposed_prov`, with the provenance work.
- The runtime message "ILL-FORMED itree ERROR" in `Denotation.v` was left
  alone.
- `ITreeDefinition.ml` is still extracted (something in the closure still
  uses itrees); harmless.

## What the library gives us

- **Tree type.** `ctree E B R` has constructors `Ret`, `Stuck`, `Step`,
  `Guard`, `Vis` and `Br`. `CTree.iter` guards with `Guard` (silent);
  `CTree.iterS` guards with `Step` (an observable τ). The `MonadIter`
  instance is `CTree.iter`.
- **Interpretation.** `Interp/Fold.v` defines `fold h g`, `interp h` (events
  only; branches re-emitted through `MonadBr`), `refine g` (branches only;
  events re-emitted through `MonadTrigger`) and `translate`.
  `Interp/FoldStateT.v` has `fold_state`, `interp_state`, `refine_state`.
- **Goal 2 is already supported.** `Interp/Refine.v` proves
  `refine h t ≲ t` whenever `forall c, h c ≲ branch c`
  (`refine_ctree_ssim`), and the stateful analogue `refine_state_ssim`. The
  executable semantics is `refine` applied to the model with a scheduler.
- **`mrec` is missing.** The installed `rocq9.3` branch has no `mrec`,
  `interp_mrec` or `rec`. The ctrees repo has `origin/mrec` (2025-11-25, one
  commit, "most of a port of ITrees mrec to CTrees") adding
  `Interp/Recursion.v` and `Interp/RecursionFacts.v`; the latter has two
  `Admitted` (`unfold_interp_mrec_h`, `rec_as_interp`). It branches from a
  2025-11-14 base, so it needs rebasing onto `rocq9.3`.
- **Names.** `CTree.v` re-exports ITree's `Basics`, `Subevent` and `Sum`, so
  `+'`, `-<`, `~>` and `subevent` are unchanged. `Ret`, `Vis`, `observe`,
  `trigger`, `translate`, `interp`, `RetF`, `VisF` clash if both libraries
  are imported in one file.
- **Universes.** (Update) Fixed in the library; nothing in it unsets
  universe checking any more.
- **Embedding.** `Interp/ITree.v` has
  `embed : itree (C +' E) ~> ctree E (B01 +' C)`, which turns a chosen
  family of events into `brS` nodes (see "Alternative" below).

## Changes in `Denotation.v`

Most of the file is do-notation over smart constructors (`gread`, `lread`,
`lwrite`, `load`, `store`, `alloca`, `call`, `intrinsic`, `raise`, `raiseUB`,
`raiseLLVM`, `stack_*`, `convert`, `freeze`, `apply_attrs`,
`check_call_return`, `lift`, …) and monad-generic combinators (`map_monad`,
`loop_monad`). It ports unchanged once those are retargeted in the files
listed in the next section. The real changes are:

| Lines | Item | Change |
|---|---|---|
| 7–10 | Imports | Swap to `CTree`. `Interp.Recursion` has no installed counterpart. `Events.Exception` looks unused apart from a comment (not checked by compiling). (Update: `Interp.Recursion` is now installed; `Events.Exception` was indeed unused.) |
| 96 | `lift := EOU_to_itree` | Rename to a ctree version. |
| 381–383 | `OP_Freeze` → `freeze` | The only nondeterministic point reachable from this file. The change is in `Operations/Freeze.v`: the two `draw` calls (poison, and per-bit freezing of a mixed byte) become `Br` nodes. |
| 387 | `denote_closed_exp` | The `Ret v` match still works (`Ret` is `go (RetF x)` in both libraries). No other use of it was found in `src/rocq`. |
| 393 | `withCall := translate inr1` (defined in `LLVMEvents.v`) | Use the ctree `translate`. |
| 876 | `denote_ocfg_map` uses `ITree.iter` | `CTree.iter` or `CTree.iterS` (decision 3). |
| 920 | `exc_of_event` | If `DrawE` leaves the event signature, `LLVMExcE` becomes the 8th summand of `CFGEtop`: drop one `inr1`. |
| 926 | `run_exc` | Matches on `RetF`/`TauF`/`VisF`; needs six cases. `Br` passes through (`Br c (fun x => Ret (inl (k x)))`), `Stuck` stays `Stuck`, and `Guard`/`Step` replace `Tau`. |
| 960 | `pop_call_frame : itree E unit` | Type annotation only. |
| 1030 | `denote_mcfg` uses `mrec` | Blocked until `mrec` exists for ctrees (decision 4). |

The header comment and section comments also describe the semantics as
itree-based and need rewording.

## Decisions to make first

1. **Branch signature for `freeze`.** Recommendation:
   `DrawB (dt : dtyp) : DrawB dvalue` with a plain `br`, followed by `Stuck`
   on any value that is ill-typed, non-canonical, or contains poison. The
   alternative is a branch over a sigma type of well-typed values, which is
   harder to extract and to schedule. Either way, the scheduler's proof
   obligation is that `default_dvalue_of_dtyp` passes the filter.
   `dvalue_is_canonical` (a boolean, used by the test harness) is a
   candidate for the filter; whether it rejects poison was not checked.
   Sub-question: `br` (silent) or `brS` (choice followed by a `Step`);
   `internalize` uses `brS`.
2. **Where `B` is fixed.** Recommendation: `freeze` polymorphic in `B` with
   `DrawB -< B`, and `CFGtop := ctree CFGEtop DrawB`. The `interp`
   congruence lemmas are stated with `B -< C`, so the memory handler can
   widen `B` later for `Cnext_key` and `Cfresh_prov`.
3. **`Guard` or `Step` for block jumps.** Recommendation: `Guard`, the
   library's `MonadIter` default, which keeps jumps invisible to strong
   bisimulation. The catch is the one recorded in the 2026-10-08 meeting
   notes: `Guard^ω ≲ t` for every `t`, so termination sensitivity has to
   come from the refinement chosen later. With `Step`, each jump is an
   observable τ, and block-merging transformations are no longer strongly
   bisimilar.
4. **Where `mrec` lives.** Recommendation: rebase `Recursion.v` from
   `origin/mrec` onto `rocq9.3` (definitions only) and re-pin. The two
   admitted facts can wait until the theory is ported. The fallback is a
   local `interp_mrec` in Vellvm (about fifteen lines).

### Alternative: keep the denotation on itrees

`vellvm-optimization.md` (requirement 4 of "Requirements on the ctrees
refactor") prefers a deterministic denotation that stays on itrees, so that
proofs at the levels with no nondeterminism can use the existing `ruttc`.
`embed` would turn `DrawE` into a choice with almost no change to
`Denotation.v`. A middle route keeps `DrawE` as an event in a ctree
denotation and applies `internalize` afterwards. This plan is for the native
port; the alternative is recorded in case that preference still holds.

## Files that must change before `Denotation.v` compiles

(Update: `Traversal.v` and `ListUtil.v` did not need to change for
`Denotation.v` to compile. `Traversal.v` was ported anyway; `ListUtil.v`
was left.)

- **`Utils/ITreeUtil.v`, `Utils.v`**: `trigger_cast` and the ITree
  re-export.
- **`Semantics/LLVMEvents.v`**: every smart constructor is typed
  `itree E _`; also `CFGtop`/`MCFGtop` (and the `bot` versions), `withCall`,
  `EOU_to_itree`, and `DrawE` becoming `DrawB`.
- **`Operations/Freeze.v`**: the `draw` calls (decision 1).
- **`Operations/Conversion.v`, `Attributes.v`, `IntrinsicsDefinitions.v`**:
  signature changes only (`itree E _`, `EOU_to_itree`,
  `semantic_function`).
- **`Syntax/Traversal.v`**: the `Endo_itree` instance (`ITree.map` and
  `translate`).
- **`Utils/ListUtil.v`**: the `map_monad_itree` section (eutt lemmas, used
  by the theory only).

## Downstream of `Denotation.v`

- **`TopLevel.v`, `Libraries.v`**: mechanical, plus one `ITree.iter` in
  `Libraries.v`.
- **`Handlers/*`, `InterpretationStack.v`**: move to the ctree
  `interp`/`interp_state`. `Handlers/Draw.v` becomes the `Draw` scheduler.
  `Handlers/Intrinsics.v` has `Tau`-specific lemmas to restate.
  `memM_interp`'s `Mchoose` cases become real branches for the model (the
  commented-out `memM_model` anticipates this).
- **Executable semantics**: `refine` with a scheduler. The `Draw` scheduler
  is stateless (`default_dvalue_of_dtyp`, which is in `EOU`, so the
  scheduler's target needs the failure events). `Cnext_key` depends on the
  memory state, which `interp_state` has already consumed by the time a
  later `refine` runs: either the branch carries the information it needs,
  or the choice is resolved in a fused `fold_state`. See "Looking ahead"
  below: the answer is a second handler, not `refine`.
- **Extraction**: `ml/interpreter.ml:80` matches `RetF`/`TauF`/`VisF` and
  needs the new constructors (`BrF` should be unreachable after `refine`).
  `fold` is built from `iter` plus `fmap`, which allocates more per node
  than the itree `interp`; re-run the perf suite.
- **Theory**: `Theory/Equational.v`, `Utils/rutt_cutoff.v` and
  `Theory/I2F/*` (about 9,000 lines on `eutt`/`rutt`/`ruttc`) need a ctree
  simulation with heterogeneous events and cutoffs. This is the largest
  cost; leave it until the semantics compile.

## Looking ahead: memory choices and provenance

Checked against `provenance.md` (sections 5–7), `Interfaces/Memory.v`,
`Handlers/Memory.v` and the uses of `next_key`/`fresh_prov` in
`Implementations/Memory.v`. The four decisions above stand; what changes is
the shape of goal 2 and the scope of the port.

- **The port should leave memory deterministic.** `memM_interp` keeps
  resolving every `Mchoose` as it does today, so the port is
  behaviour-preserving and `freeze` is the only new `Br`. The branching
  handler (`memM_model`) and `AngelE` arrive with the provenance work
  (`provenance.md` section 7, step 5). The port only has to avoid closing
  doors.
- **Decision 2 becomes a hard requirement, for `E` as well as `B`.** The
  model memory handler will emit branches (`Cnext_key`, `Cfresh_prov`) and
  an event (`AngelE`, for `Cexposed_prov`) that must survive every later
  handler. So handlers and `MCFGEbot` must be stated over open signatures
  (`DrawB -< B`, `UBE -< E`, …), not closed sums, and nothing downstream may
  assume the bottom tree has no branches.
- **`refine` covers `Draw` only.** The memory answer sets depend on the
  memory state (free ranges, unused ids, the exposed set), and the
  executable scheduler in `provenance.md` 6.6 *changes* that state (it binds
  a provenance variable at first use). That is not a post-hoc scheduler over
  branch nodes. The executable semantics is instead the same denotation
  interpreted with a second, deterministic interpretation of `memS`, and the
  refinement is a handler-level simulation. The library has the right
  theorem: `ssim_interp_state_h` (`Interp/FoldStateT.v`) gives
  `interp_state h t st ≲ interp_state h' t st'` from a per-event simulation
  between two handlers with different states, events and branch
  signatures. This settles the question left open under "Executable
  semantics" above.
- **`≲` is only the demonic half.** For the angelic choice, `exec ⊑ model`
  needs the `refines`/alternating simulation of `provenance.md` 6.3–6.4,
  which the library does not have. Goal 2's final theorem is therefore two
  layers: `refine_ctree_ssim` and `ssim_interp_state_h` for branches, and a
  new relation for `AngelE`.
- **Decision 1 is consistent with the provenance design.** `Stuck` as the
  empty demonic choice is what 6.1 assumes. The filter should be one named
  predicate, because the provenance model changes it: a drawn pointer is
  "any address with no provenance" rather than today's `null`.
- **Keep UB and OOM behind their smart constructors.** Section 6.1 makes UB
  the empty angelic choice (`angel void`) and suggests OOM may become the
  empty demonic one. `raiseUB` and `raiseOOM` already hide the event, so
  nothing in `Denotation.v` should match on `UBE` or `OOME` directly (today
  only `exc_of_event` matches on an event, and on `LLVMExcE`).
- **Decision 3 is not resolved by provenance either.** Section 6.4 hits the
  same `Guard^ω` problem for one-sided angel moves, and the working-group
  note on allocation elision turning OOM into an infinite loop makes
  termination sensitivity a requirement on the refinement, whichever guard
  is used.
- **Decision 4 is reinforced.** The obligations in 6.5 include congruence
  for `mrec`, so `mrec` and its facts belong in the ctrees library, not in a
  local copy.
- **One later change to `Denotation.v`.** `OP_GetElementPtr` is pure today
  (`lift (eval_gep …)`, also used by `INSTR_VAArg`). Checking `inbounds`
  against object bounds and liveness needs the memory state, so it will
  become a `MemoryE` event. Expressions already live in a signature with
  `MemoryE`, so this does not affect the port.
- **The infinite-to-finite proofs should not be ported as they are.** They
  require identical answers to every `Mchoose` (`I2F_Mchoose`); with real
  branching this becomes a simulation (`provenance.md`, gap 7).

## Order of work

1. Settle decisions 1–4. (Done.)
2. Land `Recursion.v` in ctrees and re-pin. (Done.)
3. Port `Utils` and `LLVMEvents.v`. (Done.)
4. Port `Freeze.v`, `Conversion.v`, `Attributes.v`,
   `IntrinsicsDefinitions.v`, `Traversal.v`. (Done.)
5. Port `Denotation.v`; checkpoint when `Denotation.vo` builds. (Done.)
6. Port the handlers, `InterpretationStack.v` and `TopLevel.v`, then
   `refine`, extraction and the tests. (Done; see "Current state".)
7. Port the theory. (Not started, apart from `ExecRefinement.v`.)
