# Verified Optimization Passes: Design Notes

Planning notes on implementing LLVM IR optimization passes (and the analyses
they need) in Rocq and proving them correct against the Vellvm semantics,
either directly or by translation validation.

Status: brainstorming (2026-11-22). Nothing is designed or built. The
document assumes two pending changes land: the move to ctrees (a
nondeterministic model for allocation and `freeze`) and the provenance
upgrade (a better model of memory UB, with read-only memory). Neither was
available to read, so what the plan needs from them is collected as
requirements rather than assumed.

How this was produced: `Denotation.v`, `LLVMEvents.v`,
`InterpretationStack.v`, `TopLevel.v`, the handlers, the memory and
provenance interfaces, `Utils/rutt_cutoff.v` and the I2F refinement
statement were read directly. `Scope.v`, `ScopeTheory.v`, `Traversal.v`,
`Theory/Equational.v`, `DynamicValues.v`, `Attributes.v` and
`MemoryBytesFacts.v` were read as outlines plus spot checks. The removed
`Analysis/` and `Transformations/` directories were looked at in git history
by name, size and admit count only. The branches `origin/ctree-experiments`,
`origin/ctree-memory-experiments` and `origin/switch-optim` were not read.
Literature is cited from memory. Effort figures are guesses by analogy.

## Summary

Which optimizations are feasible depends almost entirely on which part of
the state a proof has to look at. That gives these tiers:

| Tier | The proof looks at | Examples | Blocked on |
|---|---|---|---|
| 0 | Nothing: the uninterpreted trees are equal event for event | block merging, unreachable-block removal, constant-branch folding, event-preserving peepholes | nothing; can start now |
| 1a | SSA locals; computed values are *equal* | DCE, constant propagation / SCCP, copy propagation, CSE / GVN of pure expressions, LICM of pure expressions | one infrastructure theorem (locals are frame-private) |
| 1b | SSA locals; target values are *more defined* than source | most of InstCombine (`x * 0 -> 0`), branch-to-select, anything touching `freeze` | the ctrees model and its refinement |
| 2 | Memory contents, same allocations on both sides | store-to-load forwarding, redundant load elimination, dead store elimination | the provenance upgrade |
| 3 | Memory, with different allocations on each side | mem2reg / SROA, dead alloca elimination, inlining, global DCE | provenance upgrade, plus an open semantic problem (see "The allocation-removal problem") |

Main conclusions:

1. **Tiers 0 and 1a are feasible now and do not depend on either pending
   change**, provided the denotation stays a deterministic tree (it never
   branches itself). `ruttc` already has `bind`, `iter` and `mrec` rules,
   and it already cuts on source UB, which is the shape an optimization
   refinement needs.
2. **Nearly every "obvious" peephole is tier 1b, not 1a.** `mul x 0 -> 0`
   turns poison into 0. That needs a value-refinement relation, a
   monotonicity proof for the whole semantics (comparable in shape and size
   to the I2F proof, about 7.4K lines), and a source model in which
   `freeze` can be resolved by the prover.
3. **Memory optimizations that involve calls are unsound in today's model**
   and become provable only if the provenance upgrade makes non-exposed
   allocations inaccessible to code that was not handed the pointer.
4. **Removing an allocation is the hard case** and has a soundness problem
   that is independent of proof technique. mem2reg, the most valuable
   single pass on `-O0` IR, sits behind it.
5. **Use translation validation for search-heavy passes and for the
   analyses**; verify directly the passes that are simple rewrites. A
   verified block-local validator with a library of verified rewrite rules
   covers much of tiers 1a and 1b with one proof.
6. **Three decisions about the refinement relation should be made early**
   because every pass proof depends on them: whether source `FailureE` is
   cut like UB, how OOM is treated, and transitivity.

## Why do this

`riscv-backend.md` observes that the backend can be fed `clang -O2` output
and that LLVM's optimizations are then on the source side of the theorem.
Verified passes are still worth having for three reasons:

- **Testing the semantics.** Proving standard optimizations is the sharpest
  available test of the poison, `freeze`, byte-type and provenance design.
  A pass LLVM performs that we cannot prove points at a bug in one or the
  other.
- **A claim about the original program.** A theorem that starts from `-O0`
  IR (or from another verified frontend) needs its own optimizer.
- **Backend-side passes.** The backend's intermediate languages need
  cleanup passes (dead code, copy propagation) with the same proof shape.

## What exists today

- **Syntax support.** `Scope.v` has `def_sites`, `use_sites`,
  `predecessors`, `successors`, `wf_ocfg_bid` and `wf_cfg`; `ScopeTheory.v`
  has about 840 lines of lemmas on them. `Traversal.v` has the `Endo` and
  `TFunctor` generic traversals, with identifier substitution as an example.
- **Equational theory of the denotation.** `Theory/Equational.v` (587
  lines): `denote_code_app`, `denote_ocfg_unfold_*`, `denote_ocfg_app`,
  `denote_ocfg_flow_left/right`, `denote_ocfg_prefix`, and the `has_post`
  lemmas that say a CFG exits only through its `outputs`.
- **A refinement with cut-offs.** `ruttc Rcutl Rcutr REv RAns RR`
  (`Utils/rutt_cutoff.v`, 938 lines) relates two trees over different event
  types, lets the left side stop at a cut event and the right side stop at
  another. It has `ruttc_bind`, `ruttc_iter`, `ruttc_mrec`,
  `ruttc_interp_mrec`, `ruttc_interp_itree` and compatibility with `eutt`.
  **There is no transitivity lemma.**
- **A worked relational proof over the whole semantics.** The I2F proof
  (`Theory/I2F/`, about 7.4K lines) shows that the denotation and the
  handlers preserve a value relation. It is the template, and the size
  estimate, for the monotonicity proof in tier 1b.
- **A deterministic denotation.** `denote_ocfg_map` is an `ITree.iter` over
  `(from, to)` block pairs; calls are `CallE` events tied by `mrec` in
  `denote_mcfg`; `run_exc` turns an unwind into a value at the function
  boundary.
- **A printer.** `ml/libvellvm/llvm_printer.ml` can write `.ll`, so
  transformed programs can be run through `llubi` and `clang`.

What is missing:

- **No analyses or transformations.** `Analysis/` (`Kildall.v`, `Dom.v`,
  `DomKildall.v`, `Iteration.v`, `ssa.v`; about 1,100 lines, no admits) was
  removed in `493005b8` (2026-05-11). The older `Transformations/`
  (`BlockFusion.v`, 779 lines, no admits; `DeadCodeElimination.v`;
  `Peephole.v`; `Renaming.v`, 1,616 lines with 23 admits) and
  `Theory/LocalFrame.v`, `ExpLemmas.v`, `InstrLemmas.v`,
  `SymbolicInterpreter.v` went at the same time. All of it was written
  against the old `uvalue` semantics.
- **No SSA or type well-formedness.** Reading an unbound local raises
  `FailureE` at run time. Nothing checks that definitions dominate uses.
- **No homogeneous refinement.** `ruttc` is only instantiated between the
  infinite and finite `Params`. There is no relation in which poison is
  refined by a value.
- **No layered-interpretation theory.** `InterpretationStack.v` fuses
  globals, locals, stack, memory and `draw` into one `interp_state` pass.
  The per-family interpreters still exist in `Handlers/`, but nothing
  proves the fused pass equal to their composition.
- **Unmodelled attributes.** `noalias`, `readnone`, `readonly`,
  `memory(...)`, `willreturn`, `mustprogress`, TBAA and the lifetime
  intrinsics have no semantics (no occurrence under `Semantics/`).
  Fast-math flags are ignored (`TODO: fast_math?` in `denote_exp`).

## The refinement to prove

A pass `opt : mcfg -> mcfg` is correct if, for every program, the model of
`opt p` refines the model of `p`. The pieces of that statement:

- **UB.** Source UB is refined by anything. `ruttc`'s left cut does this.
- **Poison.** The returned value and the arguments of external calls and
  I/O may be more defined in the target. Answers from the environment are
  equal.
- **Nondeterminism.** Every target choice (address, provenance, `freeze`
  value) must be matched by some source choice. The simulation is
  backward, or forward with the prover picking the source's choices, as in
  `riscv-backend.md`.
- **Termination.** The relation must be termination-sensitive. The
  `Guard^ω` problem in the 2026-10-08 meeting notes matters here as it
  does for the backend.
- **Transitivity.** Passes compose only if the relation is transitive, or
  if each pass is proved against a relation that composes with the next.
  This is not automatic for a heterogeneous relation with cut-offs and has
  to be proved once.

Decisions to make (recommendations given):

- **`FailureE` in the source: cut it, like UB.** Otherwise `add x 0 -> x`
  is wrong when `x` holds a struct, because the source fails and the
  target does not. The alternative is to carry a typing invariant through
  every proof, which needs a verified type checker that does not exist. A
  checker can be added later to turn "refines, or the source fails" into
  plain refinement for checked programs.
- **OOM: prove passes in the infinite model and compose with I2F.** In the
  finite model a pass that removes an allocation makes the source run out
  of memory where the target does not, which the relation would have to
  permit separately. In the infinite model allocation does not fail. This
  needs the pass refinement and I2F to compose (transitivity again).
- **`undef`: restrict the theorems to `undef`-free programs.** `EXP_Undef`
  is denoted as poison. That makes the modelled source less defined than
  the real one, so a refinement proved in the model does not transfer to
  programs that contain `undef`.

## Proof architecture

### Tier 0: equal trees

Compare `denote_function f` and `denote_function f'` directly with `eutt`
or `ruttc`, events in lockstep, and lift to whole programs with
`ruttc_mrec` and `ruttc_interp_itree`. Nothing about handlers is used, so
these proofs survive both pending changes untouched.

The tier is narrow. A rewrite belongs here only if it preserves the exact
sequence of local reads: `shl x 1` for `mul x 2` qualifies; `add x x` does
not, because it reads `x` twice.

### Tier 1: locals are frame-private

Removing a dead instruction removes a `LocalWrite` event, so the trees
differ before interpretation. But `LocalE` and `StackE` are interpreted
*after* `mrec`, on whole-program trees, which is the wrong place for a
per-function argument.

**Recommended: prove once that locals can be interpreted per activation.**
The statement: the whole-program semantics is equal to one in which each
function body runs its own `interp_state` over a local environment
initialized from its arguments, and emits no `LocalE` or `StackE` events
(`StackRaise` and `StackGetExc` are frame-local too). It holds because
every `denote_function` brackets its body with `stack_push` and
`stack_pop`, on the normal and the unwinding path.

With that theorem, a tier 1 proof is:

1. relate the locally-interpreted bodies of `f` and `f'` with `ruttc`,
   under an invariant on the pair of local environments, with memory,
   call, global and I/O events still in lockstep;
2. apply `ruttc_iter` with the invariant indexed by block label (the
   CompCert pattern: analysis result at each program point, lockstep
   simulation);
3. lift with `ruttc_mrec`.

This is the role `Theory/LocalFrame.v` played in the old development. It
is the single most useful piece of infrastructure in this plan.

Two invariants cover most of the tier:

- **Agreement on live variables** (DCE, and the base case of everything
  else). It needs a small lemma: code run in two environments that agree
  on its `use_sites` produces equal events and agreeing environments.
- **The SSA equational invariant** (CSE, GVN, copy and constant
  propagation): for every definition `%x = e` that dominates the current
  point, the environment satisfies `x = eval e`. It needs well-formed SSA
  (unique definitions, definitions dominate uses), hence dominators and a
  checker. Zhao et al. (POPL'12, PLDI'13) is the reference for this proof
  on LLVM IR.

What counts as a pure expression needs care:

- `freeze` is not pure: it emits `Draw`. Two freezes may be merged (a
  refinement, tier 1b) but one may not be duplicated.
- `inttoptr` and `ptrtoint` are `Conv` events in `MemoryE`, not pure. See
  the provenance requirements.
- Division is pure but can be UB. That is fine for CSE and for removal,
  and wrong for hoisting.

### Tier 1b: poison refinement

The target computes values that are more defined. This needs:

- **A value refinement** `v ⊑ v'` on `dvalue`: reflexive, poison below
  everything, bitwise on `BYTE_Mixed`, pointwise on aggregates, and
  compatible with the canonical forms (an all-poison aggregate *is*
  `DVALUE_Poison`).
- **Monotonicity of the semantics**: every operation in `DynamicValues`,
  `Operations/`, `Attributes` and serialization maps related inputs to
  related outputs or to source UB, and the denotation and handlers
  preserve the relation. This is the I2F proof with a different relation;
  expect a similar size.
- **Prover-resolved `freeze`.** Source `freeze poison` draws; target
  `freeze 0` does not. The source has an extra event whose answer the
  prover must choose. Today's `handle_draw` returns the type's default,
  so this is false against the executable interpreter and needs the
  model. A stand-in is possible before ctrees land: a `ruttc` constructor
  that lets the left side take a `Draw` with a chosen answer.

### Tiers 2 and 3: memory

Memory is global state that a callee may change, so the per-activation
trick does not apply. Two ways to get a per-function proof rule:

- **A. A stateful relation before `mrec` (recommended).** Generalize
  `ruttc` so that events are related through a ghost pair of memory
  states that each event updates as its handler would, with either side
  allowed to stutter on an event that is state-only. Prove `bind`, `iter`
  and `mrec` rules, and one adequacy lemma into the interpreted trees.
  The `mrec` rule gives each call a rely/guarantee contract.
- **B. Commute `interp_state` with `mrec`.** Turn calls into state-passing
  events and reason on interpreted trees. Equivalent in content; the
  commutation lemma is a known pain point of itree developments.

Either is a one-off development, and either should be written against an
*interface* of memory lemmas (read-over-write, read-over-allocate,
allocation freshness, frame pop) and not against
`Implementations/Memory.v`, since the provenance upgrade will change the
implementation. `MemoryBytesFacts.v` (235 lemmas) already covers much of
the serialization side.

Tier 3 additionally needs a memory relation that is not the identity (the
source has blocks the target lacks) and an invariant that unknown code
preserves private blocks.

## The allocation-removal problem

This is my own analysis and should be checked against the ICFP'24
two-phase memory model paper, which I did not re-read.

Take a model in which addresses are concrete, the allocator may return any
free address, and addresses are observable through `ptrtoint`. Remove a
dead alloca `X` from a program. In the target, `X`'s address is free, so a
later allocation `B` may be placed there. The source has `X` there, so it
cannot place `B` at the same address, and the program can print the
difference.

- **Choosing `X`'s address cleverly does not help under simulation.** The
  source must place `X` before the target makes its later choices.
- **It does not help with prophecy either, for infinite runs.** A target
  loop that allocates, prints the address and frees can visit every
  address. No placement of a live `X` is consistent with that run. So the
  transformation is not a refinement of infinite behaviours even with
  infinite memory. It is a refinement of finite trace prefixes.

Ways out, each a semantic decision and not a proof trick:

- **Logical allocations.** A block gets a concrete address only when it is
  exposed (Kang et al., PLDI'15, quasi-concrete). A non-exposed alloca
  occupies no address and can be removed. This fits naturally with an
  exposure-based provenance model.
- **Twin allocation** (Lee et al., OOPSLA'18).
- **Weaken the observable**: compare finite prefixes plus divergence, not
  a coinductive simulation.
- **Restrict the pass**: remove only allocations whose removal the model
  can justify, and accept that mem2reg is out.

The same problem appears wherever a pass changes how many allocations
happen:

- **Inlining.** `push_call_frame` allocates a varargs struct on *every*
  call, variadic or not, and every allocation takes a `Cnext_key` choice
  and a fresh provenance. Inlining removes one. (Extending a callee
  alloca's lifetime to the caller's frame, the other effect of inlining,
  goes the easy direction.)
- **Global DCE.** `allocate_declaration` allocates a pointer-sized block
  per function and `allocate_globals` one per global.

## Analyses

| Analysis | Needed by | Approach |
|---|---|---|
| Liveness | DCE | Verified Kildall (backward) |
| Constant / range lattice | constant propagation, SCCP | Verified Kildall; SCCP's reachability by validation |
| Dominators | SSA checker, CSE, GVN, LICM | Untrusted computation plus a verified checker, or restore `Dom.v` / `DomKildall.v` |
| SSA well-formedness | everything in tier 1 beyond DCE | Verified checker over a dominator certificate |
| Value numbering | GVN | Untrusted OCaml plus a verified check of the congruence classes |
| Loop structure | LICM, unrolling | Untrusted plus a checker (natural loops from back edges) |
| Escape / alias | tier 2, mem2reg | Verified, simple: syntactic non-escape of allocas |

- **Restore `Analysis/` from `493005b8^`** and port it. It had no admits
  and is independent of the semantics, so only the Rocq 9.3 port is at
  stake.
- **Validate where the algorithm is a search.** Checking a dominator tree
  or a value numbering is much easier than proving the algorithm that
  finds it, and it lets the search be efficient OCaml.

## Verify or validate

- **Verify directly** the passes whose transformation is a simple function
  of an analysis result: DCE, constant propagation, copy propagation,
  block merging, unreachable-code removal.
- **Validate** where the transformation involves search or heuristics:
  GVN, LICM, SCCP's CFG pruning, phi placement in mem2reg, and loop
  transformations.
- **A block-local symbolic validator is the best first investment.** It
  symbolically evaluates two blocks (later, two extended blocks) to terms
  over the incoming locals and the sequence of effectful events, and
  checks the terms equal up to a set of rewrite rules, each proved once
  as a lemma about `eval_iop` and friends. One soundness proof then
  covers constant folding, CSE, copy propagation, instruction reordering
  and every peephole whose rule is in the library. With 1a rules
  (equalities) it needs no new semantic machinery; adding 1b rules
  (refinements) reuses it. Prior art: Tristan and Leroy's validators for
  CompCert; Tristan, Govereau and Morrisett (PLDI'11) for LLVM.
- **Validating LLVM's own `opt` output** is the stretch goal. With a
  same-CFG-shape restriction the block validator can already be pointed
  at `opt -passes=instcombine` output to measure how much it accepts.
  Passes that restructure the CFG need hints from the optimizer; Crellvm
  (PLDI'18) did this by instrumenting LLVM and is the cautionary tale on
  cost.
- **Peephole rules are bit-vector identities.** In Rocq they are manual
  proofs over CompCert-style `Integers`. The Lean port's `BitVec` and
  `bv_decide` could discharge the same identities automatically; worth
  keeping in mind when choosing where a rule library lives.

## Feasibility by optimization

Difficulty is relative, assuming the infrastructure for the tier exists.

| Optimization | Tier | Approach | Difficulty | Notes |
|---|---|---|---|---|
| Unreachable-block removal | 0 | verify | low | old proof was 77 lines; blocks with a taken `blockaddress` stay |
| Block merging | 0 | verify | low–medium | port `BlockFusion.v`; phi sources in successors change |
| Constant-branch / switch folding | 0 | verify | low | |
| Event-preserving peepholes | 0 | verify | low | narrow; mainly a warm-up for the rule library |
| DCE of pure instructions | 1a | verify | low | also removes instructions that can only UB or fail |
| Dead load removal | 1a+ | verify | low–medium | needs "a load does not change the state", including under exposure |
| Constant propagation | 1a | verify | medium | Kildall plus lockstep simulation |
| Copy propagation, phi simplification | 1a | verify | medium | SSA invariant |
| CSE / GVN of pure expressions | 1a | validate | medium | SSA invariant plus dominators |
| SCCP | 1a | validate | medium–high | combines propagation with CFG pruning |
| LICM of pure, non-trapping expressions | 1a | validate | medium–high | hoisting `add nsw` is fine (poison is deferred); hoisting division is not |
| InstCombine-style rewrites | 1b | rule library + validator | medium each, large in total | open-ended; pick rules by frequency in `opt` output |
| Branch to `select` | 1b | verify | medium | sound; the reverse needs `freeze` |
| Loop unswitching | 1b | validate | high | needs `freeze` of the condition (Lee et al., PLDI'17) |
| Loop unrolling / peeling | 0–1a | validate | high | equational on `iter`, but duplicates definitions, so needs renaming |
| Store-to-load forwarding, block-local | 2 | verify or validator | medium | needs the serialization round trip for the type |
| Redundant load elimination | 2 | validator | medium–high | needs alias facts |
| Dead store elimination, block-local | 2 | verify | medium | |
| Anything in tier 2 across a call | 2 | | high | needs the callee-cannot-touch-private-memory invariant |
| Folding loads from `constant` globals | 2 | verify | medium | unsound today; needs read-only memory |
| mem2reg / SROA | 3 | validate phi placement | very high | behind the allocation-removal problem |
| Dead alloca elimination | 3 | verify | very high | the allocation-removal problem itself |
| Inlining | 3 | verify | very high | also needs capture-avoiding renaming; attribute checks at the boundary can be dropped soundly |
| Tail-call elimination | 3 | | very high | changes frame structure |
| Global DCE, IPSCCP, argument promotion | 3 | | very high | changes initial allocations or signatures |

Not feasible without changing the semantics first:

- **Loop deletion** and anything else that may remove an infinite loop:
  unsound for a termination-sensitive refinement unless `mustprogress` or
  `willreturn` is given a meaning.
- **CSE, hoisting or removal of calls** based on `readnone`, `readonly` or
  `memory(...)`: the attributes have no semantics.
- **Optimizations justified by `noalias`, TBAA or lifetime markers.**
- **Fast-math rewrites** and FP reassociation.
- **Vectorization**: out of scope.
- **Anything concurrent.** Atomics are sequential today. Passes that are
  valid sequentially (for example, introducing a speculative store) can be
  wrong under a concurrent model, so proofs that rely on the sequential
  reading should say so.

## Requirements on the ctrees refactor

1. **`Draw` as an internal choice** the prover resolves on the source side.
2. **`Cnext_key` and `Cfresh_prov` as real choices** over every free
   address and every unused identifier. Then most passes can keep
   addresses and provenances *equal* on the two sides and need no
   renaming relation. With today's bump allocator and
   `next_provenance` counter, any pass that changes the number of
   allocations shifts every later address and identifier.
3. **A refinement that is transitive, termination-sensitive, and a
   congruence for `bind`, `iter`, `mrec` and state interpretation**, with
   source UB at the top. Same requirement as the backend's, plus
   transitivity for composing passes.
4. **A deterministic denotation.** If `Denotation.v` stays on itrees
   (option 2 in `lean-port.md`), tier 0 and tier 1a proofs can be written
   today with the existing `ruttc` and stay valid. From the optimization
   side this is a clear preference for option 2: most pass proofs live at
   the level where there is no nondeterminism.
5. **Layered handlers.** Tier 1 interprets locals and nothing else; tier 2
   adds memory. The fused pass is fine for execution as long as it is
   proved equal to the layered composition.

## Requirements on the provenance upgrade

1. **Non-exposed allocations are inaccessible to code that was not given
   the pointer.** Today `inttoptr` yields `wildcard_prov`, which may
   access every allocated byte, so a callee can legally write to a
   caller's non-escaped alloca by guessing its address. Every alias fact
   that involves a call, and all of mem2reg, depends on this changing.
2. **An answer to the allocation-removal problem**, or a decision that
   tier 3 is out of scope.
3. **Read-only memory covering `constant` globals**, so their loads can be
   folded. (Also asked for by the backend.)
4. **Clarity on which conversions have effects.** If `ptrtoint` exposes,
   it is not removable as dead code, because removing it can make a later
   `inttoptr` UB in the target only. `ptrtoaddr` should stay pure.
   `Conv` is already a memory event, which is the right structure.
5. **Optionally, semantics for memory attributes** (`readonly`, `noalias`,
   lifetime markers) if we want the optimizations they justify.

## Engineering

- **Which AST the passes run on.** The interpreter runs on `mcfg dtyp`
  after `convert_types`; the printer works on the parsed AST. Passes
  written generically in the type parameter (as `Endo` / `TFunctor`
  traversals are) can run before conversion and be proved after it, given
  a lemma that they commute with `convert_typ`. Not checked: whether
  anything can print `dtyp`-level programs.
- **Driver.** An `-opt` option on the `vellvm` executable that runs
  extracted passes and prints `.ll`.
- **Differential testing before proofs.** Run the interpreter on each
  program under `tests/` before and after a pass and compare outcomes;
  run the output through `llubi` as a third opinion. Cheap, and it finds
  wrong passes and wrong semantics before any proof effort is spent. The
  same harness measures validator acceptance on `opt` output.
- **Layout.** `src/rocq/Analysis/`, `src/rocq/Transformations/`, and the
  refinement and proof rules under `src/rocq/Theory/`.

## Phasing

0. **Now; independent of both pending changes.**
   - Define the homogeneous refinement and settle `FailureE`, OOM and
     transitivity.
   - Restore and port `Analysis/`.
   - Driver option and differential-testing harness.
   - Tier 0 passes: unreachable-block removal, block merging (port
     `BlockFusion.v`), constant-branch folding.
1. **Locals.** The frame-privacy theorem. SSA well-formedness checker with
   a dominator certificate. DCE, constant propagation, copy propagation.
   The block-local validator with a first set of equality rules. CSE.
2. **After the ctrees model and its refinement settle.** Value refinement
   and monotonicity. Refinement rules in the validator (InstCombine
   subset). Branch-to-select. LICM.
3. **After the provenance upgrade.** The memory lemma interface and the
   stateful relation. Block-local store-to-load forwarding and dead store
   elimination. Non-escape analysis and the private-memory invariant
   across calls.
4. **If the allocation-removal problem has an answer.** Dead alloca
   elimination, then mem2reg by validated phi placement, then inlining.

A spike worth doing before phase 1 commits to the architecture: DCE for a
function with one call, proved end to end through `mrec` and the
interpreter. It exercises the frame-privacy theorem, the liveness
invariant and the lifting to whole programs, and it is small.

## Open decisions

- **Source `FailureE`:** cut like UB (tentative) or carry typing.
- **OOM:** prove in the infinite model and compose with I2F (tentative),
  or allow source OOM to be refined by anything.
- **Locals:** prove frame privacy as a theorem about the current stack
  (tentative), or restructure the denotation so each activation
  interprets its own locals.
- **Memory proof rule:** stateful relation before `mrec` (tentative)
  versus commuting interpretation with `mrec`.
- **Interim source model for tier 1b:** wait for ctrees, or extend
  `ruttc` with a prover-resolved `Draw` now.
- **Tier 3:** in scope or not, pending the provenance design.
- **Validator ambition:** block-local only, or aim at validating `opt`.
- **`undef`:** restrict theorems to `undef`-free programs (tentative).

## Things to check next

- Read `origin/ctree-experiments`, `origin/ctree-memory-experiments` and
  `origin/switch-optim` for anything that overlaps with this plan.
- Read the old `LocalFrame.v`, `BlockFusion.v` and `SymbolicInterpreter.v`
  closely enough to say how much ports and how much is rewritten.
- Check whether transitivity of `ruttc` with cut-offs holds as stated, or
  needs side conditions on the event relations.
- Check the allocation-removal argument against the two-phase memory
  model paper and against the planned provenance design.
- Check which serialization round trips hold
  (`memory_bytes_to_dvalue (dvalue_to_memory_bytes v)`) and for which
  types they fail (padding, mixed bytes, type punning).
- Survey `opt -O1` output on `tests/` and the c2rust tests under
  `tractor/` to rank passes and InstCombine rules by how often they fire.
