# Vellvm — CLAUDE.md

Vellvm is a Rocq formalization of LLVM IR semantics with an extracted OCaml
interpreter. We are starting a **Lean 4 port**. This file records what has been
**settled** for that port and what is still **open**. Claude must not settle
open items on its own. Paths below are relative to the repo root.

## Repository

- `src/rocq/`: Rocq development (`Syntax/`, `Numeric/`, `Semantics/`,
  `Theory/`, `Utils/`). On this branch it is itree-based. The itree→ctree
  migration lives on branch `ctrees` (Roger).
- `src/ml/`: OCaml frontend (menhir lexer/parser), driver, interpreter loop,
  extracted code.
- `tests/`: `.ll` test suite with `; ASSERT` comments (differential testing,
  incl. `clang-bugs`, `llvm-arith`).
- `src/lean/`: Lean port (only this file so far).
- Lean-port design docs, both input to this file:
  - `notes/lean-port.md`: Steve's notes (2026-11-22). Spec-first,
    SMonad-style interface, executable interpreter design, phasing,
    cross-validation.
  - `notes/lean-port-analysis.md`: Roger's analysis (2026-12-01). Lost
    statements, proof-engineering challenges, risks.

## Rules for Claude

- **Do not decide anything listed under "Open decisions".** Present the
  options (with both docs' positions) and ask Roger and Steve.
- **Ask when a step is not 100% clear**, and point out any discrepancy you
  notice between the two design docs, this file, or the code, rather than
  picking a side.
- **Respect ownership** (below). Ask before changing files in the other
  person's area.
- **Rocq is authoritative.** The Lean port follows Rocq. Don't change Rocq
  semantics to suit Lean. Flag mismatches instead.
- **Targeted builds only** (a single `.vo` via `make`, a single module via
  `lake build <Module>`). Never build the whole tree unless asked: parts of
  the repo are mid-migration.
- Personal workflow preferences (scratch files, tools) live in each person's
  own global Claude config, not here.

## Ownership and tracks

The two tracks run **in parallel**. Roger's proofs-first approach and Steve's
spec-first approach are both being pursued; they are not either/or.

- **Roger: Lean ctrees.** First step: evaluate
  <https://github.com/elefthei/ctrees-lean>, a recent AI-produced port of
  ctrees whose quality and suitability are unknown. Includes the coinduction
  and up-to infrastructure and generalized rewriting (see analysis §2).
  Roger also owns the Rocq `ctrees` migration.
- **Steve: Vellvm semantics in Lean.** Spec port (syntax, numerics,
  values, memory, denotation, handlers), the executable interpreter, the
  OCaml AST→JSON bridge, and cross-validation/drift tooling.

## Settled

1. **ctrees only on the Lean side.** No Lean itree library and no
   itree→ctree embedding. (Whether Rocq also goes ctrees-throughout is
   open; see below.)
2. **Interface stopgap.** If the semantics needs ctree operators or
   principles that Roger's library doesn't provide yet, **axiomatize** them,
   each marked with a `TODO(ctrees)` comment so it can be found and replaced
   once the Lean ctrees library lands.
3. **Rocq is the source of truth.** Drift control uses both mechanisms:
   - a `.v`→`.lean` manifest recording the Rocq commit each Lean file was
     last synced to, checked in CI;
   - shared tests (`tests/`) run through both implementations.

   Neither is implemented yet.
4. **Literal port, for the spec only.** Mirror the Rocq file tree and
   definition names under `src/lean/Vellvm/` so a `.v` can be diffed against
   its `.lean`. Deviations are documented. Current list from
   `notes/lean-port.md`: `BitVec n` for integers, `Std.TreeMap` for maps,
   extraction hooks dropped, `Params` stays a class. **The ctrees library is
   not bound by this.** It may diverge from Rocq ctrees.
5. **Floats: use what already exists in Lean.** The candidate is the Flocq
   translation in <https://github.com/fanlong/compcert4lean> (evaluation
   pending; licensing open).
6. **Toolchain:** the Lean version that works with both ctrees-lean and
   compcert4lean. The exact pin follows from those evaluations.

## Open decisions (ask Roger and Steve)

Both design docs propose the first four, but they are **not** settled:

- **Integers as `BitVec n`** (vs. porting CompCert `Integers.v`, e.g. via
  compcert4lean).
- **Frontend:** keep the OCaml/menhir parser, serialize the AST, and decode
  it in Lean (vs. a Lean parser).
- **Definitions before proofs:** port definitions first, and don't port
  itree-era `Theory/I2F` proofs (port proofs from the Rocq ctree versions
  instead).
- **Executable Lean interpreter** so the `tests/` suite exercises the Lean
  definitions.

- **Mathlib.** Steve: keep the spec/exec libraries Mathlib-free and allow it
  only in a later model/theory library. Roger's analysis: QPF-based ctrees
  bring Mathlib (and its churn). Depends partly on the ctrees-lean analysis.
- **Where the Lean ctrees library lives**: separate Lake package vs.
  inside `src/lean/`. Pending the ctrees-lean evaluation.
- **Abstract semantic interface.** Port SMonad's `Op.v` operator classes
  (Steve's tentative plan) or define our own. Also open: the exact operator
  set the ctrees library must export (`trigger`, `iter`, `mrec`,
  `interp`/stateful handlers, `branch`) and universe levels (no cumulativity
  in Lean; `ULift`, analysis §1).
- **Executable instance:** direct-style monad, resumption tree, or both.
  Steve proposes a toy-language prototype first (`notes/lean-port.md`,
  "The interpreter core").
- **Executable ↔ model relationship:** Roger's analysis proposes a
  fuel-bounded agreement theorem. Steve's notes propose two instances of one
  interface, with `partial def` sufficient for cross-validation.
- **Timing of the Denotation/handlers port** relative to the Rocq ctrees
  migration and the Lean ctrees library.
- **Rocq-side ctrees path:** ctrees throughout vs. itrees early with ctrees
  at memory/`draw` (`notes/lean-port.md`, "Interaction with the Rocq ctrees
  refactor").
- **Nondeterminism in cross-validation:** the scheduler as an explicit
  shared parameter (Steve's proposal).
- **Licensing:** compcert4lean (and any CompCert/Flocq-derived code) likely
  inherits LGPL / INRIA non-commercial terms. This matters for upstreaming to
  Mathlib or Lean core (Apache 2.0).
- **Float runtime:** compute with the spec-level model, or map to native
  `Float` via `@[implemented_by]` (trusted).
- **Axiom policy** (`Classical.choice`, constructivity) beyond the temporary
  `TODO(ctrees)` axioms.
- **lean-mlir overlap:** whether to share an integer/poison layer with them.
