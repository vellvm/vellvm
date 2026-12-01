# Lean Port: Design Notes

Plan for a Lean 4 port of the Vellvm semantics that lives in this repo
(`src/lean/`) alongside the Rocq development. The goal is to maintain both
versions of the semantic spec and cross-validate them against each other.

Status: proposal (2026-11-22). Nothing has been ported yet; `src/lean/` is
empty. The state of Lean ITree/CTree libraries and Flocq ports has not been
surveyed and needs to be before committing to the choices marked below; a
Lean port of the ctrees library may be available soon (see Strategy 4).

## What the Rocq code looks like for porting

| Layer | Size (lines) | ITree-dependent? | Porting difficulty |
|---|---|---|---|
| `Syntax/` (AST, CFG, dtyp, scope, printers) | ~9.4K | No | Mechanical |
| `Numeric/` (CompCert integers, Flocq extras) | ~10K | No | Mostly replaced rather than ported |
| Pure semantics: `DynamicValues`, `MemoryBytes`, `Operations/`, `Interfaces/`, `Implementations/`, `Attributes`, `IntrinsicsDefinitions` | ~6.5K | No (uses `EOU` and the inductive `memS` free monad) | Moderate |
| Effectful layer: `LLVMEvents`, `Denotation`, `Handlers/`, `InterpretationStack`, `TopLevel` | ~2.5K | Yes (`iter`, `mrec`, `interp_state`) | The hard design problem |
| `Theory/` | ~14K | Yes | Out of scope initially |

Only about 2.5K lines actually touch itrees, and that is the same layer the
planned ctree refactor will rewrite. Everything below it is pure and should
survive the refactor largely intact.

## Strategy

### 1. Port the spec, not the proofs

The goal is two executable definitions of the same semantics. `Theory/` (the
I2F refinement, `MemoryBytesFacts`) stays Rocq-only until the Lean spec is
stable.

### 2. Keep the port literal

Use the same file tree under `src/lean/Vellvm/`, the same definition names,
and the same case structure, so a reviewer can diff a `.v` against its
`.lean`. Deviations are limited to a short documented list:

- **Integers:** `bit_int` becomes Lean's core `BitVec n`, which removes most
  of `Integers.v` and `Zbits.v` and gives access to `bv_decide`.
- **Maps:** `IntMaps` and `RawIdMaps` become `Std.TreeMap`.
- **Extraction hooks:** `printer_object`, `locals_object` and similar are
  dropped.
- **`Params`:** stays a class, as it is now.

### 3. Share the OCaml frontend

Don't rewrite the menhir parser (`llvm_parser.mly` is ~65KB). Add a
serializer from the parsed `LLVMAst` to JSON or S-expressions (a sibling of
`-print-ast`), and have Lean deserialize it. This makes `LLVMAst.v` the first
shared contract and keeps parser differences out of the comparison.

### 4. Put the effectful layer behind an interface

Write `Denotation` and the handlers in Lean against an abstract semantic
domain: a monad with `trigger`, `iter`, `mrec`, and later `branch`. Then
instantiate it twice:

- an executable instance (a direct state/exception monad using `partial` or
  `partial_fixpoint`), which is all cross-validation needs;
- later, a real coinductive ITree/CTree instance for reasoning. Lean has no
  native coinductive data, so this would be an M-type/QPF encoding.

This decouples the port from the ctree work: the switch becomes a change to
the interface and one instance.

Two leads to follow up before designing this layer (per Steve, 2026-11-22):

- **Lean port of the ctrees library.** One may be available soon. If so, it
  is the natural candidate for the reasoning instance, replacing a
  home-grown M-type/QPF encoding, and its event/branching signature should
  inform the shape of the abstract interface.
- **`SMonad` interface from Benjamin Bonneau's PhD thesis.** Rather than
  inventing the abstract interface for `iter` and the other combinators
  used in `Denotation.v`, reuse the design of `SMonad`. See "Comparison
  with SMonad" below for a first reading of the library.

### 5. Floats need an early decision

Lean has no Flocq. Options:

1. port the computational slice of `SpecFloat`/`Binary`;
2. adopt a community Flocq port, if one is mature (not yet surveyed);
3. use native `Float`/`Float32` with no formal model.

Tentative recommendation: option 1, differential-tested against native
floats.

## Cross-validation

- **End-to-end differential testing.** Run both interpreters over the `.ll`
  files under `tests/` (542 at time of writing) using the existing
  `; ASSERT` harness. Compare a normalized outcome: the returned dvalue, or
  UB/OOM/failure/uninterpreted call, plus stdout. `llubi` can be a third
  oracle, as it is already used for testing.
- **Component-level vectors.** Expose pure Rocq functions through the
  extracted binary (`eval_iop`, conversions, GEP, dvalue-to-bytes
  serialization, `sizeof`) and generate golden vectors that Lean replays.
  This localizes a divergence to one function instead of one program.
- **Fuzzing.** Run `tests/gen.py`, `llvm-stress` or csmith through both, and
  reduce divergences with `utilities/vellvm-reduce.sh`.
- **Nondeterminism.** Today `handle_draw` picks a default value. Once ctrees
  land, make the scheduler an explicit shared parameter so both sides resolve
  choices identically. For small programs, also compare bounded exhaustive
  outcome sets.
- **Drift control.** Keep a manifest mapping each `.v` to its `.lean` with
  the Rocq commit hash it was last synced to. CI flags any Rocq spec file
  that changes without its counterpart. Without this the two versions will
  silently diverge.

## Phasing

0. **Interpreter-core prototype first.** The toy-language spike described
   under "The interpreter core", since its outcome shapes the interface
   everything in phase 4 is written against.
   **Walking skeleton.** Lake project, pinned `lean-toolchain`, `make lean`
   and `make xval` targets, CI job, the AST JSON bridge, and an integer-only
   straight-line interpreter passing `tests/ll/add.ll` on both sides. This
   proves the harness before the bulk work.
1. **Syntax.** `LLVMAst`, `DynamicTypes`, `CFG`, `TypToDtyp`, `Scope`,
   validated by AST round-trip.
2. **Numerics and values.** `BitVec` integers, floats, `DynamicValues`,
   `Operations/`, validated by vectors.
3. **Memory.** `EOU`, `memS`, `MemoryBytes`, interfaces and implementations,
   intrinsics, attributes.
4. **Effectful layer.** Denotation, handlers and top level against the
   abstract domain, then the full test suite.
5. **Later.** CTree instance, selected theorem statements, proofs.

Phases 0–3 don't depend on the ctree refactor and can start now. Phase 4
should either start after the refactor lands or be coordinated with it so the
Lean interface matches the new event signature.

## Interaction with the Rocq ctrees refactor

Two paths are under consideration for moving the Rocq development to ctrees:

1. move the entire interpretation stack to ctrees, removing any dependency
   on itrees;
2. keep itrees in the early stages and introduce ctrees only where
   nondeterminism becomes relevant (the memory model and `draw`).

Neither changes much about the port, provided the Lean side goes through the
abstract interface from Strategy 4. The differences are in which Lean
libraries are needed, when phase 4 can start, and how literally the Lean
files mirror the Rocq ones.

### What stays the same either way

- **Phases 0–3** (syntax, numerics, values, memory in `EOU`/`memS`) touch
  neither tree type.
- **The Lean `Denotation`** would be written against a monad with
  `trigger`/`iter`/`mrec` and no `branch`, because the denotation itself
  never branches. That text is the same under both options.
- **The executable instance and the end-to-end tests** are unaffected. The
  scheduler parameter enters at the memory and `draw` handlers in both
  cases.

### Option 1: ctrees throughout

- **One Lean dependency.** The Lean ctrees port would be the only
  coinductive library needed, with no Lean itree encoding and no
  itree-to-ctree embedding.
- **One interface.** There is a single semantic domain, with `branch` as one
  more operation.
- **Phase 4 waits.** Every file in the effectful layer changes on the Rocq
  side, so porting `Denotation` before the refactor lands means syncing it
  twice.
- **Determinism of the denotation is not enforced by the Rocq types.** Lean
  can still enforce it by keeping `branch` out of the interface `Denotation`
  is typed against.
- **The open equivalence questions** from
  `meeting-notes/testing-and-ctrees-20261008.md` (weak bisimilarity,
  `Guard^ω`, termination-sensitive refinement) apply to the whole stack.
  That matters for a later theory port, not for the spec.

### Option 2: itrees early, ctrees at memory and `draw`

- **`Denotation.v` stays as it is.** Its Lean port could start now against a
  stable target; only the handlers, `InterpretationStack` and `TopLevel`
  wait.
- **The itree stage is short.** The current stack fuses global, local,
  stack, memory and `draw` into one `interp_state` pass
  (`InterpretationStack.v`). If that fusion is kept, the pass lands in
  ctrees, so itrees cover only the denotation, `mrec` and
  `interp_intrinsics`.
- **Two tiers in the interface.** There is a deterministic tier, a branching
  tier, and a handoff that interprets an itree into a state monad over
  ctrees.
- **A literal reasoning instance needs two Lean libraries.** No mature Lean
  itree library is known to us (not surveyed), so that means a second
  coinductive encoding plus the embedding.
- **Cleaner component-level cross-validation.** The event trace out of the
  denotation is deterministic by construction, so the two implementations
  can be compared there with no scheduler involved.

### Assessment

From the port's side there is a slight preference for option 1, because it
needs one Lean library instead of two. But the Lean port does not have to
mirror the choice at the instance level: under option 2, Lean could
represent the itree stage as branch-free ctrees and still match the Rocq
semantics, at the cost of being less literal in that layer.

So the decision is better made on Rocq-side grounds: proof reuse in
`Theory/`, and how much of the equivalence theory should depend on
unresolved ctree questions. Option 2's main benefit to the port is that the
`Denotation` port is unblocked earlier.

## Comparison with SMonad

First reading (2026-11-22) of Benjamin Bonneau's `SMonad` library
(<https://gricad-gitlab.univ-grenoble-alpes.fr/bonneaub/smonad>, checked
out locally at `/Users/stevez/Code/smonad`, commit `b37ab39`). Based on the
library sources, not the thesis text. `Op.v`, the `State` transformer and
the MiniBTL example were read closely; `Ref.v`, the models and the
interpreter were only skimmed for structure.

### What it is

- **A Rocq library, not a Lean one.** It is a design to port, not a
  dependency. It targets Rocq 9.1.1 with `coq-paco` and modified forks of
  `coq-ext-lib` and `coq-itree`, so Vellvm (Rocq 9.3, `rocq-itree` on
  `rocq-coinduction`) could not depend on it directly on the Rocq side
  either without porting work.
- **Domains are indexed by events and result type:**
  `sem_s := EventFam.t -> TypeR -> Type`, the same shape as `itree`.
- **One typeclass per operator** (`Op.v`, 250 lines): `Ret`, `Bind`,
  `Trigger`, `MapEv`, `Interp`, `Tau`, `Iter`, `MRec`, `Any` (demonic
  choice), `Choose` (angelic choice), `UB`, `Assert`.
- **Laws are separate from operators** (`Ref.v`, ~2.6K lines). They are
  stated against a refinement relation that is heterogeneous in both the
  event families and the result types.
- **Several models:** `ITreeS` (itrees), `LTS` (stuttering simulation),
  `Omni` (weakest-precondition style) and `UPred`.
- **Transformers:** `State` and `ExternalEvents`. The MiniBTL example
  builds its domain as `State.S Mem.t (ExternalEvents.S IO LTS.t)` and gets
  all operator and law instances by typeclass resolution.
- **An executable interpreter** (`Model/LTS/Interp.v`): a free `Syntax`
  type with instances of the operators, run with fuel after extraction.

### Mapping onto what Vellvm uses

| Vellvm (effectful layer) | SMonad | Fit |
|---|---|---|
| `ITree.iter` (`denote_ocfg_map`, `Libraries`) | `Iter` | Direct; same `A -> S E (A + B)` signature |
| `mrec` over `CallE` (`denote_mcfg`) | `MRec` | Direct; handler into `sum D E` plus an initial event |
| `trigger` | `Trigger` | Direct |
| `translate inr1` (`withCall`) | `MapEv` | Direct |
| `interp` (`interp_intrinsics`, `interp_draw`) | `Interp` | Direct |
| `interp_state` into `stateT S (itree E)` (fused pass, per-family handlers) | `State` transformer + `Interp` | Different structure, see below |
| `E -< F` injection classes, `case_` | `EventFam.sum` with `Fun.inl`/`Fun.inr` | No `-<`-style class found; explicit injections |
| `UBE` void event, `raiseUB` | `UB` operator | Available as a first-class operator with its own refinement law |
| `OOME`, `FailureE`, `LLVMExcE` void events | none | Stay ordinary events; no OOM operator |
| `Mchoose` in `memS`, `DrawE` (future branching) | `Any` / `Choose` | Covers the planned nondeterminism |

### Observations for the port

- **The operator signature is close to what `Denotation.v` needs.** A Lean
  version of `Op.v` is small, and the spec port needs only the operators.
  The laws in `Ref.v` matter only for a later theory port.
- **State is handled differently from `interp_state`.** In
  `State.S ST S0 E A := ST -> S0 (State.t ST E) (A * ST)` the state is
  threaded through the events, and only event-free computations can be
  lifted. So instead of interpreting a stateless tree into `stateT`, the
  semantics is written in the state-transformed domain and handlers run
  with plain `Interp`. Whether Vellvm's handlers (and the fused pass in
  `InterpretationStack.v`) fit this cleanly needs a worked example; it is
  the main open point of the comparison.
- **The itree model has no nondeterminism.** `ITreeS` provides no `Any`,
  `Choose` or `UB` instances; those live in the `LTS`, `Omni` and `UPred`
  models. A ctree model with `Any` would be new work, and is where the
  Lean ctrees port would plug in.
- **The executable interpreter reifies choice as events.** Its syntax has
  `Any (e : TE R)` for a separate family `TE` of choice events, which stay
  visible to whoever runs the program. That is the "scheduler as an
  explicit shared parameter" design proposed under Cross-validation, and it
  matches `memS`, which already reifies its choices as `Mchoose (c : memC)`.
- **`UB` as an operator vs. an event.** Adopting `UB` as an operator would
  be a change to the Rocq spec, not just to the Lean port. For a literal
  port, keep `UBE` as an event and leave this for the theory discussion.
- **OOM has no counterpart.** The October meeting notes expect OOM support
  to be symmetric to UB; SMonad would need extending for that.
- **Universes.** `Op.v` relies on universe constraints between result types
  and event families. Lean has no cumulativity, so the Lean classes will
  need explicit universe design.

### Tentative conclusion

SMonad's operator classes are a good template for the Lean abstract
interface: port `Op.v` (minus `Assert`, and initially minus `Any`/`Choose`)
as Lean typeclasses, write `Denotation` against them, and provide the
executable instance in the style of its `Syntax` interpreter. Before
committing, work one handler (e.g. `Handlers/Local.v`) through the `State`
transformer to check the fit, and read the thesis for the rationale behind
the state-in-events design.

## Design sketch: the Lean executable interpreter

Sketch (2026-11-22) of the Lean counterpart to the current setup, where an
OCaml parser and driver are linked against OCaml extracted from Rocq. The
biggest difference is that there is no extraction step: Lean 4 compiles its
own definitions to native code, so the driver, the run loop and the spec can
all be Lean. The one piece to keep in OCaml is the parser.

**The interpreter core is the unsolved part of this design.** Everything
else below is routine; see "The interpreter core" for the problems, which
should be settled by a prototype before any bulk porting.

### How the pieces map

| Today (Rocq + OCaml) | Lean equivalent | Notes |
|---|---|---|
| Extraction to OCaml, then `dune build` | `lake build` compiles Lean to C to a native binary | The unverified compiler replaces extraction + `ocamlopt` in the trusted base |
| `Extract Constant`, `Extract Inlined Constant` | `@[extern]`, `@[implemented_by]` | Same role and same trust cost; needed much less |
| `main.ml`, `driver.ml` | `def main : List String → IO UInt32` | Ordinary Lean code in the `IO` monad |
| `interpreter.ml` (`step` walks the lazy itree) | A run loop in Lean | Does not carry over literally; see "The interpreter core" |
| `printer_object`, `locals_object` hooks | State fields in the executable monad | The hooks exist only because extraction needed them |
| `Camlcoq.ml`, binary `positive`/`Z` | Nothing | `Nat`/`Int` are GMP-backed at runtime, and `BitVec n` sits on `Nat` |
| opam switch, `_RocqProject`, `rocq makefile` | `lean-toolchain` file, `lakefile`, `lake-manifest.json` | `elan` reads the toolchain pin; dependencies are pinned git revisions |
| `llvm_lexer.mll`, `llvm_parser.mly` | Kept in OCaml | See "Frontend" |

### Pipeline

```
 foo.ll ──► OCaml frontend (existing lexer/parser)
                │   vellvm -dump-ast : JSON  { module AST, ASSERT list }
                ▼
        vellvm-lean (one native binary, all Lean)
        ┌───────────────────────────────────────────────────┐
        │ Driver      CLI, JSON decode, test runner    (IO) │
        │ Exec        executable domain + run loop          │
        │ Semantics   Denotation, handlers (domain-generic) │
        │ Pure        Syntax, Numeric, DynamicValues, Memory│
        └───────────────────────────────────────────────────┘
                │   normalized outcome (JSON line)
                ▼
        xval script: diff against  vellvm  (and llubi)
```

### Frontend

- **Keep the menhir parser and add a dump mode.** The OCaml side serializes
  the parsed AST to JSON, including the `; ASSERT` lines that `assertion.ml`
  already parses, so the Lean side does not reimplement the test-comment
  parser.
- **The Lean decoder is derived.** `deriving FromJson, ToJson` on the AST
  inductives generates it (checked on Lean 4.36 with a nested inductive).
  The OCaml encoder is the hand-written half; it could be a Rocq function
  next to `ReprAST.v`, extracted like the rest.
- **Process boundary, not FFI.** `vellvm-lean` either reads the JSON file or
  spawns the frontend itself. Linking OCaml into a Lean binary through C
  stubs is possible but not worth it.
- **Deferred alternatives:**
  - a parser written in Lean, which duplicates the grammar;
  - LLVM's own parser through a C shim, which adds an LLVM dependency and a
    second parser to disagree with;
  - embedding `.ll` syntax in Lean's macro system, which is the natural
    replacement for `SurfaceSyntax.v` and the internalizing workflow
    (`Internalizing.md`) but is not needed for the interpreter.

### The interpreter core

In Rocq the denotation is a lazy coinductive tree. Handlers transform that
tree layer by layer, and the OCaml driver forces the result one step at a
time. None of that carries over directly:

- **Lean has no coinductive data types.** M-type/QPF encodings exist for
  reasoning but are not a practical runtime representation.
- **Lean is strict.** "Build the whole tree, then walk it" is not available
  for free the way it is with a lazy `CoInductive` and OCaml thunks.

The proposal is to write `Denotation` once, generic in the domain, using
operator classes in the style of SMonad's `Op.v`:

```lean
class Iter (M : (Type → Type) → Type → Type) where
  iter : (α → M E (α ⊕ β)) → α → M E β
-- likewise Trigger, MRec, MapEv, Interp

def denoteOcfg [Monad (M E)] [Iter M] [Trigger M] ... :
    ... → M E (BlockId × BlockId ⊕ DValue)
```

and then give it an executable instance. Two candidates:

- **Direct-style monad.** Something like
  `StateT FusedS (ExceptT Outcome IO)`, where `trigger` runs the handler
  immediately and `iter`/`mrec` are real loops and recursion. This is the
  fused pass of `InterpretationStack.v` taken to its conclusion.
- **Resumption tree.** An inductive `ret | tau (thunk) | vis e k`, built
  lazily by closures and walked by a driver loop. Close to today's
  `single_step`.

Both can be instances of the same interface. Neither is free of problems,
and none of the following has been prototyped.

#### Problems to resolve

1. **Interpretation as an operator does not fit a direct-style monad
   naturally.** The Rocq stack uses `interp` and `interp_state` to turn a
   tree over one event family into a tree over another (`interp_intrinsics`
   followed by the fused pass). A direct-style monad has no tree to
   transform: handlers must be supplied before the computation runs. The
   likely encoding is a "final" one, where `M E A` is a function from a
   handler for `E` into a base monad, so that `interp h u` is composition of
   handlers. Whether `MRec` and stateful handlers type-check and compose in
   that encoding is unverified. This is the same open point as the
   state-in-events design noted under "Comparison with SMonad".

2. **The Lean executable will not mirror the Rocq stack line by line.** With
   a direct-style instance there is no counterpart to the composition in
   `interp_mcfg`, and no intermediate tree to inspect. The "keep the port
   literal" rule (Strategy 2) therefore breaks down in exactly the layer
   where the semantics is subtlest, and review-by-diff is not possible
   there. The resumption-tree instance is closer to Rocq but slower.

3. **`partial def` makes the interpreter opaque to proofs.** It compiles to
   a plain loop, but Lean's logic sees an opaque constant, so nothing can be
   proved about a semantics defined with it. That rules out a Lean analogue
   of "the interpreter refines the model". `partial_fixpoint` avoids this
   by giving the unfolding equation as a theorem; it was checked on Lean
   4.36 for an `iter` over `Option` only. It needs an order structure on the
   monad, and whether that can be provided for a state/exception stack, a
   handler-passing encoding, or anything involving `IO` is unknown. For
   cross-validation alone `partial def` suffices; the cost is deferred to
   the theory port.

4. **Recursion depth and tail calls.** If `mrec` is native recursion, a
   deeply recursive LLVM program consumes native stack, where the current
   OCaml loop keeps continuations on the heap. Similarly, `iter` must
   compile to a real loop or long-running programs will grow the stack.
   Tail calls through a monadic bind are only loops if the compiler
   specializes the monad away.

5. **Domain-generic code depends on compiler specialization for speed.**
   `Denotation` written against `[Monad (M E)] [Iter M] ...` is compiled
   with dictionary passing unless Lean specializes it to the executable
   instance (`@[specialize]`, `@[inline]`). If specialization is incomplete
   the interpreter may be much slower than the extracted OCaml, and problem
   4 gets worse. Needs measurement on `tests/perf`.

6. **Event-level cross-validation is harder without a tree.** Comparing the
   event trace out of the denotation against Rocq's (the deterministic
   comparison point noted for ctrees option 2) is straightforward with the
   resumption tree and needs explicit logging hooks in a direct-style
   monad.

7. **Driver-handled events move.** `interpreter.ml` handles
   `ExternalCallE`, `IO_stdout`/`IO_stderr`, `DebugE` and the abort events
   outside the extracted code. In a direct-style monad these become `IO`
   actions and exceptions inside the base monad, which mixes `IO` into the
   executable semantics and aggravates problem 3. `debugger.ml`-style
   stepping also has no natural home there, which argues for keeping the
   resumption tree available.

#### Recommended prototype

Before porting anything, build a spike on a toy language with the same
shape: blocks linked by `iter`, calls linked by `mrec`, a state handler, an
abort event, an external-call event and one choice event. Use it to answer:

- does the handler-passing encoding support `Interp`, `MRec` and stateful
  handlers (problem 1)?
- can `partial_fixpoint` be used for `iter` and `mrec` in that encoding, and
  what does it cost (problem 3)?
- do loops and deep recursion run in bounded native stack, and how does
  speed compare to an extracted Rocq equivalent (problems 4 and 5)?
- is the resumption-tree instance fast enough to be the only instance,
  which would dissolve problems 1, 2, 6 and 7?

The outcome decides between direct-style, resumption tree, or both, and it
should feed back into the SMonad-style interface before `Denotation` is
ported.

### Package layout

- `Vellvm` (library): Syntax, Numeric, pure semantics, domain-generic
  Denotation. Computable, no Mathlib.
- `Vellvm.Exec` (library): the executable domain instance and handlers.
- `vellvm-lean` (executable): CLI, JSON decoding, test runner, outcome
  printing.
- `Vellvm.Model` (library, later): the ctree instance and theory. It may be
  noncomputable and may depend on Mathlib, and is kept out of the
  executable's import closure.

### Other open points

- **Floats at runtime.** Native `Float` and `Float32` exist but are opaque
  to proofs. The choice is between computing with the spec-level model
  (faithful, slow) and mapping it to native operations with
  `@[implemented_by]` (fast, trusted). See also Strategy 5.
- **Performance.** Native `Nat`/`BitVec` and in-place array updates should
  compare well against the extracted code, but that is a guess until
  `tests/perf` runs on both.

## Open decisions

- **Timing of phase 4:** port it now against itrees, or wait for ctrees.
  Tentative: wait; phases 0–3 are most of the work anyway. The availability
  of the Lean ctrees port also bears on this, as does the choice of ctrees
  path: under option 2 the `Denotation` port could start early (see
  "Interaction with the Rocq ctrees refactor").
- **Executable instance:** direct-style monad, resumption tree, or both.
  To be decided by the prototype described under "The interpreter core";
  this is the main technical risk of the port.
- **Abstract interface:** adopt or adapt Bonneau's `SMonad`, or define our
  own (see Strategy 4 and "Comparison with SMonad"). Tentative: port its
  operator classes, pending a check of how the state handlers fit.
- **Mathlib:** tentative: keep the spec Mathlib-free (core + Std/Batteries)
  for build time and stability, and allow it only in a later theory library.
- **Floats:** which of the three options above.
- **Source of truth:** whether Rocq stays authoritative with Lean following,
  or changes may originate on either side. This determines how strict the
  drift check is.
