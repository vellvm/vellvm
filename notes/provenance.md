# Pointer Provenance: Survey and Design Notes

Notes on upgrading Vellvm's treatment of pointer provenance: what Vellvm
does today, what LLVM's LangRef says, what the proposed LLVM provenance
model says, and a sketch of how angelic choice could be defined over ctrees.

Status: survey and brainstorming (2026-11-30), on branch `provenance`.
Nothing is designed or built.

How this was produced: the Vellvm sources under `src/rocq/Semantics` and
`src/rocq/Theory` were surveyed, mostly by a search agent, with spot checks
of the memory monad and handlers. LangRef was read from `llvm/docs/LangRef.md`
on llvm-project `main` (LLVM 24.0.0git) on the same date. The RFC and the
working-group notes were read through a fetch tool, so wording quoted from
them is approximate unless it is in quotation marks. The ctrees library
version Vellvm will move to was **not** read; constructor names below
(`Br`, `Vis`, `Step`, `Guard`, `Stuck`) are assumptions. The branches
`origin/ctree-experiments` and `origin/ctree-memory-experiments` date from
late 2025, predate the `memC` choice events, and were not relied on.

Related notes: `vellvm-optimization.md` ("Requirements on the provenance
upgrade", "Requirements on the ctrees refactor", "The allocation-removal
problem"), `memory-model.md` (the dead-alloca refinement problem),
`riscv-backend.md`, `meeting-notes/testing-and-ctrees-20261008.md`.

## Sources

- **RFC**: nikic, "[RFC] A Provenance Model for LLVM",
  <https://hackmd.io/@nikic/SJBt4mFCll>. A draft; several sections are
  marked TODO, and it describes its model section as "not intended as
  normative wording".
- **Allocator provenance draft**: <https://hackmd.io/@nikic/H1rStzDefe>
  (not read).
- **Working-group notes**: "Notes - Formal specification working group",
  <https://docs.google.com/document/d/1muS2gZ7PUhbypbl0bmjb2J-UUzY7K8AO9a8RHVw_Mjo>.
  Contains a "Known provenance-related issues" list.
- **LangRef**: <https://llvm.org/docs/LangRef.html>; source at
  `llvm/docs/LangRef.md`.
- **Byte type**: <https://blog.llvm.org/posts/2025-08-29-gsoc-byte-type/>;
  first patch llvm/llvm-project#188030.
- **Twin allocation**: Lee, Hur, Jung, Liu, Regehr, Lopes, "Reconciling
  high-level optimizations and low-level code in LLVM" (OOPSLA 2018),
  <https://research.ralfj.de/papers/2018-oopsla-twinsem.pdf>.
- **Angelic and demonic choice as events**: Song, Cho, Lee, Hur, Sammler,
  Dreyer, "Conditional Contextual Refinement", POPL 2023 (PACMPL 7(POPL),
  article 39, pp. 1121-1151). DOI
  [10.1145/3571232](https://doi.org/10.1145/3571232); arXiv
  [2203.07431](https://arxiv.org/abs/2203.07431); Coq development at
  <https://github.com/alxest/CCR>. See "Precedent" below.

## 1. Vellvm today

| Area | Current behaviour | Where |
|---|---|---|
| Provenance types | `provenance := N`, `allocationId := option N`, `prov := option (list N)`; `None` is wildcard, `Some []` is nil | `Implementations/Provenance.v` |
| Pointer | `ptr := (iptr * prov)`; `null := (zero, nil_prov)` | `Implementations/Pointer.v` |
| Memory | `byte := (memory_byte * allocationId)`: each allocated byte carries one allocation id | `Implementations/Memory.v` |
| Load / store | UB unless `access_allowed pr aid` for every byte; unallocated address is UB | `Implementations/Memory.v` |
| Stored pointers | Each byte keeps the whole source pointer (`BYTE_Pointer p idx`), so provenance survives memory | `DynamicValues.v`, `MemoryBytes.v` |
| Load at `ptr` | The pointer, if all eight bytes are the same pointer in order; otherwise the address with `nil_prov` | `MemoryBytes.v` |
| Load at `iN` | Address bits only; provenance dropped silently, no exposure | `MemoryBytes.v` |
| Load at `b<N>`, `memcpy` | Bytes copied verbatim; provenance preserved | `MemoryBytes.v`, `Implementations/Memory.v` |
| `inttoptr` | Always `wildcard_prov`, which may access every allocated byte | `convert_impure_base` |
| `ptrtoint`, `ptrtoaddr` | One shared branch; no side effect | `convert_impure_base` |
| `addrspacecast` | Error: unimplemented | `convert_impure_base` |
| GEP | Keeps the base provenance. `nusw` and `nuw` checked. `inbounds` is `nusw` plus a null check; object bounds are not checked | `Operations/Gep.v` |
| `icmp` | Addresses only | `Operations/Compare.v` |
| `freeze` | A poison pointer becomes `null` (via `Draw`); bytes freeze per bit and keep pointer bits | `Operations/Freeze.v` |
| `free` | Looks up the raw address in the heap; no provenance check | `Implementations/Memory.v` |
| Address reuse | Bump allocator above the highest live key; a reused address gets a fresh id, so stale pointers are UB | `Handlers/Memory.v` |
| Globals, functions | Each is an allocation in the initial frame with fresh provenance; constants are not read-only | `TopLevel.v` |
| Lifetime markers | No-ops | `libll/rust-intrinsics.ll` |
| `ptrmask` | Absent (falls through to an uninterpreted external call) | |
| `noalias`, `captures`, `nofree`, `readonly` | Parsed, no semantics | `Syntax/LLVMAst.v` |

Defined but unused: `aid_access_allowed`, multi-element provenance sets, the
`None` allocation id, and the `Cexposed_prov` choice (its handler returns
`None` and nothing calls `exposed_prov`).

**Choice infrastructure.** The memory monad `memS` already has an `Mchoose`
constructor over `memC` (`Interfaces/Memory.v`). Every choice is resolved
deterministically today:

| Choice | Today's handler | As a real choice |
|---|---|---|
| `Cnext_key size align` | first aligned key above the highest live key | any free, aligned range (or OOM in the finite model) |
| `Cfresh_prov` | counter, `N.succ` | any unused id |
| `Cexposed_prov` | always `None` | pick among exposed provenances (angelic) |
| `Draw dt` (`DrawE`, for `freeze`) | the type's default | any value; for a pointer, any address with no provenance |

`Handlers/Memory.v` has a commented-out `memM_model` stub marked "branching
based on ctrees". The `memS` level is therefore the natural place to write
the provenance model: it does not depend on whether the tree underneath is
an itree or a ctree.

**Theory.** The infinite-to-finite refinement requires provenance to be
syntactically equal on both sides (`I2F_Addr`), equal allocation ids per
byte, equal `state_provenance`, and identical answers to every `Mchoose`
(`I2F_Mchoose`). `MemoryBytesFacts.v` proves the byte round trip preserves
"pointer bits with their provenance" and that provenance read at an integer
type "stays lost". Nothing proves an aliasing or non-interference property.

**Tests.** `tests/ub/provenance.ll` covers cross-object GEP, stale pointers
and `inttoptr`. Its round-trip and multi-based `inttoptr` cases pass only
because of wildcard provenance. No test covers `ptrtoaddr`, `addrspacecast`
or `ptrmask`.

## 2. LangRef (trunk)

- **No provenance section.** The "Pointer Aliasing Rules" still say "A
  pointer value formed by an inttoptr is based on all pointer values that
  contribute (directly or indirectly)". This is integer provenance, which
  the RFC calls non-viable.
- **Capture table** (Pointer Capture): "ptrtoint: Captures address and
  provenance." "icmp, ptrtoaddr: Captures only address." GEP, `bitcast`,
  `addrspacecast`, `select`, `phi` capture nothing.
- **`ptrtoint`** "always captures address and provenance". **`ptrtoaddr`**
  operates on the index bits only and "does not capture the provenance".
  The **`inttoptr`** entry says nothing about provenance.
- **`icmp`** on pointers "is equivalent to `icmp` on the `ptrtoaddr` of the
  pointers".
- **Byte type** has landed, with `bitextract` and `bitinsert`. A `bitcast`
  from bytes to a pointer gives that pointer if "all bits of `value` are
  from the same pointer and are correctly ordered", otherwise "a pointer
  with the address given by the integer value of the input, and without
  provenance". To an integer: "their provenance stripped without being
  exposed". Loads at a different type are defined by reference to `bitcast`.
  Vellvm already implements these rules. Vellvm does not have `bitextract`
  or `bitinsert`.
- **`inbounds`**: with any non-zero index, the base must be in bounds of
  "the allocated object that it is based on", and stay so at each step;
  "being in-bounds of a deallocated object is sufficient". Violations give
  poison.
- **`freeze`** of an `undef` or `poison` pointer gives "a non-dereferenceable
  pointer".
- **`llvm.ptrmask`**: result and argument "are based on the same underlying
  object".
- **Lifetime**: loading from a stack object outside its lifetime "returns a
  poison value"; storing is UB.
- **Allocated objects**: bytes "can only be read or written through a
  pointer that is based on the allocation value".
- **Attributes**: `captures(address, address_is_null, provenance,
  read_provenance)`; `nofree` gives the callee "a new pointer with the same
  address and a derived provenance".

## 3. The RFC

- A pointer has an address, optional non-address bits and external state,
  and a provenance. Provenance has a spatial part (it may not span objects)
  and a temporal part.
- Kinds: **per-allocation**, **nullary** (null, `undef`/`poison` pointers,
  pointers read from integer bytes) and **derived** (a subset of a parent's
  permissions). There is no wildcard. Integers carry no provenance.
- GEP, `select`, `phi`, aggregates, calls, `bitcast` and `addrspacecast`
  propagate provenance.
- Accessing memory without covering provenance is UB. `inbounds` with a
  non-zero offset is poison if the pointer has nullary provenance or the
  result leaves the spatial provenance; temporal provenance is ignored here.
- **`ptrtoint` exposes** its argument's provenance. `ptrtoaddr`, `icmp` and
  integer loads do not.
- **`inttoptr`** picks a provenance from the previously exposed set, or
  memory outside the abstract machine. The choice is **angelic**: one that
  makes execution well defined; if none exists, UB. The choice is fixed once
  the pointer is used in a provenance-restricted operation.
- Memory bytes hold a value and a provenance. A pointer load yields the
  provenance if all bytes share one, else nullary. `memcpy` is defined via
  the byte type and preserves provenance.
- **Optimization consequences.** Not allowed: deleting an unused `ptrtoint`,
  moving `inttoptr` before `ptrtoint`, folding `inttoptr(ptrtoint p)` to
  `p`, CSE of two `inttoptr`s of the same integer. Allowed: deleting an
  unused `inttoptr`, CSE of `ptrtoint`, folding `ptrtoint(inttoptr i)` to
  `i`.
- **Address nondeterminism** justifies eliding the exposure of an alloca
  whose address is never observed. The RFC notes this is "somewhat
  problematic" in finite memory.
- **Provenance monotonicity**: more provenance only makes a program more
  defined.
- **Left open**: constant-expression `ptrtoint`, `noalias`, unstable
  pointers, the mapping from C.

### Working-group notes

- Known provenance issues: `inttoptr(ptrtoint x) -> x` (#33896); replacing a
  pointer by an "equal" one (#220206, #163144); `i8` incorrectly preserving
  provenance (#36817); alloca address equality (#34450, #45725).
- April: "Adding provenance to load/store and adding the byte type are
  mostly agreed upon. The inttoptr and ptrtoint parts remain open." Also no
  agreement on whether a pointer can carry several provenances.
- June: allocator provenance as a tree, where each allocation adds a leaf
  and disables its parent, and deallocation restores it.
- November: allocation elision can turn an out-of-memory program into an
  infinite loop, so several allocations "must" be able to share an address
  in finite memory.

## 4. Gaps

Vellvm already agrees with the RFC on memory and type punning: per-byte
provenance, non-exposing integer loads, pointer loads of mixed bytes,
provenance-preserving `memcpy`, GEP propagation, address-only `icmp`. The
gaps are:

1. **`inttoptr` is too permissive.** Wildcard lets a callee write a caller's
   unescaped alloca by guessing its address.
2. **No exposure.** `ptrtoint` needs an effect; `ptrtoaddr` must stay pure.
   Both are already `Conv` memory events.
3. **No allocation records.** Memory has a per-byte id but not an object's
   base, size or liveness, so `inbounds` cannot be checked, least of all
   against a dead object.
4. **`free` and lifetime** ignore provenance and liveness.
5. **No derived provenance**, which `captures`, `nofree` and `noalias` need.
6. **All choices are deterministic**, so address nondeterminism, which the
   RFC's exposure-elision argument and the alloca-equality issues depend on,
   cannot be expressed.
7. **The infinite-to-finite refinement** demands identical choice answers.
   With real branching it becomes a simulation, which is a rewrite.

## 5. Two kinds of choice

The model needs both kinds of nondeterminism.

- **Demonic** (the program must be correct for every outcome): allocation
  address, `freeze`, fresh ids. These map onto ctree branching.
- **Angelic** (the program is defined if some outcome avoids UB): the
  provenance picked by `inttoptr`. Branching does not express this.

Angelic choice cannot be encoded as a demonic guess plus discarding wrong
guesses, because "UB only if every guess fails" is not a local condition.

## 6. Sketch: angelic choice over ctrees

The idea is that UB needs no separate treatment. It is the empty angelic
choice, so one definition covers both.

### 6.1 The event

Demonic choice stays on the native branching nodes. A non-branching `Vis`
event is co-opted for the angel.

```coq
Variant AngelE : Type -> Type :=
| Angel (X : Type) : AngelE X.

Definition angel {E B} `{AngelE -< E} X : ctree E B X := trigger (Angel X).

(* UB is the angel with nothing to choose from. *)
Definition ub {E B R} `{AngelE -< E} : ctree E B R :=
  x <- angel void ;; match x with end.

(* "assert P, else UB" *)
Definition assume {E B} `{AngelE -< E} (P : Prop) : ctree E B unit :=
  _ <- angel P ;; ret tt.
```

Dually, the empty demonic choice is `Stuck`: no behaviours, so it refines
everything. The existing rule that the finite side may always run out of
memory has that shape, so OOM may fit the same scheme.

For provenance, the memory handler turns `Cexposed_prov` into
`angel { p | In p exposed }` rather than a branch. The event stays in the
tree up to the top level.

### 6.2 What refinement must mean

Write `t ⊑ s` for "target `t` refines source `s`".

| Choice | In the source | In the target |
|---|---|---|
| Demonic (branch) | prover picks one | must hold for all |
| Angelic (`Angel X`) | must hold for all `x` | prover picks one |

The source-angelic row is the usual law: an angelic choice is refined by
exactly what refines every alternative. With `X := void` this gives both UB
facts: anything refines source UB, and a target can be UB only if the source
already was.

### 6.3 Reference definition

A resolution replaces every `Angel` node by one of its children, or gives up
with an explicit UB leaf. The choice may differ along different paths.

```coq
CoInductive resolve
  : ctree (AngelE +' E) B R -> ctree (UBE +' E) B R -> Prop :=
| res_ret r :
    resolve (Ret r) (Ret r)
| res_br c k k' :
    (forall x, resolve (k x) (k' x)) -> resolve (Br c k) (Br c k')
| res_vis e k k' :
    (forall x, resolve (k x) (k' x)) ->
    resolve (Vis (inr e) k) (Vis (inr e) k')
| res_pick X k x t' :
    resolve (k x) t' -> resolve (Vis (inl (Angel X)) k) (Guard t')
| res_giveup X k :
    resolve (Vis (inl (Angel X)) k) (trigger UB)
(* Step / Guard / Stuck: structural *).

Definition refines t s :=
  forall s', resolve s s' ->
  exists t', resolve t t' /\ t' ≲ s'.
```

`≲` is the UB-aware demonic refinement the ctrees work needs anyway.
`res_giveup` is harmless under the universal quantifier and is what makes
`angel void` resolvable.

### 6.4 Proof technique: alternating simulation

Quantifying over whole resolutions is awkward in proofs. Add a simulation
with these clauses on top of the ordinary step-matching clause, and prove it
sound for `refines`.

```coq
| sim_angel_src X k : (forall x, sim t (k x)) -> sim t (Vis (Angel X) k)
| sim_angel_tgt X k : (exists x, sim (k x) s) -> sim (Vis (Angel X) k) s
```

The one-sided moves should be inductive, nested inside the coinductive
synchronized steps, like the one-sided tau rules of `eutt`. Otherwise an
infinite run of angel choices on one side is accepted vacuously. This is the
`Guard^ω` problem from `meeting-notes/testing-and-ctrees-20261008.md` again.

### 6.5 Obligations

- **Soundness** of the simulation for `refines`. The converse will not hold.
- **Congruence** for `bind`, `iter` and `mrec`.
- **Interpretation**: `interp h` is monotone for handlers that leave
  `AngelE` alone. This needs `resolve` to commute with `interp`.
- **Executable interpreter**: `exec s ⊑ s`, where `exec` has no angel. It
  says the interpreter's run lies inside every non-UB resolution.
- **Choice-insensitivity of the provenance model**: any two non-UB
  resolutions of an `inttoptr` are ordered by refinement. Without this no
  executable interpreter can exist. It is the formal content of the RFC's
  monotonicity claim.

### 6.6 The executable scheduler

`inttoptr` mints a fresh provenance variable, restricted to what was exposed
at that point. The memory state binds it at first use.

- For memory accesses this is exact: at most one live exposed allocation
  contains a given address.
- For `inbounds` it is not obviously exact. The check yields poison rather
  than UB and applies to dead objects too, so several candidates can satisfy
  it at one address. The scheduler must end up with the most-defined
  candidate, which suggests narrowing a candidate set rather than binding at
  first use.
- Derived provenance makes this harder, because several provenances can then
  share an address.

### 6.7 Open points

- **Quantifier order.** In `refines` the target's resolution may depend on
  all of the source's, including choices on other paths. The simulation is
  stricter. Check the permissive version against the RFC's examples.
- **UB after visible events.** The simulation preserves events before the UB
  point, so UB does not "time travel". The working-group notes show this is
  open upstream.
- **Layering.** `AngelE` must survive every handler, so the top-level theorem
  is over trees that still contain it.
- **Library fit.** The ask/receive split of `Vis` transitions in the ctrees
  refactor may change the details.
- **Does the planned ctrees refinement already support dual
  nondeterminism**, or UB in a way that encodes it?

### 6.8 Precedent

Conditional Contextual Refinement (Song et al., POPL 2023; see Sources) uses
angelic and demonic choice as events in interaction trees. From memory, and
to be checked against the paper: the events are called `take` (angelic) and
`choose` (demonic), the simulation has the same four rules as the table in
6.2, and UB is defined as `take` over the empty type, with "no behaviour" as
`choose` over the empty type. If that is right, their simulation and its
congruence proofs are the closest existing template for 6.3 and 6.4.

The underlying algebra is the refinement calculus (Back and von Wright),
where `abort` is the empty angelic choice and `magic` the empty demonic one.

## 7. Plan

1. **Specify the choices.** For each choice event give its answer set, say
   whether it is demonic or angelic, and record the state it depends on: the
   exposed set, and allocation records with base, size and liveness.
2. **Write the model in `memS`.** Exposure in `ptrtoint`; pure `ptrtoaddr`;
   `inttoptr` through `Cexposed_prov`; bounds-checked `inbounds`;
   provenance-checked `free`; lifetime markers.
3. **Keep a deterministic handler** as the executable scheduler (6.6).
4. **Test corpus** from the RFC's examples and the known-issues list, with
   expected outcomes stated against the specification. Revisit the cases in
   `tests/ub/provenance.ll` that rely on wildcard.
5. **When ctrees lands**, add the branching handler and `AngelE`, and state
   that the scheduler refines the model.
6. **Later.** Derived provenance and the attributes that need it, `ptrmask`,
   `addrspacecast`, read-only constants, `null_pointer_is_valid`,
   constant-expression `ptrtoint`, allocator provenance.

## 8. Open decisions

- **Follow the RFC rather than LangRef's "based on all contributing
  pointers" rule?** Tentatively yes: it is where the working group is
  heading and matches what Vellvm already does for memory.
- **Answer set of `Cnext_key`.** May an allocation reuse or overlap the
  address of a dead or unobserved allocation? This is tied to the
  allocation-removal problem and to the finite-memory conclusion in the
  November notes.
- **Angelic choice**: a distinct event with dual refinement (section 6),
  late binding written into the specification itself, or both with a
  refinement proof between them. Tentatively both.
- **Proof repair**: keep the infinite-to-finite refinement green at each
  step, or repair it once after steps 1 to 4.
