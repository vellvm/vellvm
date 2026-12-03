# Ghost allocations

Notes on the third outcome of `alloca` in the ctrees memory model: what it
is, why it is `Stuck` and not UB or poison, what it justifies, and what it
obliges us to prove. Written 2026-12-03, branch `ctrees`. The analysis that
led here, with the alternatives, is in `ctrees-port.md` ("Allocation failure
and ghost allocations"); this file is the summary.

## The outcome

A stack allocation is a demonic choice with three kinds of answer:

1. **Placed** at a free, aligned, non-null address whose range exists.
2. **Failed**: a visible out-of-memory event, and the program stops.
3. **Ghost**: the allocation returns a pointer and reserves nothing.

A ghost has a fresh provenance id and an allocation record (base, size,
liveness, and a ghost flag), but no bytes. Its address is an arbitrary
aligned, non-null address that is *not reserved*: later allocations may
overlap it.

A memory access through a ghost has **no behaviour**: the execution does
not exist (`Mstuck` in the memory monad, `Stuck` in the tree). That is
neither UB nor an error.

## Why "no behaviour", not UB or poison

The purpose is to justify removing an allocation: the source must be able
to match a target that never allocated. The source's choice is demonic, so
in a refinement proof it is the prover's.

- If the unallocated branch returned **poison**, or made later accesses
  **UB**, the prover would pick it at every `alloca` that is later stored
  through. Source UB is refined by anything, so every program using stack
  memory would be refined by every target.
- With **`Stuck`**, a source branch that picks the ghost and then uses it
  has no behaviour, so it cannot simulate a live target. The prover can
  only pick the ghost where the pointer is never accessed, which is the
  side condition of the optimization.

So the ghost is the "this branch can be pruned" reading made formal: the
demon may refuse to allocate exactly when nobody will notice.

## What observes a ghost

| Operation on a ghost pointer | Result |
|---|---|
| load, store (non-zero size) | `Stuck` |
| `free` | `Stuck` |
| `ptrtoint` | `Stuck` |
| `icmp`, `ptrtoaddr` | the ghost's address |
| GEP | computed; `inbounds` checked against the record's bounds |
| lifetime markers | set the liveness flag only |
| storing or loading the pointer value itself | allowed |

Two of these rows are design decisions.

- **`ptrtoint` is `Stuck`**, so a ghost's id never enters the exposed set
  and `inttoptr` can never recover it. Ghosts do not interact with the
  angelic choice of provenance.
- **Lifetime markers are not accesses.** Otherwise an `alloca` whose only
  remaining uses are markers, which is what dead store elimination leaves,
  could never be a ghost.

The ghost flag lives in the allocation record, not in the pointer. Derived
pointers (GEP, copies through memory) keep the id and need nothing.

## The address of a ghost

`icmp`, `ptrtoaddr` and the `nusw`/`nuw` checks read the address without
the memory state, so they cannot see the record. Three options were
considered: make them `Stuck` by marking the pointer; turn them into memory
events; or give the ghost a real but unreserved address. We took the last.

The cost is in what the model promises the programmer. A never-accessed
`alloca` may be a ghost whose address equals another object's, so `a == b`
on two distinct, never-accessed allocas may be true in the model. This is
the alloca-equality territory that is open upstream. It is the weakest
choice and can be tightened to "comparison of a ghost is `Stuck`" without
changing the record.

One known gap: a load of stored pointer bytes at an integer type does not
see the ghost.

## Impact on optimizations

Within one model (source and target both infinite, or both finite):

| Transformation | Justified by |
|---|---|
| Remove an unused `alloca` | ghost: the source picks it, memories agree |
| mem2reg, SROA | rewrite loads and stores with the allocation real, then remove the now unused `alloca` by a ghost |
| Fold `%a == %b` to false for distinct allocas, then remove them | fold with real addresses, then ghosts |
| Elide an unused allocation in a loop | ghosts: the source diverges too, instead of running out of memory |
| Reorder two allocations | placement: the source picks the target's addresses |
| Add an allocation (inlining, spills) | not ghosts; needs the OOM cut in the relation |
| Remove an `alloca` whose address is observed by `ptrtoint` | not justified, correctly |
| Merge allocas with disjoint lifetimes | none of the three outcomes; needs markers that release the address |

The loop row is the one that failure alone cannot give: without ghosts,
the source of a loop that allocates and never uses must eventually fail in
a finite memory, while the optimized target runs forever.

Ghosts remove allocations; they never add them. A target allocation with
no source counterpart still needs out-of-memory to be cut by the relation.

## Relation to `Stuck`, and what it does to refinement

Ghosts make `Stuck` reachable in the model, and give it a definite meaning:
the empty set of behaviours. Two consequences for the refinement relation.

- **Source side.** A stuck source branch matches nothing. This is what
  makes the ghost safe to offer.
- **Target side.** A stuck target is refined vacuously: it has no
  behaviour to match. A target that picks a ghost and accesses it is
  stuck, and that must be acceptable. So the liveness clause of the
  relation can be about divergence only; it cannot require the target to
  keep going.

The second point is the price. `Stuck` now refines everything, so a
refinement theorem about a target says nothing unless the target is known
not to be stuck.

## The need for progress

The executable semantics is the model with its choices resolved by a
scheduler, and it is proved to be simulated by the model. With ghosts in
the model that theorem alone is too weak: an executable that got stuck
would satisfy it. We need, separately:

> The executable semantics never picks a ghost and is never stuck.

"Never picks a ghost" is by construction: the scheduler answers placement
with the bump allocator's address, or with failure when that range does not
exist (finite model only). "Never stuck" is a theorem, and the shape of the
argument is an invariant: no allocation record is a ghost.

Status:

- **Proved, per event.** From a ghost-free state, with any scheduler that
  makes no ghost, every memory and intrinsic event ends in a value, OOM,
  UB or an error, never `Stuck`, and leaves the state ghost-free. The
  initial state is ghost-free. (`Theory/MemoryProgress.v`,
  `Theory/CTree/MemoryExec.v`.)
- **Not yet proved, whole program.** The lift through the interpreter is
  missing. Scheduling has been shown to commute with interpretation (the
  fusion law, now in the ctrees library), so the remaining statement is
  about a single fold.
- **A second source of `Stuck`** has to be excluded in the statement:
  `freeze` at a type with no default value is genuinely stuck in the
  executable. These are the only two places the semantics writes `Stuck`.

The same obligation falls on any other target semantics we relate to the
model, for instance a backend: its refinement theorem needs a progress
theorem beside it.

## Scope and limits

- **Stack only.** Ghosts are offered for an `alloca` of non-zero size in a
  function's frame. Globals and `main`'s arguments (bottom frame) have
  static storage and are never ghosts. Size-0 stack objects are always
  placed, because every call allocates one for its variadic arguments.
- **`malloc` is undecided.** There, "return null without allocating" is
  real behaviour and may be the better third outcome.
- **Use after return.** A ghost's record is never dropped, so a use after
  the function returns is `Stuck` where a real `alloca` gives UB. The UB
  is still present on the branch that places the object, so the program is
  still UB overall.
- **Initially dead allocas** are not modelled: a store before
  `lifetime.start` is not caught. That needs a static pass and is on hold.

## Testing

The scheduler takes a setting: place (the executable), ghost every
`alloca`, or fail every `alloca`. All three are refinements of the model.
The driver flags are `-ghost-allocas` and `-fail-allocas`; the harness has
`ASSERT STUCK`, `ASSERT OOM`, and the prefixes `ASSERT GHOST` and
`ASSERT NOSTACK`. See `tests/memory/ghost-alloca.ll` and
`tests/memory/alloca-fail.ll`.
