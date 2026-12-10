# Ghost allocations

**Status (2026-12-10): removed.** The branch `no-ghosts` takes ghost
allocations out of the model; this note describes the design as it is on
the branch `ctrees`, and is kept for reference. What stays on
`no-ghosts`: allocation records, failure of `alloca` as out of memory,
and `malloc` returning null.

Notes on the third outcome of `alloca` in the ctrees memory model: what it
is, why it is `Stuck` and not UB or poison, what it justifies, and what it
obliges us to prove. Written 2026-12-03, branch `ctrees`. This file is the
summary of the analysis; `ctrees-port.md` lists the change among the others
of the port.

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
| `free` | stack ghost: UB, as for any stack object; heap ghost: allowed, drops the record |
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
- **Proved, whole program.** For every program and every scheduler that
  makes no ghost, the tree the driver runs has no reachable `Stuck`
  (`interpreter_progress`, `Theory/CTree/DenotationProgress.v`, on top of
  `Theory/CTree/ExecProgress.v`). The statement is about nodes, not
  transitions: it does not say that the tree is productive.
- **The second source of `Stuck`** was `freeze` at a type with no
  default value. The denotation now raises an error there, so no
  hypothesis on the program is needed. The only other `Stuck` is the
  filter after `freeze`'s draw, which the default value passes.

The same obligation falls on any other target semantics we relate to the
model, for instance a backend: its refinement theorem needs a progress
theorem beside it.

## Scope and limits

- **Which stack objects.** Ghosts are offered for an `alloca` of non-zero
  size in a function's frame. Globals and `main`'s arguments (bottom frame) have
  static storage and are never ghosts. Size-0 stack objects are always
  placed, because every call allocates one for its variadic arguments.
- **`malloc`** has the same three outcomes, with two differences (see
  the next section).
- **Use after return.** A ghost's record is never dropped, so a use after
  the function returns is `Stuck` where a real `alloca` gives UB. The UB
  is still present on the branch that places the object, so the program is
  still UB overall.
- **Initially dead allocas** are not modelled: a store before
  `lifetime.start` is not caught. That needs a static pass and is on hold.

## The heap

`malloc` is a demonic choice of the same three kinds, decided 2026-12-03.

- **Failure is a null return**, not an out-of-memory event, for C
  compatibility: a target whose `malloc` returns null and takes its error
  path must have a source counterpart. The objection to an "unusable
  pointer" outcome for `alloca` does not apply: a program can check for
  null, so the demonic null branch makes UB only the programs that
  dereference unchecked, which are UB in C.
- **Freeing a heap ghost is allowed.** It drops the record, as freeing a
  real block does, so a second `free` or a later use is UB. Without this
  an unused `malloc`/`free` pair could not be removed.

Access and `ptrtoint` through a heap ghost are `Stuck`. A heap ghost is
not null, so on the ghost branch a null check is false: that is what
justifies folding the check when the pair is removed. `malloc(0)` may
return null as well. (Known difference with C, to revisit: a non-null
`malloc(0)` is not guaranteed distinct from other allocations, which
C11 7.22.3p1 asks for; only pointer comparison can tell.)

In a finite heap a loop that allocates and never uses must eventually see
null, while the optimized target stays on the success path forever; as
for the stack, it is the ghost, not the failure outcome, that justifies
the removal.


The scheduler takes a setting: place (the executable), ghost every
`alloca`, fail every `alloca`, ghost every `malloc`, or make every
`malloc` return null. All are refinements of the model. The driver flags
are `-ghost-allocas`, `-fail-allocas`, `-ghost-mallocs` and
`-fail-mallocs`; the harness has `ASSERT STUCK`, `ASSERT OOM`, and the
prefixes `ASSERT GHOST`, `ASSERT NOSTACK`, `ASSERT HEAPGHOST` and
`ASSERT NOHEAP`. See `tests/memory/ghost-alloca.ll`, `alloca-fail.ll`,
`malloc-ghost.ll` and `malloc-null.ll`.
