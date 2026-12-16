# A bounded memory with an unknown bound: a thought experiment

Status: speculation, written 2026-12-16. Not a proposal for Vellvm and
not part of the design in `vellvm-refinement.md`. Nothing here is
checked in Rocq.

## The suggestion

As Steve reported it, from Peter Sewell, who dislikes Vellvm's
infinite (unbounded) memory model:

- memory is bounded, and the bound is unknown. One way to make that
  precise: the whole semantics takes the bound as a parameter, and
  results are proved for every bound;
- refinement "ignores" running out of memory in some way, perhaps: a
  situation in which both the source and the target run out does not
  count.

Steve's questions: would refinement pick the same bound for the source
and the target? Would some optimizations, `mem2reg` in particular, be
easier to justify?

What follows is a reconstruction of what the suggestion could mean. It
is not taken from anything Sewell wrote.

## Short answer

A bounded model could make `mem2reg` easier, but only in the variant
where the source is given a larger bound than the target. With the
same bound on both sides, allocation removal needs the source's
running out of memory to cancel all obligations, and the proof is no
easier.

## Two ways to make it precise

Write `P_N` for the behaviour of program `P` with bound `N`.

### Same bound: for every `N`, `T_N` refines `S_N`

- Removing an allocation means the source needs more memory. At a
  tight `N` the source runs out where the target does not.
- So this works only if "ignoring OOM" means that a source run that
  runs out carries no obligation: a cut on the source side.
  `vellvm-refinement.md` rejects that cut (decision 16) because, when
  an allocation may fail at any time, every allocating program is then
  refined by anything. Here it is more defensible: with a fixed bound,
  and OOM only on real exhaustion, it reads "no guarantee on a machine
  where the source itself does not fit". CompCertS (Besson, Blazy,
  Wilke), as remembered and not re-read, has a result of this shape:
  the compiled program uses no more memory than the source, so it runs
  wherever the source does.
- It does not help the proof. The source's extra block still sits at
  an address below `N` that the target may allocate later, so the
  source must be placed with knowledge of the target's future choices
  (`vellvm-refinement.md`, O10). As a statement about traces it holds
  (a placement exists unless memory is tight, and then the source runs
  out, which is cut); as a simulation it needs prophecy.

### Different bounds: for every `N` there is `M >= N` with `T_N` refining `S_M`

- This is the finite shadow of decision 16: "a source that is large
  enough" in place of "an infinite source". For finite runs the two
  agree; they differ on a source that runs forever using ever more
  memory, which no finite target matches without running out anyway.
- It helps `mem2reg` directly. The source places the removed blocks at
  addresses in `[N, M)`, which the target can never allocate. No
  knowledge of the future is needed and no collision is possible. The
  addresses of those blocks are never observed (that is what makes the
  allocas promotable), so it does not matter that the target has no
  such addresses.
- It composes: each pass raises the bound, so a chain of passes gives
  increasing bounds, `T_N` against `U_M` against `S_K` with
  `K >= M >= N`.

So, to "would refinement pick the same bound?": it should not, if
allocation removal is the goal.

## Where the different-bounds variant has trouble

- **How much more room.** Removed allocas live as long as their
  frames. Recursion depth is unbounded while the target's memory use
  stays fixed, because the model charges nothing for frames. So no
  finite `M` works uniformly, unless the model also charges for stack
  frames. That would be more realistic, and may be part of the intent.
- **A ceiling.** If pointers are 64 bits wide, `M` cannot exceed the
  address space, so the theorem needs a side condition that the source
  still fits.
- **Bookkeeping.** Every pass that changes the use of memory has to
  say by how much. Unbounded integers exist to avoid this.

## What "ignore OOM" should not mean

If it means that every run ending in OOM is discarded, on both sides,
it is weaker than decision 16: a target that prints garbage and then
inevitably runs out would be acceptable. "The events before OOM are
preserved" should hold under any variant.

## What the suggestion gets right

The likely objection to the infinite model is faithfulness, and there
a bounded model is better.

- Pointer-sized integers keep their real width, so arithmetic on
  addresses wraps as on a machine. In Vellvm's infinite model they are
  unbounded, and some programs behave differently.
- Values have the same type on both sides. No translation between two
  domains of values is needed (what `Theory/I2F` does today).
- A program that allocates forever means "eventually runs out" at
  every bound. The infinite model says it runs forever.
- Every `S_M` is a machine that could exist.

## What could be taken from it without adopting it

The trick is independent of the bounded model: *put the source's
removed blocks where the target provably cannot allocate.*

- In Vellvm's setting: prove `mem2reg` as a finite-model target
  against an infinite-model source, with the removed blocks at
  addresses beyond the finite range.
- The catch is composition. Passes are to be proved from the infinite
  model to itself (decision 16), where the target can allocate
  anywhere. So this works for a pass at the end of the chain, or with
  an address region reserved for the purpose, which is the bound of
  this note under another name.
- Late realization of addresses (`vellvm-refinement.md`, O10, C28)
  avoids the question by giving such blocks no address at all. It
  remains the candidate; the reserved region is a fallback worth
  remembering if late realization turns out too costly.

## Open, if this is ever picked up

- What does Sewell actually propose? In particular: one bound or two,
  what is bounded (the address space, the total allocated, or the
  stack as well), and what "ignored" means for the events before OOM.
- Does charging for stack frames make a finite `M` sufficient?
- Is there a formulation with a fixed pointer width and no ceiling
  condition?
