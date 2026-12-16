# Implementing the refinement design: plan

*Written 2026-12-16, at the end of the design discussion. The design is
in `vellvm-refinement.md` (thirty-two decisions; the changes are the
C-items of its section 11) and the specification in
`vellvm-refinement-spec.md`. Parts II and III of the design document
are postponed until the implementation exists, since the details will
move as it is built. This file says how the work is to be cut up; it
should be corrected as we learn.*

## How the work is to be done

The aim is a history that a person can review: each commit does one
thing, and the definitions are the cleanest we can find for the idea.

**One concern per commit.** A commit is one of three kinds, and says
which in its subject line.

- *Mechanical:* a rename, a move, a change of signature threaded
  through its uses. No change of meaning. A reviewer skims it.
- *Definition:* new or changed definitions and the statements of the
  theorems about them, with as little proof as will build. This is
  what a reviewer reads closely, so it is kept short.
- *Proof:* proofs of statements already reviewed. Rocq checks these;
  the reviewer looks at the structure.

A change of meaning is never mixed with a rename, and a refactoring
that prepares a change comes before it, in a commit of its own.

**Every commit builds and passes the tests** (`make vellvm`, `make
test`, with a short timeout: a long compile is a hang). A commit that
changes the outcome of a test says which tests and why. No `Admitted`
enters the main line; a statement whose proof is not ready stays on
its branch.

**Reuse before writing.** Before a new definition, look for one in
Vellvm, in the ctrees library, and on the branches `provenance` and
`value-refinement`, which hold work the design now depends on. The
commit message names what was reused. Lemmas that are not about LLVM
IR go to the ctrees library, in a commit there first.

**One series per change, on its own branch,** cut from the integration
line and merged when reviewed. Series that do not depend on each other
do not sit on each other. Nothing is pushed unless Steve says so.

**The commit message** cites the decision and the C-item, and says in
a sentence what a reviewer should check.

## Shared abstractions to look for

These recur in the design. Each should be one definition with its
lemmas proved once, introduced by the first series that needs it and
used by the later ones. Whether each is warranted is to be judged when
the second use appears, not before.

- *A demonic choice filtered on the state* (decision 2): placement,
  `freeze`, the answers to pointer comparisons. One combinator, with
  the progress lemma "some candidate is accepted" as its obligation.
- *The angelic choice of a provenance among the exposed blocks:* one
  function for `inttoptr` and for pointers that arrive from an
  external call (decision 14 asks for exactly this).
- *The convention:* a relation on two states given by a predicate
  "shared" and a bijection on allocation ids. The matching of
  questions at external calls (decisions 7, 13, 24) and the convention
  at internal calls (decision 28) should be two instances.
- *Kinds of block:* stack, heap, global, function (decision 31), in
  place of separate treatments.
- *Attributes:* `apply_attrs` exists; new attributes extend that table
  and do not get code of their own at each use.
- *Unary specifications of functions* (decision 32), parallel to the
  relation on calls.

## The order

| Series | Content | C-items | Depends on |
|---|---|---|---|
| H. Housekeeping | commit what is pending, settle the base | C3 | |
| A. Small changes | failure kinds; failure as a source cut; three sites to UB; unknown intrinsics fail; exposure tests | C5b, C5, C4, C24, C43 | |
| P. Provenance | exposure, `ptrtoaddr`, angelic `inttoptr`, allocation records; the interpreter's late binding; function blocks and lookup by id | C19, C36, C45 (first half) | H |
| T. Attributes | a semantics for `readonly`, `captures`, then others, one per commit | C41, C33 | P |
| M. Addressless blocks | realization on observation; pointer comparisons; function addresses | C28, C45 (second half) | P |
| B. The boundary | exposure at calls; the observation and the snapshot; the guard on answers; call attributes in the event; no final memory | C20, C21, C29, C25, C30, C9, C8 | P |
| R. Renames | the names that say top and bottom | C1, C2 | a moment with no other branch open |
| V. Values | poison refinement and monotonicity | C6 | `value-refinement` branch |
| O. Observational refinement | the label relation; the statement; the trace-level definition and its link to `wsim` | C26, C22, C7, C10, C32, C13 | B, V |
| F. Function-level refinement | the convention; invariance under renaming of ids; reflexivity; adequacy; modules; unary facts | C39, C44, C46, C40, C27 | B, V, M for `mem2reg` |
| D. Theorems about the model | deadlock-freedom, consistency | C14, C15, C16, C35 | after P, M and B have settled the choices |
| L. Library | transitivity for heterogeneous labels, comparison with Chappe | C11, C12, C38 | any time; C38 low priority |

A and P do not depend on each other. T, M and B all sit on P and are
independent of one another, so they can be reviewed separately. V can
proceed in parallel with all of them.

## Where to begin next time

1. **Housekeeping (series H).** Three things are uncommitted and each
   needs Steve's word: `wsim_br` in the ctrees library (C3, mine,
   built); `full_obs` in `InterpretationStack.v` (Steve's); and which
   of the files in `notes/` are to be tracked (`ctrees-wip.md` never).
   Then name the integration line. The current branch `extcall-state`
   is the natural one.

2. **Assess the `provenance` branch before writing any provenance
   code.** It holds seventeen commits (exposed and derived provenance,
   through stage 4) that are not on the current line, and it was cut
   before the ghost allocations were removed and before
   `ExternalCallE` took a parameter, so it will not rebase cleanly.
   The first task of series P is a reading, not a change: what on that
   branch already implements decisions 7, 13, 14, 18 and 19; what the
   decisions add (exposure at external calls, erasure at the boundary,
   function blocks); and whether to rebase it, or to re-apply its
   commits one by one on the current line. The same reading is owed to
   `value-refinement` before series V. The outcome is a list of
   commits for series P, which Steve reviews before any is made.

3. **Series A meanwhile,** since it is small and touches nothing the
   provenance work does. In order, each one commit or two:
   - C5b: `raiseUB` at the three sites in `Libraries.v`;
   - C5: `fail_kind` in the payload of `Throw` (mechanical: every
     site becomes unclassified), then nothing else;
   - C4: failure as a cut on the source side (definition), then the
     proofs that mention the cut;
   - C24: the test "is an intrinsic" by the reserved prefix
     (definition), then failing at the call, with the no-op intrinsics
     added to the table first;
   - C43: the exposure tests, with expected results as the RFC has
     them (they will fail until series P; they go in `tests/failing`
     or are marked, as Steve prefers).

4. **Renames (series R) are deliberately not first.** They touch many
   files and would make every commit of the `provenance` and
   `value-refinement` branches conflict. They go in once those
   branches are reconciled.

## What is not planned yet

Series M, O, F and D are named and ordered here but not cut into
commits. Each gets its list of commits when it is reached, in the
light of what P and B turned out to be. The design of the realized
`mem2reg` model (series M) has rules on paper (decisions 26 and 30)
and no Rocq sketch; expect it to send changes back to the design.
