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
| A. Small changes | failure kinds; failure as a source cut; three sites to UB; unknown intrinsics fail; exposure tests | C5b, C5, C4, C24, C43 | |
| P. Provenance | exposure, `ptrtoaddr`, angelic `inttoptr`, allocation records; the interpreter's late binding; function blocks and lookup by id; provenances as sets, empty heap blocks, lifetime markers | C19, C45 (first half), C47 to C50 | K, for the angel |
| K. Relations on the memory monad | `mem_rel`, a relation on computations of the memory monad with its adequacy for the trees; the library that P, C44 and the convention use | part of C36; serves C44, C39 | |
| T. Attributes | a semantics for `readonly`, `captures`, then others, one per commit | C41, C33 | P |
| M. Addressless blocks | realization on observation; pointer comparisons; function addresses | C28, C45 (second half) | P |
| B. The boundary | exposure at calls; the observation and the snapshot; the guard on answers; call attributes in the event; no final memory | C20, C21, C29, C25, C30, C9, C8 | P |
| R. Renames | the names that say top and bottom | C1, C2 | a moment with no other branch open |
| V. Values | poison refinement and monotonicity, down to the model with the angel from `main` | C6 | `value-refinement` branch; P |
| X. Relations indexed by a world | a relation on pointers, and with it the label relation of `wsim` and the relation on states, indexed by a world that grows during a run; one design for three worlds: the answers given to the angel (C36), the bijection on the ids of shared blocks (C39, C44), and which blocks have an address (C28); then the theorem that the interpreter refines the model with the angel, with late binding as a translation | C36; serves C39, C44, C46, C28 | V; K has `mem_krel` for the memory monad; W for the hypothesis of C36 |
| O. Observational refinement | the label relation; the statement; the trace-level definition and its link to `wsim` | C26, C22, C7, C10, C32, C13 | B, V |
| F. Function-level refinement | the convention; invariance under renaming of ids; reflexivity; adequacy; modules; unary facts | C39, C44, C46, C40, C27 | B, V, X for the bijection, M for `mem2reg` |
| D. Theorems about the model | deadlock-freedom, consistency | C14, C15, C16, C35 | after P, M and B have settled the choices |
| L. Library | transitivity for heterogeneous labels, comparison with Chappe | C11, C12, C38 | any time; C38 low priority |
| W. Well-formedness | a predicate on the syntax of a module that theorems take as a hypothesis, with a checker: lifetime-marker arguments, SSA, a struct index of `getelementptr` is an `i32` constant | C51 | none; C36 needs the clause for lifetime markers |

A and P do not depend on each other. K depends on neither, and P needs
it only for its last step, the angel. T, M and B all sit on P and are
independent of one another, so they can be reviewed separately. V can
proceed in parallel with all of them.

## Status on 2026-12-18

This section records where the work stands. The section "Where to begin
next time" at the end of it is the place to resume from; the section
after that is the plan as first written, kept for the record.

**In one table.**

| Series | Status | What is left |
|---|---|---|
| K | done, merged into `extcall-state` | lemmas about the operations, written by each user |
| P | done, merged into `extcall-state` on 2026-12-18 | nothing in the series; C36 moved to V and from there to X, the static check of lifetime markers to W |
| A | done (C5b, C5, C4, C24), merged into `extcall-state` on 2026-12-18 | C5a, sorting the failures by kind, stays lazy |
| T, B | not started | unblocked now that P is merged; independent of each other |
| M | not started | Q24 is answered (decision 36); no Rocq sketch yet; begins with the conjecture about the ghost model |
| V | done on 2026-12-21, on `series-V-values` (not merged): C6. The relation; the operations, the bytes and the memory; the denotation, with the intrinsics; the handlers of the states; the top level, to `model_angel_main`. Nothing admitted | nothing in the series. Its theorems from the handlers down are about `interp_mcfg_angel`; that the model the interpreter runs refines it is C36, now in X |
| X | in the tree on 2026-12-23, on `series-X-worlds` (from `series-V-values`; not merged), all stages: `Theory/WSimK/` (stages 1, 2), `Theory/World.v` and the files of series V from `DenotationRelations.v` to `TopLevelMonotone.v` at a world, in place, with `ModelMonotone.v` for the statement with no world (stages 4 to 6), `Theory/ImplRefinesModel/` (stages 7, 9: `late_refines_model_main`, `interpreter_refines_model`). Stage 8 was done before the series (`Handlers/MemoryLate.v`). Nothing admitted. The design log is `notes/series-x-design-log.md` | the statement of C36 by addresses (design log, entry 25, points 1 and 2). C36 assumes `marker_named`, for series W; traces with the angel wait for series O; the lenses other than `no_obs` for series F |
| W | not started | C51 |
| R | the order of arguments is done (2026-12-18, merged into `extcall-state` the same day) | the names: C1, C2, and those listed below |
| O, F, D, L | not started | as in the order table |

**Series P was merged on 2026-12-18,** by fast-forward: `extcall-state`
and `series-P-provenance` point at the same commit, the one that adds
this paragraph. The checks made before the merge are under "The test
baseline" below. The next paragraph describes the branches as they were
the day before.

**Series A on 2026-12-18.** `series-A-small` was rebased onto the
merged tip; the failure kind had to be added at three sites that P and
K brought. Then, in order:

| Commit | Content |
|---|---|
| `79da14da` | C4: `ub_top` and `ub_bot` hold failure, each case named |
| `579f7fa7` | `F2I_memM_model` is a corollary of `mem_rel_model`, and moves to `MemRel/MemRelI2F.v` |
| `0226d85e` | `eou_rel` in place of `I2F_EOU` and `F2I_EOU` |
| `2b8ae32b` | the lemmas about `eou_rel` take its name and move to `Theory/EOURel.v` |
| `65145897` | `cfin` chooses its lemma by the shape of the goal |

Replacing `I2F_EOU` reached further than its own rule. `I2F_EOUP` and
`I2F_memS` had the same rule, both sides fail, and the lemmas that pass
between them and `eou_rel` need it to be a cut of the source in all
three; so it is. `no_cut`, which says that a computation whose result
is matched on takes no cut, now excludes failure as well; the byte
computations it is proved of never fail.

The last commit is a repair. `cfin` tried `F2I_cfg_raise` on goals that
are undefined behaviour, and the unification that fails there was slow:
a minute for `I2FInstr.v`, and no return at all once
`IntrinsicsDefinitions.v` had one more definition. A compile of that
file that takes more than a few seconds is this again.

C24 is done (2026-12-18, the commit after the table's last), in a
form settled with Steve. It is not a test on the name at the call
site, as the design sketched, because libll *defines* some `llvm.`
names (`llvm.dbg.declare`, `llvm.expect.i1`, `llvm.fmuladd`): that is
how an intrinsic that can be written in LLVM IR is supported without
being part of the semantics, and so without a share in every proof.
The meaning of a call to `llvm.x` is looked for in three places, in
order: in Rocq (`intrinsic_table`, tested first by `Denotation.v`); in
LLVM IR (a module of the program defines the name); nowhere, and then
the call fails with the kind unsupported. For the third case
`unsupported_intrinsics` gives the denotation `unsupported_intrinsic`
to the names that are declared, have the prefix, are not in the table
and are not defined; `named_functions` in `TopLevel.v` is that list
after the library functions. `Denotation.v` did not change, and no
test outcome did, so no no-op intrinsic had to be added to the table.

Left open by it: a table name that a library also defines is served by
Rocq, silently; a call to an `llvm.` name with no declaration fails at
the lookup of the global, unclassified; both are clauses for C51. An
`invoke` of an unsupported intrinsic was not tested. The driver does
not show the kind of a failure. `address_one_library_function` and the
binder `libraries` now also serve these intrinsics and could be
renamed.

**Branches** (as of 2026-12-17). Nothing is pushed. `extcall-state` is
the integration line. Series K, the relational library (below), was merged
into it on 2026-12-17, so its tip is now `9ad02c88`; the branch
`series-K-memrel` points at the same commit. `series-P-provenance` was
rebased onto that tip the same day, without conflicts, and holds the
commits described below; their ids changed with the rebase and are the
new ones here. `series-A-small` was cut from `370509b0`, before the
library, and holds C5b and C5 (`3c8bddee`, `7fc07695`); it needs
rebasing onto the tip before it is merged, and C4 and C24 are still to
do on it.

**The `provenance` branch was assessed** (item 1 below). The outcome was
to re-apply its final state as fresh commits, not to rebase it: a trial
merge gave 43 conflict hunks in 13 files. It remains a reference, as
does its test file, which is now `tests/ub/provenance-rfc.ll`.

**Series P was reordered** so that every commit builds with no
`Admitted`. The table above lists "angelic `inttoptr`" before "the
interpreter's late binding"; they were done the other way round. Late
binding came first, as one implementation that the model and the
executable share: `inttoptr` makes a provenance variable whose
candidates are the objects exposed so far, and the first access through
it decides which one it stands for. The table of candidates
(`state_exposed_candidates`) sits inside the memory state. The angel in
the model (`ProvE`, decisions 18 and 19) comes later, because the proof
that the executable refines it needs a relational library for the memory
model that does not exist yet.

Done on `series-P-provenance`, in order:

| Commit | Content |
|---|---|
| `9c11ceb2` | `ptrtoint` exposes the object its argument is based on (`ar_exposed`, `expose`) |
| `4c21e1e6` | `inttoptr` makes a provenance variable, decided by the first access (`check_access`) |
| `5138fb1f` | `free` checks the provenance of its argument |
| `169f34cd` | tests: the cases of the RFC, and the five exposure functions (C43) |
| `652021e4` | one allocation primitive, which takes the kind of the object; `Alloca` carries the kind |
| `40fa8dca` | a function is an object of its own kind, `AK_Function` (C45, first half) |
| `c9750b33` | a call is resolved by the allocation id of the function (`Callee`, `Function_key`) |
| `f7a33385` | the provenance of a pointer allows what all its members allow; `prov_join`, `prov_keys` (C47) |
| `3c360169` | a pointer made of the bytes of several has the join of their provenances (C47) |
| `68c8da2d` | the access check ranges over the members of a provenance (C47) |
| `e4328ac7` | tests: pointers made of the bytes of two casts |
| `f7d92a76` | the provenance of an `inttoptr` pointer is a choice, read by late binding (C48, first half; no change of behaviour) |
| `b2833b62` | `ProvE`; `memM_tree` with the reading of the choice as a parameter; `memM_angel`, `interp_mcfg_angel` (C48, second half) |

Also done: `9724f2f7`, adequacy of `mem_rel` for the model with the
angel. `MemRelModel.v` now has one theorem, `mem_rel_adequate`, over any
two ways of running the memory monad that satisfy `src_rules` and
`tgt_rules`; the angel is the instance `angel_src`, with `angel_sem`.

**A trial of C36, outside the series** (2026-12-17). The untracked file
`src/rocq/Theory/MemRel/AngelTrial.v` proves, for `Inttoptr_prov` and
`check_access` only, that late binding is related by `mem_rel` to the
model with the angel. It compiles by hand (`rocq compile -R rocq Vellvm`)
and is not in `_RocqProject`. What it found:

- The argument of O14 goes through for these two operations. The world
  maps the key of a provenance variable to the angel's answer. The
  relation on states says: the allocation records are equal; the
  model's table of candidates is empty; an answer of the angel is still
  among the candidates of its variable; only variables have candidates;
  and the variables are provenances already used.
- No bijection on allocation ids is needed. The interpreter uses a
  provenance for each variable and the model does not, so the counters
  differ; but a new provenance is a demonic choice of any later one, so
  the model can take the interpreter's. The relation asks only that the
  model's counter is not ahead.
- The interface of provenances lacks laws the proof needs, taken as
  hypotheses: a provenance has a key, and the key determines it;
  `prov_keys` of the provenance of one object and of none; and
  `access_allowed` in terms of `prov_keys`. They hold of the one
  instance. The wildcard has to be excluded at each step, though it is
  made nowhere: a reason to remove `wildcard_prov`.
- The relation on provenances is provisional ("whatever the model's
  provenance allows, every member of the interpreter's stands for"),
  and the memory is left out of the relation on states. Both are for
  series V.

**C50 is done** (2026-12-18), in three commits.

| Commit | Content |
|---|---|
| `2e86cd62` | the angel of `inttoptr` is its own node of `memS`: `Mangel` over `memA`; `memC` holds the demonic choices only; `choice_sem` has `an_ok`, `an_upd` and the flag `an_angelic`; `mem_rel` has two more rules, for a level that answers for the angel |
| `ec3abb12` | `MemB` has one branch for every demonic choice, `Choice c σ`, which carries the state; `choice_ok` and `choice_upd` are beside the handler |
| `cb9acaa3` | an empty heap block is in the heap map; a placement reads the heap map besides the memory (`addr_free`, `footprint`); `free` treats an empty block as any other, and finds it among the records when it is given an `inttoptr` pointer |

Asking `key_ok` with size 1 when the block is placed was not enough for
decision 35: an empty block has no bytes, so the memory did not show
where it was, and the bump allocator gave two calls of `malloc(0)` the
same address. That is why the placement had to see more of the state.

The flag `an_angelic` is to go with C36: late binding is then a
translation of the computation that replaces `Mangel` by a demonic
choice, and an angel's node is angelic at every level (noted at C36 in
the design).

The trial file `AngelTrial.v` was written before these commits and no
longer compiles against them.

**C49 is done as far as this series takes it** (2026-12-18). The
check on lifetime markers is a dynamic rule in `Set_lifetime`: the
pointer must have the provenance of a stack object and be at its
start; otherwise the marker is a failure. It was a silent no-op before.
The static check, that the argument is a variable defined by an
`alloca`, is a clause of a well-formedness predicate on syntax that
does not exist yet (C51, a series of its own); C36 takes it as a
hypothesis. Decision 34 is amended in the design with the reasons. The
test format has no assertion for a failure, so the rule was checked by
hand on three programs (a cast pointer, a pointer inside the object, a
heap block), each of which fails with the new message.

**The relational library is done,** as series K on `series-K-memrel`.
It was item 1 of what remained of series P.

| Commit | Content |
|---|---|
| `c995feb8` | `mem_rel`, `choice_sem`, `mem_triple`, `mem_krel` (`Theory/MemRel/MemRel.v`) |
| `49900b8c` | adequacy: `model_sem`, `exec_sem`, `mem_rel_model`, `mem_rel_exec` (`MemRelModel.v`) |
| `a8014bda` | `I2F_memS` implies `mem_rel` when the choices are compatible (`MemRelI2F.v`) |
| `d23e8aad` | `eou_rel`, the relation on pure computations (`Theory/EOURel.v`) |
| `2373f3f6` | the structural lemmas: `get`, `put`, `lift`, the rules of `mem_triple`, the lists |
| `9ad02c88` | `mem_krel` simplified, with `ret`, `bind` and monotonicity |

The relation is not `I2F_memS` with worlds added. `I2F_memS` relates two
terms of the same shape and does not carry the state, so it cannot
relate the one angelic choice of the model at `inttoptr` to the get,
`fresh_prov`, get, put of late binding. `mem_rel` is on configurations,
a term and a state on each side, with a postcondition on the final
states and results; every rule but those for results and the cuts moves
one side only. What a choice means at a level of the semantics (the
answers a state allows, what an answer does to the state, whether the
choice is angelic) is a parameter, `choice_sem`; `model_sem` and
`exec_sem` are the two instances. Worlds are a layer on top
(`mem_krel`), for relations on states that grow: a bijection on
allocation ids, the answers given to the angel so far.

Three things about it are not finished, and each waits for something
else.

- *The angel rules are not exercised.* No choice is angelic in
  `model_sem` yet, because the tree has no event for the angel until
  `ProvE` exists; the choice of `inttoptr` has the single answer `None`,
  as in the handler. (No longer so: see C48 and C50 above; `angel_sem`
  has the angelic choice and `angel_src` uses `wsim_ang_r`.) The ctrees library has `wsim_ang_r` and `wsim_ang_l` in
  the shapes of the two rules, so the cases of the adequacy proofs are
  expected to be one application each.
- *Failure is a cut of the source in `mem_rel` and in `eou_rel`*
  (decision 5), ahead of C4. The adequacy theorems take an abstract cut
  that holds undefined behaviour and failure, so they do not wait for
  C4; but `F2I_memM_model_cut` is not `F2I_memM_model`, whose cut
  `ub_bot` does not hold failure. After C4 the existing proof in
  `I2FInterp.v` becomes a corollary of `mem_rel_model`, and `I2F_EOU`
  and `F2I_EOU` can be replaced by `eou_rel`, which differs from them
  only in the rule for failure. Both belong to series A, with C4.
- *There are no lemmas about the operations of the memory model.* They
  come with each user: one lemma per primitive, per instance.

**What remains of series P**, and where to begin. Decision 33
(2026-12-17; O14 of the design) changed this item. In the model the
pointer that `inttoptr` makes holds the provenance of the object the
angel chose, not a variable; the interpreter keeps the variable. The
two levels then hold different values, so the proof that the
interpreter refines the model needs a relation on values and moves
after series V. What stays in series P, in order:

1. *Done (the four commits above).* C47: a provenance is a set read as an intersection.
   `access_allowed` changes, and reassembling a pointer from bytes
   joins the provenances of the bytes. A definition at both levels;
   the tests of `tests/ub/provenance-rfc.ll` gain the case of two casts
   whose bytes are mixed.
2. *Done (the two commits above), without theorems.* C48: `ProvE`,
   the angel in the model. `inttoptr` asks the angelic choice
   `Aexposed_prov` (a choice `Cexposed_prov` of `memC` until C50),
   which has two readings: late binding (`memM_model`, and so
   `interp_mcfg` and the executable, all unchanged) and the angel
   (`memM_angel`, `interp_mcfg_angel`, on a signature with `ProvE`).
   The stack was not made generic in its handler: the angel has a
   second stack that reuses the handlers that do not touch the memory.
   Every theorem is still about `interp_mcfg`. Left for C36: a
   `choice_sem` for the angel, the predicate that marks `ProvE`, the
   angelic cases of the adequacy theorems, and moving the statements to
   the model with the angel.
3. *Done (the three commits above).* C50: an empty heap block is
   alone at its address, and `free` of such a block through a
   provenance variable.
4. *Done as a dynamic rule (above).* C49, what was left of it: the
   check on lifetime markers (decision 34).

Series P is then complete but for what was moved out of it: C36 after
series V, and the static check of lifetime markers with C51.

The theorem (C36) is no longer in this series. Its world is the
answers given to the angel so far, a map from provenance variables to
objects, and its relation on values is that of series V with a clause
for provenance.

**The test baseline.** On `extcall-state`, `make test` passes 3991 of
4019; the 28 failures were there before this work. On the tip of
`series-P-provenance` it passed 4037 of 4064 before C47 and passes 4048 of 4075 after C50
(three tests came with C47, eight with C50), with 27 failures (since
C47 only the count was compared), all
among those 28 (`tests/ub/call.ll` line 62 now passes). On the tip of
`series-K-memrel`, now also that of `extcall-state`, it passes 3991 of
4019 as before: the series adds theory files only. After the rebase
`series-P-provenance` still passes 4037 of 4064. With C47 and its three tests it passes 4040 of 4067, with 27 failures as before. 
*Before the merge of series P* (2026-12-18) both suites were run on
both tips and the sets of failing tests compared, not only their
number. In the default model the baseline fails 28 and the tip of P
fails 27, which are the same tests without `tests/ub/call.ll` line 62.
With `-finite` the baseline passes 3978 of 4019 and the tip of P 4034
of 4075, 41 failures each: the 27 above and 14 that fail only in the
finite model. Of the 41, forty are common; `tests/ub/call.ll` line 62
now passes, and one test fails that passed before:
`tests/ll/gep-index-width.ll`, `@gep_i8(i8 -128)`, with "Out Of
Memory" at the `getelementptr`. It is not a change of meaning. Since
`40fa8dca` a function is an object of one byte and not of eight, so
everything is placed lower (the first `alloca` of a small program at
220, where it was at 556), and this test steps 384 bytes below the
start of its array, which is now below address 0. A `getelementptr`
that leaves the address range is an out-of-memory failure in the
finite model; three tests of the baseline fail for that reason already
(`bool-literals.ll` `@gep_index_true`, and the `wraps_below_null` cases
of `icmp-ptr.ll`). Whether it should wrap instead is a question about
the finite model, not about series P.

**The `value-refinement` branch was assessed** (2026-12-18; item 3 of
"Where to begin next time"). It was cut from `b91fef53` on 2026-12-07
and is 58 commits behind `extcall-state`. It holds one commit of code,
`4fcf8324`, and two of notes; its plan and findings are in
`notes/value-refinement.md` on that branch.

What it has of C6. The relation (`Theory/ValueRefinement.v`, 222
lines): `bit_refine`, `bv_refine`, `byte_refine`, `base_refine`,
`dvalue_refine`, reflexive and transitive, with inversions. It is
syntactic and untyped, the target is its first argument, and pointers
are equal. The file compiles unchanged against the current line, in
under a second. Then the scalar operations
(`Theory/ValueRefinementOps.v`, 701 lines): `eval_iop`, `eval_icmp`,
`eval_fop`, `eval_fcmp`, `eval_fneg`, `eval_select` and `convert_pure`
are monotone, vectors included. And three changes to the semantics
that those lemmas needed: `vector_elts` rejects a vector with the
wrong number of lanes; `eval_select` gives the one value at an empty
type and expands its operands by `vector_elts`; `IPtrTheory` has two
more laws. Nothing of aggregates, bytes, memory or the denotation
(its stages V2 to V5).

The outcome is to re-apply, not to rebase. The one commit mixes the
changes of the semantics with the theory, which the practice here
separates; a trial cherry-pick conflicts in `I2FValues.v`, where
`I2F_EOU` has since become `eou_rel`; and the other five files of the
semantics it touches have not changed since, so their hunks apply as
they are.

Three things on the branch do not fit what was decided after it.

- *Failure.* Its relation on pure computations, `EOU_refine`, lets a
  target that fails with a type error refine anything. That was the
  price of a relation with no types: `fadd poison, x` is poison, and
  the value that refines poison may be one `fadd` rejects. Decision 5
  and C4 make failure a cut of the source, and `eou_rel` has that
  rule. For `eou_rel` the untyped statement is false, by the same
  example. So the lemmas need the target's operands well typed, and
  the half of type safety the branch called optional ("on well-typed
  operands, no `raise_error`") becomes an obligation. This settles
  the question the branch left open on 2026-12-07 in favour of the
  typed relation, `dvalue_refine_at dt`, which Steve preferred then.
- *Orientation.* The branch has the target first, as `wsim` does.
  `eou_rel`, `mem_rel` and the infinite-to-finite relations have the
  source first, and they are what the lemmas are to be stated with.
- *Provenance.* O14 asks for the relation of C6 "with one more clause,
  for provenance", indexed by the answers given to the angel. The
  branch has pointers equal, in `base_refine` and inside `bv_refine`
  (a `BYTE_Pointer`).

Steve's answers (2026-12-18). The relation is typed and stated with
`eou_rel`; `EOU_refine` goes. The changes to `vector_elts` and
`eval_select` are dropped from the series, since a typed relation does
not need them; the two laws of `IPtrTheory` stay. The relation on
pointers is a parameter, equality for C6 and the clause for provenance
for C36. On the orientation the answer was to make the whole
development consistent first, which is the next paragraph.

The definitions were shown to Steve with the source first, before that
decision: `bit_refine`, `bv_refine`, `byte_refine`, `base_refine`,
`dvalue_refine` over a relation `RP` on pointers, with constructors
that follow `I2F_dvalue` case by case and add the rules for poison, and
`dvalue_refine_at dt`, which adds `dvalue_has_dtyp` of both sides. They
are to be restated with the target first, and shown again, before the
first commit of series V. Three points were raised with them: a
`BYTE_I` or `BYTE_Pointer` of the source is refined only by the same
constructor, though bytes in memory are not all canonical;
`DVALUE_None` refines only itself; both sides are in one `Params`.

The first is settled (2026-12-18). The semantics keeps the values of
registers canonical, but not the bytes of memory, and the relation has
to serve both. So `bv_refine` compares the bits of the two sides,
whatever constructor represents them:
`Forall2 bit_refine (dvalue_bv_to_memory_bits bv') (dvalue_bv_to_memory_bits bv)`.
With it went a second question, whether a poison bit may be refined by
a pointer bit, which gives the target provenance where the source has
none. Steve's inclination was no. The sources say yes, and that is the
decision: the LangRef lets poison be replaced by any value of the type,
which at `ptr` is a pointer; `store` is monotone only if the bytes
follow the value; and Alive2 accepts any byte in place of a poison byte
(entry 6 of `langref-questions.md`). The other two points stand as
shown: `DVALUE_None` refines itself and poison, and one `Params` is
enough until C36.

**Series V, as built so far** (2026-12-18, on `series-V-values`, cut
from `extcall-state` after the change of order below; not merged).

| Commit | Content |
|---|---|
| `a85b487a` | the relation: `Theory/ValueRefinement.v` |
| `1c59a468` | it is an order where the relation on pointers is; the induction principle; inversions |
| `3b6f41c4` | two laws of `IPtrTheory`, and `no_ub` |
| `c00cca40` | `no_cut` moves to `EOU.v` |
| `a3a1df30` | an unsupported operation fails on every operand, poison included |
| `2813720d` | tests for it: `tests/ll/unsupported-poison.ll` |
| `56d66da8` | `select` checks its types and expands vectors by `vector_elts` |
| `fe361ad5` | tests for it: `tests/ll/select-typed.ll` |
| `55dcec8e` | the scalar operations test the type of their operands first |
| `4e6e37bb` | tests for it: `tests/ll/ill-typed-poison.ll` |
| `84555ac0` | `convert_pure` tests the conversion and its two types first |
| `9eb7ca56` | a third law of `IPtrTheory`: arithmetic at `iptr` does not fail; `is_err` |
| `556fe672` | failure of a scalar operation is decided by its type: `Theory/OperationFailure.v` |

The suite passes 4090 of 4117, with the 27 failures it had.

*What the scalar operations need, and why the semantics changed.* The
list first proposed had a lemma "well-typed operands do not fail". It
is false. Some operations are not supported and fail on well-typed
numbers; and they gave poison when an operand was poison. Then
`frem poison, d` returns and `frem d, d`, which refines it, fails, and
a failure of the target is no refinement (decision 5). Two statements
were possible. One adds a predicate "the operation is supported at the
type" to every lemma, and in the end to the theorem, as a hypothesis on
the program. The other says that failure is decided by the type: if the
operation fails on well-typed operands, it fails on every well-typed
operand of that type. Steve chose the second, with the semantics
repaired so that it holds: it is the cut that `eou_rel` has, it puts no
hypothesis on the program, and an unsupported operation then behaves
the same with poison and without, which is the honest account. To
implement the operations instead was considered and is the better
repair where it can be done; see the two questions below.

Five places were repaired (`a3a1df30`): `frem`; `sdiv`, `srem` and
`ashr` at `iptr`; the signed predicates of `icmp` at `iptr`; `trunc`,
`zext` and `sext` with the sizes in the wrong order; `uitofp` and
`sitofp` to a floating-point type other than `float` and `double`.
`convert_pure_base` was read case by case for this. `fptoui`,
`fptosi`, `fpext` and `fptrunc` need nothing: at an unsupported source
type no number is well typed.

*The same at the types an operation does not apply to.* After the five
repairs the lemma was still false: `add` at a pointer type, `fadd`,
`fneg` or `fcmp` at an integer type, and `select` on a condition that
is not an `i1`, gave poison for a poison operand and failed on
numbers. This is not valid IR, but the lemma is about every type, and
so would the theorem be about every program. Again two ways: a
hypothesis that the instruction is well typed, which in the end is a
typing judgment on programs that Vellvm does not have; or the
semantics tests the type of the operands first. Steve chose the
second (`55dcec8e`): `iop_supported`, `fp_supported`, `fop_supported`
and `icmp_supported` say at which types an operation is defined, and
`eval_iop`, `eval_fop`, `eval_fneg`, `eval_fcmp` and `eval_icmp` test
them before they look at an operand. `eval_select` was corrected by
itself (`56d66da8`): it takes the type of the condition and of both
arms, which the denotation had and did not pass. The checks cost no
time that could be measured, on `loop-phi-arith.ll`, `wide-arith.ll`
and a loop of selects. If a typing judgment on programs is written
later, the tests become redundant, not wrong. With them the lemma of
commit 5 can be exact: on well-typed operands an operation fails
exactly when its predicate is false.

The conversions got the same (`84555ac0`): `conv_supported` says for
which conversion and which two types `convert_pure` is defined, and
`convert_pure` tests it first. One more case fails by it where it gave
poison: `fptoui` or `fptosi` of poison from a floating-point type other
than `float` and `double`. Its cost was not timed, and the cases of the
predicate have no tests of their own yet.

The lemmas are proved (`556fe672`), all seven in the exact form, for
instance `is_err (eval_iop iop dt v1 v2) <-> iop_supported iop dt =
false` for `v1` and `v2` of type `dt`. The proof for integers needed a
law the interface did not have (`9eb7ca56`): `IPtrTheory` said that
arithmetic at `iptr` is not undefined, and nothing said that it does
not fail. No further hole in the semantics turned up in the proofs.

*Where it will come up again.* The pattern is a failure that depends on
a value which may be poison in the source. Of the roughly 130 places
where `Semantics/` fails, most are dynamic type errors, which typing
excludes on both sides; some are unsupported features decided by the
type alone, which are harmless once the test comes before the poison
case; the rest depend on a value or on the state. Those are to be
expected in the aggregates (`extractvalue`, `insertvalue`,
`insertelement`: the branch `value-refinement` met shapes and indices
there), in the conversions through memory (`inttoptr`, `ptrtoint`,
`bitcast`, in `Semantics/Implementations/Memory.v`, not read yet), and
in the memory handlers; C51 is one already known. This is from reading
the scalar operations and from the count, not from an audit of every
place.

*The scalar operations are monotone* (`61037b61` floating point,
`02727c02` integer arithmetic, `1e6a13c8` comparison, select and
conversion; in `Theory/OperationMonotone.v`). For `eval_fop`,
`eval_fcmp`, `eval_fneg`, `eval_iop`, `eval_icmp`, `eval_select` and
`convert_pure`: from operands related by `dvalue_refine_at` at the type
the instruction names, the two computations are related by
`eou_rel (dvalue_refine RP)`. No lemma assumes that the operation is
supported: where it is not, the source fails. Under `eou_rel` a target
whose source is poison may run out of memory, but must be neither
undefined nor a failure: the first is `no_ub`, the second is
`556fe672`. Only `eval_icmp_mono` needs something of `RP`, as a
hypothesis of its section: related pointers have one address
(`ptr_to_int`). At `eq` it holds trivially; the clause for provenance
of C36 has to give it.

Three things the proofs showed. Division was the case to fear, and it
holds: a poison divisor is undefined in the source, and a poison
dividend is undefined exactly when the divisor is 0, or -1 for `sdiv`
and `srem`, which are the cases where a number in its place can be
undefined. `select` on a poison condition gives `poison_of_dtyp`, which
at an empty type is not poison but the one value of the type; so the
proof needs that an empty type has one value (`empty_dtyp_unique`).
And the two assumptions made when the branch's changes to
`vector_elts` and `eval_select` were dropped hold: typing is enough.

*A variant not taken: a typed conclusion.* The lemmas conclude
`dvalue_refine RP` of the results, without a type. They could conclude
`dvalue_refine_at` at the result type instead, which would give the
denotation one lemma for each operation where it now needs two (this
one, and that the result has its type, for both sides). It needs the
result type of each operation stated (`i1` or a vector of it for the
comparisons, the type of the arms for `select`, the target type for a
conversion) and a proof that each side has it. Steve chose to keep the
conclusion untyped for now (2026-12-19) and to look at the variant
when the denotation is done: that is where one sees whether the typing
lemmas are wanted by themselves.

*The aggregates and `getelementptr`: the same pattern, repaired the
same way* (2026-12-19, `9b3bc1dc`). Before any statement was
drafted, `extractvalue`, `insertvalue`, `extractelement`,
`insertelement`, `shufflevector` and `getelementptr` were read for the
pattern, and each case found was confirmed by a pair of programs, a
poison operand against a number in its place. Five of the six had it;
`insertvalue` did not. None of the cases is valid IR, as with the
scalar operations at types they do not apply to, and the repair is the
one Steve chose there: the semantics decides before it looks at an
operand that may be poison.

- `extractvalue` of a poison array did not check the index against the
  type, where `insertvalue` does: out of bounds was undefined for a
  value and returned poison for poison. It checks now.
- `extractelement` returned poison for a poison vector without looking
  at the index, and neither it nor `insertelement` knew the type of the
  index. Both take the types now and test `vector_index_supported`
  first: a vector, and an index of a type `iN`.
- `shufflevector` did not know the type of the mask or of its second
  operand. It takes them and tests `shuffle_supported` first: two
  vectors of one type, and a mask that is a vector of `i32`.
- `getelementptr` returned poison for a poison base without looking at
  the indices, and for a poison index without looking at the indices
  after it; so an error, or the undefined behaviour of a vector whose
  elements have no address, was hidden. Now the walk over the type goes
  on after a poison index (`then_pois`), a poison base runs
  `gep_steps` as a pointer does, and `eval_gep` takes the types of the
  base and of the indices and tests `gep_supported` first. A poison
  struct index is an error, by Steve's decision: a number in its place
  selects any field or none, so the walk has no type to go on in.

That a struct index of `getelementptr` is an `i32` constant is a clause
for the well-formedness predicate (C51, series W): with it the dynamic
error cannot happen in a well-formed program.

The suite is unchanged by the repairs (4090 of 4117, the same 27
failures); `tests/ll/aggregate-failure-poison.ll` adds 35 assertions, the pairs
and seven well-formed uses that still return.

Seen while reading, for the lemmas to come. Monotonicity of
`getelementptr` needs more of `RP` than one address: `int_to_ptr` at
one address with the provenances of related pointers must give related
pointers, and must not fail or be undefined for the target; trivial at
`eq`, and whether `int_to_ptr` can fail is not checked yet. That the
result has its type needs the type of the element that `insertvalue`
and `insertelement` insert, which neither checks. The conversions
through memory (`inttoptr`, `ptrtoint`, `bitcast`) are still not read.

*`int_to_ptr`, and the conversions through memory* (2026-12-19,
`c67a96d5` and `1f146252`). `int_to_ptr` is `from_Z` on the address with the
provenance attached, and in both instances `from_Z` returns or runs out
of memory; but no law said so. Two laws are added: `from_Z_no_ub_err`
in `IPtrTheory` and `int_to_ptr_no_ub_err` in `PITheory`. They are what
`getelementptr` and `inttoptr` need when the source has poison and the
target a number.

Reading `inttoptr`, `ptrtoint`, `ptrtoaddr` and `bitcast` found the
pattern twice more. `ptrtoint` and `ptrtoaddr` did not test the source
type, so from a type that is not a pointer poison gave poison and a
number was undefined; they test the types first now
(`assert_ptrtoint_types_ok`), as `inttoptr` did. That is not valid IR.
An ill-typed `inttoptr` or `ptrtoint` was undefined behaviour and is
now a failure, by Steve's decision: every other instruction at types it
does not apply to fails, and it cost three words and no proof.
The other is valid IR, and is the monotonicity of `load` that the
relation on bytes was made for: the reader of bytes
(`memory_bytes_to_dvalue`) fails at a base type it does not support
(`half`, `fp128` and the like) whatever the bytes, but at an aggregate
it answers poison for bytes that are all poison, and for such a field,
without visiting the type. So `load {half, i32}` gave poison from a
fresh `alloca` and failed after a store there. The semantics now reads
through `read_memory_bytes`, which tests `dtyp_readable` first; the
reader itself and the facts about it (`Theory/MemoryBytesFacts.v`) are
unchanged. `load` and `bitcast` use it.

The suite is unchanged by these (4125 of 4152, the same 27 failures);
`tests/ll/unsupported-type-poison.ll` adds 15 assertions.

Not failures, but for C36: `ptrtoint` of a pointer of the target
exposes an object where the poison of the source exposes nothing, and
`inttoptr` asks for an exposed provenance on the side of the target
only; this is the question of exposure already recorded. `bitcast` of a
pointer to an integer goes through the bytes and reads the address
without exposing.

*The aggregate operations and `getelementptr` are monotone*
(2026-12-19; `Theory/AggregateMonotone.v`: `4c1ed5ae` failure,
`74440843` vectors, `916cf068` values, `be02c34e` `getelementptr`). The
statements are those of the scalar operations: operands related at
their types, the conclusion untyped. For `extractelement`,
`insertelement` and `shufflevector` failure is also shown exact,
`is_err (op ...) <-> supported = false`, against the predicates the
repairs added. `extractvalue`, `insertvalue` and `getelementptr` have
no such lemma: their failure depends on the constant indices as well as
on the type, and monotonicity is proved by walking the type on both
sides.

Three things the proofs needed, none of them in the statements.

- Where the aggregate is poison, `extractvalue` and `insertvalue` go on
  with `poison_of_dtyp` of the field, and that is not always a value of
  the field's type: at an empty type with a `void` in it nothing is.
  So the induction is over values that *fit* the type (`fits`: of the
  type, or its `poison_of_dtyp`), with `agree` the relation between two
  such. The inserted element is related without a type.
- `getelementptr` compares the walks, not the results. `steps_rel`
  says: where the walk of the source gives steps, that of the target is
  the same walk and the indices are equal; where it gives poison, that
  of the target returns. The second is where the repair of the walk
  (`then_pois`) is used, and the laws for `int_to_ptr`: a target with a
  number where the source has a poison index computes a pointer, and
  that must not fail.
- `getelementptr` takes two hypotheses on `RP`: related pointers have
  one address (`RP_addr`, as for `icmp`), and `int_to_ptr` at one
  address with the provenances of related pointers gives related
  results (`RP_int_to_ptr`). Both hold at `eq`. They are obligations on
  the provenance clause of C36.

*Bytes* (2026-12-19; `Theory/BytesMonotone.v`). Proved, with nothing
admitted: a read fails exactly when its type is not readable
(`read_memory_bytes_err`) and is never undefined
(`read_memory_bytes_no_ub`); a value of the type has bytes
(`dvalue_to_memory_bytes_ret`); writing is monotone
(`dvalue_to_memory_bytes_mono`), with no hypothesis on `RP`; and reading
is monotone (`read_memory_bytes_mono`), for source bytes of eight bits
each and under three hypotheses on `RP`: `RP_addr`, as for
`getelementptr`, and `RP_nil` and `RP_bytes`, below.

One repair came out of the proof (a7c65322). `memory_bytes_to_byte_value`
answered a whole `BYTE_Pointer` for a run of bytes of one pointer shorter
than the value; it tests `covers_bits` now. No load differs, since a
load supplies the store size, but for byte lists in general the read was
not monotone where `RP` relates two pointers of the target to one of the
source.

What the proofs rest on, for the stages to come. The value read at a
byte type has exactly the bits of the bytes (`byte_value_bits`), whatever
its representation, so the read is monotone because the bits are. The
target has no more leading poison than the source (`poison_split_mono`),
so it may read a field that the source skips; what it reads refines
poison at the field's type (`read_refines_poison`), which for an empty
type means that it is the one value of the type. `iptr` is readable but
not `serializable` in `MemoryBytesFacts.v`, so the typing of what a read
returns is not available at `iptr`; the proofs here do not need it.

*To revisit: `RP_bytes`* (Steve, 2026-12-19; answered 2026-12-21,
see "The relation on pointers" below). Reading a pointer takes a
hypothesis that does not follow from the laws even at `RP := eq`: the
pointers put together from related bytes are related,

    RP p' p -> Forall2 (byte_refine RP) dbs' dbs ->
    eou_rel RP (int_to_ptr (ptr_to_int p') (bytes_prov p' dbs'))
               (int_to_ptr (ptr_to_int p) (bytes_prov p dbs)).

`bytes_prov` joins the provenance once for a `BYTE_Pointer` byte and
once per bit for a `BYTE_Mixed` byte, `byte_refine` relates those two
representations of the same bits, and the only law of `prov_join` is
idempotence. The questions: whether `prov_join` should have the laws of
a semilattice (the list implementation would have to satisfy them);
whether `bytes_prov` should be made independent of the representation;
and what the provenance clause of C36 must say about a join. The
hypothesis is kept until then. `RP_nil` (the pointer at an address
without provenance is related to itself) is taken with it.

*Memory* (2026-12-19; `Theory/MemoryMonotone.v`). Proved, with nothing
admitted: the operations of the memory model are monotone. Two states
are related (`SR`, target first) when they are equal but for two things:
each byte of the target refines the byte of the source at its address,
and an object that the source has exposed the target has exposed too.
The bytes of the source have eight bits each, which the read of the
bytes stage asks for. The statements are triples of `mem_rel` from `SR`
to `SR`, with `angel_sem` on both sides and pointers related by
equality; `RP_bytes` is the one hypothesis.

Most operations do the same thing on the two sides, step by step. Those
are proved with the lockstep relation of the two-model proof
(`I2F_memS`, here between two states of one model), one lemma per
primitive after `Theory/I2F/I2FMemory.v`, and one theorem
(`lockstep_triple`) brings lockstep to a triple. That theorem is where
the two sides of the state relation are used: a demonic answer of the
target is one the source may give because the two memories have the same
addresses, and an answer to the source's angel is one the target's may
give because the target has exposed what the source has.

The memory events are covered by `handle_memoryM_mono`, over a relation
on events (`memE_refine`): the same operation on operands that refine,
with the operand of a store and of a conversion taken at the type of the
event. Besides it: `memcpy`, `memmove`, `memset` on bytes that refine,
`malloc`, `free` on arguments that refine, and the lifetime markers.

Five things the stage found.

- The target may change the state where the source does not. `ptrtoint`
  of a pointer that refines poison exposes the pointer's object, and the
  source, at poison, touches nothing. This is why "exposed" is one-sided
  in `SR`, and it is sound because exposure only widens the angel's
  choices.
- `inttoptr` is monotone at the angel's level only. For a number that
  refines poison the target asks its angel for a provenance and the
  source asks nothing; the proof answers "none". Under late binding the
  target would draw a fresh provenance variable and the states would
  differ, so the interpreter's level waits for C36.
- The lifetime markers are not monotone in their argument: a marker at a
  pointer resets the object's bytes to poison, and at poison it does
  nothing, so a target with a pointer where the source has poison ends
  with *less* defined bytes. They are stated for equal arguments; C51
  is to supply that the argument is the `alloca` itself.
- The check of an `inbounds` address is not monotone by itself: it gives
  back the address it is handed, or poison, and it checks nothing where
  an operand is poison. The event relation therefore asks that where the
  operands differ the source's address is poison already. The
  denotation has to supply this: the address computed from a poison
  operand is poison. For a vector of addresses with one poison lane
  this needs a look.
- `alloca` at `void` was undefined behaviour, decided by the type. It
  is a failure now, like every instruction at a type it does not apply
  to. The parser rejects `alloca void`, so no test reaches it.

The conversions need the operand at its type. Untyped, a target with an
integer where the source has poison fails at `ptrtoint`, and the source
returns poison. The conclusion of every statement is still untyped; the
denotation will want the typed variant for what a load returns, and
that is where `iptr` not being `serializable` will have to be faced.

Not done in this stage. The handlers that take the arguments of
`memcpy`, `memmove`, `memset` and `malloc` as values
(`handle_memtransfer`, `handle_memset`, `handle_malloc` on arguments
that differ, and `handle_intrinsicM` over them) are not proved for
arguments that refine. They need typed arguments, for the reason
`ptrtoint` does, and one more fact: a copy of length zero between any
two pointers returns without touching the memory, which is what the
target does where the source, at a poison pointer and length zero,
returns. Two things read on the way and only recorded: `memset` takes a
length at `iN` but not at `iptr`, where `memcpy` takes both; and
`malloc` of a poison size is a failure, where a poison length of
`memcpy` is undefined behaviour.

*The denotation: a gap of typing, and its repair* (2026-12-19). The
denotation was read for the last stage (expressions, instructions,
calls, `freeze`, the handler of the locals; not yet the terminators, the
phis, `cmpxchg` and `atomicrmw`, the attribute checks, or the
initialization in `TopLevel.v`). Its first statement, that
`denote_exp` is monotone, was false. The operation lemmas need the
target's operand at the type the instruction names; a value read from a
local carried no type; and poison is a value of every type. So a use at
another type than the definition's failed for a number and returned for
poison in its place:

    %a = add i32 poison, 0      ; against  add i32 5, 0
    %y = fadd float %a, 1.0

The first returned, the second failed, and a failure of the target is
no refinement. The same happened across a call whose argument types do
not match the parameters. This is the question "definition against use"
that the branch `value-refinement` had left open.

It cannot be settled in the label relation. A simulation asks for a
related answer of the source for *every* answer of the target, so the
relation on the answers of an event has to be total on the target's
side, and "the answer to a read has its type" is not. What can be said,
and is total, is "the target's answer refines the source's, and has the
type if the source's does"; the pairs where the source's answer is
ill typed remain, and for those the source has to fail.

Two ways were put to Steve: a typing judgment on programs as a
hypothesis (series W), with the proof done after the state is
interpreted, for which there is no template; or the semantics records
types and tests them, so that the failure is the same on both sides.
Steve chose the second, as for every earlier case of this pattern.

The repair, as built:

- A local is written with the type of its definition and read with the
  type of the use (`LocalE`); the environment keeps the type
  (`local_env`), and a read at another type fails. A parameter is
  recorded at the type the call site passes it at (`StackPush`).
- A value that an event answers with is tested against the type it is
  used at before an operation sees it (`assert_typed`, by
  `dvalue_is_canonical`): after a read of a local or a global, after
  `blockaddress`, after a conversion through the memory, after the
  bounds check of `getelementptr inbounds`. The test on a read is not
  made redundant by the recorded type: the recorded type makes a
  mismatched use fail alike on both sides, and the test is for the
  pairs the label relation cannot exclude, since the operations test the
  type of the instruction and not that an operand has it.
- `%x = op` names no type, so the type of what an operation defines is
  computed (`op_dtyp`, with `cmp_dtyp` and `field_dtyp`); an operation
  with none fails. `getelementptr` is scalar only (`gep_supported`), so
  its result is a `ptr`, and the condition that the memory stage put on
  the `inbounds` check has no vector case.

Two things were not in the definitions first shown to Steve.

- A write may have no type. The payload that a `landingpad` binds is
  the placeholder of the internal throw (`DVALUE_None`), a value of no
  type, and `resume { ptr, i64 } %lp` failed the test. The payload is
  now written without a type (`lwrite_opaque`) and `resume` reads it at
  none; a typed read of it fails. Recording it at `void` would not do:
  poison is a value of `void` as `dvalue_has_dtyp` stands. If
  exceptions are to carry values that are inspected, they will need
  types of their own.
- A call that names the type of the function, `call i64 (i64) %f(...)`,
  reached the semantics with the type `ptr`, since a function type is
  converted to a pointer. Nothing had noticed, the type being used for
  attributes only. The parser now gives such a call the type of its
  result (`call_result_typ`).

A parameter is recorded at the call site's type and not compared with
the declared one, so a mismatched argument that the callee never uses
goes unnoticed; to compare at entry would fail at the call. The cost of
the tests at run time was not measured: one comparison of types and one
`dvalue_is_canonical` at each read of a local.

What the stage still needs, whichever way: that the result of each
operation has the type `op_dtyp` gives when its operands have theirs,
on the target when on the source. This is the typed conclusion logged
above as a variant; it is now an obligation, since what is written to a
local has to be "of the type if the source's is". The label relations
and the statements are drafted (not in the tree): the relations of
`I2FRelations.v` with `dvalue_refine`, the memory's as proved in the
memory stage, external calls by C26 (arguments by refinement, answers
by equality), and `freeze` with its operand at its type.

*The operations give values of their result types* (2026-12-19).
`Theory/OperationTyped.v`: for each pure operation, operands of the
type the instruction names give, where the operation returns, a value
of the type `op_dtyp` gives (`eval_iop_typed`, `eval_fop_typed`,
`eval_fneg_typed`, `eval_icmp_typed`, `eval_fcmp_typed`,
`convert_pure_typed`, `eval_select_typed`, `extract_element_typed`,
`insert_element_typed`, `shuffle_vector_typed`, `extract_value_typed`,
`insert_value_typed`, `eval_gep_typed`). The lemmas are about one run;
nothing is related. `freeze`, `load`, calls and the conversions through
the memory are not pure operations: the last is tested by
`assert_typed`, the others belong to the denotation.

Two of the conclusions need a condition on the type that nothing in
the semantics gives.

- `select` on vectors, `extractelement`, `insertelement` and
  `shufflevector` make a poison lane, or poison at the vector type, and
  poison is not a value of an empty type. `dvalue_has_dtyp` admits
  `<0 x i32>` and `<2 x {}>`, where the conclusion is false. The lemmas
  assume `vector_wf`: a vector type has a lane at least, of a type that
  is not empty and has no `void`.
- `extractvalue` and `insertvalue` on a poison aggregate go on with
  `poison_of_dtyp` of the field, which is not a value of a field type
  such as `[0 x void]`. The lemmas assume `NO_VOID` of the aggregate
  type.

The denotation cannot discharge either from the program. The repair
proposed, by "fail uniformly": the support tests of these operations
ask for it, so that such an instruction fails on every operand.

*A second gap of typing: literals.* A literal is not tested against the
type it is used at: `null` is a pointer whatever the type says. So

    %y = add i32 null, %x

returns when `%x` is poison and fails (`ill_typed-iop`) when it is `5`
(both were run; `icmp eq i32 %x, null` likewise). The lemmas of
monotonicity do not cover it, since they take the source's operand at
its type. The literals that take their value without looking at the
type are `null`, `true` and `false`, the struct, array and vector
literals, and C strings. The repair proposed is the one of the locals:
test them with `assert_typed`.

*The two repairs, as built* (2026-12-19).

- Literals. The literals that are not built from the type they are used
  at are tested against it (`literal` in `Denotation.v`, by
  `assert_typed`): `null`, the booleans, the struct, array and vector
  literals, strings, splat, `zeroinitializer`, and `poison` at a type
  (it is not a value of a type with a `void` in it). The integer and
  floating-point literals are built from the type and are on the hot
  path, so they are not tested. Metadata operands are the placeholder
  `DVALUE_None`, of no type, and are left alone. A nested aggregate
  literal is tested once at each level of nesting; the cost was not
  measured.
- Types. `vector_dtyp_ok`: a vector type has a lane at least, of a base
  type that is not `void` (LangRef: "N elements of a primitive type; N
  must be greater than 0"); it is stricter than the `vector_wf` of the
  lemmas and gives it (`vector_dtyp_ok_wf`). `vector_index_supported`,
  `shuffle_supported` and the vector case of `select_supported` ask for
  it. `extractvalue` and `insertvalue` had no test: the denotation now
  runs `eval_extract_value` and `eval_insert_value`, which test
  `agg_supported` (no `void` in the type) and then walk as before, so
  the lemmas about the walks stand.

With them the typed conclusions the denotation uses have no side
condition (`eval_select_typed`, the three element operations,
`eval_extract_value_typed`, `eval_insert_value_typed`).
`tests/ll/typed-literals.ll` has the cases; `[0 x void]` and `<2 x {}>`
cannot be written (the parser refuses them), so `agg_supported` and the
base-element half of `vector_dtyp_ok` are exercised by no test.

*Expressions: four more repairs, and a draft proof* (2026-12-19;
`5e2e5e64` the definitions, `72942a97` the tests, `ac692e02` the
relations). Before the proof for `denote_exp` was
written, its statement was run against the interpreter, a poison
operand against a number in its place, and it failed in three more
places; a fourth was found by reading. None is valid IR. Steve approved
the repairs as shown, all by the same rule: the semantics decides from
the types before it looks at an operand.

- A nested operation used at another type than its result's
  (`add i32 sitofp (i32 1 to float), %x`), and an aggregate literal
  whose element types do not make up the type of use. `used_at top o`
  tests it, and `denote_exp` makes the test before anything else.
- An inserted element of another type than the field or lane:
  `op_dtyp` gives such an `insertvalue` or `insertelement` no type, and
  an instruction that defines a value of no type fails. By it an
  `insertvalue` at a struct index out of range is a failure, where it
  was undefined behaviour (two assertions of
  `tests/ll/aggregate-failure-poison.ll` changed).
- A metadata operand passed the value it wraps on at the type
  `metadata`. Now its value is the placeholder `DVALUE_None`, which is
  made a value of the type `metadata`; the wrapped value is evaluated
  and dropped, and `METADATA_Null` is the placeholder too, where it was
  a null pointer.

The tree builds; `I2FExp.v` needed the new test threaded through and
the metadata case redone. The suite passes 4171 of 4198, the same 27
failures; `tests/ll/used-at-type.ll` adds 14 assertions.

The label relations are in `Theory/DenotationRelations.v`, which Steve
read before it went in. The proof for expressions is a draft,
`notes/denotation-draft/ExpMonotone.v` (untracked; compiled by hand
with `rocq compile -R rocq Vellvm ../notes/denotation-draft/ExpMonotone.v`
from `src/`). The statement: the result of `denote_exp top o` is related at
a type on both sides (`vat t`), the type of use when there is one and
the type of the result of an operation otherwise. An answer of an event
is related by `ref_to t`: the target's refines the source's and is of
the type if the source's is, which is total on the target's side where
`vat t` is not.

Two more repairs came out of the proof, and Steve approved them the
same day; neither was confirmed by a pair of programs.

- `insertelement` converted the element to a base value before the
  index was evaluated, so a target with an aggregate where the source
  has poison failed one event earlier than the source. The element is
  evaluated as the other operands are; the type test of the operation
  covers it. The local definitions `denote_exp_base` and
  `eval_texp_base` in `denote_exp` had no use left and are removed.
- An array, vector, string or splat literal whose element type has a
  `void` in it: the source's literal can be poison and of the type
  where the target's is not. `lit_elts_at` and the splat case of
  `used_at` ask for `NO_VOID` of the element type.

A seventh change, on Steve's question whether globals should be read
at a type: a global identifier and a `blockaddress` are used at the
type of pointers, or at none (`used_at`). Every global is written with
what an allocation answers, which the relation gives as a pointer if
the source's is and no more, so a relation on globals at every type
could not have been supplied at the write. The relation on globals is
`ref_to` at the type of pointers (`gref`), and `GlobalE` is unchanged.
No test relied on a global at another type.

With them `denote_exp_mono` is proved in the draft, every case, with
nothing admitted, from three hypotheses that are still to be proved.
`freeze_mono`, after `I2FFreeze.v`. `bitcast_mono`: a bitcast through
the bytes is monotone and gives a value of the target type; the first
half is the stage of the bytes with its hypothesis `RP_bytes`, the
second is the typing of what a read returns, which
`MemoryBytesFacts.v` does not have at `iptr`. `gep_same_or_poison`:
where the operands of `getelementptr` differ the source's result is
poison, which the bounds check asks for.

The suite is unchanged by the three (4171 of 4198, the same 27
failures); they have no tests of their own.

*The three hypotheses, as far as they went* (2026-12-19, in the draft,
after the commits above).

- `gep_same_or_poison` is proved (`eval_gep_same_or_poison`), from
  `gep_steps_mono` and `refine_idxs`: a pointer of the source is the
  pointer of the target, and a walk of the source that gives steps has
  the target's indices equal.
- `freeze_mono` is false with pointers related by equality. Where the
  source has poison at `ptr`, `freeze` draws a pointer without
  provenance (`draw_ok`, after the LangRef's "a non-dereferenceable
  pointer"); the target may hold a pointer with provenance there, which
  `freeze` returns as it is; and no pointer the source can draw is equal
  to it. The same for a byte value with pointer bits. The behaviour is
  not at fault: a pointer with provenance does everything the pointer
  without it does, and more where that one is undefined. What is too
  strict is the relation. It needs a pointer to refine the pointer
  without provenance at its address, which is a clause for provenance,
  the question already open for C36 (the target may hold provenance
  where the source holds poison). Until that is decided `freeze_mono`
  stays a hypothesis, and the relations of
  `Theory/DenotationRelations.v`, which fix equality, will have to take
  the relation on pointers as a parameter, as the lemmas about the
  operations do. The stage of the memory was done at equality and uses
  it (`refine_pointer_inv`).
- `bitcast_mono` is not started. Its first half is
  `dvalue_to_memory_bytes_mono` and `read_memory_bytes_mono`, which
  takes `RP_bytes` and well-formed bytes of the source. Its second
  half, that what is read has the type, is
  `memory_bytes_to_dvalue_has_dtyp`, for a `serializable` type only: it
  leaves out `iptr`, which is readable.

*The relations take the relation on pointers as a parameter* (Steve's
decision, 2026-12-19; in the working tree, not committed).
`Theory/DenotationRelations.v` has `RP` as a variable of its section,
and the facts of reflexivity take `RP_refl`. Two questions of the
memory changed with it, since they named the same pointer on both
sides: the base of a bounds check and the argument of `Seal` are
related by `vref`, where they were equal. The draft proof for
expressions is over `RP` with three hypotheses, `RP_refl`, `RP_addr`
and `RP_int_to_ptr`, and still has nothing admitted.

What is owed for it. `freeze_mono`, under one more hypothesis on `RP`:
every pointer refines some pointer without provenance
(`forall p', exists q, ptr_no_provenance q = true /\ RP p' q`). The
proof has a unary part that the two-model proof did not need: where the
source has poison, the target's `freeze` is any tree of draws, and each
of its results has to be matched by one draw of the source, the result
with its provenance taken off; that this is a value `draw_ok` accepts
goes into the canonical forms of the byte values (two pointers of one
address and different provenances become one). And the stage of the
memory, which was done at equality (`refine_pointer_inv`), is to be
redone for `RP`: an access through a pointer of the source that is not
the target's has to be undefined in the source. One thing was checked
by a run: `getelementptr inbounds` from the pointer that `freeze` gives
poison answers poison, as it does past the bounds of a real object.

*`freeze` of a byte value, bit by bit* (2026-12-19; found on starting
the proof, open). The hypothesis above is not enough. Where the source
has a byte value with a poison bit and the target a pointer bit in its
place, the source's `freeze` puts an integer bit there, bit `i` of the
integer it draws, and the target keeps its pointer bit; `bit_refine`
relates a pointer bit to a pointer bit or to poison only, so the two
results are not related, whatever `RP` is. The behaviour is again not
at fault, as far as one run shows: a `bitcast` of pointer bits to an
integer gives the bits of the address (a pair of programs,
`store ptr %q` under a `store i8 7`, loaded at `b64`, frozen and cast,
ends the same on both sides), so the source can draw the integer that
agrees. Two repairs, for Steve to choose: a clause of `bit_refine`, a
pointer bit refines the integer bit of its address at that index; or
`freeze` draws a byte value for the poison bits, so that the source
can draw the bit of the pointer without provenance. This is question 6
of `langref-questions.md`, which left it undecided. The draft has the
rules for the part of the target alone (`FreezeMonotone.v`, `tgt_all`)
and no more.

*Decided* (Steve, 2026-12-21): the second, and it is in the working
tree, not committed. `freeze_bits` takes the bits to fill with,
`freeze_mixed_bits` may now give a `BYTE_Pointer` (the poison bits may
be filled with the missing bits of the one pointer), and `freeze_base`
draws at `b sz`. The two-model lemmas were repaired
(`I2F_freeze_bits`; `I2F_draw_fill` and `I2F_freeze_mixed_bits`, now
in `I2FFreeze.v`). The tree builds and the suite is as before,
4171/4198 with the 27 standing failures. Question 6 of
`langref-questions.md` has the two programs, the two repairs and the
decision.

*A pointer without provenance is in bounds of everything* (2026-12-21,
on Steve's question; open). Monotonicity fails at a use of the pointer
that `freeze` gives, and a pair of programs was run that shows it. Both
store `%o`, a pointer 1000 bytes past an `i32`, into a slot; the source
then stores `i8 poison` over its first byte. Both load the slot at
`b64`, freeze, cast to `ptr`, take `getelementptr inbounds i8, ..., 1`
and branch on a comparison of the result with null. The target has
`%o` back, with its provenance, out of the bounds of its object: the
`getelementptr` is poison and the branch is undefined. The source has
integer bits in the first byte, so the cast gives the pointer without
provenance at that address; the bounds check finds no object for it,
checks nothing (`InBounds` in `Implementations/Memory.v`, "no single
live object: nothing to check against"), and the program returns 0.
The source is defined and the target is not. It does not depend on the
change to `freeze` of this date: the integer bits are what the earlier
`freeze` gave too. The LangRef asks that the base be in bounds of "the
allocated object that it is based on" when an index is not zero; a
pointer based on no object is then not in bounds, and the repair that
follows it is poison there. A second departure was seen on the way:
with all indices zero the LangRef has every pointer in bounds, and
Vellvm answers poison for a base out of the bounds of its object
(`freeze ptr %o` against `freeze ptr poison`, `inbounds` by 0: the
target is undefined and the source returns).

*Both repaired* (approved by Steve, 2026-12-21; in the working tree,
not committed). `gep_stays` (`Operations/Gep.v`): no step moves the
pointer, which is the test already made for a null base;
`gep_in_bounds` holds where it does. `InBounds` on a pointer with no
object on record answers poison if the pointer has no provenance
(`ptr_no_provenance`) and some step moves it; for the wildcard, a
provenance of several objects, and an object whose record is gone it
checks nothing, as before. The test is on offsets, where the LangRef
says "all-zero indices": an index that is not zero at a type of size
zero is taken not to move the pointer. Proofs repaired:
`tgt_inbounds`, `src_inbounds_poison` and the case of
`handle_memoryM_mono`; `I2F_gep_in_bounds`, new `I2F_gep_stays` and
`I2F_ptr_no_provenance_eq` (the two models agree on the test, where
one direction was proved), and the case of `I2F_handle_memoryM`. The
tree builds; the suite is as before, 4171/4198. The pairs were run
again: the first now has poison at the branch on both sides; the
second returns on both sides (1 in the source, which draws null, and 0
in the target; the source may draw the pointer at the target's
address). Other uses of a pointer without provenance (an access of
size zero, `free`, the comparisons) were not looked at.

*`freeze_mono` is proved* (2026-12-21, in the draft,
`FreezeMonotone.v`; nothing admitted, and `Print Assumptions` shows the
axioms of the library only). It takes one hypothesis on `RP`,
`RP_strip`: for every pointer, `int_to_ptr` at its address with
`nil_prov` returns a pointer, and the pointer refines that one. Where
the source has poison the target's `freeze` runs alone (`tgt_all`: a
tree with no event, whose every result satisfies a predicate), and
gives a value of the type without poison; the source then draws that
value with the provenance taken off (`strip`), which `draw_ok` accepts
and which the target's value refines. For a byte value with poison
bits the source draws the stripped value of the target's result and
fills its poison bits from it. The canonical form after stripping is
that of `freeze_mixed_bits` with nothing to fill, so the facts about it
(its bits are the bits given; it is a value of the byte type) serve
both. The expression theorem now uses it and takes `bitcast_mono`
only, with `RP_refl`, `RP_addr`, `RP_int_to_ptr` and `RP_strip` on
`RP`. Both drafts compile after the changes of this date.

*`bitcast_mono` is proved, and the expression theorem has no
hypothesis left but those on `RP`* (2026-12-21, in the draft,
`BitcastMonotone.v`). The two halves are `dvalue_to_memory_bytes_mono`
and `read_memory_bytes_mono`, with the bytes of both sides well formed
(`dvalue_to_memory_bytes_wf`); `RP_nil` follows from `RP_refl`, and
`RP_bytes` stays a hypothesis on `RP`. That what is read is a value of
the type was in the tree for the `serializable` types only; the draft
has it for every readable type (`read_typed`, the same proof with
`iptr` added at the base), and it belongs beside
`memory_bytes_to_dvalue_has_dtyp` when the drafts move. So
`denote_exp_mono` holds for every `RP` with `RP_refl`, `RP_addr`,
`RP_int_to_ptr`, `RP_bytes` and `RP_strip`; no such `RP` has been
given yet (equality fails `RP_strip`), which is for C36.

*The drafts are in the tree* (2026-12-21, six commits, `76fc122f` to
`7412154e`). The unfolding of `freeze` (`freeze_fields`,
`freeze_elts` and the three equations) moved from `I2F/I2FFreeze.v` to
`Theory/FreezeFacts.v`. The typing of what the reader returns at a
readable type is in `MemoryBytesFacts.v`
(`memory_bytes_to_dvalue_readable_has_dtyp`,
`read_memory_bytes_has_dtyp`), and `bitcast_mono` in `BytesMonotone.v`,
stated with `dvalue_refine_at`. Three new files: `DenotationRules.v`
(the rules of `mono_top`, and `tgt_all`), `FreezeMonotone.v`
(`freeze_mono`, with the facts first and no local hypothesis) and
`ExpMonotone.v` (`denote_exp_mono`). The hypotheses on `RP` stay in
the series, since the instance is to follow soon (Steve). The copies
in `notes/denotation-draft/` were deleted.

*The relation on pointers* (2026-12-21; `f98e284d`, `20091fa8`,
`520efb79`, `6e95ef25`). `Theory/PointerRefinement.v` has the instance:

    Definition prov_refine (pr' pr : prov) : Prop :=
      pr = nil_prov \/ pr' = pr.

    Definition ptr_refine (p' p : ptr) : Prop :=
      ptr_to_int p' = ptr_to_int p
      /\ prov_refine (ptr_provenance p') (ptr_provenance p).

A pointer refines itself and the pointer without provenance at its
address, and nothing else: it is the least reflexive relation with
`RP_strip`. It is an order, and it has the five things asked of `RP`
(`ptr_refine_refl`, `ptr_refine_addr`, `ptr_refine_int_to_ptr`,
`ptr_refine_bytes`, `ptr_refine_strip`), so the theorem for expressions
holds of it with no hypothesis left (`denote_exp_mono_ptr`, at the end
of `ExpMonotone.v`). `ptr_refine_inv`, a source with provenance is
refined by itself only, is what replaces `refine_pointer_inv` when the
memory is redone.

Two things changed for it, and they answer the questions left under
"To revisit: `RP_bytes`".

- `RP_bytes` takes one more premise: the bytes of the source are those
  of a pointer (`valid_pointer_bytes ... = raise_ret (NoPois true)`).
  Without it the hypothesis asked too much, of this relation and
  probably of any sound one: where the source has a poison byte the
  target may have a byte of a pointer to another object, and its
  provenance then admits less than the source's. There the source
  reads poison, so the case was never needed; the one caller,
  `read_ptr_mono`, had the premise already.
- `ProvenanceTheory` has three more laws, and a semilattice is not
  needed: `nil_prov` is absorbing on both sides
  (`prov_join_nil_absorb_l`, `prov_join_nil_absorb_r`), and joining a
  provenance a second time changes nothing (`prov_join_rep`), which
  makes `bytes_prov` independent of whether a byte is a `BYTE_Pointer`
  or a `BYTE_Mixed` (`byte_prov_bits`). They are proved of `ProvenanceV`
  for lists that are not sorted too.

On the name: `prov_join` is not a join in the order where a provenance
that admits more is higher. It gives what both arguments admit, so it
is the meet there, with `nil_prov` the bottom and absorbing and the
wildcard the top and the unit (the last holds of the instance and is
not a law). Steve noticed this at the laws about `nil_prov`, which were
renamed to say "absorb"; the operation keeps its name until the pass on
names. It is the meet of what is admitted and not of the
representation: `prov_join` of the provenances of two objects admits
nothing and is not `nil_prov`.

A relation that was considered and not taken: one address, and the
target's provenance admits what the source's admits. `RP_bytes` would
follow from one law about `access_allowed`. But the semantics tells a
provenance of several objects from none: the bounds check answers
poison for `nil_prov` and checks nothing for several objects (read in
`InBounds`; no pair of programs was run). Such a relation would relate
a target that gets poison to a source that gets a pointer. So a
provenance of several objects is not treated as none here, though the
design calls it the RFC's pointer without provenance.

The relation has no world. It is the instance for one model (C6). For
C36 the same shape is expected, with the target's provenance read under
the answers of the angel (`pr = nil_prov \/ subst w pr' = pr`), of which
this is the case with no variables; that is a guess and nothing checks
it.

*The memory at the relation on pointers* (2026-12-21; `0d798e69`,
`75f04012`, `b0875138`, `0ba6f81e`). `MemoryMonotone.v` relates
pointers by `ptr_refine`, and takes no hypothesis on the relation any
more. What is new is one case, a pointer of the source without
provenance where the target's has one. There the source can do
nothing: an access, a call and a `free` are undefined
(`src_Read_byte_nil`, `src_Write_byte_nil`, `src_Function_key_nil`,
`src_Free_nil`), and `ptrtoint` exposes nothing where the target may
expose its object, which the one-sided "exposed" of `SR` allowed
already. Loads and stores are proved byte by byte (`read_dvalue_mono`,
`write_dvalue_mono`), so a load of size zero, which reads no byte and
is defined through any pointer, is still related.

Three definitions changed for it; Steve chose the first two among the
alternatives put to him.

- `nil_prov` allows no access. `access_allowed` let every provenance,
  `nil_prov` included, access a byte whose allocation id is the
  wildcard; it answers false for `nil_prov` now, and `ProvenanceTheory`
  says so with two laws beside it (`access_allowed_nil`,
  `prov_allocation_id_nil`, `prov_keys_nil`). No allocation makes a
  wildcard id. The alternative was an invariant of `SR`, that no byte
  of the source has the wildcard id, kept by every write and
  allocation.
- Sealing a pointer based on no object fails, where it did nothing.
  Otherwise the target's object became read-only and the source's
  state did not change, and a later write was undefined in the target
  alone. Only the initialization of a constant global seals. With it
  `ME_Seal` takes arguments that refine, as `ask_Memory` has them.
- The bounds check is asked on a base of the source that is not
  poison, in `ME_InBounds` and in `ask_Memory`: a target with a pointer
  where the source has poison may be answered poison while the source
  keeps its result. `eval_gep_same_or_poison` supplies the clause. On a
  base without provenance the source has poison if a step moves the
  pointer, and where none does the target's check passes too
  (`inbounds_mono`).

Each of the four commits was built in full by itself (`make rocq`,
which compiles all of `Theory/`; `make vellvm` does not). The suite
was run on the last: 4171 of 4198, the count of the baseline; the set
of failing tests was not compared. The change to `access_allowed` and
the failing `Seal` have no tests of their own.

Still stated for equal arguments, as before this stage: the lifetime
markers, `memcpy`, `memmove`, `memset` and `malloc`.

*Instructions: begun, and six places where the statement failed*
(2026-12-21; a draft, `notes/denotation-draft/InstrMonotone.v`,
untracked, compiled from `src/` with
`rocq compile -R rocq Vellvm ../notes/denotation-draft/InstrMonotone.v`).
This paragraph and the list after it are the state before the repairs;
"Where the instructions stand" below is the state after them, and the
place to resume from. The draft had the rules of `mono_cfg`
(those of `mono_top`, and `mono_withCall`), the events of
instructions, and the cases that hold as the semantics stands: every
instruction but `load`, `cmpxchg`, `atomicrmw` and `va_arg`, every
terminator but `indirectbr`, the phi nodes, code, blocks and the body
of a function (`denote_cfg_map_mono`). It takes three hypotheses:
`H_apply_attrs` and `H_bundles`, believed and not proved, and
`H_call_return`, which is false. A value that a block returns is
related with no type (`blk_rel`), which is too weak for the knot.

The statement was read against the semantics and run where a run can
show it, as for expressions. What was found:

1. *A returned value has no type.* A call at one type of a function
   that returns at another, and a `ret` at another type than the
   function's: with poison the caller goes on, with a number in its
   place a later use fails (`ret_poison.ll`, `ret_7.ll`,
   `retin_poison.ll`, `retin_7.ll` in `notes/hand-run-pairs/`: the
   first of each returns 0, the second fails with "a value is not of
   the type it is used at"). It is the gap of the locals, at the
   return. The repair after the locals: `ret` returns the value with
   its type, and the function fails where that is not the type the
   call names.
2. *`nocreateundeforpoison` is not monotone,* in the LangRef as in
   Vellvm. A function that returns poison, called with the attribute:
   on a poison argument the call returns, on `5` it is undefined
   (`ncp_poison.ll`, `ncp_5.ll`; run). No test on the values can make
   this monotone; either the attribute is not checked, or the theorem
   excludes it.
3. *The alignment check comes before the access.* `load`, `cmpxchg`
   and `atomicrmw` test the alignment and then ask the memory. Where
   the source's address is poison the test does nothing and the source
   asks its question; a target with a misaligned pointer is undefined
   before it asks. Both are undefined in the end, so no run shows it,
   but the two trees are not related event by event. `store` has the
   repair already: a poison address is undefined before the memory is
   asked.
4. *An answer of the memory or of a call is used with no test.* The
   metadata of a `load` and the attributes of a call's result rewrite
   the answer, and `cmpxchg`, `atomicrmw` and `va_arg` compute with
   it; the answer relation (`ref_to`) says nothing of the target where
   the source's answer is ill typed, and the rewriting does not keep
   "of the type if the source's is" (a vector of the wrong length
   under `!range`; a struct under `nofpclass`). Two ways: test the
   answer (`assert_typed`), which costs a canonicity test at each
   load and call; or make the answer relation "related at the type,
   or the same value", which is total too, costs nothing at run time,
   and asks more of the handlers.
5. *`indirectbr` reads the block addresses as they are.* A block
   whose address is poison in the source is skipped there and may be
   taken by the target, which then jumps to another block than the
   source. No run reaches it (a block address is written once, by an
   allocation). The repair: a listed block whose address is not a
   pointer is a failure.

*The five, decided and built* (Steve, 2026-12-21; `0a38fb48` item 2,
`2f222fa6` item 3, `0a0d268a` item 5, `172178de` item 1, `3028837f`
item 4).

- 1, the returned value. `denote_terminator` returns the value with
  the type of the `ret` (`void` and the placeholder for `ret void`),
  so a block returns `block_id + dtyp * dvalue`, and `denote_function`
  fails where the type is not the one the call names. The test
  harness called every function at `void` for the assertions that
  name no result (`SUCCEEDS`, `FAILS`, `UB`, `STUCK`, `OOM`); it calls
  at the type the assertion's call names now (`ml/assertion.ml`).
- 2, `nocreateundeforpoison` is not checked. Entry 7 of
  `langref-questions.md` has the programs and the decision; the two
  assertions of `tests/ub/call-fn-attrs.ll` that expected undefined
  behaviour expect poison.
- 3, a poison address is undefined before the alignment is tested, in
  `load`, `cmpxchg` and `atomicrmw`.
- 4, the answer relation. `ref_to t v' v` is `vat t v' v \/ v' = v`:
  related at the type, or the same value. What the test of a value
  against a type needs is less, and keeps the old shape under a name
  of its own, `test_at` (the target's refines the source's and is of
  the type if the source's is), with `ref_to_test`; a string literal,
  which is not built in canonical form, has `test_at` and not
  `ref_to`. `assert_typed_mono`, `literal_mono` and
  `array_literal_ref` are stated with it. `cmpxchg`, `atomicrmw` and
  `va_arg` compute with an answer, and "the same value" is not enough
  there, since the other operand may differ; they test what they load
  with `assert_typed` (`299ce16b`). The value that `va_arg` returns is
  written to a local as it is, and is not tested.
- 5, `indirectbr` fails where the address of a listed block is not a
  pointer; `indirectbr_target` takes addresses, not options.

The tree builds in full (`make rocq`); the suite passes 4171 of 4198,
the count of the baseline.

*A sixth: `dereferenceable_or_null` on poison* (2026-12-21; run, and
repaired on Steve's word, `d07ec3d7`). `dereferenceable` counts as
`noundef`, so poison under it is undefined; `dereferenceable_or_null` does not, and
`assert_attrs_dereferenceable` checks pointers only. So a call that
passes poison under `dereferenceable_or_null(8)` returns, and with a
pointer out of bounds in its place it is undefined (`don_poison.ll`,
`don_ptr.ll` in `notes/hand-run-pairs/`). The LangRef says of
`dereferenceable` that the pointer "should be well defined" and says
nothing of the kind for `dereferenceable_or_null`. The load metadata
and the `llvm.assume` bundle of the same name are undefined on poison
already. The repair: the attribute is too.
`assert_attrs_dereferenceable` checks every value and not pointers
only, so poison is undefined and a value that is not a pointer is a
failure. Both programs of the pair are undefined now, and the suite
passes 4171 of 4198 as before. It has no test of its own.

*Where the instructions stand* (2026-12-21, at `616e8f34`; the place
to resume from). Every definition change that the stage was known to
need is committed. The proof is in `Theory/` (moved from the drafts of
`notes/denotation-draft/` on 2026-12-21, after Steve saw its
definitions; the folder is removed): the rules of `mono_cfg`, with
`unit_rel`, are in `DenotationRules.v`, and `AttributesMonotone.v` and
`InstrMonotone.v` are new files. The tree builds in full (`make rocq`)
with nothing admitted, and the proof has no hypothesis but the five on
the relation on pointers. The suite was last run before the move, at
4171 of 4198; the move and the change to `ask_Intrinsic` touch
`Theory/` only.

What the files have. `AttributesMonotone.v` is the pure part of the
attributes, and asks of the relation on pointers only that related
pointers have one address: `nonnull`, `align`, `range` and `nofpclass`
keep the refinement and keep the type (`value_attrs_poison_vat`), so
does `!range` (`value_metadata_range_vat`), a value that refines a
well-defined one is well defined (`vref_wd`), and so
`apply_value_attrs` is monotone at the type
(`apply_value_attrs_mono`). `InstrMonotone.v` has the rules of
`mono_cfg`, with `mono_cfg_weaken`; one lemma for each event; the
checks that read memory (`assert_dereferenceable_mono`), `apply_attrs`
at the type, and `check_call_return` at `ret_to`, where the two
answers are related at the type or are the same value and the two
sides are then the same tree (`apply_attrs_same`); the operand bundles
of `llvm.assume`, check by check; `denote_instr_mono` and
`denote_terminator_mono` for every instruction and every terminator,
the five that were left out among them; the phi nodes, code, blocks,
`denote_ocfg_map_mono` and `denote_cfg_map_mono`; the call frame
(`push_call_frame_mono`, which returns addresses related by the
relation on pointers); `run_exc`; `denote_function_mono`; and the
knot, `denote_mcfg_mono`, for a table
of functions each of which is monotone. The three hypotheses of the
earlier draft (`H_apply_attrs`, `H_bundles`, `H_call_return`) are
lemmas now.

*The question of an intrinsic* (decided by Steve and made,
2026-12-21). `push_call_frame` returns the address of the variadic
arguments, which is what an allocation answers, and the two answers
are related at the type of pointers: they need not be the same
pointer. The body of the function then runs at two addresses, and the
one place that uses the address is the call of an intrinsic, which is
asked with it. `ask_Intrinsic` said `va1 = va2`, so the body was
monotone at one address only. It relates the two addresses by the
relation on pointers now (`optp`, in `DenotationRelations.v`), as
`F2I_denote_function` does with `opt_rel F2I_Addr`. The tree builds in
full with the change; nothing else in it mentions `ask_Intrinsic`. In
`InstrMonotone.v` the instructions, code, blocks and the body are stated at
`va'` and `va` with `optp va' va`, and `denote_function_mono` has no
hypothesis. The handlers of the intrinsics will have to answer on
related addresses.

*The pass of the intrinsics* (2026-12-21; in the working tree, not
committed). `Theory/IntrinsicsMonotone.v` is new and has nothing
admitted: `handle_intrinsics_mono`, the handler on questions related
by `ask_Intrinsic`; `intrinsics_handlers_mono`, the same for every
event, where the others go through unchanged (`pass_mono`, with
`ans_top_total`); and `interp_intrinsics_mono`, the pass keeps
`mono_top`. It asks of the relation on pointers that it is reflexive
and nothing else.

The statement was read against the semantics first, and it failed in
two places. Both are repaired, and a third change was asked for by
Steve.

1. *The integer intrinsics failed on a number where they returned on
   poison.* `llvm_int_intrinsic` answers poison as soon as an argument
   is poison, before the intrinsic looks at the shapes. Three pairs
   were run (`intr_vec_*`, `intr_rt_*`, `intr_wd_*` in
   `notes/hand-run-pairs/`): `llvm.smax` on a vector with a poison
   lane, at a result type that is not the operands', and on operands
   of two widths. Each returned with the poison and failed with a
   number in its place. The repair is that of `55dcec8e`: an
   intrinsic has a signature (`intrinsic_sig`, a test on the result
   type and the argument types as the call names them), and `at_sig`
   tests it before an argument is looked at. `Intr_int` carries the
   signature beside the function; there are seven (`sig_binary`,
   `sig_overflow`, `sig_flagged`, `sig_unary`, `sig_funnel`,
   `sig_three_way`, `sig_reduce`). `intrinsic_semantics` and
   `named_intrinsic_semantics` take the argument types, which the
   handler had and dropped. The forms on vectors, lane by lane, are
   not implemented and now fail on poison too. What a signature says
   of its intrinsic is `sig_sound`: at these types the arguments are
   read, and where none is poison the intrinsic answers with a value
   of the result type; it is proved of the 34 entries of the table
   (`intrinsic_table_sound`).
2. *`va_copy` stored what it loaded with no test.* The answer of the
   load is at `ref_to` and the store is asked at `vat`. It tests the
   loaded value with `assert_typed`, as `299ce16b` did for `cmpxchg`,
   `atomicrmw` and `va_arg`.
3. *`llvm.fabs`, `llvm.maxnum` and `llvm.minimum` failed on poison*
   (run: `intr_fabs_poison.ll`). That was monotone, since a failure
   of the source is a cut, and it was not the LangRef. They answer
   poison for a poison operand now (Steve). With that they need a
   signature like the integer ones, or `fabs` at `i32` would return
   on poison and fail on a number: `sig_fp_unary` and `sig_fp_binary`,
   at `float` and `double` only. `base_sound` is what these
   signatures say, and it is proved of the three.

`I2FIntrinsics.v` and `Progress/ExecProgress.v` follow the
definitions. The internal throw and `llvm.assume` have no signature:
they are undefined or fail where an argument is not a number, and are
proved as they were (`base_fn_rigid`).

The tree builds in full (`make -f RocqMakefile`); the suite passes
4171 of 4198, the count of the baseline. `tests/ll/intrinsic-sig.ll`
is new, 18 assertions for the three changes, and passes by itself; the
suite was not run again with it.

Seen and left: the three floating-point intrinsics on vectors are not
implemented (they fail, by the signature); a signature compares the
types of the call and not the declaration of the intrinsic, which is
for C51.

*The memory intrinsics* (2026-12-21; `49f70d71` to `733c83a9`). `Theory/MemIntrinsicsMonotone.v` is new and has nothing
admitted: `handle_intrinsicM_mono`, the handler of `memcpy`,
`memmove`, `memset`, `malloc`, `free` and the lifetime markers on
arguments related by `targs`, from `SR` to `SR`, with the answer at
`ret_to`. It has no hypothesis; the relation on pointers is
`ptr_refine`, as in the stage of the memory.

The statement was read against the semantics first, and it failed in
two places (the pairs are `mem_*` in `notes/hand-run-pairs/`). Both
are repaired, on Steve's word.

1. *The handler returned on poison at a type it is not defined at,
   and failed on a number there:* `memcpy` with the destination at
   `i32` and length 0, `memset` with the fill value at `i32`, a marker
   at `(i32, i32)`. The repair is that of the integer intrinsics:
   three signatures (`sig_memtransfer`, `sig_memset`, `sig_lifetime`)
   and `mem_at_sig`, which tests one before the handler runs. Each
   admits what its handler accepted, but the volatile flag, which is
   at `i1` only now. `malloc` and `free` have no signature and need
   none: where the source's argument is poison the source fails or is
   undefined.
2. *A lifetime marker was not monotone in its argument:* on poison it
   did nothing, and on a pointer it resets the object to poison, so
   the target ended with less defined bytes (`mem_life_poison.ll`
   returned the 3 that was stored, `mem_life_0.ll` poison). The stage
   of the memory had seen this and stated the marker for equal
   arguments. The repair: `handle_lifetime` fails on poison, as on
   every argument that is not the result of an `alloca`, and the
   marker on the literal `poison`, which the LangRef allows, is
   recognised in the syntax of the call and skipped by the denotation
   (`marker_of_poison`, at the types of a marker, in the case of
   `INSTR_Call`). The source at poison is then a cut.

*The alternative for the marker, to revisit with C51* (Steve,
2026-12-21: when there are more static guarantees about the
programs). Keep the handler as the LangRef reads, a no-op on a poison
value, with no special case in the denotation, and have the theorem
ask that where the source's argument of a marker is poison the
target's is too (`poison_kept` in the draft; the proof of the handler
under that premise was written and checked, then dropped with the
draft). The premise cannot be discharged today: the relation on
locals lets the source hold poison where the target holds a pointer,
and it does not know which local was defined by an `alloca`. With the
well-formedness predicate, the argument of a marker is a variable
defined by an `alloca` or the literal `poison`; what is missing
besides is an invariant that such a variable holds the same pointer
on both sides (what an `alloca` answers is asked at `ref_to` only).
With both, the special case in `Denotation.v` and the failure on
poison could go. Until then a marker on a value that is poison at run
time fails, which only an ill-formed program can reach.

What the proof rests on. At length zero nothing is read or written
and `no_overlap` holds, so a copy or a fill of length zero at any
pointers returns, as the source does at poison (`transfer_zero`,
`memset_zero`). `memcpy` tests the overlap on addresses, which
related pointers share. The fill byte of the target refines the
poison byte of the source (`byte_refine_poison`).

The tree builds in full (`make -f RocqMakefile`); the suite passes
4200 of 4227, with the same 27 failures in number as the baseline
(4171 of 4198, and the 18 of `intrinsic-sig.ll`).
`tests/ll/mem-intrinsic-sig.ll` is new, 11 assertions. The proofs of
the two models follow the definitions (`I2FMemory.v`, `I2FInstr.v`),
and so do `InstrMonotone.v` and `handle_lifetime_mono`.

Seen and left: `memset` takes its length at `iN` and not at `iptr`,
where `memcpy` takes both; `malloc` of a poison size is a failure,
where a poison length of `memcpy` is undefined; `invoke` of an
intrinsic was not looked at for the marker.

*The handlers* (2026-12-21; `512871d1` to `2852ed1f`).
`Theory/HandlersMonotone.v` is new and has nothing admitted:
`state_handlers_mono`, every handler of the states on questions
related by `ask_top`, from related states; `interp_state_angel_mono`,
the pass of the states; and `interp_mcfg_angel_mono`, the model with
the angel keeps the refinement of trees related by `mono_top`. The
pointers are related by `ptr_refine`.

It is the model with the angel (`interp_mcfg_angel`) and not
`interp_mcfg`: the memory is monotone at the angel's reading of
`inttoptr` only, and late binding waits for C36. `MemRelModel.v` had
the angel model as a source only; `angel_tgt` and `mem_rel_angel` make
it a target too.

The definitions, all seen by Steve first.

- *The events after interpretation.* `ask_bot`, `ans_bot`, `L_bot`,
  `mono_bot` are those of `I2FRelations.v` in one model. C26 is here:
  an external call is asked on arguments that refine and on
  observations related by a parameter `Ro`, and is answered with the
  same observation and the same value. `L_angel` and `mono_angel` add
  the event of the angel, which is no question: it is angelic on both
  sides (`ang_prov`). A tree without the event is related among those
  with it by `wsim_translate` (`mono_bot_angel`), so the handlers that
  do not touch the memory are proved at `mono_bot`.
- *The states.* `fused_ref`: the memories by `SR`; a local by
  `ref_opt` at the type of its definition (`tv_ref`); a global by
  `gref`; the pending exception of a frame by `optv`. `ObsOK` is what
  the lens of an external call has to satisfy: related states are
  observed as related, and putting one observation back keeps them
  related. `no_obs` has it.
- *The question of a bounds check.* `ask_Memory` and `memE_refine`
  relate the two addresses that the check is handed at the type of
  pointers, and no longer with no type: the check gives the address
  back, and an answer of the memory is asked at its type. The
  denotation had the typing already (`eval_gep_typed`), and its proof
  did not change.
- *A fact about one computation.* `returns Q m` (`MemRel.v`): every
  result of `m` satisfies `Q`, whatever the state and the choices.
  `mem_rel_returns` adds what each side returns to a postcondition.

What the memory answers with, which the stage of the instructions had
left open. `res_refine` is stronger: a load answers at the type of the
load on both sides (`read_memory_bytes_has_dtyp`; the target's bytes
have eight bits because the source's have, `byte_refine_wf`); a
bounds check answers with a pointer or poison (`inbounds_returns`);
an allocation answers the same on both sides. A conversion through
the memory answers at its type or with the same value
(`convert_impure_mono`, with `convert_impure_base_ok`): the second
case is a vector of no lanes converted to a type that is not
converted to, `<0 x void>` say, where both sides have the same
ill-typed value and the test of the denotation fails on both. That
is `ref_to` exactly.

The tree builds in full (`make -f RocqMakefile`). No definition of
the semantics changed in this stage, and the suite was not run again.

*The top level* (2026-12-21; `9a782ba4` to `07b4d064`).
`Theory/TopLevelMonotone.v` is new and has nothing admitted.
`denote_vellvm_mono`: a whole program, on arguments that refine, at
the signature of the denotation; with it the initialization of the
globals, the table of functions, `putchar`, `puts` and the intrinsics
that are not supported. `model_angel_mono`: the model with the angel,
from states related by `fused_ref` and a generator of arguments that
refines. `model_angel_main`: from `main` with the arguments of the
command line and the initial state, with no hypothesis but `ObsOK`.

The two sides are two runs of one program, and the proof uses it
twice. An allocation answers them with one address. And the tables of
their functions are one table: a global is read at `gref`, so the
target's address of a function refines the source's, and then the two
have one provenance and one key, or the source's has none and the
source fails (`function_entry_mono`).

Three definitions changed, all seen by Steve first. They have one
cause: at the signature of the denotation nothing says that what an
allocation answers is a pointer, and the initial value of a global at
a type with `void` in it is not at its type.

- *An allocation is answered the same on both sides* (`ans_Memory`,
  where it had `ref_to` at the type of pointers). The handler proved
  that already. It holds of this series, where the two memories have
  the same objects at the same addresses; a refinement that removes
  an allocation, as `mem2reg` does, relates neither the events nor
  the states this way, and replaces it.
- *A store is asked on values at the type, or on one value*
  (`ask_Memory` has `ref_to` where it had `vat`; `memE_refine` has a
  second case, `ME_Store_same`, by `write_dvalue_same`).
- *`build_main_args` tests that `argv` is a pointer*, in the
  semantics. A call takes its arguments at their types (`targs`), and
  `argv` is what an allocation answered. The test does not fail in a
  run; the suite is as before, 4200 of 4227.

What is owed, in the order to take it.

Nothing in this series: it is closed at C6 (2026-12-21).

**Series X, and why C36 left this one** (2026-12-21). C36 came here
from series P with decision 33: the model's `inttoptr` pointer holds
the provenance of the object the angel chose, the interpreter's a
variable, so the two levels are related by the refinement of values
with a clause for provenance, under the answers given so far. That
clause is not a relation on pointers. Whether a variable stands for an
object is in neither pointer and not in the source's state, and the
answers grow during the run; every theorem of this series takes one
fixed `RP`. Three ways around it were looked at and do not work: the
world under an existential in the relation on states loses the link
for a value between two events of one instruction; a world fixed
before the run fails, since the angel's answer and the new variable
are both quantified universally in the simulation; and a model in
between, where the angel answers but the pointer keeps a variable,
makes the first half a proof at equal values and leaves the world to
the second.

The same is asked twice more in the plan, with other worlds: the
bijection on the ids of shared blocks, which grows at each allocation
(C39, with C44, the invariance under renaming of ids, which is the
theorem of this series at such a relation); and which blocks have an
address, and where (C28). So the generalization is a series of its
own, X, to be designed against the three at once. What it starts
from:

- `mem_krel` (`MemRel.v`, series K) is a relation on the memory monad
  indexed by a world already; `AngelTrial.v` has the world of C36 and
  its relation on states for two operations (it no longer compiles).
- The proofs of series V are generic in `RP`, with five hypotheses.
  Two of them do not hold of the later instances as they stand: the
  two pointers have one address (not before a block has one), and
  `RP` is reflexive (not of a renaming of ids).
- `wsim` has one label relation for a whole simulation
  (`wsim_interp_state`, `wsim_interp_mrecS_sum`). Answers related in
  some later world need a change to the ctrees library or a layer
  over it. Not looked at.
- The first definition of C36 is drafted: `late`, in
  `notes/c36-draft/LateDraft.v`, with `late_tree`, that its tree is
  the tree of late binding. With it `an_angelic`, `late_ok`,
  `exec_late_ok` and the two `MR_ans` rules can go.
- The laws of provenances that the trial took as hypotheses (a
  provenance has a key, which determines it; `prov_keys` of the
  provenance of one object and of none; `access_allowed` by keys)
  become laws of the interface or stay hypotheses. Not decided.

A design is proposed in the section "Series X: the design", near the
end of this file.

Two things the proofs of this round found. `value_nofpclass` is a
fixpoint on the type and not on the value (Rocq chose the first
argument that works), so it computes only once the head of the type
is known; the lemmas take the type apart first. And `va_arg` has no
test for a poison address, unlike `load`: it is monotone as it is,
since the load is asked on addresses that refine, and whether poison
there should be undefined before the memory is asked, as for a
`load`, was not looked at.

Three things the draft's proofs taught. A source that is undefined
under a continuation is `mono_cfg_ub_bind`, and a source that returns
at once is `mono_cfg_src_ret`; `mono_cfg_ub` and `mono_cfg_fail` apply
to a bare `raiseUB` or `raise` only. A case with a call or a test in
it wants `cbn -[...]` with the definition named, or `cbn` unfolds it
past the lemma about it. And `ref_to_refl` no longer depends on
`RP_refl`, so an abbreviation that passes it one argument too many
fails with an error about a `dtyp`.

Open for the stage of the handlers. The answers the memory gives are
asked at `ref_to`, for a load, an allocation, a conversion and a
bounds check, and `ref_to` now asks more: related at the type, or the
same value. For a bounds check the question relates the two results
with no type (`vref r1 r2`), so a handler that answers with them
cannot supply it; the question may have to say `vat` at the type of
pointers, which the denotation can give (`eval_gep_typed`). Whether
each intrinsic can supply `ref_to` for its result was not looked at.

Left over, none of it started: tests for the repairs of the returned
type, the poison address, `indirectbr` and `dereferenceable_or_null`
(the pairs are in `notes/hand-run-pairs/`); and the parameter of
`check_call_result` and `check_call_return` that nothing reads.

Two things left from this stage. The pairs of programs that were run
by hand for the repairs of `freeze` and `inbounds` are not tests yet:
they are in `notes/hand-run-pairs/` (untracked, with a README), and a
test file with assertions is to be made of them. And between
`3e1dbb4a` and `0ba6f81e` the suite was not run; at both it passes
4171 of 4198.

**Every refinement relation has the target first** (2026-12-18). Before
this the development had two conventions. The trees and the
specification had the target first: `wsim` and `ssim` of the ctrees
library, `refine_top`, `refine_bot`, `refine_cfg`, the label relations
and `t ⊑ s` of the design. Values, states and computations of the pure
and the memory monads had the source first: the `I2F_` relations, a
habit of the development on itrees, and `eou_rel` and `mem_rel`, which
had followed them. Where the two met, the sides were exchanged by hand.
Steve's decision: one order everywhere, the target first, and no
notation that reverses it.

Done on the branch `series-R-target-first`, cut from `extcall-state`,
in two commits. It was merged into `extcall-state` on 2026-12-18 by
fast-forward, at the commit that adds this sentence, and
`series-V-values` was cut from there:

| Commit | Content |
|---|---|
| `e12e3be6` | `mem_rel`, `mem_triple`, `mem_krel`: side 1 is the target; the rules are mirrored, not only the arguments |
| `a136c179` | `eou_rel` and every relation of `Theory/I2F/`; about 1,500 lines, most of them by script |

Both build in full with no `Admitted`. They touch `Theory/` only, so
the tests were not run again. What was learned: most of the change is
the exchange of two arguments and can be scripted; the proofs that
break name both sides in a pattern, pass both by position, or rely on
the direction of an equation, about 45 places in 9,000 lines; and a
`rewrite` that aligns two convertible terms can depend on which side it
meets first.

Left for a pass on names, which Steve wants later and as one piece:
`prov_join`, which is a meet (see "The relation on pointers"), with
`prov_join_idem`, `prov_join_rep` and the two laws of absorption;
the prefix `I2F_` (and `F2I_` would be no better, since neither model
is translated to the other); `F2I_dvalue`, `F2I_Addr`, `F2I_FusedS`
and `F2I_EOU`, which are now other names for the same relations; the
constructors `I2F_Merr_l`, `I2F_Mub_l` and `I2F_Moom_r`, whose
suffixes now say the wrong side; the lemmas `F2I_Forall2`,
`F2I_Forall2_flip` and `F2I_cfg_liftI`, which are identities or
duplicates since the flip; and the primes and the order of binders
(statements read `I2F_dvalue v' v`, and many lemmas bind `x x'` and
relate `x' x`).

Left for a later cleanup, with or after the pass on names (Steve,
2026-12-21): the relations on results that the proof for one model
(`InstrMonotone.v`) and the proof across the two models
(`I2FDenotation.v`) each define. `unit_rel` is the same definition
written twice, and could be one. `blk_rel` and `ocfg_rel` have the
same text in both, `sum_rel Logic.eq tv_rel`, and differ only through
`tv_rel`, which has `F2I_dvalue` in one and `ref_to` at the carried
type in the other; they could be one definition with the relation on
returned values as a parameter. `bs_rel` repeats in each file what
that file's `ask_Stack` says for `StackPush`. None of it is done in
this series: the move into `Theory/` keeps the names and the
definitions as they are in the draft.

**Open questions for Steve.**

- *Answered 2026-12-18 (decision 36):* Q24, the coexistence
  constraint on realization. Yes, from allocation to deallocation.
- Whether to rename the event `Alloca` to `Alloc`, now that it also
  makes globals and functions.
- Whether `place_kind` (`PK_stack`, `PK_heap`) should give way to
  `alloc_kind`, at the cost of a third case in the scheduler.
- Whether the harness's check of the line of an `ASSERT UB` is meant to
  be strict: a wrong line number was accepted.
- Boundary versions of the exposure tests, which belong to series B.
- *Added 2026-12-18.* What a `getelementptr` that leaves the address
  range should do in the finite model. It is an out-of-memory failure
  now, at the instruction, also when the result is only cast or
  compared and never accessed. Four tests fail with `-finite` for that
  reason: `tests/ll/bool-literals.ll` `@gep_index_true`, the
  `wraps_below_null` and `wraps_to_null` cases of
  `tests/ll/icmp-ptr.ll`, and, since functions became objects of one
  byte in series P, `tests/ll/gep-index-width.ll` `@gep_i8(i8 -128)`.
  Each expects the address to wrap. Whether it should wrap, and
  whether the LangRef says so for a `getelementptr` without `nusw` or
  `inbounds`, was not looked up.
- *Added 2026-12-18.* What a stack object is before its first
  `lifetime.start`. The LangRef can be read two ways (entry 2 of
  `langref-questions.md`): dead from its allocation if a marker will
  be executed on it, or dead only if the function has a marker for it.
  *Checked 2026-12-21:* in Vellvm every allocation starts alive,
  whether or not the function has a marker for it, so `alloca` follows
  neither reading where there are markers. Under either reading the
  denotation of `alloca` is not local: it depends on the markers of
  the function. Entry 2 has the consequence and what a repair would
  need (a pass over the function, or a clause of C51 from the `alloca`
  to its markers). Not decided.
- *Added 2026-12-18, for C36.* The target may hold provenance where the
  source holds poison, since any bit refines a poison bit. It may then
  also expose it, or let it escape to an external call, where the
  source exposes nothing. Using the poison as an address is undefined
  behaviour of the source, so accesses are no concern. But an argument
  that what the target exposes is bounded by what the source exposes
  has to take a poison position of the source as "anything". What the
  clause for provenance (`RP`) and the world must say for that is open.
- *Added 2026-12-18.* `frem` is not implemented. Flocq, the library of
  floating-point numbers, has no remainder: it has `Bplus`, `Bminus`,
  `Bmult`, `Bdiv`, `Bfma`, `Bsqrt`, `Bnearbyint`, `Btrunc`, `Bldexp`,
  `Bfrexp`. It cannot be composed from these, since
  `x - y * trunc (x / y)` is wrong once the quotient is rounded; it
  would be written on the mantissas, with exact integers, and
  validated. Until then `frem` fails on every operand.
- *Added 2026-12-18.* What a sign means at `iptr` in the infinite
  model. There `iptr` is an unbounded integer with no sign bit, and
  `sdiv`, `srem`, `ashr` and the signed predicates of `icmp` fail at
  `iptr`, on purpose as it seems. An `iptr` of 64 bits with its top
  bit set is negative when read with a sign, and the same number is
  positive in the infinite model, so a meaning for these operations in
  both models has to be reconciled with the infinite-to-finite
  refinement. Until that is decided they fail on every operand.
- Whether `choice_sem` should become the definition of the handlers.
  Partly answered by C50: `choice_ok` and `choice_upd` are now defined
  beside the handler, `memM_tree` and `mem_run` use them for every
  demonic choice, and `model_sem` is built from them. What is left is
  the angel's node, whose late-binding meaning is still spelled out in
  `late_reading`, in `mem_run` and in `late_ok`; that goes with the
  translation of C36.

**Not checked.** The first two tests of
C50 (two empty blocks, a block after an empty one) were not confirmed
to fail before it.

**Where to begin next time** (written 2026-12-18). Series P is
complete, so the next session starts something new. In the order I
would take them:

1. *Done.* Merge `series-P-provenance` into `extcall-state`. T, B and
   M all sit on the result.
2. *Done.* Series A is merged into `extcall-state`, by fast-forward:
   the two branches point at the commit that adds this line.
3. *The reading of `value-refinement` is done* (above), and so is the
   change it led to, the target first in every relation. Both are merged,
   and the branch `series-V-values` is cut from the result. Next, on
   that branch: restate the relation on
   values with the target first and show it to Steve; then a list of
   commits for C6. V is on the way to C36, O and F, so it holds up the
   most.
4. *T or B,* after the merge.

Series M has Steve's answer to Q24 (decision 36), so it is unblocked.
It should begin by stating, in Rocq, that the model with late
realization has exactly the runs of the ghost model that are not
stuck.

Places where the LangRef, the provenance RFC or what `clang` does are
ambiguous or disagree are collected in `langref-questions.md`; add to
it when one is met.

Practice learned in series P, for whoever resumes: stage files by
name (`git add src/rocq` picks up the untracked trial file
`Theory/MemRel/AngelTrial.v`, which must not enter a series, and which
no longer compiles after C50); build the file being edited alone with
a limit of a couple of minutes before its dependents; do not close a
goal with `eauto` where a relation or an instance is left for the
search to guess.

## Series X: the design (proposed 2026-12-21; Steve's answers at its end)

*Where series X stands. The reasons for the series are under "Series X,
and why C36 left this one" above. The proposal is as first written;
Steve's answers and what they change are at the end, and where the two
differ the end is right.*

### The example

`%a` is an exposed object, and `%p` is made from its address:

```
%x = ptrtoint ptr %a to i64
%p = inttoptr i64 %x to ptr
%q = getelementptr i8, ptr %p, i64 1
store i8 1, ptr %q
```

In the model the angel answers the `inttoptr` with an object, say that
of `%a`, and `%p` holds its provenance. In the interpreter `%p` holds a
new variable `v`. The two pointers are related only under the fact "`v`
stands for the object of `%a`", which is in neither pointer and in
neither state. Call a set of such facts a *world*. It grows: before
the cast it did not mention `v`. And `%p` is not always in a state: the
cast is an event of the memory (`Conv`), its answer is handed to the
rest of the instruction, and until the write to `%p` the value is held
by the continuation of the tree. So the relation on trees, and not only
the relation on states, has to know the world; that is why hiding the
world under an existential in the relation on states loses it.

### Three parts

**1. A world structure** (Vellvm, one new file). A type `W`; a preorder
`ext w w'`, "`w'` is later"; a relation on pointers `RP : W -> ptr ->
ptr -> Prop`, monotone in the world; and a relation on states `RS : W
-> State -> State -> Prop`, which is not asked to be monotone, since
states change. The relations of series V are built from `RP` alone
(`vref`, `vat`, `ref_to`, `byte_refine`, the label relations), so each
becomes a family by applying it to `RP w`, and each is monotone because
`RP` is.

**2. A simulation indexed by a world** (in Vellvm; Steve, 2026-12-21). `wsim` with one more
argument. Three things change in its step, and nothing else:

- a question or a result is related at the current world;
- at the end of each run of the source the proof may move to a later
  world. This is where the example grows its world: the target has
  chosen `v`, the source has heard the angel, and neither is an answer
  of the environment;
- an answer of the environment moves the world as the label relation
  says. The relation on answers has the form `Rrcv w e f x y w'`. For a
  tree that is still to be interpreted it is "`w'` is later than `w`,
  and the answers are related at `w'`", for every such `w'`: the
  handler will choose. For an external call it is "the same answer,
  the same world".

At the world `unit` the step is that of `wsim`. The draft is
`notes/x-draft/WSimK.v`: `klrel`, `wsBK`, `wsFK`, `wsimK`, with the
monotonicity that the greatest fixed point needs. It compiles against
the installed ctrees library (checked 2026-12-21). Not proved: that at
`unit` it is `wsim`; the rules; the theorem below.

The theorem the series needs of it is `wsim_interp_state` with a world:
from trees related at `w` and states in `RS w`, if the handlers answer
related questions, from states in `RS w`, with states in `RS w'` and
answers related at `w'` for some later `w'` of their choosing, then the
interpreted trees are related at `w`, and return in a later world.
`wsim_mrecS` with a world is the same statement for calls, and is what
series F needs; it is not part of X.

**3. Three worlds.** Each is an instance of the structure, and they can
be multiplied.

| | The answers to the angel (C36) | The bijection on ids (C39, C44) | Which blocks have an address (C28) |
|---|---|---|---|
| A world | variable ↦ object or none (`world` of `AngelTrial.v`) | a partial bijection on allocation ids | not designed (series M has no sketch) |
| It grows | at an `inttoptr` | at an allocation; at the return of a call | when an address is observed |
| `RP w p' p` | one address; every member of `p'` stands under `w` for what `p` allows (`prov_rel`), or `p` has no provenance | one address; the provenances correspond | the provenances correspond; one address once the source's block has one |
| reflexive | yes | no | no |
| one address | yes | yes | no |

The other four hypotheses of series V (`RP_int_to_ptr`, `RP_bytes`,
`RP_strip`, `RP_nil`) are expected to hold in every column, at each
world. Not checked: `RP_bytes` for the angel, where the interpreter
puts together a set of variables (O14).

### What the two failing laws cost

*Reflexivity* is used in two ways. The first: a value that both
sides compute alike is related to itself (`vref_refl`, about 27 uses
in the tree layer). For a value with no pointer in it that asks
nothing of `RP`, and for a literal pointer `RP_nil` should do; which
of the uses are of these two kinds was not sorted. The second: an
answer is related by `ref_to t`, "at the type, or the same value", and
a lemma that reads the second case needs reflexivity (`ref_to_vref`,
`ref_to_test`). The second case is there because `wsim` asks that
every answer of the target have a related answer of the source, and an
answer that is not of its type has none at the type. For a bijection
"the same value" has to read "the same up to the renaming". Two ways:
the world structure supplies that relation (it is equality for the
angel), or the indexed simulation stops asking for a related answer at
events that a handler will interpret, and `ref_to` loses its second
case. The second is smaller in Vellvm and changes what `wsim` says. It
is a question for series F; X only has to leave the place open, and
does: reflexivity is a law of the instance, not of the structure.

*One address* has 18 uses, each a place where the denotation looks at
an address without asking the memory: a comparison, `ptrtoint`, the
arithmetic of `getelementptr`, an alignment. In the model of series M
these are observations, so they become events, and the law is then
used by a handler, where the world can grow. X keeps the law, since
the first two columns have it.

### How series V is used

The proofs of series V come in three layers, and the world reaches
them differently.

- *Values, operations, bytes* (`ValueRefinement`, `OperationMonotone`,
  `BytesMonotone`, `AggregateMonotone`, `AttributesMonotone`,
  `FreezeMonotone`, the pure part of `ExpMonotone`): no events, so one
  world. They are used as they are, at `RP w`.
- *Trees* (`DenotationRules`, `ExpMonotone`, `InstrMonotone`,
  `IntrinsicsMonotone`, `TopLevelMonotone`; about 3,500 lines):
  restated at `wsimK`. The rules (`mono_top_bind`, `mono_top_event`,
  and the like; about 25 lemmas) are proved once more. After a bind the
  continuation is in a later world, and what was known of earlier
  values has to be carried there by monotonicity. That is the work of
  the port; a tactic that lifts the hypotheses of the context should
  do most of it.
- *The memory* (`MemoryMonotone`, `MemIntrinsicsMonotone`; 1,800
  lines): from `mem_rel` at `SR` to `mem_krel` at `RS w`. Most
  operations keep the world. `mem_rel_adequate` already gives the
  trees, since `mem_krel` is a `mem_triple` with an existential in its
  postcondition.

Two shortcuts were looked at and do not work.

- *Keep the theorems about trees at a fixed `RP`, and derive the
  indexed simulation from "related at `RP w'` for every later `w'`".*
  Each instance chooses its own run of the source, and the instances
  have to agree on it. They would if the source had no choice of its
  own, but a tree before interpretation branches: `freeze` draws a
  value (`MCFGtop` is over `DrawB`).
- *No new simulation: the world as a tag that the source's events
  carry, and `wsim` unchanged.* It works where the world moves only at
  an answer, which is the case before interpretation. After the states
  are interpreted an allocation is silent, and the question of the
  next internal call has to be related in the world after it. Series F
  needs that, so there would be two mechanisms.

### C36 in this design

The angel's world needs no bijection, although the interpreter uses up
provenances that the model does not. An allocation id is a demonic
choice of any provenance not used so far (`Cfresh_prov` in
`allocate_bytes`), so the source can take the id the target took, as
long as the interpreter's counter is not behind the model's. That is
`rs_prov` of the trial. So `Alloca` is still answered the same on both
sides.

`RS w` is `SR` with three changes, all from the trial: the bytes
refine at `RP w`; the counters are ordered and not equal; and for the
tables of candidates, the model's is empty, each answer in `w` is
still a candidate of its variable, and only variables have candidates.

The statement: for a module that is well-formed (C51, the clause for
lifetime markers), the model that reads `inttoptr` by late binding
(`interp_mcfg`) is simulated by the model with the angel
(`interp_mcfg_angel`), from the initial state. With `late` and
`late_tree` of the draft, the memory's part is `mem_krel` between
`late m` on the target and `m` on the source, at arguments related at
`w`; `an_angelic`, `late_ok`, `exec_late_ok` and the two `MR_ans` rules
go. At the bottom the label relation should not mention a world: the
arguments of an external call have one address on both sides, which
`RP w` gives at every `w`, so the call can be related by addresses and
the theorem stated with `wsim`. (Erasing provenance at the boundary is
series B; this is the same erasure, made by the relation.)

### Stages

Each is a few commits. All are in Vellvm (answer 1 below).

1. The indexed simulation and the rules that Vellvm uses.
2. `wsim_interp_state` with a world, and the other theorems about
   interpretation that the stack uses.
3. *The older refinements at `wsimK`* (Steve, 2026-12-21): `refine_top`,
   `refine_bot` and `refine_cfg` of `Refinement/InterpRefinement.v`,
   the relations and theorems of `I2F/`, and `MemRel/MemRelI2F.v`,
   restated at the structure with one world (`one_world`). Mechanical:
   no statement changes its meaning. It needs the rest of the
   library's lemmas that these files use proved for `wsimK`:
   `wsim_interp`, `wsim_translate`, `wsim_catch_ev`,
   `wsim_interp_mrecS`. After it nothing in Vellvm mentions `wsim`
   but the lemma that `wsimK` at one world is `wsim`, which stays as
   the link to the library's definition by traces (`tref`), until
   series O decides where that definition lives.
   *Done 2026-12-23.* The older refinements have no relation on
   pointers of the kind a `world` holds, so their one world is `unit`
   (`wsim_unit`, with equality as the order, which the theorems about
   interpretation ask of their input); the rules of `wsimK` are used
   directly. `MemRel/MemRelModel.v` is generalized instead: adequacy
   of `mem_rel` at any one world of any structure. `model_mono` and
   `interpreter_refines_model` are stated in `wsimK` too. `wsim` is
   left in `Theory/WSimK/WSimKForget.v`, in the proof of reflexivity
   (`wsim_Lvrel_refl`, from the library's `wsim_refl`) and in the two
   proofs of `ImplRefinesModel/InterpreterRefinesModel.v`.
4. The world structure; the relations of series V as families;
   monotonicity. No proof of V changes.
5. The rules of the denotation at `wsimK`, then the four files of the
   tree layer, one each.
6. `RS` and the memory at `mem_krel`, with the handlers of the states.
7. The angel's world: the instance and its laws. The laws of
   provenances that the trial assumed are laws of the interface
   (answer 4 below).
8. `late` enters the semantics; the flag `an_angelic` goes.
9. C36.

Stages 1, 2 and 4 to 6 are done at an arbitrary world structure, so
series F starts from them with a second instance. Stage 3 does not
depend on 4 to 9 and can be reviewed apart.

### Steve's answers (2026-12-21)

1. *Where the indexed simulation lives:* in Vellvm, since the relation
   is becoming specific to this semantics, and the existing uses are
   generalized in place. What follows from it: the lemmas of the
   library that Vellvm uses of `wsim` are proved again for `wsimK`,
   here. There are about twenty; the large ones are the bind, the
   iteration, `wsim_interp_state`, `wsim_interp`, `wsim_translate`,
   `wsim_catch_ev` and `wsim_interp_mrecS`. Confirmed by Steve: Vellvm
   uses `wsimK` only, and the older refinements, which series X does
   not otherwise touch, are restated in a stage of their own (stage
   3). `wsim` stays in the library.
2. *A related answer is asked at every event,* also one that a handler
   will interpret: it will be needed in the long run. So `ref_to`
   keeps its second case, and the structure supplies what "the same
   value" means (`EP`, below).
3. *The tree layer is ported.*
4. *The laws of provenances* are laws of the interface for now; the
   provenance model has changes still to come.
5. *The bottom of C36:* to discuss when it is reached.

And one requirement: the structure introduced now has to serve the
renaming that the removal of an `alloca` needs (`mem2reg`). The next
part is that check.

### What `mem2reg` asks of the structure

The source has `%a = alloca i32`, stores and loads; the target has
registers. The pass is proved on bodies whose states are interpreted
and whose internal calls are events (decision 28), and it asks five
things.

- *A correspondence of ids that is partial on both sides.* The block
  of `%a` is in the source only; a spill slot would be in the target
  only. A world holds a partial bijection, and `RP w` relates two
  pointers when their provenances correspond. A pointer to the block
  of `%a` is then related to nothing, which is right: it sits in the
  source's `%a` only, and the target has no such local. Nothing in
  the structure asks `RP w` to be total on either side, but for `EP`
  below, which only needs that a correspondence can be extended.
- *A frame condition across a call:* the callee leaves the block of
  `%a` as it was. It is a relation between the world at the call and
  the world at the return, so it is part of `ext`, and a world has to
  hold the two memories at the call, as CompCertO's worlds for
  injections do. So a world is not a set of facts that grows, and
  `ext` is any preorder. Two consequences for what is built now:
  `RS w` is not monotone (it is not, in the proposal), and the proof
  must be able to move the world at each of its own steps, since a
  step that writes memory makes the snapshot stale. `wsBK` allows the
  move at the end of every run of the source. A world of the source
  alone, with no step of the target (the `alloca` of `%a` itself),
  is taken in the run that answers the target's next step.
- *A relation on states chosen by the pass.* The contents of the block
  of `%a` are related to a register of the target, which one depending
  on the program point. That is the invariant of the pass's own
  simulation and not `RS`. What the pass needs of the standard `RS` is
  that it constrains corresponding blocks only, so that the handlers,
  proved once, apply to the instructions the pass leaves alone. So
  the `RS` of series F is stated through the correspondence, where the
  `SR` of series V says that the two states have the same blocks. The
  angel's `RS` can keep saying so: it is the case of the identity.
  The interpretation theorem takes `RS` as a parameter and does not
  care.
- *No reflexivity, and no "same answer".* An allocation answers with
  two pointers that correspond in a later world, and an answer that is
  not of its type is "the same value up to the correspondence". Hence
  a second relation in the structure, `EP w p' p`: the two are one
  pointer up to the world. It is included in `RP w`, monotone, and
  every pointer of the target has one of the source in some later
  world, which is what a related answer needs. `ref_to` reads its
  second case with `EP`, and `Alloca` and `Callee` are answered at
  `EP`. For the angel `EP` is equality. This has to be in the port of
  the tree layer from the start, or series F ports it again.
- *The source's block has no address* (decision 29; series M). The law
  "one address" then holds only of blocks that have one. This is the
  one thing the structure does not provide for now: series M changes
  what a pointer is and turns the 18 places that read an address into
  events, and the law moves to the handlers with them. Until M has a
  sketch I do not see how to state the law in its final form, so X
  keeps it and M pays for those 18 places.

No offsets: a block corresponds to a block (O7). The splitting of an
`alloca` is an invariant of its pass on private blocks, as `mem2reg`
is.

The draft of the structure is `notes/x-draft/World.v`: `world` (`W`,
`ext`, `RP`, `EP`), `world_laws`, and `one_world`, a fixed relation as
the structure with one world. It compiles against the tree (checked
2026-12-21). `RS` is not a field: each theorem takes it.

*Not settled by this check.* Where reflexivity is used for a value that
both sides compute alike (`vref_refl`, about 27 uses), each use has to
be a value with no pointer in it, a literal pointer (`RP_nil`), or a
value known at `EP`. They were not sorted; a use that is none of the
three would be a gap in the structure.

### The interpretation theorem, as a draft (2026-12-21)

`notes/x-draft/WSimKInterp.v` has `wsimK_interp_state`, proved, with
nothing admitted; `Print Assumptions` shows `eq_rect_eq` only, which
the library's proof has too. `WSimK.v` grew what it needed: the lemmas
of the step (twenty, each the library's with a world), and the bind
(`wsimK_bind`). Both files compile against the installed ctrees
library with `coqc -Q . XDraft`. About 800 lines, of which the library
has 700 in another form.

The statement. Trees related at `w` before interpretation, states in
`Rs w`, and handlers such that, for questions related at `w` and
states in `Rs w`, the two handlers are related from `w` and return in
a world `w'` with states in `Rs w'` and an answer that `L1` allows
from `w` to `w'` (`ans_relK`). Then the interpreted trees are related
at `w`. The hypotheses on results, on running out of memory and on
undefined behaviour are the library's.

Three things the proof taught, each a correction to the proposal.

1. *Before interpretation the proof must not move the world.* The
   states are in `Rs w`, and a handler is run where its question is
   related; were the trees allowed to move to a later `w'` at a silent
   step or at a question, the states would be known at the wrong
   world, and `Rs` is not monotone. So the order of worlds is a
   parameter of `wsimK`, and the trees before interpretation are
   related with equality for it: only an answer moves their world, to
   where the relation on answers says (later, for `ext`). After
   interpretation the order is `ext`. The theorem takes the first and
   gives the second.
2. *A tree that is not waiting for an answer is related at every
   earlier world* (`wsFK_earlier`), since none of its steps reads the
   world it starts in. The bind needs it: the prefix returns in a
   later world without a step of the whole, and the continuation is
   related there. It needs `ext` transitive, and it is the reason a
   result is related in a later world and not in the current one.
3. *With equality for the order, a result does not say that its world
   is later than the one the tree started in.* The port of the tree
   layer needs that, to carry earlier facts over a bind. It is
   `wsimK_later` (`WSimK.v`, proved 2026-12-21, nothing admitted): a
   tree related at `w` is related with results that are, besides, in a
   world later than `w` (`from_world w`). "Later" is a third relation,
   a preorder that holds the order the proof moves by and every step
   an answer makes; before interpretation the first is equality and
   the second is `ext`, so "later" is `ext`.

Not proved: that at one world `wsimK` is `wsim`.

### Next

*Status, 2026-12-23.* What follows in this section was written while
the files were drafts in `notes/x-draft/`.  They are in the tree now,
under the names given at the head of `notes/series-x-design-log.md`;
the decisions taken on the way are the entries of that log.

The definitions of stages 1, 2 and 4, for Steve to see before they
enter the tree: `klrel`, `wsBK`, `wsFK`, `wsimK` and `ans_relK` are in
the drafts as they would enter; the world structure is in `World.v`.
Steve has seen them (2026-12-21): "a good starting point".

The rules of the denotation at `wsimK` are drafted and proved
(`notes/x-draft/DenotationRulesK.v`, with the rules of the simulation
it needs in `WSimK.v`; 2026-12-21): `KL_top`, `mono_topK`, and the
rules for a result, a bind, an event, a pure computation, a failure
of the source, a weaker relation, a list, and `tgt_allK`. The same at the signature with calls (`KL_cfg`, `mono_cfgK` and
its rules) and `mono_withCallK` are drafted and proved too, with
`wsimK_translate` in `notes/x-draft/WSimKTranslate.v`.

The first file of the tree layer is ported as a draft
(`notes/x-draft/FreezeMonotoneK.v`, 2026-12-21; `freeze_monoK`
proved). What it showed: the part of the file on values (all before
"The draw") is used unchanged at `RP K w`, and only the part on trees
is restated; a fact goes to a later world by the class `Later` and
the tactic `later EX` (in `DenotationRulesK.v`, with `tbind`, `tret`,
`tlift`, `tweaken` and `tnext`, which introduces the continuation of
a bind and lifts what is known); a hypothesis of an induction on
trees is asked at every later world (`BOTH`); the laws of the world
are a class, found by resolution. `notes/x-draft/build.sh` compiles
the drafts in order.

The file on expressions is ported as a draft
(`notes/x-draft/ExpMonotoneK.v`, 2026-12-22; `denote_exp_monoK`
proved).

**"The same value" is gone, and `EP` with it (Steve, 2026-12-22).**
Series V said "the two answers are the same value" with an equality:
in the second case of `ref_to`, at the answer of an allocation and at
the answer of an external call. A first draft kept that as a relation
`same`, built on `EP`. Steve's aim is that the generalization should
not ask for the same values anywhere: a store of `5` at `p'` in the
target may refine a store of poison at `p` in the source. What the
proofs on trees use of the equality is only that the target's value
refines the source's and is of the type if the source's is, which is
`test_at`. So in the drafts:

- `ref_to t` is `test_at RP t` (`notes/x-draft/DenotationRelationsK.v`;
  in the tree, a change of `DenotationRelations.v` in place), and the
  answers of an allocation and of an external call are related by it;
- the world structure has no `EP` (`World.v`: `W`, `ext`, `RP`);
- the theorem on expressions has one hypothesis beyond the laws,
  `ref_total`: every value of the target refines, at a type, some
  value of the source in a later world. It holds at one world with a
  reflexive `RP` (`ref_total_one`). For the other worlds it is to be
  proved from what the world says of pointers;
- equality stays only where it is meant (`Callee`).

Not yet tested: the questions that carry `ref_to` (stores, writes of
locals and globals, pushed arguments), in `InstrMonotone.v` and in
the handlers, where series V could use that the two values were
equal when they were not of the type. The text of the design above
that speaks of `EP` is from before this decision.

Reflexivity at a literal is replaced by "the literal has no
provenance" (`np_vref`, from the law `RP_nil`): the integer,
floating-point and boolean literals, `null`, the default values,
poison at a type, and the placeholder of metadata. No use of
`vref_refl` is left in this file. The label relation still reads
the answers with `RP` alone; `EP` enters with the relations of stage
4. Shown to Steve; not in the tree.

## The plan as first written (2026-12-16)

*Kept for the record; items 1 and 2 are done or under way, see the
status section.*

The integration line is the branch `extcall-state`. Nothing was pending
there: the notes, `full_obs` and, in the ctrees library, `wsim_br` (C3)
were committed on 2026-12-16.

1. **Assess the `provenance` branch before writing any provenance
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

2. **Series A meanwhile,** since it is small and touches nothing the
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

3. **Renames (series R) are deliberately not first.** They touch many
   files and would make every commit of the `provenance` and
   `value-refinement` branches conflict. They go in once those
   branches are reconciled.

## What is not planned yet

Series M, O, F and D are named and ordered here but not cut into
commits. Each gets its list of commits when it is reached, in the
light of what P and B turned out to be. The design of the realized
`mem2reg` model (series M) has rules on paper (decisions 26 and 30)
and no Rocq sketch; expect it to send changes back to the design.
