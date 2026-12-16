# ctrees: design notes on `Stuck`, a smaller datatype, and angelic choice

Written 2026-12-08, from a reading of the ctrees library at `rocq9.3`
(`6895441`, the version pinned by opam) and of the `ctrees` branch of
Vellvm. These are design notes, not results: everything under "sketch"
is unproved, in Rocq or on paper. File and line references are to the
ctrees library unless a path starts with `src/`.

Contents:

1. What `Stuck` means in the library today
2. `Stuck` as the empty set of computations: the pruned relation
3. A smaller tree datatype
4. Angelic choice
5. Recommendations and open questions

## 1. What `Stuck` means in the library today

The tree type has six constructors: `Ret`, `Stuck`, `Step`, `Guard`,
`Vis`, `Br` (`Core/CTreeDefinitions.v`).

In every relation of the library, `Stuck` is the state with no
*transition*. It is not the empty set of *computations*: a `Vis`
commits to its event before its continuation is looked at.

Transitions of a `Vis` (`Eq/Main/Trans.v`):

- `Vis e k` does `ask e` and becomes a passive state; the passive state
  does `rcv e x` to `k x`, for each answer `x`.
- `Vis e k` is never stuck, even at a void answer type: it still does
  `ask e` (`vis_is_not_stuck`, line 1186, has no inhabitation
  hypothesis). Only the passive state is stuck then
  (`passive_void_is_stuck`).

So `Vis e (fun _ => Stuck)` and `Stuck` are told apart by every
relation:

| Relation | `Stuck` vs `Vis e (fun _ => Stuck)` |
|---|---|
| `≅` (`equ`) | different constructors |
| `≃`, `≈` (strong, weak bisimilarity) | one moves, the other does not |
| `≲`, `wsim` (simulations) | `Stuck` is below everything (`ssim_stuck`, `wsim_is_stuck`); the converse fails |
| `traceq` (`Eq/Trace.v`) | trace sets are prefix-closed (`Nil` is accepted at every state), so the partial trace `[ask e; rcv e x]` counts |

The algebra of `Stuck`:

- Unit of choice: `br2 t Stuck ≃ t`.
- Left zero of bind: `Stuck >>= k ≅ Stuck` (`bind_stuck`).
- Not a right zero of bind: `t >>= (fun _ => Stuck)` is not `Stuck`.
  This is the law the "set of computations" reading asks for.

Other trees that are stuck, and so strongly bisimilar to `Stuck`
(`is_stuck_sbisim`, `Eq/Main/SBisim.v:769`), though not `equ` to it:

- a `Br` at a void branch type (`br_void_is_stuck`,
  `br_fin0_is_stuck`): in the main transition system a `Br` is not a
  transition, a transition of `Br c k` is one of some `k x`;
- `Guard^ω` and `spin` (`spin_is_stuck`, `spin_gen_is_stuck`).

`Step^ω` is not stuck: it steps for ever.

Vellvm's progress predicate agrees with this. `nsb`
(`Interp/NoStuck.v:48`) asks, at a `Br`, for an answer of the scheduler
and a stuck-free chosen branch, so it rejects a void `Br` as it rejects
`Stuck`.

## 2. `Stuck` as the empty set of computations: the pruned relation

### Why

The ghost allocations of the port read `Stuck` as "no behaviour": the
run in which an object was made a ghost and then accessed should not
exist. The model's tree does not say that. It has the run that emits
events and then stops at the access.

For that reading, a computation has to be a *complete* run: one that
ends in a `Ret`, or is infinite. A run that ends in `Stuck` is
discarded, with the events it emitted.

### Definition (sketch)

A state is *dead* if it has no `val` transition and every transition
leads to a dead state. Dead is inductive: every run from a dead state
is finite and ends stuck. *Live* is its complement.

```coq
Inductive dead : S -> Prop :=
| Dead s : (forall v s', ~ trans (val v) s s') ->
           (forall l s', trans l s s' -> dead s') -> dead s.

Definition psb R s t :=
  (forall l s', trans l s s' ->
     (~ is_val l /\ dead s') \/ exists t', trans l t t' /\ R s' t')
  /\ (forall l t', trans l t t' ->
     (~ is_val l /\ dead t') \/ exists s', trans l s s' /\ R s' t').

Definition psbisim := gfp psb.
```

Each side may ignore its own transitions into dead states; every other
transition is matched. The `val` label is excluded from the excuse
because `Ret v` goes to `Stuck` on `val v`, and that transition must
count.

Amendment, 2026-12-09: events with a void answer type are terminal, not
dead. `Vis Halt k`, UB, out-of-memory and errors end a complete run:
`Vis Halt (fun _ => Stuck)` is not equal to `Stuck`. So `dead` is by
kind of state, and the definition above (which makes a passive state
with no answer dead) is replaced by:

```coq
Inductive dead : S -> Prop :=
| DeadActive t :
    (forall v s', ~ trans (val v) (Active t) s') ->
    (forall l s', trans l (Active t) s' -> dead s') ->
    dead (Active t)
| DeadPassive Z (e : E Z) k :
    inhabited Z ->
    (forall z, dead (Active (k z))) ->
    dead (Passive e k).
```

A state is *terminal* if it has a `val` transition, or is passive with
no answer. Dead is: not terminal, and every transition leads to a dead
state. `Vis e (fun _ : bool => Stuck)` is still equal to `Stuck`.

Not a congruence for `interp` (2026-12-09, sketch). A handler that may
not return makes a dead state live: `Vis e (fun _ => Stuck)` is dead,
and its interpretation is live if `h e` can raise UB, or loop. Vellvm's
handlers do raise UB, out-of-memory and errors. So the pruned relations
are to be used on fully interpreted trees. Under `interp` they are a
congruence at most for handlers `h` such that `h e >>= (fun _ => Stuck)`
is dead for every `e`.

The shape is a coinductive relation with an inductive predicate inside.
`wsim` has this shape already (a nested inductive part, for
divergence).

### Dead must be inductive

`dead s` is the same as `psbisim s Stuck`. One could drop `dead` and
write `R s' Stuck` in its place, which gives a plain greatest fixed
point. That is a different relation:

- inductive `dead`: `Step^ω`, and a loop that emits events for ever,
  are live;
- self-referential version: `{(Step^ω, Stuck)}` is a valid candidate,
  so every state that cannot reach a `Ret` equals `Stuck`. This is the
  partial-correctness reading: only terminating runs are computations.

Vellvm needs the first: a program that does not terminate and prints
must not collapse to `Stuck`.

### Expected properties (sketch)

- `dead s <-> psbisim s Stuck`.
- `≃` is included in `psbisim`; `psbisim` equates
  `Vis e (fun _ => Stuck)` with `Stuck`, and makes `Stuck` a right zero
  of bind.
- If `psbisim s t` and `dead s` then `dead t`, by induction on
  `dead s`. Transitivity follows without classical logic.
- An equivalence. Probably a congruence for bind, since a dead state
  stays dead under bind. `iter` and `interp` not looked at.

### Consequences to accept

- Answers are pruned too. `Vis e (fun b => if b then Ret tt else Stuck)`
  equals the tree that only accepts `true`. `Stuck` acts as
  `assume false` and constrains the environment after the fact.
- `Step^ω` is a computation; `Guard^ω` is the empty set.
- Not executable: liveness is undecidable, and an interpreter that
  reaches `Stuck` after emitting `e` has emitted `e`.

### Factorization

As transition systems: holds. Let the pruned system have the same
states and only the transitions that are `val` or go to a non-dead
state. `psbisim` is strong bisimilarity of the pruned system. One
direction uses excluded middle on `dead s'`.

As trees: fails in general. The statement would be "`psbisim s t` iff
there are pruned trees `s0`, `t0` with `s0 ≃ t0`".

- The pruned form of `Vis e (fun b => if b then Ret tt else Stuck)`
  must have no `rcv e false` transition, and every `Vis e k` has one
  for each answer. No ctree is that pruned form.
- Where a pruned tree exists, building it needs a decision of `dead` at
  each node.

The tree-level statement holds only for trees whose deadness never
depends on an answer.

Correction, 2026-12-09 (sketch). The failure above comes from asking
too much of a pruned tree. Ask instead for a *normal* tree: every
reachable dead state is stuck (has no transition). Then:

- a normal form exists for every tree, classically: replace each dead
  subtree by `Stuck`. The normal form of
  `Vis e (fun b => if b then Ret tt else Stuck)` is itself: its `rcv e
  false` transition goes to a stuck state, which is allowed;
- on normal trees `psbisim` and `≃` should coincide;
- so `psbisim s t` iff there are normal `s0`, `t0` with `psbisim s s0`,
  `psbisim t t0` and `s0 ≃ t0`.

Proved, 2026-12-09, in the ctrees library (`theories/Eq/LiveSim.v`,
untracked there), with one change to the definition of normal. "Every
reachable dead state is stuck" is too weak: `br2 (Step Stuck) (Ret 1)`
satisfies it, because `Step Stuck` is a subtree and not a state reached
by a transition, yet the tree has a `τ` into a dead state. The
definition that works is on transitions: no transition, from the state
or from one it reaches, leads to a dead state, except a `val` or an
`rcv`. The theorems are `normal_sbisimT` (on normal trees the live
bisimulation is the strong one) and `lsbisimT_nf_sbisimT` (two trees
are live bisimilar iff their normal forms are strongly bisimilar). The
normal form `nf` is a function given a decision of `dead`, taken as a
hypothesis; the library has no classical axiom.

The reason: two passive states on the same event have an `rcv`
transition for every answer on both sides, so `psbisim` relates them
iff, answer by answer, the continuations are both dead or related.
Excusing an `rcv` into a dead state never excuses anything that the
other side could not match with a dead state of its own.

### Use for refinement

The simulation form is the one of use to Vellvm: prune the source only,
so that the target's transitions are matched by source transitions into
non-dead states.

- Expected (sketch): if `t ≲ u` and `t` has no reachable stuck state,
  then `t` refines `u` in the pruned sense. A simulation sends live
  states to live states. `interpreter_progress`
  (`src/rocq/Theory/Progress/DenotationProgress.v`) gives the
  hypothesis for the interpreter under a scheduler that makes no ghost.
- What changes: the model gets smaller, so "target refines model"
  becomes a stronger statement. Today a target that emits a prefix and
  halts silently is accepted twice: `Stuck` refines everything, and the
  ghost branch of the model offers that prefix.

## 3. A smaller tree datatype

Proposal:

```coq
Variant ctreeNewF (ctree : Type) : Type :=
| RetF (r : R)
| VisF {X : Type} (e : E X) (k : X -> ctree)
| BrF  {X : Type} (c : B X) (k : X -> ctree).
```

with `Stuck` a `Br` on an empty choice, `Guard` a `Br` on a unit
choice, and `Step` a `Vis` on a unit event.

### History

The library had almost this type until May 2024 (changed in `58b47e7`,
`52432fa`):

```coq
| RetF (r : R)
| VisF {X} (e : E X) (k : X -> ctree)
| BrF (vis : bool) {X} (c : B X) (k : X -> ctree)
```

`stuck` was a branch on `B0`, `Guard` an invisible branch on `B1`,
`Step` a visible branch on `B1`. No recorded reason for the change was
found.

### `Stuck` and `Guard` as branches: feasible

Gains:

- `Br` is already crawled by the main transition system, so `Stuck` and
  `Guard` need no transition rule of their own.
- `Br` is an indexed union, `Stuck` the empty one, `Guard` the
  singleton.
- `nsb` already treats `Stuck` as a choice with no answer.

Costs, visible in the old code:

- Constraints on `B`: everything that makes a `Guard` (`iter`, `mrec`,
  `interp`) carried `B1 -< B`, or was stated over `B01 +' B`.
- `refine` takes a handler for all of `B`, so it can send the unit or
  the void choice elsewhere. Laws about `Guard` and `Stuck` then need a
  hypothesis on the handler. At a void choice a handler may return any
  `M void`, which can emit events for ever.
- Recognising a guard means matching through the sum of choice
  signatures (the positional matching already a weak point of the port:
  `exc_of_event` in `src/rocq/Semantics/Denotation.v`).

### `Step` as a `Vis`: not recommended

- A `Vis` does `ask e` then `rcv e x`: two observable transitions, not
  one `τ`. The weak relations would treat one event as silent.
- That needs a test on an arbitrary `E`, not only an injection: `E`
  gets a fixed shape `TauE +' E'`, or every definition takes a
  projection.
- `interp`, `translate` and every handler need a case for the step
  event.
- Run time: each step is an event under injections, with a closure. The
  step after every event already costs about 20% in `make perf`.

Alternatives: four constructors (`Ret`, `Step`, `Vis`, `Br`), or the
old flag on `Br`.

### The encoding does not give pruning

A void `Br` is strongly bisimilar to `Stuck` today, and
`Vis e (fun _ => Br void)` is still not. Pruning comes from the
relation of section 2, whatever the datatype.

## 4. Angelic choice

Three encodings.

| | Angels as events | Angels in `Dem +' Ang` | A new constructor |
|---|---|---|---|
| Where | this branch, `Eq/WSim.v` | PR #43, `Eq/ADSim.v` (`origin/feat/angelic`) | not written |
| Polarity lives | outside the tree: predicates `angt`, `angs` given to the relation | in the choice signature, by position in a sum | in the tree |
| Tree type | unchanged | unchanged | changed: a third signature, or a flag on `Br` |
| `trans`, `≃`, `≲` on an angel | an ordinary event: sound, too fine | read as a demon: unsound | to be decided; every match has a new case |
| Relation for angels | `wsim`: weak, divergence-sensitive | `adsim`: strong only, over `atrans s P` | to be written |
| Cost | none | a second transition system | every structural definition and lemma, in the library and in Vellvm |

### What a constructor buys

- No misreading. In the PR, `sbisim` and `ssim` take angels for demons
  (the file says there is no up-to-`sbisim` principle for that reason).
  With a constructor each definition by cases says what an angel is.
- Separate handlers: `refine` on demonic choices cannot touch angels.
- No `angt`, `angs` on theorems. Lost with them: reading one tree with
  different sets of angels.
- A lattice, with the type of section 3. Demonic choice is a join,
  angelic choice a meet. The empty demonic choice is `Stuck`, the
  bottom: it refines everything. The empty angelic choice is the top:
  everything refines it, as UB on the source side. The UB cut of `wsim`
  might then be derived. Not checked against the clauses of `wsim`.

### What it does not buy

An angelic node has no meaning as a plain labelled transition, in any
of the three. It needs either a set-valued transition (`atrans s P`:
the demons can be resolved so that every angelic resolution lands in
`P`), or to count as a visible step, as `srun` does in `wsim`. The
constructor only records the polarity elsewhere.

Its own costs:

- `equ`, bind, `fold` (a third handler), `interp`, `iter`, both
  transition systems and every up-to proof gain a case.
- It adds a constructor where section 3 removes some: five in all
  (`Ret`, `Step`, `Vis`, demonic `Br`, angelic `Br`).
- The weak relation is redone. Probably mechanical (`srun` already
  quantifies over every answer of an angel); not tried.

## 5. Recommendations and open questions

Recommendations:

1. Pruning and the datatype are separate projects. Develop the pruned
   relation on the present six constructors, where `Stuck` is a
   constructor; reduce the datatype afterwards, as a refactoring with
   no semantic content.
2. In the reduction, encode `Stuck` and `Guard` as branches; keep
   `Step` as a constructor.
3. Angels: stay with events unless the type is being redesigned anyway.
   If a constructor is added, give the angelic node its own visible
   label in the plain `trans`, so that `≃` and `≲` stay sound (too
   fine), and define `wsim` or `adsim` over those labels. Do not adopt
   the sum encoding as it stands.

Open questions:

- Is `psbisim` a congruence for `iter` and `interp`? Which up-to
  principles of `≃` carry over?
- The pruned form of `wsim`: how the dead-state excuse combines with
  the existing nested inductive part and with the cuts for UB and for
  running out of memory.
- Is pruning the answers of external events wanted, or should a `Vis`
  with some dead answers be kept whole?
- With a void `Br` for `Stuck`, which law on handlers makes `refine`
  preserve the empty set?
- Does "UB is the empty angelic choice" agree with the UB cut of
  `wsim`?
- Why did the library leave the three-constructor type in May 2024?
  Worth asking its authors before going back.
