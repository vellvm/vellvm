# Live simulation: related literature

Written 2026-12-08. Literature related to "bisimulation after pruning":
a relation on ctrees under which `Stuck` (and `Guard^ω`) is the empty set
of computations, so that `Vis e (fun _ => Stuck)` equals `Stuck`. The
definition and its expected properties are in `ctrees-design.md`,
section 2.

**Status of the references.** Sections 1 to 4 are from memory and were
not looked up; check each reference before citing it. Section 6 comes
from a web search, and four of its papers were read (marked "read").

The design discussion that used to be in this note (the handler
contract, `interp` and staging, time-travelling UB, a refinement per
layer) is in `refinement-design.md`.

## Summary

No paper known to us defines exactly this relation: strong bisimilarity
on the live part of a coinductive tree, with an inductive deadness
predicate, shown to be a congruence for bind, `iter` and `interp`. Each
ingredient is standard under another name:

| Ingredient | Where it appears |
|---|---|
| `t >>= (fun _ => Stuck) = Stuck` (right zero) | Kleene algebra; `MonadPlus` laws; fails in process algebra |
| `Stuck` as "this run does not exist" | miracles in the refinement calculus; `assume false` |
| Removing states with no complete run | trimming; nonblocking; machine closure |
| A choice made before it is known to be safe | prophecy variables |

## The relation in one paragraph

A state is *terminal* if it has a `val` transition, or is a passive
state with no possible answer (an event with a void answer type: `Halt`,
UB, out-of-memory, an error). A state is *dead* if it is not terminal
and every transition leads to a dead state (inductive: every run is
finite and ends stuck). A state is *live* otherwise. The pruned relation
is strong bisimilarity in which each side may ignore its own transitions
into dead states. An infinite run is a computation, so `Step^ω` is live.

So `Vis Halt (fun _ => Stuck)` is live, and
`Vis e (fun _ : bool => Stuck)` is dead.

### Complete runs, precisely

Runs are sequences of *transitions* of the main transition system
(`Eq/Main/Trans.v`; labels `τ`, `ask e`, `rcv e x`, `val v`), not paths
in the tree. `Guard` and `Br` are not transitions: `trans` crosses them
inductively, so only finitely many lie under one transition.

A run from `s0` is a finite or infinite sequence
`s0 -l1-> s1 -l2-> ...`. It is *complete* if one of:

1. it is finite and its last label is `val v`;
2. it is finite and its last state is passive with an empty answer
   type;
3. it is infinite.

A finite run that ends anywhere else is *incomplete*: its last state is
an active state with no transition, or it could be continued.

Consequences:

- `Guard^ω` has no transition, so its only run is the empty one, which
  is incomplete. It is dead, like `Stuck`, a `Br` on an empty type, and
  any infinite tree of `Guard` and `Br` nodes alone.
- `Step^ω` has the infinite run of `τ`: complete. Divergence by `Step`
  is a computation; divergence by `Guard` is not.
- After `val v` the state is `Stuck`. Clause 1 is on the label for that
  reason: the run is complete though it ends in a stuck state.

Live as a predicate, with no mention of sequences:

```coq
CoInductive live : S -> Prop :=
| LiveVal s v s' : trans (val v) s s' -> live s
| LiveHalt Z (e : E Z) k : (Z -> False) -> live (Passive e k)
| LiveStep s l s' : trans l s s' -> live s' -> live s.
```

A proof of `live s` is a complete run from `s`. `live s` implies
`~ dead s`; the converse is classical. To get a run as a sequence from
`~ dead s` takes dependent choice as well.

In the alternative transition system (`Eq/Alt/Trans.v`) `Guard` and
`Br` are transitions, with label `ε`, and `Guard^ω` has an infinite
run. Stated there, clause 3 must ask for infinitely many labels other
than `ε`.

## 1. The right-zero law

- **Process algebra.** In ACP (Bergstra and Klop), deadlock `δ` has
  `x + δ = x` and `δ·x = δ`, and not `x·δ = δ`. This is the algebra of
  `Stuck` in the ctrees library today.
- **The linear time – branching time spectrum** (van Glabbeek). The map
  of which equivalences see a deadlock after a prefix.
  - *Completed trace* semantics still records the run that ends stuck.
    It is not the pruned reading.
  - *Completed simulation* is the library's `cssim` (`Eq/CSSim.v`).
- **Kleene algebra with tests** (Kozen). `0` is a zero on both sides.
- **Algebras that drop the right zero.** Variants made for processes or
  for nontermination drop the right-zero law and left distributivity
  `x(y + z) = xy + xz`: demonic refinement algebra (von Wright), basic
  process algebra with iteration (Fokkink, Zantema).
  - The pruned bisimulation would have the right zero and still not
    left distributivity. It sits between the two.
- **Monads with failure.** The law `m >> mzero = mzero` for
  `MonadPlus`.
  - Gibbons and Hinze, "Just do it: simple monadic equational
    reasoning" (ICFP 2011).
  - Pauwels, Schrijvers and Mu, "Handling local state with global
    state" (MPC 2019): the law separates effects that are undone on
    failure from effects that are committed.
  - This is the closest statement of the question in a monadic setting.

## 2. `Stuck` as `assume false`

- **Refinement calculus.** A miracle (`magic`) is the command that
  cannot run, the top of the refinement order.
  - Morgan, "The specification statement" (1988).
  - Nelson, "A generalization of Dijkstra's calculus" (1989).
  - Back and von Wright, *Refinement Calculus* (1998).
  - There `S; magic = magic` when `S` terminates. This agrees with
    deadness being inductive.
- **Verification languages.** `assume` in Boogie: a run that violates
  it is not considered.
- **DimSum** (Sammler et al., POPL 2023; cited by the angelic PR of the
  ctrees library). "No behaviour" is the dual of UB, the empty choice
  of one polarity. As far as remembered, its simulation still commits
  to the events before that point: it has the names and not the
  pruning.

## 3. Pruning a transition system

- **Trimming.** In automata theory, removing the states that cannot
  reach an accepting state (the co-accessible part). In the supervisory
  control of Ramadge and Wonham the property is *nonblocking*. Both are
  about finite runs.
- **Machine closure** (Abadi and Lamport), also *feasibility* (Apt,
  Francez and Katz, "Appraising fairness"). Every finite prefix allowed
  by the safety part extends to a full behaviour. A dead state is a
  prefix that does not extend; pruning gives the machine-closed form.
  This is the notion for infinite runs.
- **Maximal trace semantics.** Cousot, "Constructive design of a
  hierarchy of semantics of a transition system by abstract
  interpretation" (TCS 2002). The base semantics is the finite complete
  traces with the infinite ones. A blocked state ends a trace there, so
  pruning needs one more distinction: final against blocked.

## 4. Early choices

For a choice made before it is known to be safe (a ghost allocation
picked at the `alloca`, when only later events show whether the address
is needed):

- Abadi and Lamport, "The existence of refinement mappings" (1991).
  Prophecy variables are what a forward simulation lacks.
- Discarding the wrong guesses as runs that end stuck is the
  counterpart for traces. It works for inclusion of complete traces,
  not for a pruned simulation: the difficulty is the early choice, not
  the stuck branch.

Memory models that avoid the early choice by placing an object when its
address is first needed:

- Kang et al., "A formal C memory model supporting integer-pointer
  casts" (PLDI 2015), the quasi-concrete model.

## 5. What seems to be missing

- A coinductive, branching-time relation on trees with pruning, as
  opposed to trace sets or to finite automata.
- Its congruence for bind, `iter` and `interp`, and its up-to
  principles. (Prototyped since, except `interp`:
  `refinement-design.md`, section 2.)
- A weak, divergence-sensitive form (a pruned `wsim`).

The work on interaction trees and choice trees is where it would
belong.

## 6. Alternation: angels, demons and the two empty choices

Added 2026-12-09, from a web search. Titles, authors and venues were
confirmed by the search; the contents are from abstracts and from
memory unless marked "read", and none is marked so yet.

The structure in question (`refinement-design.md`, section 2, and the
discussion of `wsim`):
demonic choice is a join and angelic choice a meet in the refinement
order; the empty demonic choice (`Stuck`) is bottom and the empty
angelic choice (UB) is top; an event with no answer is a third thing,
observable.

Alternation itself:

- Chandra, Kozen, Stockmeyer, "Alternation", JACM 28(1), 1981.
  Existential and universal states; a universal state with no
  successor accepts and an existential one rejects. The same two
  empty cases.
- Parikh, "The logic of games and its applications", 1985; Pauly and
  Parikh, "Game logic: an overview", Studia Logica 2003. PDL with a
  dual operator; games as monotone predicate transformers.

Simulation for alternating systems:

- Alur, Henzinger, Kupferman, Vardi, "Alternating refinement
  relations", CONCUR 1998. Alternating simulation and alternating
  trace containment; simulation is PTIME-complete, trace containment
  EXPTIME-complete (Theorems 3 and 5; an earlier version of this note
  said 2EXPTIME, from a search summary). The gap between `wsim` and a
  reference definition with angels is this one. Read: see below.
- de Alfaro, Henzinger, "Interface automata", FSE 2001. Alternating
  refinement: assume less on inputs, guarantee more on outputs;
  optimistic composition prunes the states from which the environment
  cannot avoid an error (`refinement-design.md`, section 1).

Refinement calculus:

- Back and von Wright, the refinement calculus: angelic and demonic
  choice as the lattice operations on monotonic predicate
  transformers, `abort` and `magic` (miracle) as the two ends, and a
  game reading. Note the order is the reverse of ours: there `magic`
  is top.
- Morris, MPC 2004; Morris and Tyrrell, "Dual unbounded
  nondeterminacy, recursion, and fixpoints", Acta Informatica 2007.
  Both choices at the level of terms; the model is the free
  completely distributive lattice over a poset.
- Mamouras, "Synthesis of strategies using the Hoare logic of angelic
  and demonic nondeterminism", LMCS 12(3), 2016. Safety games as the
  operational semantics of programs with both choices.

Verified refinement frameworks, the closest to what we are building:

- Koenig and Shao, "Refinement-based game semantics for certified
  abstraction layers", LICS 2020. Strategy specifications with
  arbitrary angelic and demonic choices by the free completely
  distributive completion, ordered by a generalization of alternating
  refinement. In Coq (CertiKOS).
- Song, Cho, Lee, Hur, Sammler, Dreyer, "Conditional contextual
  refinement", POPL 2023. `assume` and `assert` by dual
  nondeterminism, in Coq; angelic choice only for closed programs.
- Sammler, Spies, Song, D'Osualdo, Krebbers, Garg, Dreyer, "DimSum",
  POPL 2023. Refinement as a simulation with both choices; the search
  summary reports that the empty angelic choice is refined by
  everything and that termination is the empty demonic choice. From
  memory, the paper names the two ends UB and NB ("no behaviour");
  to be checked. A follow-up restricts angelic choice to silent
  transitions ("Unifying compositional verification and certified
  compilation with a three-dimensional refinement algebra", POPL
  2025).
- Silver, Westbrook, Yacavone, Scott, "Interaction tree
  specifications", ECOOP 2023. Interaction trees with logical
  quantifier events, in Coq. The closest in the data structure:
  angels and demons as events of a tree.

### DimSum and Koenig-Shao, read (2026-12-09)

Read from the PDFs: DimSum sections 1 (scope), 3 and 6; Koenig and
Shao sections 1 to 3 and 5. Not read: DimSum 2, 4, 5 and the
appendix; Koenig and Shao 4.3 to 4.7. "Inferred" marks what follows
from the definitions and is not stated in the paper.

Terminology trap. DimSum: `ub` is the empty angelic choice
(`∀x:∅`), `nb` the empty demonic one (`∃x:∅`), and
`assume φ; p = if φ then p else ub`,
`assert φ; p = if φ then p else nb`. That is the reverse of the
refinement calculus and of these notes, where `assume false` is the
miracle (`Stuck`). Koenig and Shao follow the refinement calculus,
with the order reversed from ours: `⊥` is abort (refined by
everything), demonic choice is the meet, angelic the join.

DimSum (section 3):

- A module is an LTS with transitions from a state to a *set* of
  states: several transitions are demonic, the set is angelic
  (credited to alternating automata and multirelations). Refinement
  is a coinductive simulation after Alur et al.: each step of the
  implementation is matched by a multi-step of the specification with
  the same label, then for every state of the specification's set one
  of the implementation's.
- Safety only, stated in the scope paragraph: no liveness, not
  sensitive to divergence. `nb` is also termination ("the program has
  finished executing"); there is no return value to tell a finished
  program from a failed `assert`.
- Question 1 (pruning): no. Inferred from the definition:
  `vis(e); nb` does not refine `nb`. It could not, since `nb` is
  normal termination.
- Question 2 (commuting), Fig. 10. Admissible:
  `∃x; vis e; p ⪯ vis e; ∃x; p` and `vis e; ∀x; p ⪯ ∀x; vis e; p`.
  Not admissible: `vis e; ∃x; p ⋠ ∃x; vis e; p` and
  `∀x; vis e; p ⋠ vis e; ∀x; p`. The reason given: "linking can
  inline an entire module in the place of a visible event". Their
  example: with the second forbidden rule at `x : ∅`,
  `(∀x:∅; vis A!; any) ⊕ (vis A?; p2)` is refined by everything and
  refines `p2`, so every `p1` refines every `p2`.
- The pruned law `vis e; nb ⪯ nb` is the first forbidden rule at
  `x : ∅`. The dual of their example applies (inferred):
  `(vis A!; nb) ⊕ (vis A?; p1)` runs `p1`, and with the pruned law
  and congruence for linking it refines `nb ⊕ ...`. This is the
  counterexample of `refinement-design.md`, section 2, for `interp`: the other side of the
  event need not come back.
- The forbidden `vis e; ∃x` against `∃x; vis e` is also the prophecy
  problem of the demonic `alloca`.
- Question 3: product, filter, linking and wrappers are monotone
  (Fig. 11), with one side condition (footnote 10): no non-trivial
  angelic choice on a step with a visible event. Wrappers are
  `∀; assume` on what comes in and `∃; assert` on what goes out. An
  event that cannot be linked is UB.

Koenig and Shao (section 3):

- Plays `v | m | m n s`, prefix order with `m ⊑ m n t`; the play `m`
  is "no information has been observed" after the question. The
  monad is the free completely distributive lattice on plays.
- `⊥` is used "indiscriminately to interpret failure, silent
  divergence, and any other behaviors which we wish to exclude". So
  divergence is UB there.
- Question 1. For abort: no, explicitly. `μ(m n s) := m ⊔ m n μ(s)`
  "to ensure that the effects of the first computation are preserved
  when the second computation is ⊥". For the miracle `⊤`: yes,
  inferred. The extension of `s ↦ m n s` is a complete homomorphism,
  so `m n ⊤ = ⊤` and `m ⊔ ⊤ = ⊤`; hence "ask `m`, then `⊤` for every
  answer" is `⊤` when the arity is not empty. This is the pruned law
  with the same side condition as `inhabited Z`. To be checked
  against their Coq development.
- Question 2. The model is insensitive to branching by design: the
  two choices commute with each other and with moves. The related
  work says a branching-insensitive refinement for interaction trees
  "would be more challenging".
- Question 3. Substitution `x[f]` (the handler) is an extension in
  `x`, so `⊤[f] = ⊤` whatever `f` is (inferred). A client that is
  "ask `m`, then miracle" is a miracle before the handler is
  consulted, even if the handler aborts. Composition "preserves all
  extrema on the left, and all non-empty extrema on the right"
  (Lemma 3.6). Simulation relations between layers are morphisms,
  angelic on the abstract state coming in and demonic going out.

Three positions:

| | branching | pruned law | composition |
|---|---|---|---|
| DimSum | yes | no | congruence, safety only |
| Koenig-Shao | no | miracle yes, abort no | congruence; the miracle wins over the handler |
| `lssim` | yes | yes | congruence for `returning` handlers only |

DimSum's argument, dualized, says the third row cannot have an
unconditional congruence when the other side of an event may not
return.

### Alur, Henzinger, Kupferman, Vardi, read (2026-12-09)

Read in full (16 pages, the authors' copy).

The model. An alternating transition system has a finite set of
states labelled by propositions and a set `Ω` of agents. At a state
each agent chooses a set of states (a move); the next state is the
one state in the intersection. Two requirements: every agent has a
move, and the intersection is a singleton ("nonblocking").
Computations are infinite. An LTS is the case of one agent.

Alternating simulation, for a set `A` of agents. `H` is an
`A`-simulation from `S` to `S'` when `H(q, q')` implies equal
observations and

    for every move T of A at q        there is a move T' of A at q'
    for every move R' of Ω\A at q'    there is a move R of Ω\A at q
    with (T ∩ R) × (T' ∩ R') ⊆ H.

Written `S ≤_A S'`: what `A` can enforce in `S` it can enforce in
`S'` (Lemma 1, on strategies). Facts:

- one agent: `≤_{sys}` is Milner's simulation and `≤_∅` is its
  converse;
- the order of the four choices matters: `S ≤_A S'` does not imply
  `S' ≤_{Ω\A} S` (Proposition 2);
- PTIME-complete, by the greatest fixpoint.

Alternating trace containment. `S ⊆_A S'` when for every strategy
of `A` in `S` there is one in `S'` whose set of traces is included.
So the objects compared are sets of sets of traces. Simulation
implies it and not conversely (Proposition 4); they coincide on
`A`-deterministic systems. EXPTIME-complete, by alternating tree
automata. With memoryless strategies the relation is a different
one (Remark, section 4).

Logic. `S ≤_A S'` iff every formula of ATL* whose path quantifiers
are all `⟨⟨A⟩⟩` that holds in `S` holds in `S'` (Theorem 6); trace
containment likewise for `⟨⟨A⟩⟩ψ` with `ψ` in LTL (Theorem 7).
Alternating bisimulation is strictly finer than mutual simulation
and matches the formulas over `A` and `Ω\A` (Theorem 9).

Against this project:

- `wsim` is an alternating simulation with `A` the demonic player.
  Its order of choices is the paper's: a step of the target (for
  all), a run of the source (exists), the angels of the source (for
  all), the angel of the target (exists, "chosen after the run of
  the source"). The answers of the environment fit as a second agent
  outside `A` whose moves are observed.
- No empty choice exists in the model. Nonblocking excludes both
  `Stuck` and the empty angel, and every computation is infinite, so
  no state is dead. The paper has nothing on pruning; it works under
  what `refinement-design.md`, section 2, calls the invariant "no
  reachable dead state".
  Interface automata, by two of the authors, is where blocking and
  pruning come in.
- It suggests the reference definition for `wsim` with angels, which
  `WSim.v` does not have: alternating trace containment. For every
  strategy of the demon in the target there is one in the source
  whose observations, over all resolutions of the angels and the
  environment, are among the target's. `wsim_tref` would be
  Proposition 4(1). Strategies must see the history.
- It suggests a logical statement of what is preserved, and a
  reading of `live` with angels:
  `live s` iff `s ⊨ ⟨⟨demon, environment⟩⟩ "the run is complete"`,
  which is the table of the discussion of `wsim`: a demonic node is
  dead when all options are, an angelic one when some answer is.
- Not there: silent steps and divergence, labels and return values,
  infinite state, any composition operator. The introduction
  motivates the relation by congruence for parallel composition, but
  the paper proves none; nothing bears on `interp`.

### de Alfaro and Henzinger, "Interface automata", read (2026-12-09)

Read in full (12 pages; copy in `~/Code/relatedwork/`).

The model. States, and steps labelled by input, output or internal
actions. Two things are not required. Not input-enabled: an input
that a state does not accept is an assumption that the environment
does not send it there ("illegal input"). Not non-blocking:
"Blocking states can be used to model terminating processes."

Composition, optimistic.

- The product synchronizes shared actions. A product state is
  *illegal* when one side can output a shared action that the other
  does not accept.
- A state is *compatible* when some environment can keep the product
  out of the illegal states from it. The best environment accepts
  every output and sends nothing, so the incompatible states are
  those that reach an illegal state by internal and output steps
  alone (backward reachability, linear time).
- `P || Q` is the product restricted to its compatible states. `P`
  and `Q` are compatible iff `P || Q` is not empty. Associative
  (Theorem 1).
- The pessimistic alternative: incompatible as soon as an illegal
  state is reachable. It "fails to propagate the environment
  assumption" of a part to the whole.

Refinement. Alternating simulation with the internal steps closed
over: `Q` refines `P` when `Q` accepts every input `P` accepts,
outputs only what `P` may output, and the successors are related
(Definitions 12 to 15). A preorder (Theorem 3), PTIME-complete.
Theorem 4: if `P` and `R` are compatible and `Q` refines `P`, then
`Q` and `R` are compatible and `Q || R` refines `P || R`, provided
`R` sends `Q` no input that `P` did not already take.

Stated limits: safety only; an automaton says which inputs may
occur, not which must; a state may be unreachable under every
environment because the environment cannot see internal steps
(Example 7).

Against this project:

- It is the contract reading of `refinement-design.md`, section 1,
  exactly. The inputs
  accepted at a state are `A k`; a legal environment is a handler
  that answers within it; compatible means some legal environment
  exists, which is "live is existential" (point 3 there).
- But what is pruned is the error, not `Stuck`. An illegal state is
  one where an assumption was broken: UB in our terms. Pruning moves
  it back over the system's own steps, outputs included, to the last
  input, and records it there as an input not accepted. A blocked
  state is not pruned: it is termination. So the paper does not have
  the law `Vis e (fun _ => Stuck) = Stuck` either. It has the dual:
  "the system reaches UB by its own moves" is UB at once.
- `wsim` has that dual only across silent steps and angels
  (`reaches_ub`), not across visible events. Interface automata go
  across outputs too, and still get a congruence (Theorem 4). Two
  things make that possible, and neither holds of `interp`: there is
  no UB state in a single automaton, only inputs not accepted, so UB
  always sits just after a choice of the environment; and the
  composition operator does the pruning itself, with emptiness
  reported as incompatibility, not as a top element.
- So the congruence is for a relation on pruned objects, with
  pruning inside composition: "normalize, then compare by the
  unpruned relation". For us that is `sbisim` on `nf`, with
  composition `nf (interp h t)`. Theorem 4 has a side condition and
  the hypothesis of compatibility; ours would too.
- Single-threaded interface automata (their section 5) are the shape of
  the ctrees LTS: running states with internal and output steps
  only, waiting states with inputs only, and an output leads to a
  waiting state. `Active`/`Passive`, `ask`/`rcv`.
- For a weak form: an input counts as accepted at a state only if
  every state reachable by internal steps accepts it
  (Definition 12). In ctrees a passive state has no silent step, so
  the question does not arise at `rcv`; it would for angels.

## 7. A ctree as a set of itrees (thought experiment, 2026-12-10)

A paper sketch. Nothing in this section is stated or proved in Rocq.

The idea: `t : ctree E B X` denotes a set of itrees, its resolutions.
`Stuck` and `Guard^ω` denote the empty set, `Ret x` a singleton,
`Step^ω` the singleton `{Tau^ω}`, and `Br` a union. The set is given
by a predicate `member : itree _ X -> ctree E B X -> Prop`.

### First version: members in `itree E X`

```coq
Inductive memF (R : itree E X -> ctree E B X -> Prop)
  : itree' E X -> ctree' E B X -> Prop :=
| mem_ret x      : memF R (RetF x) (RetF x)
| mem_step i t   : R i t -> memF R (TauF i) (StepF t)
| mem_vis Z (e : E Z) k' k :
    (forall z, R (k' z) (k z)) -> memF R (VisF e k') (VisF e k)
| mem_guard i t  : memF R i (observe t) -> memF R i (GuardF t)
| mem_br Z (c : B Z) k z i :
    memF R i (observe (k z)) -> memF R i (BrF c k).

Definition member := gfp (fun R i t => memF R (observe i) (observe t)).
```

- `Guard` and `Br` are inductive. Coinductive, `Guard^ω` would contain
  every itree. Inductive, `Stuck` and `Guard^ω` have no rule and are
  empty.
- `Step` and `Vis` are coinductive, so divergence is a behaviour,
  distinct from the empty set.
- An event with an empty answer type needs no rule of its own: the
  premise of `mem_vis` is vacuous, and `Vis e k` denotes the one itree
  `Vis e _`. This agrees with `halted`.
- A member is a resolution of the choices. A later choice may depend
  on earlier answers, since `k' z` is chosen for each `z`.

It disagrees with the live simulation on a `Vis` with both dead and
live answers. `Vis e (fun b : bool => if b then Stuck else Ret 1)` is
empty here (an itree continues on every answer) and live in
`LiveSim.v` (one answer leads to a complete run). The two agree when
every answer is dead and when there is no answer.

### Second version: members record the answers they continue on

One event type covers every restriction of the answers:

```coq
Inductive subE (E : Type -> Type) : Type -> Type :=
| Sub Z (e : E Z) (P : Z -> Prop) : subE E { z | P z }.
```

Members are `itree (subE E) X`, and `mem_vis` becomes

```coq
| mem_vis Z (e : E Z) (P : Z -> Prop) k' k :
    (inhabited Z -> exists z, P z) ->
    (forall z (p : P z), R (k' (exist _ z p)) (k z)) ->
    memF R (VisF (Sub e P) k') (VisF e k)
```

- `P` is any non-empty set of answers on which the member continues.
  It need not be all the live answers.
- If `Z` is empty the node is terminal. If `Z` is inhabited, `P` may
  not be empty, so a member cannot fake a halt.
- `Vis e (fun _ : bool => Stuck)` is empty. The mixed `Vis` above has
  the one member with `P = {false}`.
- Why not require `P` to be exactly the live answers: that uses
  `member` negatively (not monotone), or depends on `dead`. The lax
  rule also matches what `lssim` excuses: the mixed `Vis` is below
  `Vis e (true ↦ Ret 5, false ↦ Ret 1)`, and with the lax rule this
  is plain set inclusion, since the sets are closed under restricting
  the answers.
- A member with a singleton `P` everywhere is one complete run. The
  members with larger `P` record that a choice may depend on an
  answer.

Expected, not proved:

1. `t` has a member iff `live t`. Building the member from a proof of
   liveness probably needs a choice principle.
2. `lssim t s` implies `member _ t ⊆ member _ s`, for equal events.
3. The converse fails. See the next paragraph.

### What the sets see

- Coarser than simulation. With unit answers, `Br (a; b) (a; c)` and
  `a; Br b c` denote the same two itrees: the sets forget when a
  choice was made relative to outputs.
- Finer than traces. `Vis a (fun x : bool => Br (Ret 0) (Ret 1))` has
  four full members, `Br (Vis a (fun _ => Ret 0)) (Vis a (fun _ => Ret 1))`
  has two, and the traces are the same.

### What the reading suggests

- It is the `PropT` model of Vellvm on itrees: `member _ t` is an
  `itree _ X -> Prop`. A weak refinement would read "every member of
  `t` is eutt to a member of `s`", with the cuts for UB and OOM per
  itree. The difference is that `bind` and `interp` are defined on the
  ctree, where their laws hold.
- It restates the problem of `interp` with silent handlers.
  `(trigger e)^ω` has one member. Interpreting that itree gives
  `Tau^ω`, since `interp` on itrees inserts a `Tau`. Interpreting the
  ctree gives `Guard^ω`, the empty set. So `member` commutes with
  `interp` only if `interp` on ctrees inserts a `Step`, which is what
  `stepping` does.

### Routes not taken

- Members as runs (sequences of labels with answers). This is the
  reading of this file word for word, but it drops the dependence of
  choices on answers.
- A `Vis` is dead when some answer is dead. Then `Stuck` after an
  answer is an assumption on the environment that voids the whole
  tree, events already asked included.

## To do

- State `member` (second version) in Rocq and check the three
  expected facts of section 7.
- Check every reference of sections 1 to 4 against the source.
- Search for closer matches: "completed bisimulation", "deadlock
  pruning", "trim bisimulation", bisimulation for machine-closed
  systems, and semantics of `assume` in coinductive or monadic models.
- Check the inferred claims of section 6 (Koenig-Shao `m; ⊤ = ⊤`)
  against their Coq development; read CCR and "Interaction tree
  specifications".
