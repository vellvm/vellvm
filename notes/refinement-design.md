# Refinement for Vellvm on ctrees: design notes

Split from `live-simulation.md` on 2026-12-09. Design discussion on
how `Stuck`, pruning, angelic choice and time-travelling UB should
enter the refinement theory of Vellvm, and at which layer of the
interpretation stack.

Related notes:

- `live-simulation.md`: the pruned ("live") relation in one
  paragraph, the definition of complete runs, and the literature.
- `ctrees-design.md`: `Stuck` in the ctrees library, the pruned
  relation and its normal forms, a smaller datatype, angelic choice.
- `ghost-allocations.md`: ghost allocations in the port.

**Status.** Sketches and proposals. Nothing here is proved unless a
lemma of `theories/Eq/LiveSim.v` (ctrees library, untracked there) is
named. That file has the relations `lssim` and `lsbisim`, equivalence,
the congruences for bind, `iter`, `iterS` and the constructors, the
normal form factorization, and the up-to principles.

## 1. Dead continuations as a contract on handlers

Added 2026-12-09. A sketch: nothing here is proved.

### The reading

For `Vis e k`, let `A k` be the set of answers `x` such that `k x` is
not dead. It is what the program assumes of the answer to `e`: a
`Stuck` in a continuation acts as an `assume` on the answer.

A handler `h` meets the assumption if every value it returns is in
`A k`: `has_post (h e) (A k)` in the ctrees library (`Eq/HasPost.v`,
notation `⤳`). The condition is hereditary: it is asked at every `Vis`
that the interpretation reaches.

What it gives:

- The dead part is never entered. From a live state, a transition into
  a live state stays live, so a run in which every answer is in its
  `A k` never reaches a dead continuation. The pruned transition system
  is the set of runs in which every answer respects its assumption.
- Interpretation does not see the pruning. If `h` meets the assumptions
  of `t`, and `t0` agrees with `t` on the accepted answers (its normal
  form, for instance), then `interp h t ≃ interp h t0`. This is the
  bind rule with a postcondition; the conclusion is plain `≃`.

The same holds for `Br` and `refine`: a valid scheduler picks only
branches that are not dead. This is the case of the ghost choice.

### Why it is only part of the specification

1. It constrains the values returned, not the runs that do not return.
   - `Vis e (fun _ => Stuck)` has `A k` empty.
   - `h e := raise UB` returns nothing, so it meets the postcondition.
   - `interp h` of the tree is UB, not `Stuck`.

   Here the answer type of `e` is inhabited (a `Load`, say):
   `raise UB` has every return type, so a handler can fail at any
   event. There are two ways for `A k` to be empty, and they are
   opposite:

   | | Answer type void | Answer type inhabited, every `k x` dead |
   |---|---|---|
   | The `Vis` | live: the event ends the run | dead: equal to `Stuck` |
   | Assumption on the answer | trivial (`A k` is the whole type) | unsatisfiable |
   | Asked of `h e` | nothing: it cannot return, and its runs are the meaning of the event | no complete run |

   What matters is whether `A k` is the whole answer type, not whether
   it is empty.

   So the pruned relation is not a congruence for `interp` with an
   arbitrary handler. The missing clause: where the `Vis` is dead (an
   inhabited answer type, every continuation dead), `h e` has no
   complete run. In general, the failures and the divergence of
   a handler appear after interpretation whatever `k` assumes. With
   both clauses the pruned relation is expected to be preserved by
   `interp`; not worked through.

2. With state, the assumption cannot be read off `k`. Vellvm's handlers
   have state, and whether `k x` survives depends on later answers.
   Before interpretation, "not dead" means that some run exists, over
   free answers. So `A k` is necessary for a valid handler, not
   sufficient, and that only if the later handlers always return. The
   exact contract is on the pair of a state and a tree: the
   interpretation from this state never enters a dead state. That is an
   invariant of the interpreted tree, the shape of
   `interpreter_progress`
   (`src/rocq/Theory/Progress/DenotationProgress.v`).

3. Live is existential. In `p = alloca; x = input; if x then load p`
   the ghost branch is live: the input may be false. A scheduler that
   picks the ghost meets its obligation, and the run is stuck if the
   input is true. It is then the environment that broke the assumption
   `A k = {false}` at the input event. "Never stuck" follows only when
   every party meets its assumption, the external environment included.

### Consequence for where the relations are used

The live relations are for fully interpreted trees, as the top-level
refinement. They are not an equational theory to rewrite with under
`interp`, unless the handlers are known to satisfy both clauses of
point 1.

### Related work

Interface automata (de Alfaro and Henzinger, 2001; since read, see
`live-simulation.md`, section 6, where the match is made precise and found to be on
the side of UB, not of `Stuck`): the states from which the environment cannot avoid an error
are removed, and what remains is the assumption on the inputs of the
environment. Possibly the closest match to "pruning as a contract".

## 2. `interp`, `refine` and where `Stuck` may appear

Added 2026-12-09. Nothing in this section is proved. The prototype is
`theories/Eq/LiveSim.v` in the ctrees library (untracked there); it has
the relations, equivalence, the congruences for bind, `iter`, `iterS`
and the constructors, the normal form factorization, and the up-to
principles. The claims about Vellvm are from a grep of the port.

In the library, `interp h` is `Proper` for `ssimT Leq` and for
`sbisimT Leq` for every handler `h` (`interp_ssim_eq`,
`interp_sbisim_eq` in `Interp/FoldStateT.v`). A condition below is the
price of the pruning, not of `interp`.

### Candidate lemmas for `interp`

1. Changing the handler, same tree. Expected with no condition:

       (forall Z (e : E Z), lssimT Leq (h e) (h' e)) ->
       lssimT Leq (interp h t) (interp h' t)

   and the same for `lsbisimT`. `interp` is an `iter` whose body at
   `Vis e k` is `h e` bound to a fixed continuation, so this should
   follow from `lssimT_iter` and `lssimT_bind`. It is the live form of
   `ssim_interp_h`, and the contract reading of section 1: a handler
   may be replaced by a live-similar one.

2. Changing the tree. Expected exactly for handlers that cannot stop
   without answering:

       Definition returning (h : E ~> ctree F D) :=
         forall Z (e : E Z), inhabited Z ->
           dead (Active (h e >>= fun _ => Stuck)).

       returning h -> Proper (lssimT Leq ==> lssimT Leq) (interp h)

   and the same for `lsbisimT`. Necessary: `Vis e (fun _ => Stuck)` is
   live bisimilar to `Stuck`, and its interpretation is
   `h e ;; Guard Stuck`, related to `Stuck` only if dead. Sufficient,
   given 3. The proof needs the induction of `iter` (`iter_eps`): a
   handler that returns at once lets one transition of `interp h t`
   cross any number of events of `t`.

3. Dead trees stay dead: `returning h -> dead t -> dead (interp h t)`.
   Needs: if `s ;; Stuck` is dead and every `k x` is dead, then
   `s >>= k` is dead.

4. Corollary of 2: `returning h -> interp h (nf t) ~L interp h t`.

5. No condition on the handler alone preserves `live`: it depends on
   whether `h e` can return an `x` with `k x` live (section 1).

### Candidate lemmas for `refine`

6. Expected:

       (forall Z (c : B Z), lssimT Leq (g c) (branch c)) ->
       lssimT Leq (refine g t) t

   The live form of `refine_ctree_ssim`, with a weaker hypothesis: the
   scheduler may take visible steps that lead nowhere. Short with the
   up-to-bind principle.

7. No congruence for `refine`: the counterexample of the library
   (`Ret 1` against `br2 (Ret 1) (Ret 1)`, scheduler `Step (Ret true)`)
   has no dead state.

### The handlers of Vellvm are not returning

A memory handler that raises UB on a bad `load` can halt without
answering, so 2 does not apply. This is right: after interpretation
`Vis Load (fun _ => Stuck)` is not `Stuck`. But the relation before
interpretation says they are equal.

One repair is to make `halted` a parameter: a passive state is halted
if its answer type is empty or its event is in a declared set of
events whose handlers may not return. Lemma 2 then asks `returning`
only outside the set. The set is large in Vellvm (`Load`, `Store`,
...), although only `UB` and `OOM` have a void answer at the last
layer.

### Staging instead (Steve, 2026-12-09)

Proposal: arrange the stack so that `Stuck` cannot arise until all the
handlers that may introduce `UB` or another void-answer event have
run; a "not stuck" invariant above, pruning below.

This is plausible. The invariant to carry is not "no `Stuck` node" but

> no dead state is reachable by transitions.

It implies `normal`, and on normal trees the live relations are the
strong ones (`normal_sbisimT`), for which `interp` is a congruence
with every handler. The invariant has to be on transitions: `freeze`
has a `Stuck` in the denotation, directly under the draw branch
(`Operations/Freeze.v`), which no transition reaches as long as one
draw is accepted.

Where `Stuck` enters the port today:

| Source | Layer |
|---|---|
| `freeze` rejects the drawn value | denotation; under a choice |
| access through a ghost pointer (`mstuck`) | memory handler |
| the draw scheduler has no answer | last `refine` |

With ghosts as they are, the boundary is the memory handler itself,
which produces both `UB` and `Stuck`. The statement for the boundary,
expected with no condition on the handlers:

    ssimT Leq t u ->
    (forall e σ σ', Rs σ σ' -> h e σ ≲L h' e σ') ->
    interp_state h t σ ≲L interp_state h' u σ'

Strong above, live at the handler, live below. Excuses are used only
inside the runs of the handler, where a dead state stays dead under
every continuation (`dead_bind`). It is the live form of
`ssim_interp_state_h`. Below, only `UB` and `OOM` are left, and the
draw scheduler is covered by 6.

Caveats:

- `Guard^ω` is `Stuck`. A handler that returns without a step can turn
  an infinite loop of events into `Guard^ω`. The invariant is
  preserved by `interp` only for handlers that take a step
  (`stepping`).
- `NoStuck.nostuck` is not this invariant: it follows the choice of
  one scheduler and looks for `Stuck` nodes on that path. The proofs
  in `Theory/Progress` are a template.
- The top-level relation of Vellvm is `wsim`. The weak live form is
  not done.
- A rewrite above the memory handler that treats
  `Vis Load (fun _ => Stuck)` as `Stuck` stays unsound.

### If ghosts stop using `Stuck`

Ghost allocations as implemented do not justify all the optimizations
wanted (`notes/ctrees-design.md`; `notes/ghost-allocations.md`), so
`Stuck` for a ghost access may go. Then the two sources left are both
a `Stuck` directly under a choice, which the strong relations handle:
`Stuck` is the unit of choice. The live relations would have nothing
to do in Vellvm. They are needed only for a `Stuck` behind a visible
transition, an `assume` that fails after an event or a `Step`.

So the question to settle first is whether the replacement for ghosts
needs such an `assume`:

- stores to a ghost are no-ops, or ghosts carry contents: probably
  not;
- lazy placement (quasi-concrete): probably yes. Choosing an address
  late and discarding the runs where it contradicts what was observed
  is an `assume` after events. The boundary is then still the memory
  handler, and the statement above is the tool. Not checked against a
  concrete design.

## 3. Time-travelling UB

Added 2026-12-09. The reading of the interface automata paper is in
`live-simulation.md`, section 6.

Question (Steve): does the interface automata paper support
"time-travelling UB", which LLVM IR may want and earlier versions of
Vellvm had?

Roughly yes, up to a boundary. In the composition an error is moved
back over the system's own internal steps and outputs and stops at
the last input, which is recorded as not accepted. For a run
`in? ; out1! ; out2! ; error` the two outputs are erased with the
error; `in?` is where it stops, because the environment could have
done otherwise there, including never sending the input.

The boundary is close to LLVM's, as I understand it: UB may move back
across earlier side effects, but not across a call that may not
return (`willreturn`). An input of an interface automaton is "the
call returned". The paper has no input that is guaranteed to arrive
(its stated limitation: which inputs may occur, not which must), so
it stops at every input.

A symmetric pair of laws, with one side condition:

| Law | Holds when |
|---|---|
| `Vis e (fun _ => Stuck) = Stuck` (pruning) | the handler of `e` always returns |
| `Vis e (fun _ => UB) = UB` (time travel) | the handler of `e` always returns |

The first is `returning` of section 2. The second fails otherwise by
DimSum's own example (the forbidden rule of its Fig. 10 at an empty
choice). So time travel has the staging constraint of pruning: as an
equation it is sound below the handlers that may halt, or for events
declared to return.

`wsim` today is the form without time travel: `reaches_ub` crosses
silent steps and angelic events only, so the visible events of the
source are matched up to the point where it can ask UB (CompCert's
"goes wrong after a trace"). To add it: let `reaches_ub` cross a
visible `ask e` when UB is reached for every answer, for `e` in a
declared set of returning events. A small change to the definition;
the `interp` theorem then needs the handlers of those events to
return.

From memory, not re-checked: the old Vellvm's `contains_UB` crossed
external events existentially (UB after some answer made the tree
UB). That is stronger than "for every answer" and than interface
automata.

## 4. A refinement per layer of the interpretation stack

Added 2026-12-09. A proposal and its analysis; nothing is
implemented, and the sketch of levels was not checked against every
handler. The stack was read in `Semantics/InterpretationStack.v`.

### The proposal (Steve)

Different notions of refinement at each layer of the stack, as in
older versions of Vellvm. `Stuck` for pruning, angelic choice and
time-travelling UB belong deep in the stack, close to the end. In
between, stronger (even too strong) relations, such that refinement
at one level implies refinement of the interpretations at the next;
the later levels are in the state monad. The handlers are fused today
and could be decoupled.

    t ⊑₀ s  →  ⟦t⟧₁ σ ⊑₁ ⟦s⟧₁ σ'  →  ...  →  ⊑ₙ  →  the reference on traces

Each optimization is proved at the earliest level where it holds.
Only the last relation has to be the right one; for the others
soundness is enough. The bridging theorems mostly exist in the
library: `interp_state_sbisim` and `ssim_interp_state_h` for the
strong relations, with no condition on the handlers;
`wsim_interp_state` for the weak one, for `stepping` handlers.

### What fixes the placement

Each late feature is a law "X after the event `e` is X", and needs
the handler of `e` to return (sections 2 and 3; DimSum's argument
in `live-simulation.md`, section 6).

| Feature | Constraint | Earliest place |
|---|---|---|
| `Stuck` directly under a choice | none | anywhere |
| UB and OOM as cuts, no time travel | none | anywhere |
| weak (silent steps ignored) | see "The `Step`s" below | after the first stateful handler |
| pruning (`Stuck` after a visible step) | the handler of the event returns | below the memory handler |
| time-travelling UB | the same | below the memory handler |
| angels | not on a step with a visible event (DimSum) | where introduced: memory |

### A possible layering

| Level | After | Relation | Justifies |
|---|---|---|---|
| 0 | denotation | strong, UB as a cut | structural rewrites |
| 1 | intrinsics, globals, locals, stack | weak, sensitive to divergence, no angels | dead code, CSE, constant folding |
| 2 | memory | `wsim` with angels; pruning and time travel across events that return | dead stores, `alloca` elimination, `mem2reg` |
| 3 | draw scheduler | the same, closed trees | adequacy for the reference on traces |

Removing a dead pure instruction removes a `LocalWrite` event, so it
is not an equation at level 0.

Costs:

- Decoupling. Keep a fused definition for execution, define the
  layered stack for the theory, and prove once that they agree up to
  the last relation.
- Deep in the stack, reasoning is as compositional as the
  congruences of the late relation (`interp` commutes with `bind`
  and `iter`). This is where `lssim` or its weak form is used.
- External calls are never handled and may not return: neither
  pruning nor time travel crosses them, at any level.
- From level 1 on, results are pairs of a state and a value, and
  each relation carries a relation on states.

A first step that does not touch the memory layer: levels 0 and 1
and their bridging theorem for the existing handlers, with the
theorem that the fused and the layered stacks agree.

### The `Step`s

Two kinds, with different jobs.

- `iterS`, `mrecS`: a `Step` on every cycle. Needed for the weak
  relation to be a congruence for loops. With bodies
  `Step (Ret (inl i))` for the target and `Ret (inl i)` for the
  source, the bodies are weakly similar, the target loop is `Step^ω`
  and the source loop is `Guard^ω`, which is `Stuck`. Hence
  `wsim_iterS` has no side condition and `wsim_iter_event` asks that
  no iteration is silent. Putting the `Step` on back-edges only
  would need the denotation to know which jumps are back-edges.
  These `Step`s must reach the last layer, where divergence is
  observed.
- `stepping` handlers: a convenience for the proof of
  `wsim_interp_state` (one transition of the interpreted tree
  crosses one event). Not needed to keep divergence observable: an
  infinite run crosses infinitely many iterations or calls.

Dropping `stepping`:

- Level 1 gets simpler. A `LocalWrite` under a silent handler is a
  `Guard`, which strong bisimulation ignores, so the register-level
  optimizations are strong equations at level 1. The weak relation
  is needed only where the number of iterations or calls changes
  (loop deletion, unrolling, inlining).
- The bridging theorem at the memory layer has to be proved again
  without `stepping`. One transition may then cross any number of
  events; the induction on iterations crossed of `LiveSim.v`
  (`iter_eps`) should apply. Not attempted.
- It is sound only if every cycle of the denotation has a `Step`.
  That is the `Guard^ω` half of the invariant "no reachable dead
  state" of section 2: one predicate for both.
- `Theory/Progress` goes through `stepping_nostuck` and would be
  restated.

### Performance of the extracted interpreter

The cost Steve has in mind is run time. By inspection of the
extracted code and of `ml/interpreter.ml`; nothing was profiled.

- `iterS` and `mrecS` cost nothing over `iter` and `mrec`: a `StepF`
  node where there was a `GuardF` node, and the driver treats the
  two alike.
- `stepping` costs a little per handled event: one more `bind` over
  the handler's tree, a `Step` and a `Ret`, and the later `refine`
  pass processes the extra node.

More likely costs, and remedies:

1. Three passes over the tree (`interp_intrinsics`, `interp_state`,
   `refine`), each rebuilding every node. Remedy: one pass; the
   library's `fold h g` handles events and choices together.
2. The generic `fold`, written with `iter`, `fmap` and `bind`.
   Remedy: the fused pass as a direct cofixpoint, proved equal.
3. Left-nested `bind`s in the denotation, if present.
4. Every node is an OCaml lazy value.
5. The largest change: a step function on configurations in place of
   the tree, proved to refine the model.

This does not affect the layering. Two definitions: the layered
model, which the levels are about, and the executable, optimized
freely, with one theorem that it refines the model at the last level
(`Theory/Refinement/ExecRefinement.v` has this shape). The last
relation is weak, so the executable need not match the `Step`s and
`Guard`s of the model, only keep divergence. The `Step`s of the
model can be chosen for the proofs and those of the executable for
speed.

Recommendation: profile before changing anything.

## To do

- Decide what replaces `Stuck` for ghost accesses; it decides whether
  section 2 is needed for Vellvm.
- If it is: the invariant "no reachable dead state", the mixed
  theorem for `interp_state`, and the weak form.
- Check the old Vellvm's `contains_UB` against section 3; decide
  whether `wsim` should cross returning events.
- Section 4: profile the extracted interpreter; then levels 0 and 1
  with the fused-equals-layered theorem; then `wsim_interp_state`
  without `stepping`.
- A reference definition on traces for `wsim` with angels
  (alternating trace containment; `live-simulation.md`, section 6).
