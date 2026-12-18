# Refinement for LLVM IR in Vellvm: working document

**Status, 2026-12-16.** The design questions are answered: thirty-two
decisions are recorded in section 10, and every question of section 7
is closed. This file was consolidated on 2026-12-16: sections 3, 4, 5,
7 and 11 were rewritten from the decisions, section 6 keeps the
reasoning as it was written, and the decision log is unchanged apart
from one cross-reference. One inconsistency was found in the process
and resolved by decision 25.

*Added 2026-12-17:* one question was open again, Q24, on the rule for
realizing an addressless block (the coexistence constraint; end of
O10). It bears on C28 only, and was answered on 2026-12-18 (decision
36). Also added that day: decision 33 and O14,
on what the pointer made by `inttoptr` holds, with two open questions,
Q25 and Q26, both answered the same day (decisions 35 and 34).

Parts II and III are postponed until the implementation exists
(Steve, 2026-12-16). The plan for the implementation is in
`refinement-implementation-plan.md`.

The documents:

- `vellvm-refinement-spec.md`: Part I, the specification. The second
  draft, rewritten on 2026-12-16 after Steve's review of the first and
  accepted by Steve as Part I for now.
- this file: the reasoning, the options that were considered, the
  decisions, and the list of changes to Vellvm. Parts II (realization)
  and III (rationale) will be written from it.
- `bounded-memory.md`: a thought experiment, not part of the design.

Nothing in the Rocq development has been changed for this design.

Markers:

- **[stated]** Steve has said this, in conversation or in a note.
- **[code]** it is what the code does today (branch `extcall-state`,
  ctrees library at `rocq9.3`).
- **[proposed]** a proposal that has not been confirmed.

Much of the analysis here was done in conversation and is not checked
in Rocq. Where a claim rests on memory of a paper or of LangRef, the
text says so; section 9 says how much of each source was read.

Contents:

1. Structure of the final document
2. Terminology
3. The design in brief
4. Desiderata
5. Technical properties
6. The design space: options and reasoning
7. Questions and their answers
8. Where Vellvm is today
9. References
10. Decision log
11. Proposed changes to Vellvm
12. Appendix: experiments with LLVM

## 1. Structure of the final document

Three parts, so that the specification can be read without knowing
ctrees, and the realization without re-reading the argument.

**Part I. Specification: what refinement of LLVM IR programs means.**
Independent of ctrees and of Rocq; for a reader who knows LLVM IR and
has a general background in semantics (decision 21). Drafted in
`vellvm-refinement-spec.md`, whose sections do not follow the outline
below exactly.

1. Purpose and scope; the known departures from LLVM (`undef`, others).
2. Terminology (section 2 here, settled).
3. Desiderata, itemized and justified (section 4 here, settled).
4. What is observed of a program: external calls and what they see of
   the state, output, the returned value, termination, silent
   divergence, UB, OOM, failure.
5. Refinement of values (poison).
6. Observational refinement: the one definition everything else must
   imply, stated on behaviours.
7. Nondeterminism: who makes which choice (demonic, angelic), and what
   that does to the definition.
8. Assumptions on the environment (what an external function may do,
   whether it returns).

**Part II. Realization in Vellvm.**

9. ctrees in one page: the constructors, the transition system, `equ`
   and `sbisim`; `Stuck`, `Guard^ω`, `Step^ω`.
10. The role of `Stuck` in the model and in the relations.
11. The interpretation stack and its signatures.
12. The simulation that proves observational refinement, and the
    adequacy theorem.
13. The internal refinements for optimization proofs, each with the
    theorem that it implies observational refinement.
14. The interpreter and the finite model as refinements of the model.
15. Status table: every property of section 5, proved or not, and
    where.

**Part III. Rationale.**

16. The options that were considered and why each was kept or dropped
    (section 6 here).
17. Related work.
18. Open problems.

## 2. Terminology

**Decided 2026-12-16 (decision 1 in section 10).** "Top-level
refinement" has two readings (the whole program, or the top of the
interpretation stack, which is the *uninterpreted* end), so "top" and
"bottom" are no longer used. The terms in bold are the ones Steve
confirmed by name; the rest of the table was accepted with them.

| Term | Meaning | Replaces |
|---|---|---|
| target, source; `t ⊑ s` | `t` refines `s`: `t` may replace `s` | |
| behaviour | one thing an observer may see of a whole run (section 4 of the final document) | trace, observation |
| **observational refinement** | every behaviour of the target is a behaviour of the source, for whole programs from initial configurations | "top-level", "final", "external" refinement |
| simulation | a relation used to *prove* a refinement; not itself the specification | |
| **open refinement** | a refinement of program parts (a function body, a block) that implies observational refinement of every program built from them | contextual, function-level, internal refinement |
| adequacy | the theorem "this notion implies observational refinement" | |
| **denotation level** | trees whose events are not interpreted (`MCFGtop`, `CFGtop`) | "top", L0 |
| **model level** | trees after interpretation of the state, choices unresolved (`MCFGbot`) | "bottom" |
| **executable level** | model level with every choice resolved (`MCFGexec`) | |
| demonic choice | resolved against the prover in the target ("for all"), by the prover in the source ("exists"): `Br` | internal nondeterminism |
| angelic choice | the reverse: "for all" in the source, "exists" in the target | |
| no behaviour | the program whose set of behaviours is empty: `Stuck` | stuck, deadlock, NB, miracle |
| silent divergence | running forever with nothing observed: `Step^ω` | |
| cut | an event at which the obligations of a refinement stop (UB on the source side, OOM on the target side) | |

Terms added by later decisions:

| Term | Meaning |
|---|---|
| exposed, private | a block whose address has been given away (by `ptrtoint`, or by passing a pointer to an external call), or not (decision 7) |
| observed memory | what an external call sees: the exposed blocks and what the arguments reach (decision 7) |
| question, answer | the two halves of an external call as it is observed |
| snapshot | the answer: how the call ended and the new contents of the memory the callee may write (decision 8) |
| deadlock-freedom | every reachable state of the model of a program has a transition or has returned (decision 3) |
| consistency | the behaviour set of every program is non-empty (decision 18) |
| standard function-level refinement | the relation between two function bodies that every pass establishes: `wsim` on bodies whose internal calls carry the state, under one convention at calls and returns (decision 28, O7) |
| convention | what relates the two states at an internal call and at its return: a partial bijection on the allocation ids of shared blocks, equal addresses, contents up to `⊑`; with a frame condition |
| shared, private (at an internal call) | shared: exposed, or reachable from the arguments or from shared memory; private: the rest. Wider than exposed, since passing a pointer to an internal function does not expose |

Used in the draft of Part I and not confirmed: "reference machine" for
the infinite model and "finite machine" for the finite one.

A trap to state once in the final document: "assume" and "assert",
"angelic" and "demonic", "top" and "bottom" are used with opposite
orientations in the refinement calculus and Koenig-Shao on one side and
CCR, CRIS and DimSum on the other. In CCR/CRIS/DimSum a failed `assume`
is UB (empty angelic choice) and a failed `guarantee`/`assert` is no
behaviour (empty demonic choice). The table above follows them.

The names in the Rocq development still say top and bottom; the
renaming is item C1 of section 11.

## 3. The design in brief

Each line gives the decision it comes from; the reasoning is in
section 6 and the exact wording in section 10.

### 3.1 Starting points

Stated by Steve at the outset, and not in question since.

- Refinement is built on the ctrees semantics. `sbisim`, and to a
  lesser extent `equ`, is how the meaning of one program is unfolded
  and rewritten.
- `Guard^ω` is strongly bisimilar to `Stuck`; both are no behaviour.
  `Step^ω` is silent divergence, a behaviour.
- An event with an empty answer type (UB, OOM, failure) ends a run; it
  is not `Stuck`.
- The aim is faithfulness to LLVM IR. LangRef is a good source and not
  an authority; parts are unsettled (the provenance RFC). `undef` is
  treated as poison.
- UB and OOM are both needed. OOM is distinct from silent divergence
  and from no behaviour.
- Poison refinement and external observability must be defined.
  Angelic nondeterminism must be supported. The choices of the memory
  model (addresses, `freeze`) are demonic.
- There is one observational refinement, for whole programs. Several
  open refinements serve the proofs of passes; each must imply it.
  Refinement is transitive. A refinement of function bodies lifts to
  the linked program.
- An external call may not return.
- Ghost allocations are removed (2026-12-10). Allocation records stay.
  A failed `alloca` is OOM; a failed `malloc` returns null.
- The `Debug` event is removed (commit `60d08daf`).

### 3.2 The statement

| | Decision | No. |
|---|---|---|
| Form | The behaviours of a program are a set: union over demonic choices, intersection over angelic ones. Observational refinement is inclusion, up to the matching of events. | 18 |
| Source and target | The source is the infinite model: the meaning of a program is its behaviour there. The target is the finite model, or the infinite one when a single pass is in question. | 16 |
| What is compared | The sequence of external calls with their answers, the output, and the returned value (up to poison refinement). Not the final memory. | 10 |
| What a call observes | The exposed memory and what the arguments reach, as bytes and addresses with no provenance. | 7, 13, 14 |
| Matching two questions | Same callee and type; arguments related by poison refinement; every block observed in the source is observed in the target, same address, related bytes; the target may observe more. | 8, 24 |
| An answer | A snapshot: how the call ended and the new contents of the memory the callee may write. Two answers match when they are equal. No assumption that the environment is monotone. | 8 |
| A bad snapshot | UB on the side that cannot accept it. | 8 |
| Pointers coming in | Carry no provenance; reconstructed at use by the angelic choice of `inttoptr`. | 14 |
| UB | Nothing is required afterwards. The visible events before it are preserved, output in particular. UB moves back over the source's own choices and silent steps only. | 15 |
| UB, in words | The angelic choice with no alternative, in the specification; a separate cut in the code. | 19 |
| Failure | Treated as UB, and still a distinct event carrying a kind. | 5, 6 |
| OOM | The target may stop with OOM at any point; what came before stands; a distinct outcome. The source is never forced to run out. | 16, 25 |
| `malloc` | May return null, on either model: failing is always an outcome of the placement choice. Unchecked use of the result is therefore undefined. | 25, 27 |
| Divergence | Preserved, always a behaviour. `mustprogress` and `willreturn` are not modelled. | 17 |
| No behaviour | Does not arise in the model of a program. | 2, 3 |

### 3.3 What the semantics must satisfy

| | Decision | No. |
|---|---|---|
| The rule for `Stuck` | Every demonic choice ranges over the candidates that satisfy a predicate on the state and the candidate; `Stuck` is only the rejected candidates; the accepted set is proved non-empty. | 2 |
| Deadlock-freedom | The model of every program has a transition, or has returned, in every reachable state. Observational refinement stays insensitive to deadlock. | 3 |
| Consistency | The behaviour set of every program is non-empty: angelic alternatives that are not UB are ordered by refinement. | 18 |
| Angels | Events marked by predicates given to the relation. Never empty except for UB and failure. | 18, 19 |
| The live reading | `e; Stuck = Stuck` is not a requirement. `LiveSim.v` stays as a tool. | 4 |

### 3.4 Scope, method, plan

| | Decision | No. |
|---|---|---|
| Terminology | Observational refinement; open refinements; denotation, model and executable level. | 1 |
| Reader of Part I | Knows LLVM IR and semantics in general; no ctrees, no Rocq. | 21 |
| Proof method | `wsim`, a divergence-sensitive weak simulation with a relation on labels, two cuts and angels. Its relation to Chappe's family is a lemma to prove. | 22 |
| Open refinements | Each implies observational refinement. One standard function-level refinement at internal calls, to be designed before any program logic. | 23 |
| Later aims | Program logics, unary facts from analyses, front and back ends, concurrency: recorded as desiderata D21 to D25. | 23 |
| `mem2reg` | A goal for the memory model that follows the provenance fix. One mechanism for a dead `alloca` and an unused `malloc`. | 11, 16 |
| Ghost allocations | Removed; kept as an idea. | 4 |
| Exposure | Passes must not reduce it. Eliding it for a block whose address is never observed is open, with allocation removal. | 24 |
| Unknown intrinsics | A call to one fails as unsupported. | 9 |
| Concurrency | Out of scope for this version; a deadlocked program will have to hang, not be `Stuck`. | 3 |
| Order of work | The provenance model first or nearly first; attributes (`readonly`, `captures`, as many as possible) given a semantics with it; then the memory model for `mem2reg`. | 12, 23, 29 |
| Function-level refinement | `wsim` on bodies with calls carrying the state; convention: bijection on ids of shared blocks, equal addresses, `⊑`, frame. Reflexive and adequate; transitivity later. | 28 |
| Tables of functions | A relation on calls: the standard convention at shared functions, the pass's own at private ones. Functions found by allocation id. Modules start from a bijection on what is exported. | 31 |

### 3.5 Known gaps and limits

Collected from the decisions. Each is recorded where it was decided.

Not modelled in this version:

- `volatile` accesses (decision 9).
- `mustprogress`, and `willreturn`; UB moving back across a
  `willreturn nounwind` call (decisions 15, 17).
- Pure external functions, whose calls LLVM may delete or merge (O12).
- Callbacks from the environment into the module, and with them
  threads started on the module's functions and signal handlers
  (decision 20).
- Concurrency.
- What an external callee read; the floating-point environment
  (decision 8).

Not justified by this version:

- Removing an allocation: `mem2reg`, a dead `alloca`, an unused
  `malloc` (decision 11).
- Eliding the exposure of a block whose address is never observed
  (decision 24).

Limits of the definition:

- A target that always stops with OOM refines every program
  (decision 16).
- A program that uses the result of `malloc` without testing it for
  null is undefined from the first such use (decision 27).
- `wsim` is sound for the definition on behaviours and not complete
  (decision 18).

A rule that the gaps impose: a pass may drop an attribute that induces
UB and has no semantics in Vellvm; it may not add one or bring more
code under one (decision 17).

**Resolved (decision 25): `malloc` may return null.** Decision 16 had
recorded "`malloc` never returns null" as a departure; that was wrong
about the code and against the starting points. See O4.

## 4. Desiderata

Each is a requirement, with its reason and, where a decision settled
how it is met, the decision.

| | Desideratum | Why | How it is met |
|---|---|---|---|
| D1 | **Faithful.** The definition agrees with LLVM's intent wherever that is known; each departure is listed with its consequence. | A theorem about a different language says nothing about LLVM passes. The `undef` departure makes the modelled source less defined than the real one, so a refinement proved here says nothing about a program that relies on `undef`. | 3.5 lists the gaps |
| D2 | **Sound for replacement.** `t ⊑ s` implies that no observer allowed by the specification can tell that `t` ran in place of `s`, except by seeing a behaviour `s` could also show. | What a pass needs. | the definition, decision 18 |
| D3 | **Stated on behaviours.** Observational refinement is defined without trees, simulations or the interpretation stack. | It is the part a user must trust; a simulation is a proof method. | decision 18; Part I |
| D4 | **UB.** Once the source can reach UB, nothing more is required. The visible events before that point are. | Output before UB is preserved. | decision 15 |
| D5 | **OOM.** The target may run out of memory where the source does not, visibly, not as silence or as no behaviour. | Real machines are finite; a pass that adds an allocation must be allowed. | decisions 16 and 25; the source is never forced to run out |
| D6 | **Sensitive to divergence.** A target may not diverge silently unless the source can, nor terminate where the source can only diverge. | LLVM IR gives infinite loops a meaning unless `mustprogress` says otherwise. | `wsim`; decision 17 for the exception |
| D7 | **Not vacuous.** No behaviour is not a correct compilation of everything. | In every simulation of the ctrees library a state with no transition is below every state. | deadlock-freedom and consistency of the model, decisions 3 and 18; the relation itself stays insensitive |
| D8 | **Demonic choice.** Every choice of the target is matched by some choice of the source. | Addresses, `freeze`. | union of behaviours, decision 18 |
| D9 | **Angelic choice.** UB only if every alternative fails. | The provenance model. | intersection of behaviours, decision 18 |
| D10 | **Poison.** Where values are observed, the target's may be more defined. | | value refinement in the matching, decision 8 |
| D11 | **External calls.** What a call sees of the state, what it may change, when two calls match, when two answers match. | The whole of observability for a language whose only effects are calls. | decisions 7, 8, 13, 14, 24 |
| D12 | **A preorder.** | Passes compose, and compose with the step to finite memory. | free for the definition on behaviours; for `wsim` see P2, P3 |
| D13 | **Compositional.** Sequencing, loops, mutual recursion, linking. | | congruences of `wsim`; D22 for linking |
| D14 | **One target for all internal notions.** Every open refinement implies observational refinement. | | to be proved for each; P20 |
| D15 | **Compatible with `sbisim`.** Either side can be replaced by a strongly bisimilar tree. | Starting point 1. | P4 proved, P5 not stated |
| D16 | **Implementable.** The interpreter refines the model; every choice, angelic ones included, can be resolved by a program. | | P16 today; angels by late binding, decision 18 |
| D17 | **Finite and infinite memory.** The finite model refines the infinite one; passes are proved in the infinite one. | | P17; decision 16 |
| D18 | **Supports the optimizations we want.** Dead code, constant and copy propagation, CSE, rewrites that make values more defined, store-to-load forwarding, dead stores; allocation removal later. | | allocation removal deferred, decision 11 |
| D19 | **Ill-formed and unsupported programs.** The definition says what is required when the source fails. | | nothing, as for UB: decision 5 |
| D20 | **Usable in proofs.** Congruence rules and up-to principles; no axiom beyond those of the ctrees library. | | `wsim` |
| D21 | **Supports program logics.** An open refinement can be the model of a relational logic: rules for sequencing, loops, calls; ownership of private memory with public memory under an invariant; a rule for unknown external calls; soundness into observational refinement. | This is how passes are to be verified in Rocq. | assessed below; C42 |
| D22 | **A standard function-level refinement.** One convention at internal calls (shared memory related by poison refinement under a bijection of allocation ids, private memory unrelated and framed), reflexive and adequate, implied by every open refinement. A pass keeps its own invariant inside a body. | Economy: reflexivity (the monotonicity of the whole semantics) and adequacy are proved once. Not, as first written, that passes could not otherwise be composed: a pipeline of passes composes at the level of observational refinement. Transitivity is wanted only when linking happens outside LLVM IR (a backend, CompCertO). | designed in outline, decision 28; C39, C44 |
| D23 | **Unary facts.** "Every run of the source that reaches this point without UB satisfies φ", stated up to poison, usable in a refinement proof: either written into the program (attribute, metadata, `assume`) and used through UB, or as an invariant of the source combined with the simulation. Not covered: results about two runs (liveness, redundancy), which are the pass's relational invariant. | The results of program analyses, possibly verified. | decision 32; C40 |
| D24 | **Observations independent of the language.** | Front ends and back ends in the style of CompCert, eventually. | largely, by decision 14 |
| D25 | **Forward compatible with concurrency.** No decision has to be undone to add threads. | A longer-term goal. | notes with decisions 3 and 8 |

D21 to D25 were added by decision 23. The aim behind D21 to D23
(Steve): program transformations implemented in Rocq and verified
against Vellvm's semantics as open refinements, with program logics
for the proofs and with the results of analyses available to the
reasoning. The concern was that decisions about refinement might stand
in the way. The assessment follows.

Considered and not adopted: equivalence (refinement both ways) as a
notion of its own; a logical characterization of what refinement
preserves.

## 5. Technical properties

For the status table of Part II. "Yes" means proved today; file names
are in section 8. The last column names the change of section 11 that
would establish the property.

| | Property | Today | Change |
|---|---|---|---|
| P1 | reflexive | yes (`wsim`, equal events) | |
| P2 | transitive, same events | yes (`wsim_trans`) | |
| P3 | transitive across different event signatures or observations | no | C11 |
| P4 | strong simulation on the left: `t' ≲ t`, `t ⊑ s` give `t' ⊑ s` | yes (`ssim_wsim_trans`) | |
| P5 | strong simulation on the right; hence `sbisim` on both sides | not stated | C12 |
| P6 | congruence: `bind` | yes | |
| P7 | congruence: `Br` | yes (`wsim_br`, uncommitted) | C3 |
| P8 | congruence: loops | yes with a `Step` per iteration (`wsim_iterS`); `iter` only if no iteration is silent | |
| P9 | congruence: mutual recursion | yes (`wsim_mrecS`) | |
| P10 | monotone for `interp`, `interp_state` | yes, for handlers that step | |
| P11 | monotone for `translate`, `catch` | yes | |
| P12 | no congruence for `refine` (resolving choices) | known counterexample | |
| P13 | sound for the reference definition on behaviours | yes without angels (`wsim_tref`); the definition with angels is not written | C13 |
| P14 | complete for the reference definition | not expected | |
| P15 | tying the knot commutes with interpretation | yes (`interp_mcfg_denote_mcfg`) | |
| P16 | the interpreter refines the model | yes, a strong simulation; no angels yet | C36 |
| P17 | the finite model refines the infinite model | yes (`F2I_model_gen`) | |
| P18 | the interpreter is never stuck | yes (`Theory/Progress`) | |
| P19 | refinement at a fine observation implies refinement at a coarser one | not stated | C8 |
| P20 | each open refinement implies observational refinement | only for equal states (`interp_mcfg_mono`) | C39 |
| P21 | deadlock-freedom of the model, for every resolution of the choices | no (P18 is about the interpreter) | C14 to C16 |
| P22 | consistency: every behaviour set is non-empty | no | C35 |
| P23 | the semantics is monotone in poison refinement | no; no value refinement within one model | C6 |
| P24 | observational refinement of a finite-model target against an infinite-model source | P17, at equal observations | C32 |
| P25 | a relation on states used by an open refinement is stable under one snapshot | no | C27 |
| P26 | the standard function-level refinement is reflexive (every function is related to itself) and adequate (related tables of functions give observationally refined programs); transitive: later, when a backend needs it | not defined; `wsim_mrecS` in ctrees is adequacy in the abstract | C39, C44 |
| P27 | `wsim` without angels, cuts and label relation implies Chappe's simulation | no | C38 |

## 6. The design space: options and reasoning

For each group: the options, where each came from, what was decided
and why.

### O1. What `Stuck` means

| Option | Law | State |
|---|---|---|
| a. No transition | `e; Stuck ≠ Stuck` | what `sbisim`, `ssim`, `wsim` do [code] |
| b. No complete run (live simulation) | `e; Stuck = Stuck` when the answer type of `e` is inhabited | `Eq/LiveSim.v`, strong form only; congruence for `interp` only for handlers that always return |
| c. An invariant "no dead state is reachable", so that a and b agree | | sketched in `refinement-design.md` §2 |

Facts that bear on the choice:

- The law of b fails across an event whose handler may not return
  (DimSum's linking argument; `refinement-design.md` §2).
- CRIS, CCR and DimSum all have "no behaviour" and none has the law of
  b across visible events. Koenig-Shao has it for the miracle.
- With ghosts removed, the only `Stuck` in the model is the filter
  under `freeze`'s draw, directly under a choice, where a and b agree.
- **Decided (decisions 2 and 3):** c, with the rule that `Stuck`
  occurs only as the rejected candidates of a filtered choice. On
  models a and b then agree. b is dropped as a requirement (decision
  4). It stays available as a tool (`Eq/LiveSim.v`), in particular for
  a memory model with early choices such as ghost allocations (O10).

**The role of `Stuck` (decisions 2 and 3, 2026-12-16).**

**The rule (decision 2).**

> Every demonic choice of the model ranges over the candidates that
> satisfy a predicate on the current state and the candidate. `Stuck`
> occurs only as the rejected candidates. The predicate need not be
> decidable, and the accepted set is proved non-empty.

So `Stuck` is the empty demonic choice and has one job: to restrict
the model's own choices. A `Stuck` directly under the choice it
filters contributes no transition and is not a reachable state.

**Deadlock-freedom (decision 3).** The model of every LLVM IR program
is deadlock-free: every reachable state has a transition or has
returned. This is a property of the semantics, to be proved, and it
needs two things:

- every filtered choice is non-empty, with OOM or failure where the
  set of candidates would be empty;
- every cycle of the denotation has a `Step`, so that no loop of
  handled events becomes `Guard^ω` (which would turn silent divergence
  into no behaviour).

It is stronger than the progress theorem that exists today, which is
about the interpreter under its scheduler settings and not about every
resolution of the model's choices.

**What the two give.**

- *Vacuity (Q4, D7).* Observational refinement stays insensitive to
  deadlock: a tree with no behaviour refines every tree. It is not
  vacuous for passes, because a pass maps programs to programs and the
  model of the output has a behaviour from every reachable state. The
  non-vacuity statement is about programs, not about arbitrary trees.
  CompCert and CRIS take the same route: no real program denotes "no
  behaviour".
- *The source (Q5).* The source model has no reachable no-behaviour
  state. The readings a and b of O1 agree on models, and pruning does
  not appear in the specification.
- *In specifications about the model*, `Stuck` is only the bottom
  element. Preconditions of open refinements are carried by relations
  on states, not by `Stuck`.

**Where pruning is already free.** At the model level the handled
events are silent, and under a weak relation finitely many silent
steps before a `Stuck` are invisible (checked against the clauses of
`wsim`: `Step; Stuck` behaves as `Stuck`, as a target and as a
source). Interpretation supplies the side condition by itself:
`Load p; Stuck` becomes UB or `Stuck` depending on the state, because
the handler has run. At the denotation level the law
`e; Stuck = Stuck` is false for events whose handler may halt, and the
relations there do not have it; they may be finer than needed. Across
an external call there is no pruning: the call may not return (`exit`,
`abort`, a callee that loops), and it has then been observed.

**Who is constrained, and what a violation is.** Only the first row is
`Stuck`.

| Who is constrained | A violation is | Example |
|---|---|---|
| The model's own demonic choice | no behaviour (`Stuck`), directly under the `Br` | `freeze` draws a value of the type; the allocator draws a free address |
| The program | UB | a load from a dead block |
| The environment (an external function) | UB after the answer, as a guard (decision 8) | the callee wrote to memory it could not reach |
| The machine | OOM | no address is left |
| The input being LLVM IR at all | failure | an ill-typed instruction |

**Survey: does LLVM IR need more than the rule?** From knowledge of
LangRef, not re-read for this; "in Vellvm" was checked in the code.

| Feature | Choice | Filter | In Vellvm |
|---|---|---|---|
| `freeze` of poison | a value | well defined, canonical, of the type | yes (`draw_ok`) |
| Allocation (`alloca`, `malloc`, globals, functions) | an address | aligned, free, in range | yes (`MemB`) |
| NaN results | sign and payload | one of the cases LangRef allows | no: one legal case is picked |
| `nsz`, `reassoc`, `contract`, `afn`, `arcp` | a result | what the flag permits | no |
| `unnamed_addr`, constant merging | whether two globals share an address | once, at initialization | no |
| `vscale` | a runtime constant | `vscale_range` | no |
| `llvm.is.constant`, `llvm.objectsize` | the answer | the allowed answers | not checked |

All of these filter on the spot. Features that do not use `Stuck` at
all:

- Nearly every attribute is an assumption on the program or the
  callee, and a violation is UB or poison: `noundef`, `nonnull`,
  `range`, `align`, `dereferenceable`, `llvm.assume`, `noreturn`,
  `nounwind`, `readonly`, `noalias`, `nofree`, `captures`. The
  stateful ones can raise UB at the offending access, with ghost
  state.
- `volatile` accesses are visible events. `llvm.trap` is a terminal
  event, neither UB nor no behaviour.
- `mustprogress` and `willreturn` make silent divergence UB. That is
  not `Stuck` (a `Stuck` source is refined only by a stuck target, and
  loop deletion needs the opposite) and not a local check. It needs a
  cut of its own: O12.

Known risk: **address reuse across lifetimes** (stack colouring). If
the address is chosen at the `alloca`, "no overlap with objects alive
at the same time" is a constraint on the future, found violated at a
later `lifetime.start`, possibly after external calls. That is an
early choice with a late filter, the shape of ghost allocations. LLVM's
own semantics here is, as far as remembered, unsettled. Vellvm today
never lets allocas overlap. It belongs with O10.

Two ways the rule stretches, neither adopted:

- A prophetic predicate ("some run from here completes") is allowed by
  the wording. It is what pruning computes, so an early-choice design
  can be written within the rule, at the price of a model further from
  the interpreter.
- A filter separated from its choice by silent steps only is harmless
  under a weak relation. Not adopted: it complicates the statement of
  deadlock-freedom.

**Consequence for concurrency (recorded with decision 3).**
Concurrency is out of scope for this version. When it is taken up:

- *Blocking fits.* Interleaving is a `Br` over the enabled threads; a
  thread that cannot move contributes no branch. That is the rule.
- *Global deadlock must be a behaviour.* If every thread is blocked,
  the filtered set is empty, which the rule forbids and which would
  make "deadlock refines everything". So a deadlocked program is to be
  modelled as hanging (`Step^ω`), which is also what an observer sees.
  The alternative, a deadlock-sensitive relation (Chappe's `lock`
  parameter; CompCertTSO), is excluded by decision 3 unless that
  decision is revisited. LLVM IR has no blocking primitive, only
  atomics, so this arises only if library locks or joins are modelled.
- *Promise-style weak memory* needs a non-decidable filter
  (certification at the moment of the promise), which the wording
  admits.
- *Fairness* is outside the reach of `Stuck`: it excludes infinite
  runs only. It would be a condition on behaviours in the
  specification.

### O2. How UB enters

| Option | Source |
|---|---|
| a. A predicate on events given to the relation (a cut) | `wsim` [code] |
| b. The empty angelic choice | CCR, CRIS, DimSum; `provenance.md` §6 |
| c. A state of the transition system with every transition | Chappe 2026 |

`wsim_cut_ang` relates a and b for `wsim` [code]: on trees, reading an
event of the cut that has no answer as an angelic event of the source
gives the same simulation.

**Decided (decision 19, 2026-12-16): b in the specification, a in the
realization.** The two are not alternatives here. Since angels are
events marked by predicates (decision 18), the UB event stays in the
tree with its empty answer type, and the relation is told it is
angelic; the interpreter still sees a distinct event and reports it.

What the unified wording gives the specification:

- The laws of UB are derived. Anything refines UB: "for every answer"
  over no answers is nothing to prove. A target is UB only where the
  source is: the target would have to pick an answer.
- The behaviour set of UB is derived: the intersection of an empty
  family is everything.
- Symmetry with the rule for `Stuck` (decision 2). `Stuck` is the
  demonic choice with every candidate rejected; UB is the angelic
  choice with every candidate rejected. "P, else UB" is the angel
  choosing a proof of P. This is the vocabulary of CCR, CRIS, DimSum
  and the refinement calculus.
- Failure (decision 5) fits in the same way: another event with no
  answer, read as angelic, reported apart.

What does not carry over, to be said explicitly in Part I:

- *OOM.* The dual move would make OOM the empty demonic choice of the
  target, which is `Stuck`. OOM is a distinct outcome with the earlier
  events preserved (decision 16), and no-behaviour states are
  unreachable (decision 3). OOM stays a rule of its own.
- *Time travel.* An angelic choice with at least one alternative
  commutes backwards across an earlier event; for the empty one that
  commutation is "UB travels back", which is not allowed across
  visible events (decision 15). UB does not inherit that law.
- A case in which the two readings differ is noted in `WSim.v`: a
  target that waits for an answer, not a tree. It is described there
  as of no use; whether it matters for Vellvm was not examined.

In the realization nothing changes: the relation keeps its separate
predicate for UB, with which the reference definition `tref` is
stated, and `wsim_cut_ang` is the bridge. Folding the predicate into
the angelic one would refactor a proved library for no gain in what
can be proved.

### O3. UB and earlier events ("time travel")

| Option | State |
|---|---|
| a. Events before the UB point are preserved | `wsim` [code]; CompCert; CRIS |
| b. UB moves back across events known to return | `refinement-design.md` §3; interface automata move errors back to the last input |
| c. UB moves back across any event | the old Vellvm's `contains_UB`, from memory |

**Decided (decision 15, 2026-12-16): a**, with an extension of the
kind of b planned.

- UB moves back across three kinds of "earlier", of which only the
  third was in question:
  1. the source's own demonic choices (if some choice reaches UB, the
     source is undefined there): in `wsim` [code], standard;
  2. silent steps, which at the model level are all the memory, local
     and global operations: in `wsim` [code]. This is what a pass
     needs to hoist a trapping operation above a store;
  3. visible events, which at the observational level are external
     calls and output: **no**.
- *Output before UB is preserved* (Steve: definitely). In the model an
  output event always returns, but in LLVM output is an ordinary call
  not known to return, and LLVM keeps it.
- *Option c is unsound* in the existential form remembered:
  `x = getchar(); if x == 'q' then UB` would be undefined outright.
- *LLVM's practice, from memory:* instructions before `unreachable`
  are removed, and operations that may be UB are speculated, only past
  instructions "guaranteed to transfer execution to their successor".
  An unknown call is not one (it may exit, abort, loop or unwind); a
  call that is `willreturn` and `nounwind` is. C++ permits full time
  travel; recent C says observable behaviour before UB is preserved.
- *The planned extension* (with Q18): UB also moves back across a call
  marked `willreturn` and `nounwind`, when UB follows for every
  answer. That is the only source of such events at the observational
  level, so the specification needs no parameter: it names them. The
  right criterion is "known to return, and not required to be
  preserved": a `volatile` access, if ever added, returns and is not
  crossed.
- *Where a parameter does appear:* in the generic `wsim` of the ctrees
  library, which cannot mention `willreturn` and would take a
  predicate on events next to those for UB and OOM; and in open
  refinements at the denotation level, where memory events are visible
  and a relation may declare which it lets UB cross. Nothing is added
  to `wsim` until the extension is taken up.
- The relation must be able to see the attributes of a call: C30.

### O4. How OOM enters

| Option | Source |
|---|---|
| a. A cut on the target side: the target may ask OOM anywhere | `wsim` [code]; Beck et al. 2024 |
| b. Every behaviour set is closed under "stop here" | CRIS's `Abort` |
| c. Passes proved in the infinite model, composed with finite-refines-infinite | `vellvm-optimization.md` |
| d. Insensitivity to deadlock | how Chappe 2026 reads Beck et al. |

**Decided (decision 16, 2026-12-16): a and c together, as part of the
statement.**

- *What OOM means (Q7).* The target may stop with OOM at any point,
  and everything it did before stopping must still match the source.
  - "At any point", not only at an allocation: in the finite model OOM
    also arises when an integer does not fit a pointer-sized value,
    and a real machine can exhaust its stack at any call. `wsim`
    already matches a target OOM event with anything [code].
  - The events before it are preserved. There is no time travel for
    OOM, and none is needed, since the target may always stop earlier.
  - OOM is its own outcome: not UB, not silence, not divergence, not
    no behaviour. A target may not replace it by a quiet halt.
- *The source never runs out (Q8).* **The meaning of a program is its
  behaviour in the infinite model. A target is correct if its
  finite-model behaviours refine that meaning, with OOM allowed at any
  point.** Passes are proved from the infinite model to itself, where
  there is no OOM, and composed with one finite-refines-infinite step
  at the end (Beck et al. 2024; `vellvm-optimization.md`). Not
  re-checked: that the infinite model as coded never raises OOM.
- *Rejected: source OOM as a cut like UB.* Once the source can run
  out, the target could do anything (print garbage), and if OOM may
  happen at any allocation every allocating program is refined by
  anything. *Rejected: both sides finite, no cut.* Removing an
  allocation is then not a refinement: the source, with memory full,
  can only stop, and the target goes on.

Consequences:

- Observational refinement is heterogeneous in general: a finite-model
  target against an infinite-model source, through the relations
  between the values of the two models (`Theory/I2F`). It is a
  preorder within the infinite model; composing with the final step
  needs transitivity across event signatures (C11).
- The decisions about the boundary carry over. Addresses are equal as
  integers, and the source's allocator, whose choices are existential,
  takes the address the target took. A snapshot from the environment
  holds only values of the finite model, so it lifts to the source.
- There is no finite source: nobody proves that a finite-model target
  refines a finite-model source, and nothing needs it.

Known limits, recorded with the decision:

- *The compiler that always runs out.* A target that stops with OOM at
  once refines every program. Deadlock-freedom does not exclude it.
  Excluding it needs resource bounds (CompCert got them only through
  separate work on stack usage). Not attempted.
- ~~`malloc` never returns null.~~ Withdrawn by decision 25, below.

**Placement may always fail (decision 25, 2026-12-16).** What the code
does [code], found in consolidation and adopted:

- An allocation asks the model where to put the block: a demonic
  choice between an address that is free and suitable, and "nowhere"
  (`place_ok` in `Semantics/Handlers/Memory.v`: "failing is always
  allowed, whatever the memory").
- Placed nowhere, an `alloca` ends the run with OOM, and `malloc`
  returns null and the program carries on
  (`Semantics/Implementations/Memory.v`).
- This is so on both models. On the infinite model an address is
  always available as well; on the finite model, with memory full,
  "nowhere" is the only outcome.

What follows:

- *`malloc` may return null*, as in the C library. There is no
  departure. A finite run in which `malloc` returns null is matched by
  the run of the source that makes the same choice.
- *Removing an unused `malloc` is a refinement:* the source has the
  run in which the block is placed nowhere and takes no address (O10,
  decision 26). Folding the
  comparison of an otherwise unused `malloc` with null to "not null"
  is a refinement for the same reason.
- *"The source never runs out" (decision 16) is to be read as "the
  source is never forced to".* The infinite model does have runs that
  end in OOM, at any `alloca`, by the choice of "nowhere". They do no
  harm: they are additional behaviours of the source, which a target
  need not have, and a target may stop with OOM at any point anyway.
  What matters for the argument of decision 16 holds: the source
  always has a run in which the allocation succeeds.
- The rule for `Stuck` (decision 2) is met by this choice: "nowhere"
  is always an accepted candidate.
- *Unchecked use of a `malloc` result is undefined* (decision 27).
  Since `malloc` may always return null, a program that accesses the
  result without testing it has a run with UB at the access, and
  refinement requires nothing of the target from that point:
  `p = malloc(8); store 1, p; print "hello"` is refined by a program
  that prints anything. What came before the access stands. This is C's
  rule (a failed `malloc` followed by a dereference is undefined) taken
  with "may fail at any time". Kept as a pragmatic choice (Steve): the
  subject is a semantics for LLVM IR, and C's `malloc` is somewhat out
  of scope. The alternatives were to end the run with OOM, as for
  `alloca` (a program that checks and recovers is then not described),
  or to return null only when memory is exhausted (a finite run that
  returns null then has no matching run of the source).
- For Part I: OOM is an ending on both machines, and it is wrong to
  say that on the reference machine an allocation never fails.

### O5. How angels are represented

| Option | State |
|---|---|
| a. Events, with predicates given to the relation | `wsim` [code]; no cost; one tree can be read with different angels |
| b. A sum of choice signatures | ctrees PR #43 (`ADSim.v`); `sbisim` misreads angels as demons |
| c. A constructor | not written; every structural definition gains a case |
| d. Late binding written into the memory model, no angel in the tree | `provenance.md` §6.6, as the executable scheduler |

Restriction from DimSum (and its follow-up): no angelic choice on a
step with a visible event.

**Decided (decision 18, 2026-12-16): a.**

- *Where angels occur.* `inttoptr` in the program (a choice among the
  exposed provenances); a pointer that came in across the boundary,
  reconstructed at its use (decision 14); possibly later the bound for
  `mustprogress` (O12).
- *Why events and predicates.* No change to the ctrees library; one
  tree can be read with or without angels; and it is compatible with
  `sbisim`, which treats the event as visible and is therefore finer.
  Angels on branching nodes would be read by `sbisim` as demonic. A
  constructor would be a convenience of the library, later.
- *Discipline.* An angelic event is never observable, carries no
  observable data, and never coincides with a visible step.
- *Never empty, except for UB and failure.* The angelic choice of
  `inttoptr` can always take "no provenance"; UB then arises at the
  access, through the UB event.
- *Levels.* Angels survive to the model level. The executable level
  resolves them, by late binding (`provenance.md` §6.6), with a
  theorem that the interpreter refines the model. Known inexactness:
  for `inbounds` several candidates can fit one address, so the
  interpreter narrows a set of candidates and does not bind at first
  use.

**The meaning of an angelic choice** is fixed with the reference
definition: O11.

### O6. Divergence

| Option | State |
|---|---|
| a. A `Step` on every cycle (`iterS`, `mrecS`) and after every handled event (`stepping`) | [code] |
| b. `Step` on cycles only; handlers silent | `refinement-design.md` §4; needs the interpretation theorem redone |
| c. Progress flags in the simulation, no `Step` in trees | FreeSim, CRIS; needs divergence by `Guard` to be a behaviour, which contradicts the starting point that `Guard^ω` is no behaviour |

Related: Chappe 2026 gives a simulation (µdiv) that is complete for
divergence-sensitive weak simulation, with a library instantiated on
ctrees.

**`wsim` and Chappe's family (decision 22, 2026-12-16).** `wsim` stays
the proof method. Read for this: the paper's introduction, §2, §4, §5,
the related-work discussion and §8 (not §3, §6, §7 in detail), and the
header and statements of `WSim.v`. The two simulation games were not
compared clause by clause.

| | Chappe's family | `wsim` |
|---|---|---|
| Divergence | complete for divergence-sensitive weak simulation | sensitive; completeness not known |
| Parameters | delay, freeze, lock: twelve notions, strong to weak | one notion |
| Labels | the same label on both sides | a relation on labels |
| UB | encoded in the transition system: a state with every transition | a cut on events of the source |
| OOM | not treated; notes that some models use insensitivity to deadlock for it, citing Beck et al. | a cut on events of the target |
| Angels | out of scope ("does not fit into standard LTSs"); named as a strength of FreeSim | built in |
| Transitivity | for every setting of the parameters (Theorem 4.6) | for equal event types only |
| Congruences | bind (Theorem 5.1), `iterS` as a corollary | bind, `Br`, `iterS`, `mrecS`, `interp`, `interp_state`, `translate`, `catch` |
| Transitions of ctrees | one per event and answer | the split into ask and receive, as in the library now |

Why not rebase on the family:

- *Angels* are needed (decision 18) and are outside its framework.
  This is the decisive point.
- *Relations on labels* are needed for poison refinement on calls and
  for the finite model against the infinite one. They would have to be
  added, or encoded by saturating the transitions of the source.
- *The theorems for interpretation* (`interp`, `mrecS`), on which the
  stack depends, are not in the paper.
- *The instance on ctrees* predates the split into ask and receive.

Why it matters less than it did: the specification is stated on
behaviours (decision 18), and a simulation is a proof method that must
be sound. Completeness is useful and is not what a user trusts.

What to take from the paper:

- *A comparison lemma* (C38): with no angels, no cuts and equal
  labels, `wsim` implies Chappe's simulation, or coincides with it.
  One direction anchors `wsim` to the classical notion; the other
  would give completeness.
- *Up-to techniques* as needed, in particular the restricted forms of
  up-to transitivity (unrestricted, it is unsound for the weak
  notions).
- *The design note* that sensitivity to deadlock is unnecessary when
  the transition system has no stuck state, which is the position of
  decision 3.

*Yannick's question* (meeting notes of 2026-10-08): does Chappe's
refinement respect strong bisimilarity? As read in the paper, yes at
top level: strong simulation implies every weaker member of the family
(Lemma 4.1) and every member is transitive (Theorem 4.6), so strongly
bisimilar trees can be substituted on either side. The paper's
restriction is on transitivity inside a coinductive proof. To be
confirmed with Yannick. For `wsim`: strong simulation on the side of
the target is proved (P4); on the side of the source it is not yet
stated (P5, C12).

### O7. Where the internal refinements live

| Option | Source |
|---|---|
| a. One relation per layer of the stack, each implying the next | Yoon 2023 (levels L0 to L6); `refinement-design.md` §4 |
| b. One simulation before interpretation, on pairs of a state and a tree, with rules that interpret state events | CRIS `isim` |
| c. Interpret the state of each body, leave calls in the tree carrying the state, relate those | [code]: `interp_cfg`, `callS`, `CallInterp.v` |
| d. A stateful relation on uninterpreted trees with ghost states | `vellvm-optimization.md`, option A |

**The standard function-level refinement (decision 28, 2026-12-16).**
The form is c.

*What it is for.* A pass that rewrites `f` in `[f, g]` needs two
things of the relation it uses between function bodies: every function
is related to itself (*reflexivity*, so that `g` may be left alone),
and related tables of functions give observationally refined programs
(*adequacy*). Passes then compose as observational refinements of
whole programs, `[f, g]`, `[f', g]`, `[f', g']`, whatever relation
each used. So the case for one standard relation is economy:
reflexivity, which is the monotonicity of the whole semantics, and
adequacy are proved once. Transitivity of the function-level relation
matters only when linking happens after leaving LLVM IR, as in
CompCertO; it is not required now. (D22 as first written claimed more.)

*The form.* [code] A body can be run with its state interpreted while
its internal calls stay in the tree as events carrying the state at
the call (`callS FusedS CallE`; the state is the memory, the frame and
stack of locals, the globals). `interp_mcfg_denote_mcfg` says that
tying the knot over such bodies is the model, and `wsim_mrecS`
(ctrees, `Interp/WSimRec.v`) that bodies related whenever calls are
related give related knots. The standard relation is `wsim` on such
bodies, with a relation on the call events: the *convention*.

*The convention* has a relational part and a unary part.

- *Shared and private.* At an internal call a block is shared if it is
  exposed, or reachable from the arguments or from shared memory.
  Passing a pointer to an internal function does not expose: the
  callee uses it with its provenance. So shared is wider than exposed.
  What is shared is a parameter; until the provenance model is fixed
  it is everything.
- *The relational part.* A partial bijection between the allocation
  ids of the source and of the target, covering the shared blocks and
  growing as shared blocks are allocated. Corresponding blocks have
  equal addresses and contents related by `⊑`. Two pointers are
  related when their addresses are equal and their provenances
  correspond under the bijection. Arguments and returned values are
  related by `⊑` over this. Private memory and locals are not related
  by the convention at all.
- *The frame part,* on each side separately: a call does not change
  the caller's locals or its private blocks. This is needed even when
  the memories are equal: forwarding a store across a call needs that
  the source's callee did not overwrite the block. It is a theorem
  about the semantics, not an assumption (a callee cannot reach a
  block without a provenance it was never given), and proving it is
  part of reflexivity; it depends on C19.
- *Direction,* as in decision 24: the target may share more than the
  source, never less.
- *At a return* the convention holds again, for a bijection that
  extends the one at the call.

*Why a bijection on ids is enough* (Steve's suggestion), with no
mapping of addresses and no offsets. CompCert's injections map a block
to a block and an offset because its passes merge blocks and its
addresses are abstract. Here the source's placement is a demonic
choice and the source answers the target's move, so the source can
take the target's address; and no program observes an id, so the two
sides need only agree up to renaming. Private blocks stay out of the
convention: `mem2reg` (a private block against a register) and the
splitting of an alloca (one block against several) are invariants of
the pass inside a body.

*What it does not do alone.* A source-only block has an address, and
the target may later place a shared block there; the source cannot
answer. This is the limit of O10. With blocks that have no address
until it is observed (decision 26) it goes: the invariant is that
every source block with an address corresponds to a target block at
that address; source-only blocks are the addressless ones, and
target-only blocks (a spill slot) do no harm. So `mem2reg` needs both
this convention and that memory model (decision 29).

*Ids chosen nondeterministically* were considered and do not help: the
target may pick, as fresh on its side, an id the source gave to a
source-only block, and all the target's choices are to be matched. A
bijection is needed either way, so the bump counter stays. Its cost is
in reflexivity: the semantics must be invariant under renaming of ids
(C44; not checked in the code).

*The relation on tables of functions (decision 31, 2026-12-16).*

What the code does [code]: at startup every function, declared or
defined, gets an address by an `alloca` of a pointer-sized block
(`allocate_declaration`); the table maps integer addresses to bodies;
a call looks up the address of the callee value (`lookup_defn`), an
internal call if found and an external call if not. Provenance is not
consulted. So a function's block is an ordinary writable stack block,
and a pointer made from a guessed integer can call any function.

- *A relation on tables is a relation on calls.* `wsim_mrecS` takes a
  relation between the call events of the two sides (its statement was
  read, not its proof). The relation on tables is the choice of a
  relation `R` on calls such that two calls related by `R` reach
  bodies related by `wsim`, with `R` again at their nested calls. The
  standard convention is one such `R`. In general `R` differs by
  function:

  | Function | Relation at its calls | What a pass may do |
  |---|---|---|
  | shared: exported, or its address has escaped | the standard convention, fixed | rewrite the body |
  | private: internal linkage, address never escapes | chosen by the pass | change the signature (dead-argument elimination), specialize, inline and delete |
  | source only | none; never called in the target | removal after inlining, or as dead |
  | target only | none | outlined or cloned code |

- *Calls through a function pointer* need nothing more: related
  pointers reach corresponding functions, and whether the function is
  shared or private says which relation applies.
- *Reflexivity* is proved once, for the standard convention. A pass
  that picks its own relation for a private function has rewritten
  that function and its call sites, and proves those.
- *Functions are found by identity, not by address.* A function has a
  block of its own kind: not readable, not writable, never freed. The
  table is keyed by allocation id; a call needs a pointer whose
  provenance is the function's block, and anything else is UB. A
  function's address is unrealized until it is observed, as for any
  block, and comparing function pointers follows decision 30. A
  pointer made by `inttoptr` can call only an exposed function, by the
  usual angelic choice. This removes the obstacle to deleting a
  source-only function (the address it would occupy) and the two
  oddities above. C45.
- *Modules.* The simulation of two modules starts from a bijection
  that pairs the exported functions, the exported globals and the
  entry point. Private globals are unrelated, as private functions
  are, so a pass may remove or change them. "Exported" is defined by
  linkage, which therefore needs a meaning in the model (the syntax
  has it; what the semantics keeps of it was not checked). C46.
- *Linking* is the union of tables and preserves the relation, since
  each function is related against any related table. Left aside:
  whether treating another module as external soundly approximates
  linking with it; with callbacks out of scope (decision 20) it has
  little content.

*Unary facts from program analyses (decision 32, 2026-12-16).*

What exists [code]: `Eq/HasPost.v` in ctrees has `t ⤳ Q`, every value
`t` returns satisfies `Q`, with rules for bind and for loops and a
lemma that uses a postcondition to relate two programs with a common
prefix (`sbisim_post_bind`). No rule for the recursive knot; no lemma
that combines it with `wsim`. A run that reaches UB returns nothing,
so a postcondition is valid up to UB with no further definition.
Vellvm gives `llvm.assume`, `noundef`, `nonnull` and `!range` a
semantics: a violation is UB.

- *Route 1: facts written into the program,* as an attribute, as
  metadata, or as an `assume`. This is how LLVM mostly works: one pass
  infers, later passes read. Writing the fact is a pass; it makes the
  target less defined, so it is a refinement exactly when the source
  never violates the fact, and that is the one unary theorem. Using
  the fact needs no analysis: where it fails the source has UB and the
  simulation is over. This is the route for facts that cross a
  function boundary; the attributes of a shared function are its unary
  specification. It is why attributes need a semantics (decision 23):
  one without a semantics cannot be used so, and by decision 17 may
  not be added.
- *Route 2: facts used inside one proof,* after CompCert: the analysis
  is proved once to give an invariant of the source alone, and the
  simulation is proved only for source states that satisfy it. Needed:
  - a conjunction rule: from `wsim` of the target by the source and a
    postcondition `Q` of the source, `wsim` with the return relation
    strengthened by `Q`. Expected to hold; not stated, not proved;
  - a rule for postconditions through the knot, from a unary
    specification of each function. The standard one is the frame
    condition of decision 28 with what the attributes say; a private
    function may have a stronger one, as it may have its own relation
    on calls (decision 31);
  - a standard form for the result of an analysis: a map from program
    points to predicates on the state, with a proof that it is an
    invariant. A verified analysis and an unverified one with a
    checker both give that.
- *The judgement* is the library's postcondition on state-interpreted
  bodies. Facts are stated up to poison: "`%x` is 5" means 5 or
  poison, and replacing `%x` by 5 is a refinement because the target
  is more defined.
- *Not unary.* Liveness and redundancy are properties of two runs:
  "`%x` is dead" says that the rest of the program behaves the same
  whatever `%x` holds. Such a result is not a hypothesis of the
  simulation; it is the shape of the pass's relational invariant ("the
  states agree except on dead variables"), and its correctness is part
  of the simulation proof. D23 does not cover it.

(Pointer comparisons on addressless blocks: decided, decision 30, O10;
it adds the clause that the source's recorded disequalities on a
shared block are implied by the target's.)

### O8. External calls

| Question | Options |
|---|---|
| What a call sees | a lens on the state, `ExternalCallE O` [code]: `no_obs`, `full_obs`; or nothing, with external functions modelled as code (CRIS) |
| Matching two calls | one relation `OBS`; or a relation on answers that depends on the question (CRIS call rule, CompCertO conventions) |
| Assumptions on the callee | a guard in the semantics (UB on a bad answer); cannot be put in the relation, because every answer of the target must be matched |
| Non-return | an explicit answer; or a `Hang` behaviour at every call (CRIS); `willreturn` removes it |
| Coarser observations | compose lenses; "fine implies coarse" by interpretation (P19) |

**What a call observes (decision 7, 2026-12-16).** The observation at
an external call is the *exposed memory*, tracked by the mechanism of
the provenance model (`provenance.md`): exposure is a flag on each
allocation, set by `ptrtoint` and by passing a pointer to an external
call.

- *Why one mechanism.* Exposure and "public" have the same granularity
  (an allocation) and the same lifetime (permanent, growing). An
  unknown callee is code that may itself do `ptrtoint`, so LLVM
  already treats an escaped pointer as possibly exposed; LangRef's
  capture table and the `captures(...)` attribute use one vocabulary
  for both. And the exposed set is part of the memory state, so the
  observation is a function of the current state (a lens, the shape of
  `ExtObs`), not of the history of the run.
- *The observation at a call* is the exposed blocks, together with
  what the arguments reach, closed under the pointers stored in the
  bytes so reached. Sequentially it is enough to close at the call,
  since the environment runs only during calls.
- *After the call* the blocks the arguments reach are exposed for
  good, except through arguments marked `captures(none)`, which the
  callee may use during the call and not keep.
- *Globals* with external linkage start exposed; internal ones are
  private until their address escapes.
- *Out parameters work.* The caller's `alloca` is reachable from the
  argument, the callee may write it, and it stays exposed afterwards
  (the callee may have kept the pointer). Store forwarding across the
  call and promotion by `mem2reg` are not justified for that slot,
  which is what LLVM does for an escaped address. A block the callee
  allocates and returns arrives as a new exposed block.
- *The guard on answers* is then: unexposed blocks are unchanged. A
  violation is UB (decision 8). With decision 14 there is no check on
  the pointers in an answer: they carry no provenance.
- *Until the provenance model is fixed* (C19) `inttoptr` gives a
  wildcard provenance, every block is in effect exposed, and the
  observation is the whole memory.

Left open by decision 7 and settled since:

- *When the two sides expose different things:* decision 24, below.
- *Pointers of the two observations:* addresses equal, no provenance
  (decisions 13 and 14, below). Values and bytes: decision 8, below.
- *The state when the program exits* is not observed (decision 10).
- *Callbacks are out of scope (decision 20).* An external function
  does not call back into the module: it answers with a snapshot and
  nothing else. So `qsort` with a comparator from the module, a thread
  started on a function of the module, and a signal handler are not
  described. A callback is a nested interaction, a protocol and not a
  field of the answer; it comes with the step-by-step form of the
  boundary sketched for concurrency, or with CRIS's reading of the
  context as code. Until then: the model does not detect a callback
  (the environment is simply never given that behaviour), so a result
  about a program says nothing about runs in which one happens. A
  function pointer of the module that escapes to an external call is
  the sign that one may.

**What a call answers (decision 8, 2026-12-16): the snapshot.**

- *Matching two calls.* Same callee and type; arguments related by
  poison refinement `⊑` (the target at least as defined as the
  source); the observed memory related bytewise by `⊑`.
- *The answer* is a snapshot: how the call ends (a returned value, or
  an unwind with its value) and the new contents of the memory the
  callee may write. That memory is the observed memory less what an
  attribute protects (`readonly` and the like, once they have a
  semantics). A freed block is absent from the snapshot; a block the
  callee allocated is present.
- *Matching two answers.* Equality: the source receives the same
  snapshot as the target.
- *Putting it back.* Each side merges the snapshot into its own state.
  A snapshot that changes something that side does not expose as
  writable, or that breaks the guard above, is UB on that side (Q17).
- *No assumption on the environment.* In the model any snapshot can
  answer any question, so the source can always be given the target's.
  If the callee is LLVM code that would have returned poison on a less
  defined input, the model's source is more defined than reality,
  which is conservative.

Examples that fixed the choice:

| Example | With the snapshot |
|---|---|
| A `readonly` callee; a slot holds poison in the source and 5 in the target | the slot is not in the snapshot; each side keeps its own |
| `x = getchar(); print(x)` against `print(0)` | the same character on both sides; not a refinement |
| The callee may write; slot poison in the source, 5 in the target; the callee leaves it alone | the source ends with 5 where reality has poison: more defined than reality, so sound, at a loss of precision no pass is known to need |

Candidates rejected:

| Candidate | Why |
|---|---|
| The whole observed memory as the answer, with `readonly` as a guard on it | unchanged and rewritten cannot be told apart: in the first example the guard fires in the source, and UB there accepts any target |
| Answers related by `⊑`, the source choosing its answer | the source may choose poison for `getchar`, and `print(0)` is accepted |
| Answers related by `⊑`, for every related source answer (the shape of the clause of `wsim`) | sound, but `p ⊑ p` then needs the semantics to be monotone in `⊑`, and it assumes the environment is |
| An action (value, writes, frees, new blocks) with equality | sound and more precise (the third example is exact). The order of writes need not be canonical, since the two sides are always handed the same action. Not needed sequentially; **kept as the generalization** below |

Consequences and limits:

- *Direction of exposure.* The guard runs on both sides. A snapshot
  accepted in the source and rejected in the target gives the target
  UB the source lacks. So a target that exposes more than the source
  can be a refinement, and one that exposes less is not (decision
  24, below).
- *Monotonicity* of the semantics in `⊑` is still wanted, as the
  congruence property of open refinements (a pass that makes a value
  more defined and leaves the rest alone). It is no longer part of
  reflexivity.
- *Internal calls need none of this.* For an open refinement the two
  sides call related code, not one environment; the tool is a relation
  on states that holds again on return, with the private part
  unchanged (CCR and CRIS: the invariant at calls; CompCertO:
  conventions), which `callS` returning the state supports. The two
  meet in one lemma: the relation is stable under merging one snapshot
  into two related states.
- *What a snapshot does not record.* The callee's reads (so
  `readnone`, `writeonly` and `memory(...)` cannot be checked on an
  external callee, and nothing can be said about races); the
  floating-point environment (LLVM assumes the default outside
  `strictfp`); callbacks (Q20). Address space the callee uses
  privately needs no record: the model's allocator is demonic over the
  free addresses, and fewer of them is fewer choices, or OOM.
- *The generalization, for concurrency.* A call is then not atomic:
  a call event, steps of the environment interleaved with the
  program's, a return event. Each step carries an action: a list of
  memory operations applied by the memory handler, equal on both
  sides. Locks, thread creation and joins are steps of that protocol.
  The abstract form: the observation instance gives a type of answers
  and a function applying one to a state (a new state or UB), with two
  laws: applying one answer to states related by `⊑` gives states
  related by `⊑`; an answer rejected in the target is rejected in the
  source.

**Provenance at the boundary (decision 13, 2026-12-16).** In two
matching observations addresses are equal, and the identities of
allocations are erased. Steve's reason: an external call is truly
external. It cannot know LLVM's provenance information.

- Addresses must be equal because every pointer that crosses the
  boundary points into an exposed block, whose address the environment
  can observe as an integer. An injection on addresses has no place in
  the observational notion.
- Identities cannot be compared by equality: any pass that removes or
  reorders an allocation shifts them.

**Decided (decision 14):** provenance is erased from all data that
passes through the boundary, and its reconstruction is treated as
`inttoptr` is treated internally. Worked through, as analysis:

- *Outwards.* Arguments and observed memory are presented as bytes and
  addresses. Passing a pointer exposes what it reaches (C20), as
  `ptrtoint` would.
- *Inwards.* A pointer in the returned value or in the snapshot has no
  provenance. The program's use of it reconstructs one as `inttoptr`
  does: a choice, angelic, among the exposed provenances. A block the
  callee allocated arrives exposed, so it can be chosen.
- *The guard gets smaller.* "Every pointer in the answer is exposed or
  fresh" is no longer a check on the answer: a returned pointer into
  an unexposed block cannot be given that block's provenance, and an
  access through it is UB at the access. The guard that remains is on
  writes: only to exposed, writable, live memory.
- *Equality of snapshots becomes unproblematic:* a snapshot contains
  no identities.
- *The price.* A pointer that the program stored in writable exposed
  memory comes back from any external call without its precise
  provenance. That is sound (the block it pointed to is exposed, by
  closure, so it can be chosen again; and the choice being angelic
  makes the source more defined, which is conservative). It loses
  nothing an optimizer could use, since the callee might have
  overwritten the slot. Memory protected by `readonly` is not in the
  snapshot and keeps its provenance.
- *Attributes that give provenance back* (`noalias` on a return, as
  for an allocator: a fresh provenance) apply at the call site, like
  the attributes that create poison there.
- *The observation is then not a lens in the strict sense:* getting
  and putting back loses provenance. The laws asked of `ExtObs` have
  to allow that (C8).
- *Angels.* Reconstruction is an angelic choice made on behalf of the
  environment's data, so the treatment of angels (Q13) matters at the
  boundary and not only for `inttoptr` in the program.
- Internal calls erase nothing.

**When the two sides expose different things (decision 24,
2026-12-16).**

*The rule for matching two questions is directional:* every block
observed in the source is observed in the target, at the same address,
with related bytes; the target may observe more.

| Case | Verdict | Reason |
|---|---|---|
| The target exposes more | accepted | an environment that touches the extra block is within its rights in the target; in the source the same action is UB, and nothing is required |
| The target exposes less | rejected | the source's environment may read or write a block that the target treats as private |

- Comparing only the blocks that both sides observe would be unsound
  in the second case. The model does not record what the environment
  reads; a target could keep a block private, the real environment
  could still read it, and its answer could be one that the
  environment of the source never gives.
- This is the direction already found for bad snapshots (decision 8).
- *Passes must not reduce exposure.* Deleting a `ptrtoint` is not a
  refinement. The RFC says the same (`provenance.md` §3: "not allowed:
  deleting an unused `ptrtoint`"). The reason: the address can be had
  without exposing, by `ptrtoaddr` or a comparison, and then
  `inttoptr` of it is defined in the source, where the dead `ptrtoint`
  exposed the block, and UB in the target. Address nondeterminism does
  not help, since the program holds the real address.

*A correction.* Earlier entries of this file and the first draft of
Part I said that LLVM deletes a dead `ptrtoint` and justifies it by
the nondeterminism of addresses. The RFC allows only the narrow case
below. LLVM does delete it, and that is a bug by the RFC: see the
experiment.

*The one legitimate case, open.* For a block whose address is never
observed by any means, eliding its exposure is sound in principle: in
a run where the environment or the program reaches the block by a
guess, the source has another run, with the block elsewhere, in which
the guess is UB. The definition does not accept it, and a simulation
that proceeds step by step cannot prove it: the source would have to
place the block knowing whether a later snapshot will hit it (place it
elsewhere) and whether the target will later expose it (place it at
the target's address). This is the obstacle of allocation removal
(O10). Late realization does not obviously remove it, since `ptrtoint`
fixes the address. Twin allocation (Lee et al. 2018) was designed for
the argument from a guessed address. The RFC calls the elision
"somewhat problematic" in finite memory. Left with C28.

*The second flag is dropped.* A flag "escaped to the environment",
apart from "exposed by `ptrtoint`", was floated with decision 7.
Integers carry no provenance, so once a block is exposed any integer
handed to the environment may be its address: an exposed block must be
taken to be reachable by the environment.

*Experiment, 2026-12-16.* `opt -O2`, Homebrew LLVM 23.1.6, on five
functions. Which pass does what was not examined; `ptrtoint` is not
marked as having a side effect, so ordinary dead-code elimination
removes it.

```llvm
define i64 @dead_plus_addr() {
  %p = alloca i64
  store i64 1, ptr %p
  %d = ptrtoint ptr %p to i64      ; dead, but exposes %p
  %a = ptrtoaddr ptr %p to i64     ; the address, without exposing
  %q = inttoptr i64 %a to ptr
  store i64 2, ptr %q
  %v = load i64, ptr %p
  ret i64 %v
}
```

By the RFC as summarized in `provenance.md` this returns 2. After
`-O2` the `ptrtoint` is gone and the function returns the constant 1;
the store through `%q` is kept and taken not to alias `%p`.

| Function | After `-O2` | Against the RFC |
|---|---|---|
| `dead_plus_addr`, above | returns 1 | **differs**: 2 expected |
| a dead `ptrtoint`, an unknown call, a load | `ptrtoint` and alloca removed; returns 1 | agrees, as the elision for an address never observed |
| `ptrtoaddr` then `inttoptr`, no `ptrtoint` | returns 1 | agrees: the store is UB |
| the address passed to an unknown function by `ptrtoaddr` | the load folded to 1 | agrees: the block is not exposed |
| the address passed by `ptrtoint` | store and load kept | agrees: the block is exposed |

- The last two rows are the distinction decision 7 relies on: LLVM
  already treats `ptrtoaddr` as not exposing and `ptrtoint` as
  exposing, at an external call.
- The reading "2 expected" rests on the RFC's rules as the notes
  summarize them; the RFC is a proposal, and its treatment of
  `inttoptr` and `ptrtoint` was still open in the working-group notes.
- A Vellvm that follows the RFC reports the first transformation as
  not a refinement. That is the definition doing its work, and a case
  to raise upstream. In testing against `clang -O2` it will appear as
  a mismatch that is LLVM's.
- The five functions are in section 12 of this file.

**Poison at the boundary.** Three routes:

| Route | Examples | Introduced by |
|---|---|---|
| Out of the program | poison arguments; uninitialized and padding bytes in exposed memory | the program; covered by `⊑` on calls |
| At the call site, from a defined answer | return attributes `range`, `nonnull`, `align`, `nofpclass`; `!range` metadata; fast-math flags on the call. `noundef` goes the other way: poison becomes UB | the semantics, after the answer, the same on both sides |
| In the answer | bytes of a block the callee allocated and did not write | the environment; part of the snapshot |

`volatile` is not a source of poison (from memory of LangRef). It makes
an access observable: a volatile load reads what the device provides,
like a small external call. Vellvm parses `volatile` and gives it no
semantics [code], so a pass that deletes a volatile access is a
refinement today. **Left out for now** (decision 9): `volatile` is not
treated in this version, and this is a known gap.

**Unknown intrinsics (decision 9).** A call to an intrinsic Vellvm
does not know is an unsupported-feature failure, not an external call.
As the code stands [code]:

- `is_intrinsic` (`Semantics/IntrinsicsDefinitions.v`) means *known*:
  the name is `llvm.` followed by an entry of `intrinsic_table`
  (allowing for the type suffix of an overloaded intrinsic), or it is
  `malloc` or `free`.
- A declaration `@llvm.foo` that is not in the table is therefore
  treated as an ordinary external function: `allocate_declaration`
  (`Semantics/TopLevel.v`) gives it an address, and a call to it
  becomes an `ExternalCall`. `handle_intrinsics` also passes an
  unknown `Intrinsic` event through unchanged.

A reliable way to identify intrinsics, to be confirmed against
LangRef: the prefix `llvm.` is reserved for intrinsic names, an
intrinsic must be declared, and its address may not be taken, so a use
is always a direct call `call t @llvm.x(...)` and can be recognized
statically by the name. That suggests two predicates: *has an
intrinsic name* (the prefix) and *is known* (the table). Points to
settle when it is done (C24):

- Fail at the call, not at the declaration: a module may declare
  intrinsics it never reaches.
- Intrinsics that are no-ops for the semantics (debug and annotation
  intrinsics, `llvm.donothing` and the like) must be in the table, or
  programs that run today will fail. The test suite will show which.
- `malloc` and `free` are recognized by name without the prefix. They
  are library functions, not intrinsics, and stay as they are; a
  module that defines its own `malloc` is a separate question.
- An intrinsic name whose address is taken, or that is defined in the
  module, is ill-formed input.

### O9. Failure

| Option | State |
|---|---|
| a. A visible event, matched exactly | [code] |
| b. A cut on the source side, like UB, still a distinct event | **decided** (decision 5) |
| c. `Stuck` | rejected in discussion: a stuck target refines everything |
| d. Distinguish ill-formed, unsupported, internal invariant | **decided** (decision 6): option i below |

**Does the distinction matter?** For the refinement, no. Once failure
is a source cut, every kind is treated alike, and a site that is
really UB but raises a failure is also treated correctly by the
refinement (it differs from UB only in what the interpreter reports).
It matters for three things outside the relation:

- *What the theorem covers.* `opt p ⊑ p` says nothing from the point
  where `p` fails. To state "provided the source reaches no
  unsupported feature", or to exclude ill-formed sources by a checker
  later, the kinds must be told apart in Rocq.
- *Our own obligations.* An internal-invariant failure ("should not
  happen") ought to be proved unreachable; an unsupported feature is a
  documented gap; ill-formed input is the user's.
- *Diagnostics and testing.* The interpreter's report, and comparison
  with `llubi`, which reports UB where a misclassified site reports a
  failure.

**By the message?** Not as the code stands. `Throw : unit -> FailureE
void`, and `raise msg` is `Throw (print_msg msg)`: the string is
consumed by a printing side effect of the extracted code and is not in
the event. In Rocq all failures are one event. Options:

| Option | Cost |
|---|---|
| i. A kind in the payload: `Throw : fail_kind -> FailureE void`, with `fail_kind` a small enumeration (ill-formed, unsupported, internal, unclassified) | one event, no change to the signatures or to positional matches; `raise` takes a kind; the roughly 200 sites are classified over time, starting as unclassified |
| ii. The message in the payload, kinds by a convention on the text | fragile; strings in events |
| iii. Three events | every signature and positional match changes again |
| iv. No distinction in Rocq; a convention on messages for the interpreter only | free; theorems cannot mention the kinds |

**Decided (decision 6):** i, with the sites classified lazily: every
site starts as unclassified, and sorting them is a to-do item, not
part of the change. Also decided: the failures of `putc` and `puts`
on a wrong number of arguments become UB.

### O10. Removing an allocation

The problem (`memory-model.md`; `vellvm-optimization.md`): with
observable concrete addresses, removing a dead `alloca` frees an
address that a later allocation of the target can take and the source
cannot. For infinite runs no placement of the dead object is
consistent, even in infinite memory.

| Option | State |
|---|---|
| a. Ghost allocations: a third outcome, access is `Stuck` | built, then removed (2026-12-10); did not justify all the passes wanted and forced O1.b. **Kept as an idea** (decision 4): see below |
| b. `alloca` may return poison | `memory-model.md`; LangRef is silent |
| c. Logical blocks, placed when exposed | Kang et al. 2015 |
| d. Twin allocation | Lee et al. 2018 |
| e. Compare finite prefixes and divergence only | |
| f. `mem2reg` out of scope | |

**The problem is about private blocks (decision 11, 2026-12-16).**
`mem2reg`, and the removal of a dead allocation generally, is a goal
for the memory model that follows the provenance fix (C19), not for
this version. How it separates from observational refinement:

- With pointers related by equality, removal fails for two reasons.
  The source's extra block occupies an address that the target's
  demonic allocator may hand out later. And the source would have to
  place the block where the target never allocates, which depends on
  the target's future choices and on future answers of external calls;
  a simulation cannot choose that at the `alloca`. An infinite address
  space does not help.
- The other direction is harmless: a target that uses more address
  space at some moment (inlining hoists an alloca to the caller's
  entry) is matched by the source's choices, and may run out of memory
  at any time.
- In observational refinement only exposed blocks cross the boundary,
  and their addresses are observable, so addresses are equal there
  whatever is decided here (Q19). The statement of observational
  refinement is the same under every option of the table above.
- A promotable alloca is one whose address is never observed. What
  `mem2reg` needs is that such a block takes no address.
- *An unused `malloc` is the same problem* (Steve, 2026-12-16), so the
  same solution should serve both: a heap block whose address is never
  observed takes no address either. Differences to keep in mind when
  it is designed: a heap block is not freed with a frame, so "never
  observed" must hold until the matching `free`, which is removed with
  it; the address of a `malloc` is observed by the comparison with
  null, and `malloc` may return null (decision 25), so that comparison
  is a choice the model has already made at the allocation and not an
  observation of the address; and `malloc` is recognized by name, as a
  library function (O8, "Unknown intrinsics").

The candidate, to be evaluated with the provenance model: **late
realization**. A block gets its address when the address is first
observed (`ptrtoint`, `ptrtoaddr`, a comparison of pointers, escape to
a call). This is the quasi-concrete idea (option c of the table). The
choice is made where it is filtered, so it satisfies the rule for
`Stuck` (decision 2); realization can run out of memory at a cast; and
"exposed" and "has an address" are nearly the same event, so it
overlaps with C19 and C20. Until then (eager addresses, as today) the
passes covered are scalar, control-flow and call-site passes and
inlining, and not `mem2reg`, SROA, or the removal of a dead `alloca`
or `malloc`.

A bounded memory with an unknown bound, and the idea of a region
reserved for removed blocks: see `bounded-memory.md` (a thought
experiment, not part of this design).

**The form the later model should take (decision 26, 2026-12-16).**
Steve asked whether `alloca` elimination could be treated like
`malloc` returning null: a designated pointer that `alloca` may choose
to return for dead code. Where that leads:

- *Why null works for `malloc`.* For an unused `malloc` the source has
  a run in which the block is placed nowhere; it takes no address, and
  the target without the `malloc` matches that run. So removing an
  unused `malloc`, or a `malloc` with its `free`, is a refinement
  today. Null is a value with a semantics of its own: comparing and
  freeing it are defined, accessing it is UB. (The remark under
  decision 25 that "the obstacle that remains is the address" was
  wrong for `malloc`.)
- *Why it does not carry over as it stands.* The designated pointer
  needs a meaning for access.

  | Access to it is | Result |
  |---|---|
  | UB (like null, or poison: option b above) | every program that uses an `alloca` has an undefined run; nobody checks an `alloca` |
  | no behaviour | the ghost allocation as first built: a filter after the choice, ruled out by decisions 2 to 4 |
  | allowed: the block has contents and no address | works |

- *The version that works.* An `alloca` may return a block that can be
  loaded and stored and has no address. What is special is observing
  the address, not access. This covers a dead `alloca` and `mem2reg`
  alike (a promotable alloca is accessed, and its address is never
  observed), and it is a better ghost than the first, which made every
  access special.
- *When the address of such a block is observed,* either there is no
  behaviour (a ghost again: a late filter; made prophetic it is
  pruning, since a handler cannot see the rest of the program), or the
  block is given an address then. The second is late realization.
- *This is Kang et al. 2015, more or less as they proposed it* (Steve),
  with exposure added, and it is the most compatible with LLVM IR, in
  particular with exposure of provenance. Adopted as the direction for
  C28.

*Pointer comparisons: decided (decision 30), after the sketch that
follows.* A pointer into an addressless block is a block and an
offset.

| Comparison | Semantics |
|---|---|
| equality, same block | compare the offsets; no address needed (also when out of bounds: the addresses are equal exactly when the offsets are, modulo the size of the address space) |
| equality with anything else: another block, null, a pointer made from an integer | a demonic choice. *Unequal:* allowed when some placement is consistent with it; the disequality is recorded. *Equal:* allowed when the block can be placed so as to make it true; the block is given that address (both blocks, if both are addressless) |
| ordered, same block, both in bounds | compare the offsets |
| ordered, otherwise | the blocks are realized, then compared. Such a block cannot be removed; LLVM keeps it too |
| `ptrtoaddr`, `ptrtoint`, escape to an external call | realized (the last two also expose) |

- *The record* is a finite set of disequalities between symbolic
  addresses (a block and an offset on one side; the same, or a
  constant, on the other). Realization picks an address that is free,
  aligned and consistent with the record.
  *Decided (Q24, decision 36):* it must also avoid the addresses that
  other blocks held while this one was alive; see "the coexistence
  constraint" at the end of this section, which also changes the
  record in three ways.
- *Every "unequal" is recorded,* including between two distinct live
  blocks, where it is physically forced. This is for dangling
  pointers: a pointer into a freed block that never had an address can
  still be compared and cast, and follows the same rules: its address
  is anything consistent with the record. Without the record of the
  forced answers such a block could later be given an address that
  overlaps a block it coexisted with.
- *The rule for `Stuck`* (decision 2) holds: both answers are filtered
  on the current state. In infinite memory "unequal" is always
  available, since finitely many disequalities do not exhaust the
  addresses.
- *"Equal" stays possible.* On a machine two adjacent allocas do give
  `p+1 == q`, and a backend proof needs the source to have that run.
- *The record keeps runs honest:* a program told `p != x` never later
  sees the two addresses agree as integers.
- *The fold is a refinement.* The target answers false and has no
  alloca; the source answers "unequal", records it, and its block
  never takes an address.
- *The convention of decision 28 gains a clause:* for a shared
  addressless block, the disequalities recorded in the source are
  implied by those of the target, so that the source can follow
  wherever the target later realizes the block.
- *The interpreter needs none of this:* realizing every block at its
  allocation is one resolution of the choices.
- *In finite memory* realization can fail, which is OOM at the point
  of observation and not at the allocation; decision 16 lets the
  target stop anywhere.
- *Considered and not taken:* not recording ("unequal" always allowed,
  realization ignores the past). Every pass stays sound, since
  removing behaviours is a refinement, but the source gets runs no
  machine has, and with them UB that no machine reaches, as with
  unchecked `malloc`.
- *From memory, not re-checked against the source:* LLVM's comment on
  this fold argues that the address of an unescaped alloca cannot be
  guessed, so every guess may be taken to be wrong, provided all the
  comparisons on that alloca are folded together and it does not
  escape. That is the recording argument.

*Could ordered comparisons be recorded too?* (Steve's question, after
decision 30; analysis, no change to the decision.)

- *The general principle* behind the table: the state holds what has
  been observed of the addresses, as a set of constraints; a
  comparison is a demonic choice among the answers that some placement
  consistent with the constraints gives; the answer is added. If the
  constraints are satisfiable, one of the two answers always is (a
  witness placement decides the comparison), so there is no deadlock.
  Realization is the observation that fixes the address. Constraints
  `<` and `<=` fit this as well as `!=` does.
- *What is special about `!=`.* A disequality excludes one address. It
  never confines a block, so in infinite memory "unequal" is always
  available and the source can always follow the target's later
  allocations. An upper bound (`p < x` with `x` at a known address)
  confines the block to a finite region. Then the availability of an
  answer is a packing question, and a target that has removed the
  block and fills that region cannot be followed: the removal is not a
  refinement, in the model and in fact.
- *What recording would buy:* a block whose address is used only in
  ordered comparisons would stay addressless. LLVM does not fold such
  comparisons or remove such blocks (the `order` case above), so no
  pass we know needs it.
- *So:* ordered comparisons across blocks realize, as decided. The
  general principle is the place to extend from if a pass ever needs
  more; lower bounds and orders between two addressless blocks do not
  confine and would be the first candidates.

*The earlier remark and sketch* (Steve: pointer comparisons are not
settled by decision 26). In LLVM `icmp` on
pointers compares addresses, for any pointers, and does not expose.
For a block with no address the answer has to be consistent with
whatever address the block gets later, if any. A sketch, not worked
out:

- Between "no address" and "address known" there is partial
  information. A comparison reveals some of it. The model records what
  has been revealed, and realization must choose an address consistent
  with the record.
- An answer is a demonic choice among those for which a consistent
  placement exists: a filter on the state and the candidate, as
  decision 2 asks.
- Unequal to finitely many other addresses is always consistent in
  infinite memory. Order (`ult`) and adjacency constrain more and can
  become unsatisfiable; in finite memory any of it can, which is OOM at
  realization. (The RFC's "somewhat problematic in finite memory".)
- `ptrtoaddr` reveals everything and does not expose. So "has an
  address" and "exposed" are different flags, the first implied by the
  second.
- Not about addresses, and separate: replacing a pointer by one that
  compares equal is unsound when the provenances differ (listed in the
  RFC working-group notes).

*What LLVM does* (`opt -O2`, LLVM 23.1.6, 2026-12-16; input in section
12). All of it agrees with the sketch.

| Case | After `-O2` |
|---|---|
| a non-escaping alloca `==` an unknown pointer | false; alloca removed |
| the same alloca `==` two unknown pointers | both false |
| two distinct allocas `==` | false |
| one past the end of one alloca `==` the start of another | false |
| an alloca `==` a pointer made by `inttoptr` | false |
| `ult` between two allocas | kept, computed at run time |
| `==` when the address also escapes through `ptrtoaddr` | kept |

**Ghost allocations, kept for later (decision 4).** Steve: the idea
is still intriguing if it can be made to justify more optimizations,
and should not be lost. What a return would have to deal with, given
decisions 2 to 4:

- *What it was.* A third outcome of `alloca`/`malloc`: an object that
  takes no address, with `Stuck` at any access. A dead allocation of
  the source is matched by choosing the ghost. The design and its
  limits are in `ghost-allocations.md`; it is in the code on the
  branch `ctrees` (it entered at commit `95619369`) and was removed in
  `4e03d43d`.
- *Why it was removed.* It did not justify all the passes wanted, and
  the `Stuck` at an access comes after events, so it needed the live
  reading.
- *The conflict with decision 2.* The ghost is chosen at the
  allocation and rejected at a later access: an early choice with a
  late filter. Three ways to bring it within the rule, none worked
  out:
  1. a prophetic filter at the allocation ("the object is never
     accessed on any run from here"), which the wording of the rule
     allows;
  2. a late choice: the object is unplaced until something needs its
     address (the quasi-concrete idea, option c), so that nothing is
     ever rejected after the fact;
  3. an access to a ghost is something other than `Stuck` (the notes
     argue against UB and poison; to be re-examined).
- *The conflict with decision 3.* With the filter at the access, the
  model has reachable no-behaviour states and is not deadlock-free.
  Ways 1 and 2 avoid this.
- *The limit that does not go away.* Pruning across an external call
  that may not return is unsound, so a ghost that is discovered to be
  needed after such a call cannot be discarded with the call. Any
  revival has to say what happens there.
- *The tool.* `Eq/LiveSim.v` is the place to state that a model with
  early choices and one with late choices agree.
- *The question to answer first.* Which optimizations would ghosts
  justify that options b to d do not? That is the test Steve set.

**The ghost as a guess at the allocation (thought experiment,
2026-12-17).** Steve's proposal, as a possible alternative to decision
26: `alloca` guesses whether the block is dead, meaning that its
address will never matter to what is observed. If it guesses dead, the
block is a ghost, and there is `Stuck` only when the address is
exposed. Analysis in conversation, not checked in Rocq or against Kang
et al. It answers the test of decision 4 above, and it raises one
question about decision 30 (Q24).

*What the ghost has to be* for this to cover `mem2reg`. It is the
"better ghost" of decision 26, not the one that was built:

- it has contents and no address, so loads and stores work;
- comparisons are answered and are not `Stuck`: a ghost is unequal to
  every other block, to null and to a pointer made from an integer
  (within the block, offsets are compared). Otherwise the fold of
  `alloca == unknown` to false has no source run to match it;
- `Stuck` is at the other observations of the address: `ptrtoint`,
  `ptrtoaddr`, an ordered comparison across blocks, and an external
  call whose reachable memory contains the block.

*It works for the passes decision 26 is about.* For a dead `alloca`,
`mem2reg`, SROA, an unused `malloc` and the comparison folds, the
source picks the ghost and never reaches `Stuck`, since the pass
applies only when the address is never observed. No pruning is needed
in these proofs.

*What it buys:* a simpler model. A ghost never gets an address, so
there is no record of disequalities, no realization at casts and
comparisons, no OOM at a cast, and no clause about the record in the
convention of decision 28.

*What it costs.* The running example is a block whose deadness
depends on input:

```
p = alloca
c = getchar()
if c { print(ptrtoint p) }
```

- *With the filter at the exposure,* the run that picks the ghost and
  reads a true `c` is `Stuck` after a visible event: an early choice
  with a late filter, so decisions 2 and 3 would go. `wsim` as it
  stands remains sound, because a stuck source matches nothing. But
  the model has reachable states with no future, so the interpreter
  and every later target semantics need a progress theorem beside
  their refinement theorem (what `MemoryProgress.v` was, removed in
  `4e03d43d`). In finite memory there is a further wrinkle: such a run
  can show an observation that no completed run has (another block
  filling the space the ghost did not take), and a target that shows
  it and then runs out of memory is accepted, so the specification
  would have to say that such prefixes count.
- *With a prophetic filter at the `alloca`* ("the address is never
  observed from here"), the model stays deadlock-free, but the
  predicate is about the rest of the program. Whether `p` reaches a
  `ptrtoint` inside an internal call that is not yet resolved depends
  on linking. So the meaning of `alloca` is not given by a handler,
  and the statements that build the model from its parts
  (`interp_mcfg_denote_mcfg`) lose their shape.
- *A pass that moves the point of decision needs prophecy in its
  proof.* If the `alloca` above is sunk into the branch, the target
  allocates after `getchar` and the source must guess before it. A
  forward simulation cannot; with late realization there is nothing to
  guess.

*The answer to the test of decision 4:* ghosts justify nothing that
late realization does not. Every run of the ghost model that is not
stuck is a run of the late-realization model: a block placed at its
allocation is a block realized later at an address that happens to be
still free, and a ghost is a block that is never realized. So as a
model of the source the ghost model has fewer behaviours and justifies
fewer passes, and the proof of `mem2reg` is the same in both ("this
block is never realized").

*Where the two differ, and the coexistence constraint (Q24, decided:
decision 36).*
They differ only in the runs where realization takes an address that
another block held while this one was alive:

```
p = alloca
q = malloc(8)
x = ptrtoaddr q
free(q)
y = ptrtoaddr p
```

By the rule of decision 30 as worded above, `p` is realized at an
address that is "free, aligned and consistent with the record", and
the record holds only the pairs that were compared. So `x == y` is
possible although `p` and `q` were alive together. Two consequences:

- the source has runs that no machine has, and with them UB that no
  machine reaches. This is the objection made above to not recording
  disequalities;
- moving an observation of an address later, past a `free` or a call,
  is not a refinement: the target, realizing late, can take an address
  that the source, realizing early, could not. LLVM treats these casts
  as pure and does sink them.

The constraint that would close this, the *coexistence constraint*:
realization avoids every address that was occupied, at any time since
this block was allocated, by another block. In terms of the record:
when a block is realized or allocated with an address, a disequality
is recorded against every live block that has no address yet, as if
the two had been compared. In infinite memory this is still finitely
many constraints, so an address always exists.

- *Conjecture:* with it, the late-realization model has exactly the
  runs of the ghost model that are not stuck. The guess at the
  allocation is then the way the specification can explain the model,
  and late realization is its realization, deadlock-free and given by
  handlers: the same split as decision 19 for UB. `Eq/LiveSim.v` is
  the place to state that the two agree.
- *The price:* sinking an `alloca` past a deallocation is no longer
  justified, nor is a slot that is assigned late and reuses space, nor
  whatever stack colouring the unconstrained rule would have given
  (O1, "address reuse across lifetimes"). That is correct if LLVM
  fixes the address of a block at its allocation, which is what these
  notes have assumed.
- *Checked (2026-12-18):* LLVM does sink an `alloca` past whatever
  lies between it and an outlined region (`CodeExtractor.cpp`,
  "Sinking alloca"). The LangRef, on the other hand, takes the side of
  moving the observation: of an object that is not alive it says that
  `getelementptr`, `ptrtoint` and `icmp` "return a valid result. This
  explains code motion of these instructions across operations that
  impact the object's lifetime", and of a second `lifetime.start` that
  it "does not change the address of the object". The two are duals
  and one model cannot justify both; see `langref-questions.md`, the
  first entry. *Not checked:* what Kang et al. do at realization.

*Decided (decision 36, 2026-12-18):* late realization is the
realization for C28, with the coexistence constraint, and the
specification is worded with the guess. What the decision fixes about
the rule:

- *Coexistence is from allocation to deallocation,* not between
  lifetime markers: the LangRef gives a stack object one address for
  all its lifetimes.
- *The record holds extents, not points.* Two blocks that coexist do
  not overlap, which is a constraint on two intervals with their
  sizes; a disequality of two addresses is the case of the comparisons
  with null and with integers.
- *It stops at death.* A block that was never realized and is freed
  keeps the constraints it had. A dangling pointer into it can still
  be compared and cast, and its address must avoid what the block
  coexisted with, but may overlap what was allocated after it died, as
  on a machine that reuses addresses.
- *It subsumes one rule of decision 30.* "Every unequal between two
  distinct live blocks is recorded" follows from coexistence. What is
  left to record explicitly is the answers to comparisons with null,
  with a pointer made from an integer, and with a dangling pointer.
- *How it is kept* is for the implementation; the candidate is a log
  of the extents placed, with a time, and for each addressless block
  the times of its allocation and of its death. The answers to the
  choice of realization then depend on that log, which `choice_ok`
  can read since C50.
- *What the interpreter does* need not change: placing a block at its
  allocation is a run of this model.

*What is given up:* a pass that moves an allocation later, past a
deallocation, when the address of the block is observed; so
`CodeExtractor`'s sinking of an `alloca` needs the side condition that
the address is not observed, or is not a refinement in that corner.
Stack colouring is a pass of code generation and is not judged by this
model. *What is owed:* the conjecture above, that the model has
exactly the runs of the ghost model that are not stuck, stated in Rocq
early in series M, since a wrong detail of the rule would show there;
and the clause about the record in the convention of decision 28,
whose shape is not worked out.

### O11. The reference definition

| Option | State |
|---|---|
| a. Observations: finite or infinite label sequences, possibly ending in divergence; prefix-closed; cuts for UB and OOM | `tref` [code]; no angels |
| b. Alternating trace containment | suggested by Alur et al. 1998; not written |
| c. Resolve the angels, then compare | `provenance.md` §6.3 |
| d. A ctree as a set of itrees | `live-simulation.md` §7; a paper sketch |
| e. Sets of traces with union for demons and intersection for angels | CCR, CRIS (Fig. 6) |

**Decided (decision 18, 2026-12-16): e.** The behaviours of a program
are a set: a demonic choice is the union over its alternatives, an
angelic choice the intersection, and UB every continuation from that
point. Observational refinement is inclusion of the sets, up to the
relation on calls and answers (decisions 8, 13, 14).

- *A preorder for free* at the level of the specification. `wsim` is
  the proof method, to be proved sound for it (C13).
- *The time of an angelic choice does not matter.* Let an address be
  ambiguous between blocks A and B, and a later input decide which is
  accessed. Choosing A is UB on one input, choosing B on the other.
  The intersection constrains the target, on each run, by the choices
  that are defined on that run. So choosing at the cast, as the RFC
  says, loses nothing against choosing late.
- *Against c* (`provenance.md` §6.3, resolutions): for the source the
  two agree, classically, by distributing the intersection over
  strategies. For the target, e is more permissive than "the target
  picks one alternative", which is the rule of the simulation; the
  simulation is sound for e and not complete.
- *Vacuity returns by another route.* If two alternatives are both
  defined and disagree on what is printed, the intersection is empty:
  a program with no behaviour, which refines everything.
  Deadlock-freedom of the tree does not catch it. Hence:

**Consistency (decision 18): the behaviour set of every program is
non-empty.** A required theorem, the companion of deadlock-freedom
(decision 3). What gives it: any two resolutions of an angelic choice
that are not UB are ordered by refinement (the "choice-insensitivity"
of `provenance.md` §6.5); the intersection is then the least of them.
The same property is what makes an interpreter possible.

### O12. Divergence that LLVM declares undefined

`mustprogress` and `willreturn` make an infinite run without
observable progress UB. The readings of the attributes here are from
memory of LangRef.

| Option | State |
|---|---|
| a. Not modelled: divergence is always a behaviour | [code]; **decided for this version** (decision 17), as a known gap with the rule below |
| b. A third cut in the relation: "the source diverges silently in marked code" | the semantics must mark the silent steps that are under the attribute, and the marks must be related across the two sides for transitivity; a real change to the meta-theory of `wsim`. Koenig-Shao treat all divergence this way |
| c. `Guard` in place of `Step` on the marked cycles | wrong: it gives no behaviour, not UB |
| d. An angelic bound in the semantics | the candidate for later; see below |

**The two attributes are different problems.**

- *`willreturn` on an external callee* is a promise about the
  environment: not returning is UB. A call that never returns already
  imposes no further obligation, so no cut for divergence is needed.
  What the attribute gives is that UB after such a call moves back
  across it (decision 15, C31). LLVM also deletes and merges unused
  calls to functions that are in addition `memory(none)` and
  `nounwind`; that needs such calls not to be visible events at all,
  which is a question about pure external functions and a separate
  gap.
- *`mustprogress`, and `willreturn` on a defined function,* are a
  promise about the program's own code: a silent infinite run is UB.
  No finite prefix of a run violates it, so it is not a local check.

**What is lost without it.** Under a weak simulation finitely many
silent steps are invisible, so a pass may delete a loop or a call that
provably terminates, with no attribute. The attribute matters only
when termination is not provable, that is, when the pass relies on the
UB (loop deletion in the style of C++).

**The rule that keeps the gap sound (decision 17).** *A pass may drop
an attribute that induces UB and that Vellvm gives no semantics, and
may not add one or bring more code under one.* The reason: treating
UB-divergence as divergence makes Vellvm's source more defined than
LLVM's, which is the safe direction, but a pass can move a diverging
loop from code without the attribute into code with it (inlining into
a `mustprogress` caller, inferring the attribute). Vellvm sees
divergence on both sides and accepts; in LLVM the target is undefined
where the source was not. The rule applies to every such attribute
that is parsed and has no semantics (`provenance.md` lists `noalias`,
`captures`, `nofree`, `readonly` among them today).

**Option d, an idea, not checked.** In marked code an angel chooses a
bound on the number of silent iterations, and exceeding it is UB.

- A loop that terminates is defined: the angel picks a bound large
  enough. A loop that diverges is UB: every bound is exceeded.
- It must be angelic. With a demonic bound every loop has a run that
  reaches UB, and the source is refined by anything.
- The bound is chosen again after each visible event and each demonic
  choice, on which the number of iterations may depend. A loop that
  diverges while making infinitely many choices then stays defined,
  which is conservative.
- It uses angels, needed anyway for provenance, and adds no cut to the
  relation. How it sits with the congruence theorems is not worked
  out.

### O13. What the decisions mean for the later aims

Analysis of 2026-12-16. Of Velliris (Yoon's thesis, chapters 9 to 11)
only the table of contents was read; of `riscv-backend.md` only the
summary.

**Program logics.**

| Need | Under the decisions |
|---|---|
| A simulation with rules for sequencing, loops, calls | `wsim` has the congruences (P6 to P9) |
| UB in the source ends the proof | yes; failure too (decision 5) |
| Private memory owned, public memory under an invariant | the split into exposed and private of decision 7; Velliris and Simuliris have this shape |
| A rule for unknown external calls | the bridging lemma, C27 |
| Soundness into the trusted definition | a logic may aim at the definition on behaviours, or go through `wsim`; either way C13 is on the critical path for trusting any verified pass |

Missing until D22 is met: the relation at internal calls.

**Program analyses.**

- The unary notion exists in the ctrees library as postconditions
  (`Eq/HasPost.v`: rules for bind and loops). How it combines with
  `wsim` was not checked: C40.
- Decision 17 constrains this. A pass may not add an attribute that
  induces UB and has no semantics, so the result of an analysis cannot
  be handed to a later pass as an attribute (`readonly`, `captures`,
  `willreturn`) until that attribute has a semantics. Within one pass,
  or as a proved fact kept outside the IR, there is no difficulty.
  Hence decision 23: give the attributes a semantics, as many as
  possible, in the provenance work (C41).

**Front ends and back ends.** The decisions help more than they hurt.

- No time travel (decision 15) is CompCert's "goes wrong after a
  trace".
- OOM at any point in the target (decision 16) is what a back end
  needs for stack overflow.
- Provenance erased at the boundary (decision 14) leaves an
  observation of bytes and addresses, which machine code also has.
  Poison appears only on the source side of the relation.
- Equal addresses (decision 13) is the starting point of
  `riscv-backend.md`.
- Work remaining: CompCert's traces hold no snapshot of memory, so
  connecting to a source in that style means relating two notions of
  behaviour (nearer to CompCertO's open semantics); and a question
  still holds the LLVM type and the attributes of the call.

**Concurrency.** Nothing beyond decisions 3 and 8. The largest change
to come: memory operations are silent only because the semantics is
sequential.

### O14. The provenance of a pointer made by `inttoptr`

Decision 18 says that `inttoptr` is an angelic choice among the exposed
objects and that the interpreter resolves it by late binding. It does
not say what the pointer holds once the angel has answered. The
question came up when the angel was to be added to the model
(2026-12-17), and the two answers give different models.

The example used throughout: `A` and `B` are exposed objects, `B`
directly after `A`, so that one integer `x` is the address one past the
end of `A` and the address of the first byte of `B`. Let
`p = inttoptr x` and `q = inttoptr x`.

| Option | The pointer in the model | Cost |
|---|---|---|
| A. A variable in the model too | a fresh provenance variable; the angel's answer is recorded beside it, in the table of candidates | the proof that the interpreter refines the model is small (the two levels hold the same values); the model is less defined than the RFC |
| B. The object's provenance | the provenance of the object the angel chose, or none: an ordinary pointer | the interpreter needs more than binding at the first access, and the proof needs a relation on values |

Under both, each execution of `inttoptr` is a choice of its own: `p`
may stand for `A` and `q` for `B`. The options differ when two casts
stand for the same object. Under A they are still different pointers,
and the semantics can tell: bytes of `p` and bytes of `q` do not
reassemble into a pointer; `p` is based on no object, so `inbounds` has
nothing to check and a block of size 0 cannot be freed through it.
Under B they are the same pointer, as in the RFC, where a load keeps
the provenance that all its bytes share.

**Decided (decision 33, 2026-12-17): B.** The fidelity of the model
comes first; the interpreter may be costly, and so may the proof that
it refines the model. The condition is that the model can be
implemented at all, up to refinement, and the rest of this section is
about that.

**What the interpreter owes.** The angel is on the source side, so the
interpreter must refine the model under every answer at once. Under an
answer for which the model has undefined behaviour it owes nothing from
that point on. Under two answers that are both defined so far, it must
do what both allow. Binding at the first access is correct for an
access, and only because at most one live object holds a given byte:
every answer but one is undefined at that point. Where two answers are
both defined and differ, the interpreter may not commit: it must give
the more defined result and keep both answers open.

So in the interpreter the pointer keeps a variable, with the objects it
can still stand for (its candidates, as today), and each operation that
looks at provenance gets a rule. In the model the same operation
applies to an ordinary pointer and needs no rule of its own.

| Operation on a cast pointer | In the model, under the answer `o` | In the interpreter |
|---|---|---|
| Access (load, store, call) of a byte of the object `o'` | defined if `o = o'` | defined if `o'` is a candidate; the variable then stands for `o'` only. As today (`check_access`) |
| `ptrtoint` | exposes `o`, which is exposed already | nothing. As today |
| `getelementptr`, not `inbounds` | keeps the provenance | keeps the variable. As today |
| `getelementptr inbounds` | poison if the result leaves `o` | never poison, and the candidates are unchanged. As today |
| Reassembling a pointer from bytes of `p` and of `q` | a pointer if the two answers are the same object; otherwise a pointer with no provenance | a pointer whose provenance is both variables (below). New |
| `free` | frees `o` if it is a heap block that starts at the address | frees the candidate that starts at the address, and the variable then stands for it. As today for a block with bytes; for a block of size 0, new, and Q25 |
| `llvm.lifetime.start`, `llvm.lifetime.end` | does not occur: ill-formed (decision 34) | does not occur |

*`inbounds` must not narrow.* In the example,
`r = getelementptr inbounds p, 1` is inside `B` and outside `A`. Were
the interpreter to conclude that `p` stands for `B`, a later load from
`getelementptr p, -1` would be undefined in the interpreter and defined
in the model, under the answer `A`: there `r` is poison and is never
used. Giving the pointer and keeping both candidates is right under
both answers: a value refines poison, and under `B` it is the value the
model has. The same holds when no candidate fits: under every answer
the model has poison, and any value will do.

*A provenance is a set.* A pointer reassembled from bytes of `p` and of
`q` is, in the model, a pointer to `o` when both answers are `o`. The
interpreter cannot know that the two variables agree, and cannot give
up: it gives a pointer whose provenance is the set of both variables. A
set admits an object when each of its members does, and an access
through it makes each member stand for that object. The model can read
its own provenances the same way: a set of two different objects admits
none, which is the RFC's pointer with no provenance. So one definition
of reassembly serves both levels. `prov` is a list of provenances already,
but `access_allowed` reads a list as a union, a reading that nothing
uses; it becomes an intersection. No unification of variables is
needed.

The provenances are joined only where a pointer is made: a load at a
pointer type, or a cast of a byte value to one. A read at a byte type
keeps the bytes as they are, each with the pointer it came from. To
join there would tie the two casts together too early: the bytes of
`p` and of `q` may be separated again and each completed with the rest
of its own pointer, and under the answers `A` for `p` and `B` for `q`
the model then has `p` and `q` back, each with its own object. Had the
interpreter joined them, an access to `A` through the first would make
`q` stand for `A` as well. In the model the bytes of `p` and of `q`
are the same when the answers agree, and in the interpreter they never
are; that difference is one more thing the relation on values has to
absorb.

**Implementability, and the two questions.** That an interpreter
exists is the consistency property (C35): any two answers of the angel
that are not undefined are ordered by refinement. Where it holds, an
interpreter can always follow the more defined answer; in the worst
case it runs every answer that survives. The rules above are that
argument made operation by operation, and it goes through wherever the
answers differ only by undefined behaviour, by poison or by an absent
provenance. It fails where two answers are both defined and leave
different states. There are two such places.

- *Blocks of size 0 (Q25).* `key_ok` lets a block of size 0 sit at any
  aligned address but null, another block's included. Two exposed heap
  blocks of size 0 can then start at the same address `z`, and `free`
  through `inttoptr z` is defined under both answers and frees a
  different block under each. Which one was freed shows only later, as
  a double free under one answer and not the other. The model is
  consistent here, but the interpreter would have to carry both states.
  The same happens when a heap block of size 0 starts where a heap
  block with bytes starts.

  What the LangRef says (trunk, read 2026-12-17). Of `alloca`:
  "Allocating zero bytes is legal, but the returned pointer may not be
  unique." It says nothing else about objects of size 0: "Allocated
  Objects" asks only that a size be non-negative, a `noalias` return is
  "allocated storage disjoint from the storage for any other object",
  which an empty block satisfies anywhere, and `allockind("alloc")` is
  "a new block of memory or null". So on the stack the model must keep
  letting an empty object share an address, and for the heap the
  LangRef leaves the matter to the allocator. C does say: `malloc(0)`
  returns null or behaves "as if the size were some nonzero value", so
  its result differs from every other live block of the heap. LLVM's
  own analyses agree about the stack: `haveNonOverlappingStorage`
  (`InstructionSimplify.cpp`) notes that "zero sized regions *are*
  possible" and assumes only that "two non-empty allocas have
  different addresses".

  The hazard is narrower than the first reading. Only `free` acts on a
  block that has no bytes, and `free` through a pointer to a stack
  object is undefined under that answer. So an empty stack object may
  share any address without harm: under the answers that choose it the
  model is undefined at the `free`. What must be unique is the heap
  block that starts at an address. **Decided (decision 35,
  2026-12-17):** a heap block of size 0 is placed as a block of size 1
  is, which is C's rule; the stack is left as it is. The candidate for
  `free` is then unique.

  Placing the block so is half of it. An empty block has no bytes, so
  the memory does not show where it is, and a later object could be
  placed at its address: two calls of `malloc(0)` gave the same
  pointer. So the empty block is registered in the heap map, which
  holds the start of every heap block, and a placement must avoid the
  starts of heap blocks as it avoids bytes. The answers to a choice
  therefore depend on more of the state than the memory: the branch of
  a choice carries the whole state (`Choice c σ`), and `choice_ok` says
  what the answers depend on. Q24 is expected to need the same.
- *Lifetime markers (Q26).* `Set_lifetime` acts on the object the
  pointer is based on, whatever the address, and resets its contents to
  poison. Through a cast pointer every candidate on the stack would be
  a defined answer with a different effect. The LangRef rules the case
  out: "The argument is either a poison value or an SSA variable whose
  defining instruction is `alloca` or a call of the
  `llvm.structured.alloca` intrinsics. Otherwise, the IR is considered
  ill-formed." **Decided (decision 34, 2026-12-17): ill-formed, at both
  levels.** With a poison argument the marker does nothing. The
  condition is on the syntax of the program, so it can be checked once,
  before the program runs, and the two levels then never see a marker
  through a cast pointer.

**The proof.** Under an answer that the interpreter did not follow, the
model holds poison, or a pointer with no provenance, where the
interpreter holds a pointer it can use. So the two levels are not
related by equality of values. The relation is indexed by a world, the
answers given to the angel so far, and says that the interpreter's
value refines the model's under those answers; it has to hold of the
registers, the stack and the bytes of memory, and every operation has
to be monotone for it. That is the relation of the value refinement
(C6) with one more clause, for provenance. The theorem that the
interpreter refines the model (C36) therefore comes after C6, and no
longer with the provenance model itself.

**Order of work.** (1) Provenance as a set read as an intersection, at
both levels (C47). (2) The angel in the model, with the object's
provenance in the pointer (C48); the interpreter becomes a second
reading of the same choice. (3) The rules of the interpreter that are
new: reassembly, the check on lifetime markers, and `free` of an empty
heap block, after its placement (C49, C50). (4) The theorem (C36), after the relation on values.

## 7. Questions and their answers

All closed except Q24, added on 2026-12-17. The full answers are the
decisions of section 10.

| | Question | Answer | Decision |
|---|---|---|---|
| Q1 | Terminology | "observational refinement", "open refinements", the three levels | 1 |
| Q2 | Is Part I readable without ctrees or Rocq? | yes; the reader knows LLVM IR and semantics in general | 21 |
| Q3 | Is the live reading (`e; Stuck = Stuck`) still a requirement? | no; a derived fact across silent steps, and a tool | 4 |
| Q4 | Should observational refinement forbid a target with no behaviour? | no; deadlock-freedom of the model excludes vacuity | 3 |
| Q5 | May the source model contain reachable no-behaviour states? | never | 3 |
| Q6 | Time travel for UB | none across visible events; across `willreturn nounwind` calls later | 15 |
| Q7 | What OOM means | the target may stop at any point; earlier events stand; a distinct outcome | 16 |
| Q8 | A source that runs out of memory | the source is the infinite model, which can always place an allocation, so it is never forced to | 16, 25 |
| Q9 | Failure | a cut on the source side, like UB | 5 |
| Q9b | Kinds of failure | a kind in the payload, classified lazily | 6 |
| Q10 | What an external call observes | the exposed memory, by the provenance mechanism | 7 |
| Q10b | Is the final state observed? | no | 10 |
| Q11 | Answers: equal, or related by poison refinement? | equal snapshots; no assumption on the environment | 8 |
| Q12 | `wsim` or Chappe's family | `wsim`; a comparison lemma at low priority | 22 |
| Q13 | Angels | events and predicates; intersection of behaviours; consistency | 18, 19 |
| Q14 | Is `mem2reg` a requirement? | a goal for the memory model after the provenance fix | 11 |
| Q15 | Concurrency | out of scope for this version; forward compatibility required | 3 |
| Q16 | Missing desiderata | D21 to D25 added | 23 |
| Q17 | A bad answer from an external call | UB on the side that rejects it | 8 |
| Q18 | `mustprogress`, `willreturn` | not modelled; a rule for passes | 17 |
| Q19 | Pointers in observations | addresses equal; identities of allocations erased | 13 |
| Q20 | Callbacks | out of scope | 20 |
| Q21 | Exposure elision | questions match directionally; passes must not reduce exposure; the narrow case open | 24 |
| Q22 | `volatile`; unknown intrinsics | left out; fail as unsupported | 9 |
| Q23 | Erase all provenance at the boundary? | yes; reconstructed as for `inttoptr` | 14 |
| Q24 | Must realization avoid the addresses that other blocks held while the block was alive (the coexistence constraint)? | yes, from allocation to deallocation; the record holds extents and stops at death | 36 |
| Q25 | May a block of size 0 start at the address where another live block starts? | on the stack yes, as the LangRef has it; on the heap no: an empty heap block is placed as a block of size 1 | 35 |
| Q26 | What do the lifetime markers do through a pointer that no `alloca` gave? | ill-formed, at both levels, as the LangRef has it | 34 |

Open after the questions: the `malloc` inconsistency of 3.5; whether
"2 expected" in the exposure experiment is the RFC's final word
(section 12); the design of D22.

## 8. Where Vellvm is today

A summary for Part II; nothing here is a decision.

- **The relation.** `wsim L oom ub angt angs` (`Eq/WSim.v`, ctrees):
  weak, divergence-sensitive, heterogeneous in the events through a
  label relation `L`, with a UB cut on source events, an OOM cut on
  target events, and two sets of angelic events. `Br` is not a
  transition: target choices are "for all", source choices "exists". A
  state with no transition refines everything.
- **Its reference definition.** `tref`, on observations; `wsim_tref`.
  It does not know angels.
- **At Vellvm's events** (`Theory/Refinement/InterpRefinement.v`):
  `refine_cfg`, `refine_top`, `refine_bot`. Events are related by
  equality, so there is no poison refinement within one model.
  `refine_bot` asks for equal final states. `interp_mcfg_mono`: the
  model is monotone. `denote_mcfg_mono`: related function tables give
  related programs.
- **Calls after interpretation** (`CallInterp.v`): tying the knot of
  stateful calls gives the model, up to `sbisim`.
- **The interpreter** (`ExecRefinement.v`): a strong simulation into
  the model, for every scheduler.
- **Progress** (`Theory/Progress`): the interpreter has no reachable
  `Stuck`.
- **Finite to infinite** (`Theory/I2F`): the only place with a
  non-trivial relation on values (`F2I_dvalue`), on states
  (`F2I_FusedS`) and on observations (`ObsRel`, `ObsRelOK`).
- **External calls**: `ExternalCallE O`, the lens class `ExtObs` with
  `no_obs` and `full_obs`. No guard on answers; no non-return.
- **Not there**: a value refinement within one model; any open
  refinement with differing states; angels in use (the sets are
  empty); a reference definition with angels; transitivity across
  signatures.
- **Facts found while deciding**, relevant to the changes of section
  11: `volatile` is parsed and has no semantics; `is_intrinsic` means
  "known", and an unknown `llvm.` name becomes an external call;
  `Throw` carries no message or kind in Rocq (the string is consumed
  by a printing side effect); `ExternalCall` carries no attributes;
  `malloc` returns null when the model places the block nowhere;
  `Stuck` occurs in the semantics only under `freeze`'s draw, in the
  scheduler's answer, and structurally in `run_exc`.

## 9. References

How much was read is noted, because some claims above rest on it.

- Chappe. "A Family of Sims with Diverging Interests." POPL 2026.
  Copy in `relatedwork/`. Read: introduction, §2, §4, §5, the
  related-work discussion, §8; not §3, §6, §7 in detail.
  Divergence-sensitive weak simulation, a parameterized family
  (delay, freeze, lock), transitivity, up-to bind, instantiated on
  Choice Trees.
- Kim et al. "CRIS: The Power of Imagination in Hybrid Verification."
  PLDI 2026. Copy in `relatedwork/`. Read in full.
- Song, Cho, Lee, Hur, Sammler, Dreyer. "Conditional Contextual
  Refinement." POPL 2023. Copy in `relatedwork/`. Known through CRIS
  and from memory; to be re-read for Part III.
- de Alfaro, Henzinger. "Interface Automata." FSE 2001. Copy in
  `relatedwork/`. Read in full on 2026-12-09
  (`live-simulation.md` §6).
- Yoon. "Modular Semantics and Metatheory for LLVM IR." PhD thesis,
  University of Pennsylvania, 2023. Copy in `relatedwork/`. Read:
  §4.2.1 (refinement per level of interpretation; state related by
  the total relation). Chapters 9 to 11 are Velliris, a relational
  separation logic for LLVM IR: table of contents only.
- Beck, Yoon, Chen, Zakowski, Zdancewic. "A Two-Phase Infinite/Finite
  Low-Level Memory Model." ICFP 2024. Not re-read for this step.
- Sammler, Spies, Song, D'Osualdo, Krebbers, Garg, Dreyer. "DimSum."
  POPL 2023. Sections 1, 3, 6 read on 2026-12-09.
- Koenig, Shao. "Refinement-Based Game Semantics for Certified
  Abstraction Layers." LICS 2020. Sections 1 to 3 and 5 read on
  2026-12-09.
- Alur, Henzinger, Kupferman, Vardi. "Alternating Refinement
  Relations." CONCUR 1998. Read in full on 2026-12-09.
- Cho, Song, Lee, Gäher, Dreyer. "Stuttering for Free." OOPSLA 2023.
  Known through CRIS only.
- Kang et al. "A Formal C Memory Model Supporting Integer-Pointer
  Casts." PLDI 2015. From memory.
- Lee, Hur, Jung, Liu, Regehr, Lopes. "Reconciling High-Level
  Optimizations and Low-Level Code in LLVM." OOPSLA 2018. From memory.
- Back, von Wright. *Refinement Calculus.* 1998. From memory.
- Gäher et al. "Simuliris." POPL 2022. From memory.
- Koenig, Shao. "CompCertO." PLDI 2021. From memory.
- Besson, Blazy, Wilke. CompCertS. From memory (`bounded-memory.md`).
- Ševčík et al. "CompCertTSO." JACM 2013. Known through Chappe.
- LLVM Language Reference; nikic, "[RFC] A Provenance Model for LLVM"
  (links in `provenance.md`).

Earlier notes this file draws on, all provisional:
`refinement-design.md`, `live-simulation.md`, `ctrees-design.md`,
`ghost-allocations.md`, `provenance.md`, `memory-model.md`,
`vellvm-optimization.md`, `ctrees-port.md`, `riscv-backend.md`,
`meeting-notes/`.

## 10. Decision log

Decisions by Steve, in order. Each names the question it answers and
what it changes in this file.

1. **2026-12-16. Terminology (Q1).** The external notion is
   *observational refinement*. The internal notions are *open
   refinements*. The levels of the interpretation stack are the
   *denotation level*, the *model level* and the *executable level*.
   The rest of the table of section 2 goes with them. No change to the
   Rocq development yet; the renaming is recorded as C1 below.
2. **2026-12-16. The rule for `Stuck` (the first of three points put
   to Steve after the discussion of Q3 and Q4).** Every demonic choice
   of the model ranges over the candidates that satisfy a predicate on
   the current state and the candidate; `Stuck` occurs only as the
   rejected candidates; the predicate need not be decidable, and the
   accepted set is proved non-empty. Adopted in this wording after a
   survey of LLVM IR features and of concurrency (section 6, O1, "The
   role of `Stuck`").
3. **2026-12-16. Deadlock-freedom (Q4, Q5).** The model of every LLVM
   IR program is deadlock-free, as a property of the semantics.
   Observational refinement stays insensitive to deadlock; vacuity is
   excluded because passes map programs to programs. The source model
   has no reachable no-behaviour state. Recorded consequence: when
   concurrency is added, a deadlocked program must be modelled as
   hanging (`Step^ω`), not as `Stuck`; a deadlock-sensitive relation
   is the alternative this decision sets aside. Changes: C14, C15,
   C16.
4. **2026-12-16. The live reading (Q3).** The law `e; Stuck = Stuck`
   (live simulation) is dropped as a requirement on refinement. It
   remains true across silent steps at the model level, and
   `Eq/LiveSim.v` is kept as a tool. Ghost allocations are *not*
   discarded: the idea is to be kept in view in case it can be made to
   justify more optimizations (O10, "Ghost allocations, kept for
   later"). No change to Vellvm follows.
5. **2026-12-16. Failure (Q9).** Failure is a cut on the source side,
   like UB: once the source can fail, nothing more is required of the
   target. It remains a distinct event, so the interpreter still
   reports it apart from UB, and a target may fail only where the
   source fails or is undefined. Change: C4.
6. **2026-12-16. Kinds of failure (Q9b).** Failure carries a kind in
   its payload (ill-formed, unsupported, internal, unclassified); the
   sites are classified lazily, as a later to-do. `putc` and `puts`
   called with the wrong number of arguments are UB, not failure.
   Added the same day: so is `i8_str_index` on a byte that is not a
   defined `i8`.
   Changes: C5, C5a, C5b, C5c.
7. **2026-12-16. What an external call observes (Q10, first half).**
   The exposed memory: the blocks exposed so far together with what
   the arguments reach, closed under stored pointers. It is tracked by
   the provenance mechanism, with an external call as an exposing
   operation (O8, "What a call observes"). This requires the
   provenance model to be fixed, which goes on the list as C19; until
   then the observation is the whole memory. Changes: C8, C9, C19 to
   C22. Left open: the final state (Q10b), poison in answers (Q11), a
   bad answer (Q17), pointers (Q19), callbacks (Q20), exposure elision
   (Q21).
8. **2026-12-16. What an external call answers (Q11, Q17).** The
   snapshot formulation: the answer is how the call ends and the new
   contents of the memory the callee may write; two answers match when
   they are equal; each side merges the snapshot into its own state,
   and a snapshot that side cannot accept is UB. Two calls match when
   the arguments and the observed memory are related by poison
   refinement. No monotonicity of the environment is assumed. The
   action form (a list of memory operations per environment step) is
   kept as the generalization for concurrency. Reasoning, examples and
   rejected candidates: O8, "What a call answers". Changes: C9, C25 to
   C27; C18 folded into C9. Left open: Q21, Q22.
9. **2026-12-16. `volatile` and unknown intrinsics (Q22).** Anything
   to do with `volatile` is left out for now. A call to an unknown
   intrinsic fails as an unsupported feature; this needs a reliable
   way to identify intrinsics (O8, "Unknown intrinsics"). Change: C24.
10. **2026-12-16. The final state (Q10b).** Observational refinement
    does not consider the final memory state: only the sequence of
    external calls, with their answers, and the returned value. The
    memory is observed only through what each call observes (decision
    7). Taken from the earlier proposal and not separately confirmed:
    the returned value is compared up to poison refinement. Change:
    C10.

11. **2026-12-16. `mem2reg` (Q14).** Justifying `mem2reg` is a goal
    for the memory model that follows the provenance fix, not a
    requirement on this version. The statement of observational
    refinement does not depend on it. Candidate for that model: late
    realization of addresses (O10). Change: C28. Proposed in the same
    discussion and not confirmed: Q19.

12. **2026-12-16. Order of work.** Fixing the provenance model is on
    the critical path: it is to be done soon, first or nearly first
    among the proposed changes, and before most of them. Plans are
    made on that assumption (section 11, "Order of work").

13. **2026-12-16. Pointers at the boundary (Q19).** In observational
    refinement addresses are equal, and the identities of allocations
    are erased. Reason given: external calls are truly external and
    cannot know LLVM's provenance information. Suggested at the same
    time, recorded as Q23 and not yet confirmed: erase provenance from
    all data that crosses the boundary and reconstruct it as
    `inttoptr` does (O8, "Provenance at the boundary"). Change: C29.

14. **2026-12-16. Provenance at the boundary (Q23).** Provenance is
    erased from all data that crosses the boundary and reconstructed
    as `inttoptr` does. The guard on answers is then on writes only.
    Changes: C29, C9. Also confirmed: the staging of section 11,
    "Order of work".

15. **2026-12-16. UB and earlier events (Q6).** No time travel across
    visible events: every visible event before the UB point is
    preserved, and in particular output before UB. UB moves back
    across the source's own choices and across silent steps only. No
    parameter in the specification. Planned with Q18: UB also moves
    back across calls marked `willreturn` and `nounwind`. To remember:
    the `ExternalCall` event must carry the attributes of the call.
    Changes: C30, C31.

16. **2026-12-16. OOM (Q7, Q8).** The target may stop with OOM at any
    point, the events before it preserved, OOM a distinct outcome. The
    source of observational refinement is the infinite model, so a
    source never runs out of memory; passes are proved within the
    infinite model and composed with one finite-refines-infinite step.
    Known limits accepted: a compiler whose output always runs out is
    "correct"; `malloc` never returns null. Noted by Steve: removing
    an unused `malloc` is like removing a dead `alloca`, and the same
    solution should apply to both (O10, C28). Change: C32.

17. **2026-12-16. Divergence that LLVM declares undefined (Q18).**
    `mustprogress` and `willreturn` are not modelled in this version:
    a known gap. The rule that keeps it sound: a pass may drop an
    attribute that induces UB and has no semantics in Vellvm, and may
    not add one or bring more code under one. Recorded for later: UB
    across `willreturn nounwind` calls (C31); an angelic bound as the
    candidate semantics for `mustprogress` (C17); pure external
    functions as a separate gap (C34). Change now: C33.

18. **2026-12-16. Angels (Q13).** Angels are events marked by
    predicates given to the relation; no constructor in the library.
    In the specification the behaviours of a program are a set, with
    union for demonic and intersection for angelic choice, and
    refinement is inclusion; `wsim` is to be proved sound for it. The
    behaviour set of every program is non-empty: a required theorem
    (consistency), alongside deadlock-freedom. Changes: C13, C35, C36.
19. **2026-12-16. UB as the empty angelic choice.** A split. In the
    specification UB and failure are worded as angelic choices with no
    alternative, with OOM and time travel stated as rules of their
    own and a note on what does not carry over. In the realization the
    distinct events and the separate cut stay, with `wsim_cut_ang` as
    the bridge. The angelic choice of `inttoptr` is always inhabited;
    UB arises at the access. No change to the code.

20. **2026-12-16. Callbacks (Q20).** Callbacks from an external
    function into the module are ruled out for now and out of scope: a
    known limit (O8).

21. **2026-12-16. The reader of Part I (Q2).** Part I is to be
    readable without ctrees or Rocq, by someone reasonably familiar
    with LLVM IR and with a general background in programming-language
    semantics. A first draft written on that basis is in
    `vellvm-refinement-spec.md`; it has not been reviewed.

22. **2026-12-16. `wsim` and Chappe's family (Q12).** `wsim` stays
    the proof method. Part II describes it as a divergence-sensitive
    weak simulation extended with a relation on labels, two cuts and
    angels, and states its relation to Chappe's family as a lemma to
    prove, at low priority. Yannick's question whether that refinement
    respects strong bisimilarity is recorded as: yes at top level, by
    the paper; to be confirmed with him. Change: C38.

23. **2026-12-16. Desiderata for the later aims (Q16).** Five
    desiderata are added: support for program logics (D21); a standard
    function-level refinement, to be designed before any program logic
    is built (D22); unary facts for the results of analyses (D23);
    observations independent of the language (D24); forward
    compatibility with concurrency (D25). And: `readonly`, `captures`
    and as many other annotations as possible are given a semantics in
    the model as part of the provenance work (Steve: definitely).
    Changes: C39 to C42, C19.

24. **2026-12-16. Exposure on the two sides (Q21).** Four points.
    The matching of questions is directional: every block observed in
    the source is observed in the target, and the target may observe
    more. Passes must not reduce exposure; deleting a `ptrtoint` is
    not a refinement, as in the RFC. Eliding the exposure of a block
    whose address is never observed is left open, with allocation
    removal (C28). The second flag is dropped. Recorded with it: an
    experiment showing that LLVM 23.1.6 at `-O2` deletes a dead
    `ptrtoint` where, by the RFC, that changes the result of a defined
    program (O8, section 12). Changes: C22, C43.

25. **2026-12-16. `malloc` returns null; placement may always fail.**
    Found in consolidation: the third point of decision 16 ("`malloc`
    never returns null", recorded as a known departure) contradicted
    the code and the starting points. Adopted in its place, as the
    code has it: the placement of an allocation is a demonic choice
    that may always answer "nowhere"; an `alloca` then ends in OOM and
    `malloc` returns null, on both models. There is no departure for
    `malloc`. "The source never runs out" in decision 16 is to be read
    as "the source is never forced to run out": the infinite model has
    runs that end in OOM, and always has one in which the allocation
    succeeds (O4). No change to the code. The draft of Part I is
    corrected.

26. **2026-12-16. The form of the later memory model.** For `mem2reg`
    and the removal of dead allocations (C28): a block that can be
    accessed and has no address until its address is observed, at
    which point it is given one. This is Kang et al. 2015 with
    exposure added (Steve: more or less as they proposed it, and the
    most compatible with LLVM IR). Not settled by it: pointer
    comparisons (O10 has a sketch and what LLVM does). The question
    about `malloc` raised with it is decision 27.

27. **2026-12-16. Unchecked `malloc`.** `malloc` goes on returning
    null when placed nowhere, and it is recorded that a program which
    uses the result unchecked is undefined from that use. A pragmatic
    choice for now (Steve): the aim is a semantics for LLVM IR, and
    C's `malloc` is a little out of scope. No change to the code.

28. **2026-12-16. The standard function-level refinement.** (a) What
    is required of it is reflexivity and adequacy; transitivity only
    when a backend needs it. (b) The form: `wsim` on state-interpreted
    bodies whose internal calls are `callS` events, as the code has
    it. (c) The convention at calls and returns: a partial bijection
    on the allocation ids of shared blocks, equal addresses, contents
    and values related by `⊑`, private memory unrelated; and a unary
    frame condition; parameterized by what is shared. The
    correspondence is on ids only (Steve's suggestion), which address
    nondeterminism permits; the bump counter for ids stays. (d) The
    target may share more than the source, never less. Reasoning in
    O7. Changes: C39 restated, C44.
29. **2026-12-16. The memory model for `mem2reg` moves up.** Steve:
    "we will definitely want to support `mem2reg`". The model with
    addressless blocks (decision 26, C28) follows the provenance fix
    directly, as stage 1b, and is no longer "not in this version".

30. **2026-12-16. Pointer comparisons on addressless blocks.** (a)
    Equality within a block compares offsets; equality with anything
    else is a demonic choice between "unequal", which is recorded, and
    "equal", which realizes the block where that is true. (b) Ordered
    comparisons across blocks realize both, so such an alloca is not
    removable. (c) Dangling pointers into never-realized blocks follow
    the same rules, and every "unequal" is recorded. Table and
    consequences in O10; the convention of decision 28 gains a clause
    on the records. Part of C28.

31. **2026-12-16. The relation on tables of functions.** (a) It is a
    relation on calls: the standard convention at shared functions
    (exported, or address escaped), a relation chosen by the pass at
    private ones; source-only and target-only functions are allowed.
    (b) Functions get blocks of their own kind and are looked up by
    allocation id, their addresses unrealized until observed. (c) The
    refinement of modules starts from a bijection on the exported
    functions and globals and the entry point; "exported" is defined
    by linkage. Reasoning in O7. Changes: C45, C46; C39 extended.

32. **2026-12-16. Unary facts from program analyses.** (a) Two routes:
    facts written into the program, justified as passes and used
    through UB; facts inside one proof, as invariants of the source
    combined with the simulation by a conjunction rule. (b) The
    judgement is the library's postcondition on state-interpreted
    bodies, stated up to poison; at calls the standard specification
    is the frame condition with the attributes. (c) D23 is about unary
    facts only; liveness-style results belong to the relational
    invariant of a pass. Reasoning in O7. Changes: C40 restated.

33. **2026-12-17. The pointer that `inttoptr` makes.** In the model it
    is an ordinary pointer: it holds the provenance of the object the
    angel chose, or none. The interpreter keeps a provenance variable
    and resolves it operation by operation: an access binds it,
    `inbounds` never gives poison and never binds, and a pointer
    reassembled from the bytes of two casts has both variables as its
    provenance, a set read as an intersection. The fidelity of the
    model comes before the cost of the interpreter and of the proof,
    provided the model can be implemented up to refinement; two places
    where that is in doubt are Q25 and Q26. The theorem that the
    interpreter refines the model needs the relation on values and
    moves after C6. Reasoning in O14. Changes: C47 to C49; C36 moved.

34. **2026-12-17. Lifetime markers through another pointer (Q26).**
    A lifetime marker whose argument is neither poison nor the
    result of an `alloca` is ill-formed, at both levels, as the
    LangRef requires. Reasoning in O14. Changes: C49.

    *Amended 2026-12-18.* Being ill-formed is a property of the
    syntax, and there is no well-formedness predicate yet; writing
    one is a task of its own (C51), and its result is a hypothesis of
    theorems, not something the semantics is told. Until then the
    semantics has a dynamic rule, the same at both levels: a marker
    is defined on a pointer that has the provenance of a stack object
    and is at its start, which holds of every result of an `alloca`;
    on any other pointer it is a failure, not undefined behaviour (to
    be of the kind "ill-formed" with C5). The rule accepts some
    ill-formed programs: one that moves a pointer away from the start
    and back, or a `phi` of two results of `alloca`. It does not make
    the two levels agree on a cast pointer, which in the model may be
    the pointer of the object and in the interpreter holds a
    provenance variable; no dynamic rule can, so the theorem that the
    interpreter refines the model assumes well-formedness (C36).

35. **2026-12-17. Blocks of size 0 (Q25).** An empty stack object
    may share its address with another object, as the LangRef says
    of `alloca`. An empty heap block is placed as a block of size 1
    is, so no two live heap blocks start at the same address and
    `free` through an `inttoptr` pointer has one candidate. For this
    to last after the placement, the block is in the heap map and no
    later object is placed over the start of a heap block.
    Reasoning in O14. Changes: C50; C49.

36. **2026-12-18. The coexistence constraint (Q24).** An addressless
    block is realized at an address that no other block occupied at
    any time between its allocation and its deallocation. So the
    model has no run in which two blocks that were alive together
    have the same address, and moving an observation of an address
    later, past a `free` or a call, is a refinement, as the LangRef
    says it is. Given up: moving an allocation later past a
    deallocation when the address is observed. The record of decision
    30 changes with it: it holds extents, it stops growing when the
    block dies, and the disequalities between live blocks need not be
    recorded. Reasoning, and what is still owed, at the end of O10.
    Changes: C28.

## 11. Proposed changes to Vellvm

Changes to the Rocq development (and the ctrees library) that go with
this design. Nothing here is to be done yet. Each item says which
decision it depends on. "Decided" means the design decision is made
and only the work remains.

### Order of work (decision 12; staging confirmed with decision 14)

The staging table comes first; the changes follow, grouped by stage.
The numbers are those the changes were given as they arose, so they
are not in order.

Fixing the provenance model (C19) is on the critical path and is to be
done soon, first or nearly first among these changes. Plans are made
on that assumption. What follows from it:

- *No interim build-out.* The observation "until provenance is fixed"
  is the whole memory (the memory component of the state; `full_obs`
  in the code shows more, the locals too, and is only the extreme case
  of the lens). Nothing substantial is to be built
  on that interim: the changes that depend on what is exposed wait for
  C19.
- *Do not prove things twice.* Proofs about the memory model's choices
  and handlers (C14, C15, the monotonicity half of C6) come after C19,
  since C19 rewrites what they are about.
- *Design C19 with the later model in view* (C28, decision 11): the
  allocation records and the points where an address is observed
  should be such that late realization is an extension and not a
  rewrite. Whether late realization is taken up within C19 is for the
  provenance design to say; decision 11 does not require it.

| Stage | Items | Note |
|---|---|---|
| 0. Small, independent of the memory model; any time | C3, C5b, C24, C4, C5 (C5a and C5c lazily), C33, C43, C1, C2 | C1 and C2 touch many files: best done when no other branch is open |
| 1. The provenance model | C19, C47 to C50, C41 (C36 after C6) | with C28 in view; attributes given a semantics here |
| 1b. The memory model for `mem2reg`, directly after stage 1 (decision 29) | C28, C45 | addressless blocks; pointer comparisons by decision 30 |
| 2. The boundary, on top of stage 1 | C20, C21 with C29, C25, C30, C9 (with C18), C8 | exposure at calls, the observation, the snapshot, the guard. The erasure and reconstruction of provenance (C29) is designed inside stage 1, with `inttoptr` |
| 3. The relations | C6, C26 with C22, C7, C10, C27, C32, C13, C39 with C44 and C46, C40 | value refinement; the label relation of observational refinement; the family of open refinements |
| 4. Theorems about the model | C14, C15, C16, C35 | deadlock-freedom and consistency, after the choices have their final form |
| Library, independent | C11, C12, C38 | ctrees; any time; C38 low priority |
| Later | C17, C31, C34, C37, C42 | |
| Left out | C23 | |

The order within a stage is not fixed. Stage 3 can start on the parts
that do not mention memory (values, the shape of the label relation)
while stage 1 is under way.

### Stage 0: small, independent of the memory model

| | Change | Depends on | State |
|---|---|---|---|
| C1 | Rename what says top and bottom after the levels: the trees `MCFGtop`, `CFGtop`, `MCFGbot`, `CFGbot`; the signatures `MCFGEtop`, `CFGEtop`, `MCFGEbot`, `CFGEbot`; the refinements `refine_top`, `refine_bot`; the cuts `oom_top`, `ub_top`, `oom_bot`, `ub_bot`; in `Theory/I2F`, `F2I_top`, `F2I_bot`, `L_top`, `L_bot`, `ask_top`, `ans_top`, `ask_bot`, `ans_bot`, `Ro_top`. `MCFGexec` already fits. New names not chosen. | decision 1 | decided; names to choose |
| C2 | Comments and file headers that say "top-level refinement", "top" or "bottom" of the stack (`InterpretationStack.v`, `LLVMEvents.v`, `InterpRefinement.v`, `Theory/README.md`, `Theory/I2F/README`) | decision 1 | decided |
| C3 | Commit `wsim_br` in the ctrees library (`Eq/WSim.v`; written and built 2026-12-15, uncommitted) | none | ready |
| C4 | `Failure` as a cut on the source side: widen `ub_cfg`, `ub_top`, `ub_bot` to "UB or failure"; the event stays | decision 5 | decided; to do |
| C5 | A kind in the payload of failure: `Throw : fail_kind -> FailureE void`, with `fail_kind` an enumeration (ill-formed, unsupported, internal, unclassified), and a kind argument to `raise`. Every existing site becomes unclassified. | decision 6 | decided; to do |
| C5a | Classify the `raise` sites (about 200) by kind. Lazy: no deadline, done as sites are touched. | decision 6 | to do, later |
| C5b | In `Semantics/Libraries.v`, `raiseUB` in place of `raise` at three sites: `putc` and `puts` called with the wrong number of arguments, and `i8_str_index` reading a byte that is not a defined `i8` (a poison byte in the string given to `puts`) | decision 6; `i8_str_index` added 2026-12-16 | decided; to do |
| C5c | Look for other `raise` sites that are real UB and move them to `raiseUB` | none | to do, with C5a |
| C24 | A call to an intrinsic Vellvm does not know raises a failure of kind unsupported (C5), in place of an `ExternalCall`. Needs a reliable test for "is an intrinsic": the reserved prefix `llvm.`, separate from `is_intrinsic`, which means known. Fail at the call; put the no-op intrinsics in the table first (O8, "Unknown intrinsics"). | decision 9 | decided; to do |
| C33 | The rule for passes: a pass may drop an attribute that induces UB and has no semantics in Vellvm, and may not add one or bring more code under one. State it where passes are specified, with the list of such attributes; a checker on the output of a pass is one way to enforce it. | decision 17 | decided; to do |
| C43 | Tests for exposure: the five functions of section 12, with the expected results under the RFC, in `tests/memory/`; and a report upstream of the `dead_plus_addr` case | decision 24 | to do; the report is Steve's call |

### Stage 1: the provenance model

| | Change | Depends on | State |
|---|---|---|---|
| C19 | **Fix the provenance model** (plan in `provenance.md`; branch `provenance`): exposure by `ptrtoint`, pure `ptrtoaddr`, `inttoptr` choosing among the exposed provenances, allocation records with liveness; and a semantics for the memory attributes (C41). A prerequisite of C20 to C22 and of any memory optimization across a call. | decisions 7 and 23 | to do |
| C36 | The executable level resolves angels by late binding, with a theorem that the interpreter refines the model. The theorem relates values by refinement under the angel's answers (O14), so it comes after C6. With it, late binding becomes a translation of the memory computation that replaces the angel's node (`Mangel`) by a demonic choice of a fresh provenance variable; the theorem says that the translated computation refines the original, and the flag `an_angelic` of `choice_sem` goes, an angel's node being angelic at every level. The theorem assumes that the arguments of lifetime markers are results of `alloca` (C51): on a cast pointer the model's marker takes effect and the interpreter's fails. | decisions 18 and 33; C6 | late binding done for accesses; the theorem to do, after C6 |
| C47 | The provenance of a pointer is a set of provenances read as an intersection: it admits an object when every member does. `access_allowed` changes from the union it is today; reassembling a pointer from bytes joins the provenances of the bytes, where today it wants the bytes of one pointer. | decision 33 | decided; to do, first |
| C48 | The angel in the model: `inttoptr` chooses an exposed object or none (`ProvE`, an angelic event), and the pointer holds that object's provenance. The interpreter reads the same choice as a fresh variable whose candidates are the exposed objects. | decisions 18 and 33; C47 | decided; to do |
| C49 | The interpreter's rules for a provenance variable beyond the access: reassembly (with C47); `free` of a heap block without bytes, which frees the one candidate that starts at the address (with C50); and a check, before the program runs, that the argument of a lifetime marker is poison or the result of an `alloca`, the program being ill-formed otherwise. | decisions 33 to 35 | reassembly done with C47, `free` done with C50 (`cb9acaa3`); the check of lifetime markers is done as a dynamic rule only (decision 34 as amended); the static check is C51 |
| C50 | An empty heap block is alone at its address. It is placed as a block of size 1 (`footprint`) and registered in the heap map; a placement reads the heap map besides the memory (`addr_free`), so no later object covers the start of a heap block. For that the branch of a choice carries the state: `MemB` has one constructor, `Choice c σ`, with the answers of `choice_ok`. The angel of `inttoptr` is apart from the demonic choices, as a node `Mangel` of `memS` over `memA`. The stack is unchanged; an empty stack object may share the address of an empty heap block. | decision 35 | done (`2e86cd62`, `ec3abb12`, `cb9acaa3`) |
| C51 | A well-formedness predicate on the syntax of a module, which theorems take as a hypothesis; the semantics is not told its result. Its first clauses: the argument of a lifetime marker is poison or a variable defined by an `alloca` (decision 34), and the SSA conditions. With a checker that decides it, which a driver may run before the program. A series of its own, not part of the provenance model. | decision 34 | to do; C36 needs the clause for lifetime markers as a hypothesis |
| C41 | A semantics for attributes, as part of the provenance work: `readonly` and `captures` definitely, and as many others as can be done (`noalias`, `nofree`, `writeonly`, `memory(...)`, `nocapture` in its old form, `dereferenceable` variants not yet covered). Each attribute given a semantics leaves the list to which the rule of C33 applies, and can then carry the result of an analysis from one pass to the next. | decision 23 | decided; to do, stage 1 |

### Stage 1b: the memory model for `mem2reg`

| | Change | Depends on | State |
|---|---|---|---|
| C28 | A memory model that justifies `mem2reg` and the removal of dead allocations, of an unused `malloc` as of a dead `alloca`, by one mechanism, and with them the elision of exposure for a block whose address is never observed (decision 24). Direction (decision 26): blocks with no address until it is observed, after Kang et al.; pointer comparisons as in decision 30 (recorded disequalities; O10); twin allocation as the alternative. With the convention of decision 28 this is what `mem2reg` needs. Directly after C19, and designed with it. The rule for realization has the coexistence constraint (decision 36). | decisions 11, 26, 29 and 36 | decided; stage 1b |
| C45 | Functions as blocks of their own kind (not readable, not writable, never freed), in place of the `alloca` of a pointer-sized block in `allocate_declaration`; the function table keyed by allocation id and `lookup_defn` by provenance, a call through any other pointer being UB; function addresses unrealized until observed. | decision 31; C19 for the lookup by provenance, C28 for the unrealized addresses | decided; the block kind and the lookup with stage 1, the rest with stage 1b |

### Stage 2: the boundary

| | Change | Depends on | State |
|---|---|---|---|
| C20 | External calls expose: at a call, the blocks the arguments reach, closed under stored pointers, are exposed; `captures(none)` exempts an argument after the return; externally visible globals start exposed | decision 7 | to do, after C19 |
| C21 | An `ExtObs` instance for the exposed memory (between `no_obs` and `full_obs`), with `obs_put` merging the answer into the state | decision 7 | to do, after C19 |
| C29 | Provenance at the boundary: the observation presents arguments and exposed memory as bytes and addresses, with no provenance; a pointer that comes in (returned value, snapshot) is reconstructed as by `inttoptr`, an angelic choice among the exposed provenances; `noalias` on a return gives a fresh provenance at the call site. The laws of `ExtObs` must allow that putting back loses provenance (C8). Designed within C19, with `inttoptr`. | decisions 13 and 14 | decided; to do, with C19 |
| C25 | The answer of `ExternalCall` as a snapshot: the outcome (return or unwind) and the new contents of the writable observed memory; `obs_put` merges it or raises UB. Today the answer is `O * dvalue` and `obs_put` cannot fail. | decision 8 | to do, with C21 |
| C30 | Call attributes in `ExternalCall`: the event carries the attributes of the call (of the call site and of the callee's declaration), which today it does not (`ExternalCall o t f args`). Needed by the relation (`willreturn`, `nounwind`: decision 15, Q18), by the observation and the guard (`readonly`, `captures`, `memory(...)`: decisions 7 and 8), and at the call site (`noalias`, and the attributes that create poison: decision 14). Which attributes, and in what form, to be chosen. | decisions 7, 8, 14, 15 | decided; to do, stage 2 |
| C9 | A guard on the answers of external calls, raising UB: the snapshot writes only to exposed, writable, live memory. No check on pointers in the answer (decision 14). Also: non-return and `willreturn`. | decisions 7, 8 and 14; the starting point that a call may not return | the guard decided, after C19; non-return pending |
| C18 | The guard on answers of external calls raises UB (now part of C9) | decision 8 | decided; see C9 |
| C8 | Make `ExtObs` relative to its state type so lenses compose; "fine implies coarse" (P19) by interpretation | decision 7 | to do |

### Stage 3: the relations

| | Change | Depends on | State |
|---|---|---|---|
| C6 | A value (poison) refinement `⊑` within one model, lifted to bytes, aggregates and memories, in place of equality in `Lvrel`; and the monotonicity of the semantics in it | decision 8 | decided; to do |
| C26 | The label relation of observational refinement: calls related by `⊑` on arguments and observed memory, answers by equality (in place of equality on both in `Lvrel`); needs C6 | decision 8 | to do |
| C22 | The matching of questions is directional: every block observed in the source is observed in the target, same address, related bytes; the target may observe more (part of C26) | decision 24 | decided; to do, stage 3 |
| C7 | Lift `ObsRel`, `ObsRelOK`, `ask_ExternalCall`, `ans_ExternalCall` out of `Theory/I2F` into a family of refinements indexed by a relation on observations; I2F becomes an instance | decisions 7 and 8 | to do |
| C10 | Observational refinement does not relate final states: the total relation on the final state, poison refinement on the returned value. `refine_bot` asks for equal final states today; that may remain as a stronger open refinement, under a name that says so. | decision 10 | decided; to do |
| C27 | The bridging lemma: a relation on states used by an open refinement is stable under merging one snapshot into two related states | decision 8 | to do |
| C32 | State observational refinement with the source in the infinite model and the target in the finite model, OOM allowed to the target at any point; the pass refinements stay within the infinite model. The infinite model can end a run with OOM, by the placement choice (decision 25); what the statement needs is that it can always place. Uses `Theory/I2F` and C11. | decision 16 | decided; to do, stage 3 |
| C13 | The reference definition with angels: behaviour sets with union for demonic and intersection for angelic choice, refinement as inclusion; `wsim` proved sound for it (P13). `tref` has no angels today. | decision 18 | decided; to do, stage 3 |
| C39 | The standard function-level refinement (D22, decision 28): `wsim` on state-interpreted bodies with `callS` events, under the convention of O7 (bijection on the ids of shared blocks, equal addresses, `⊑` on contents, frame condition), parameterized by what is shared. Theorems: reflexivity; adequacy, from `wsim_mrecS` and `interp_mcfg_denote_mcfg`. Transitivity not required. The bijection is in from the start. | decisions 23 and 28 | decided; stage 3 |
| C44 | Invariance of the semantics under renaming of allocation ids: check that nothing inspects an id except for equality and membership in the exposed set, and prove it; it is the part of reflexivity that the bijection costs. The bump counter stays. | decision 28 | decided; stage 3, with C39 |
| C46 | Module refinement (decision 31): adequacy stated for a relation on calls that is the standard convention at shared functions and chosen by the pass at private ones, with source-only and target-only functions; the initial bijection on exported functions, exported globals and the entry point; linking as union of tables. Needs linkage to have a meaning in the model: check what the semantics keeps of it. | decision 31; C39 | decided; stage 3 |
| C40 | Unary facts (D23, decision 32). In ctrees: a conjunction rule for `wsim` and a postcondition of the source; a rule for postconditions through `mrecS`, from a unary specification of each function. In Vellvm: the frame condition and the attributes as the standard specification at calls; a standard form for analysis results (a map from program points to state predicates, with a proof of invariance); the lemma that writing a fact into the program is a refinement when the source satisfies it. | decisions 23, 28 and 32 | decided; stage 3 |

### Stage 4: theorems about the model

| | Change | Depends on | State |
|---|---|---|---|
| C14 | Prove deadlock-freedom of the model: every reachable state of the model of a program has a transition or has returned, for every resolution of the choices. Today `Theory/Progress` covers the interpreter under its scheduler settings only. | decision 3 | decided; to do |
| C15 | Audit the choices against the rule: each `Br` of the model (`DrawB`, `MemB`) has its filter directly under it and a proof that a candidate is accepted; `freeze` at a type with no value and allocation with no free address end in failure or OOM, not in `Stuck` | decision 2 | decided; to do |
| C16 | Audit the cycles: every cycle of the denotation and of interpretation has a `Step` (no `Guard^ω` from a loop of handled events). Part of C14's proof; it also fixes what may be dropped if `stepping` is ever removed. | decision 3 | decided; to do |
| C35 | Consistency: the behaviour set of every program is non-empty. From: any two resolutions of an angelic choice that are not UB are ordered by refinement. | decision 18 | decided; to do, stage 4, after C19 |

### The ctrees library, independent

| | Change | Depends on | State |
|---|---|---|---|
| C11 | Transitivity of `wsim` across different event signatures (P3), in the ctrees library | none | to do |
| C12 | Compatibility of `wsim` with strong simulation on the source side (P5), in the ctrees library | none | to do |
| C38 | Relate `wsim` to Chappe's simulation: with no angels, no cuts and equal labels, `wsim` implies it (and, if true, the converse). In the ctrees library; needs an instance of his family on the ask/receive transitions. | decision 22 | to do; low priority |

### Later, or not in this version

| | Change | Depends on | State |
|---|---|---|---|
| C17 | A semantics for `mustprogress`, and for `willreturn` on a defined function; candidate: an angelic bound on silent iterations (O12, option d) | decision 17 | later; not in this version |
| C31 | UB moves back across `willreturn nounwind` calls: a predicate on events in `wsim` (ctrees), instantiated in Vellvm | decisions 15 and 17 | later; not in this version |
| C34 | Pure external functions (`memory(none)`, `willreturn`, `nounwind`): calls that LLVM may delete or merge, and so cannot be visible events | none | a known gap; not in this version |
| C37 | Callbacks from an external function into the module | decision 20 | out of scope; a known limit |
| C42 | A relational program logic for open refinements (D21), developed here or after Velliris, Simuliris, CCR and CRIS | decision 23 | later; after C39, C13 and stage 2 |
| C23 | `volatile` loads and stores | decision 9 | left out for now; a known gap |

## 12. Appendix: experiments with LLVM

The input given to `opt -O2 -S` (Homebrew LLVM 23.1.6) on 2026-12-16.
Results and reading: section 6, O8, "When the two sides expose
different things".

```llvm
declare void @ext()
declare void @sink(i64)

; 1. a dead ptrtoint, nothing else
define i64 @dead_only() {
  %p = alloca i64
  store i64 1, ptr %p
  %d = ptrtoint ptr %p to i64
  call void @ext()
  %v = load i64, ptr %p
  ret i64 %v
}

; 2. dead ptrtoint exposes; address obtained without exposing; inttoptr of it
define i64 @dead_plus_addr() {
  %p = alloca i64
  store i64 1, ptr %p
  %d = ptrtoint ptr %p to i64
  %a = ptrtoaddr ptr %p to i64
  %q = inttoptr i64 %a to ptr
  store i64 2, ptr %q
  %v = load i64, ptr %p
  ret i64 %v
}

; 3. same without the dead ptrtoint: per the RFC the store is UB
define i64 @addr_only() {
  %p = alloca i64
  store i64 1, ptr %p
  %a = ptrtoaddr ptr %p to i64
  %q = inttoptr i64 %a to ptr
  store i64 2, ptr %q
  %v = load i64, ptr %p
  ret i64 %v
}

; 4. the address escapes only as an integer (ptrtoaddr), then an unknown call
define i64 @addr_escapes() {
  %p = alloca i64
  store i64 1, ptr %p
  %a = ptrtoaddr ptr %p to i64
  call void @sink(i64 %a)
  %v = load i64, ptr %p
  ret i64 %v
}

; 5. the same with ptrtoint
define i64 @int_escapes() {
  %p = alloca i64
  store i64 1, ptr %p
  %a = ptrtoint ptr %p to i64
  call void @sink(i64 %a)
  %v = load i64, ptr %p
  ret i64 %v
}
```

The input for the pointer comparisons of O10 (decision 26), same tool:

```llvm
declare void @sink(i64)

define i1 @one_cmp(ptr %x) {
  %p = alloca i64
  %c = icmp eq ptr %p, %x
  ret i1 %c
}

define i1 @two_cmp(ptr %x, ptr %y) {
  %p = alloca i64
  %c1 = icmp eq ptr %p, %x
  %c2 = icmp eq ptr %p, %y
  %c = or i1 %c1, %c2
  ret i1 %c
}

define i1 @two_allocas() {
  %p = alloca i64
  %q = alloca i64
  %c = icmp eq ptr %p, %q
  ret i1 %c
}

define i1 @adjacent() {
  %p = alloca i64
  %q = alloca i64
  %e = getelementptr i64, ptr %p, i64 1
  %c = icmp eq ptr %e, %q
  ret i1 %c
}

define i1 @order() {
  %p = alloca i64
  %q = alloca i64
  %c = icmp ult ptr %p, %q
  ret i1 %c
}

define i1 @against_int(i64 %i) {
  %p = alloca i64
  %x = inttoptr i64 %i to ptr
  %c = icmp eq ptr %p, %x
  ret i1 %c
}

define i1 @cmp_and_addr(ptr %x) {
  %p = alloca i64
  %a = ptrtoaddr ptr %p to i64
  call void @sink(i64 %a)
  %c = icmp eq ptr %p, %x
  ret i1 %c
}
```
