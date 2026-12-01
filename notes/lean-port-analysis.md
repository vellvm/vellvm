# Porting Vellvm to Lean

*Implications, lost statements, and unconsidered challenges — based on the Rocq repository as of 1 December 2026 (HEAD `7f0610c`).*

Scope assumed: a proofs-first Lean port using QPF/polynomial-functor coinductive types, built on a Lean ctrees library developed alongside the ongoing Rocq migration from itrees to ctrees. The Rocq development is 87 files and about 50k lines. It depends on paco, itree, ExtLib, Flocq and Equations, and it vendors CompCert's `Integers.v` and `Floats.v`. Its main proof is the infinite-to-finite memory refinement (`Theory/I2F`), and its executable side is an OCaml extraction plus a menhir front end that runs 542 `.ll` tests.

## 1. Which theorem statements are lost?

Essentially none at the level of logic. Lean's type theory proves strictly more than Rocq's: uniqueness of identity proofs (UIP), definitional proof irrelevance, function extensionality, propositional extensionality and quotients are all built in. The repo's uses of `JMeq_eq`, `ProofIrrelevance` and `inj_pair2` become theorems rather than axioms. Prop-valued nondeterminism (the `-> Prop` sets of behaviours) carries over unchanged, since Lean's Prop is impredicative too. What changes is the form or meaning of certain statements, in five places.

**Statements that rely on computation.** There are 40 `Defined` lemmas and about 60 `vm_compute`/`cbv` uses. One comment in `DynamicTypes.v` says outright that a lemma is `Defined` so that `eval_int_op` can reduce. In Lean, a `theorem` never computes, so these must become `def`s producing `Decidable` or `Bool`. Worse, functions defined by well-founded recursion are irreducible to the kernel by default. Any statement proved by "it reduces" must be restated as an unfolding lemma or reproved, or the function must be written with structural recursion.

**Statements that silently use cumulativity.** Lean has no universe cumulativity. A ctree's shape includes `Σ X : Type, E X` (and similarly for branch effects), so `ctree E R` lands in `Type 1`. In Rocq that bump is invisible. In Lean, anything that puts a tree, or something living in `Type 1`, into an event's answer type or a state type needs `ULift`. Polymorphic statements like "for all `E : Type u → Type v`" are fine, but statements mixing levels must be rewritten. Vellvm's own events mostly return dvalues, so the semantics are probably safe. The generic ctree library (higher-order effects, `interp` into transformer stacks) is where this bites.

**Statements about bisimilarity change shape, mostly for the better.** On M-types in Lean, bisimulation implies equality, so structural bisimilarity (`equ`, or `eq_itree`) becomes propositional `=`, and `rw` just works. This gain is smaller for ctrees than for itrees: `sbisim` and weak bisimilarity are coarser than structural equality, so they remain separate relations.

**Statements about floats.** These are stateable but unprovable until you have a float model. Lean's `Float` is an opaque native double you can't reason about, and there is no mature Lean counterpart of Flocq as far as I know. If you axiomatize the float operations, every float-specific theorem (NaN handling, conversions, the `IEEE754_extra` results) becomes vacuous or unprovable.

**Statements about the executable artifact.** `I2F_interpreter_param` is about a Gallina interpreter that also gets extracted and run. In Lean you can still state it, but in a proofs-only port nothing is actually run. The theorem survives, but the evidence that the semantics matches real LLVM does not (see Section 3).

## 2. Proof-engineering challenges

**Generalized rewriting is probably the biggest gap.** The codebase has 65 `Proper` instances, over 100 uses of `eutt`/`eqit`, over 300 uses of `rutt`, and an equational theory built on `setoid_rewrite`. As far as I know, Lean 4 core and Mathlib have nothing comparable to Rocq's generalized rewriting; Mathlib has `gcongr` and congruence lemmas, but not rewriting under arbitrary relations with Proper-style instance search. You have two partial escapes:

- **Quotients.** You can quotient ctrees by `sbisim`, since it is an equivalence. Every operation on the quotient still needs its congruence proof, though, so the work moves rather than disappears.
- **The heterogeneous relations can't be quotiented at all.** `rutt` and the `ruttc` cut-off variant are exactly what I2F is built on, and they relate trees of different types.

Realistically, someone writes a setoid-rewriting tactic in Lean. Lean's metaprogramming makes that feasible, but it should be budgeted as its own subproject.

**A coinduction library.** Coinductive predicates are not a problem: a greatest fixpoint over Prop works fine with an impredicative Prop. What you actually need is an equivalent of paco (`gpaco`, accumulation), or of the companion/up-to library the Rocq ctrees use. The up-to techniques (up-to bind, up-to transitivity, up-to guards) are what make the proofs tractable, and porting them well determines how pleasant everything downstream is.

**Corecursion ergonomics with QPFs.** Beyond the accepted performance cost, there is a proof-writing cost:

- Corecursors produce one layer per step, so `bind`, `iter`, `interp`, `mrec` and the ctree operations all need explicit state encodings (e.g. a sum of "still in the left tree" and "now in the continuation").
- The unfolding equations (`dest (corec f x) = ...`) hold only propositionally, so where Rocq uses `cbn` you'll rely on a disciplined set of simp lemmas.
- There's no `cofix` tactic, so every coinductive proof is an explicit bisimulation or library combinator.

**Numerics.** This is a mix of big gains and a real gap. `Integers.v` is 4.3k lines, and CompCert's integer API appears roughly 2,000 times across 46 files. Lean's `BitVec n`, with `bv_decide` and its overflow predicates, is a better foundation for LLVM `iN` semantics, but every proof touching it gets rewritten, not translated. The ~2,700 `lia`/`ring`/`nia`-style lines map well to `omega` and `grind`, though nonlinear goals need Mathlib's `nlinarith`. For floats, consider defining IEEE-754 operations directly as functions on `BitVec 32/64`, in the style of softfloat. That gives you something both executable and provable without porting all of Flocq.

**Datatypes and recursion.** `dvalue` and `dtyp` are nested inductives (`list dvalue`), and the Rocq code turns off elimination schemes to hand-roll induction principles. Lean handles nested inductives natively, and functional induction largely replaces Equations. The catch is the well-founded-recursion irreducibility issue noted above.

**Parameterization.** The `Params`/`IPtr`/`Provenance`/`Pointer`/`Sizeof` class hierarchy, with its Prop-valued `...Theory` law classes, maps to Lean classes reasonably well. Three smaller details to watch:

- The `Module Type` functor in `Integers.v` and `Parameter ppc64` in `Archi.v` need to become structures or `variable`s.
- Lean's `variable` only includes section variables that appear in a theorem's statement, which differs subtly from Rocq's `Context`.
- There's an `Axiom Zlog2_log_inf` in `ParserHelper.v` that should just be proved.

## 3. Aspects that may not have been considered

**Losing the executable semantics is the most serious risk.** Vellvm's credibility as an LLVM semantics comes largely from differential testing: the `tests/` directory, including `clang-bugs` and `llvm-arith`. In a proofs-only Lean port, those tests no longer exercise the Lean definitions, so nothing tells you if a ported definition drifts from LLVM or from Rocq Vellvm. Plan for a separate executable interpreter in Lean, written with fuel, `partial def`, or Lean's newer `partial_fixpoint` for monadic definitions. Alongside it, prove a fuel-bounded agreement theorem against the QPF ctree model. That gets the test suite back and adds a meaningful theorem.

**The front end.** Vellvm parses `.ll` with menhir and OCaml. The cheapest option is to keep the OCaml parser, serialize the AST (as JSON or S-expressions), and deserialize it in Lean, with a round-trip test to keep the two ASTs aligned. Writing a Lean parser for LLVM IR is a project in itself.

**Tracking upstream.** Rocq Vellvm is very active; PRs #495 and #496 (integer intrinsics, `icmp` on pointers via `ptrtoaddr`) landed in mid-November 2026. Without a policy on which version is canonical and how changes propagate, the fork drifts fast. Shared tests are the only practical way to detect divergence.

**Sequencing.** The I2F README itself says the refinement is proved for the interpreter and must be redone for the model "in a different monad", meaning the ctree transition. Porting the itree-era I2F proofs now would be wasted effort. Port definitions first (Syntax, DynamicValues, Operations, the memory model interfaces) while the Rocq ctree migration settles, then port proofs from the ctree version directly.

**Mathlib as a dependency.** QPFTypes builds on Mathlib's QPF machinery, so you inherit Mathlib's rapid churn and build times. You'll need pinned toolchains and a regular bump cadence, or a decision to vendor what you need.

**Licensing.** `Integers.v` and `Floats.v` are CompCert files, dual-licensed under the LGPL and the INRIA non-commercial agreement, and Flocq is LGPL. A Lean translation of them is arguably a derivative work. That matters if you ever want to upstream pieces into Mathlib or Lean core, which use Apache 2.0. Rebuilding on `BitVec` and your own float model avoids the issue rather than inheriting it.

**Overlap with existing Lean work.** The lean-mlir project has, as far as I know, formalized LLVM integer semantics with poison in Lean and uses `bv_decide` for peephole verification. That's an opportunity to share an integer and poison layer, and a risk of two subtly different "LLVM semantics in Lean." Worth contacting them early.

**Axiom policy.** Lean's tactics and Mathlib freely use `Classical.choice`. If anyone cares about constructivity or a minimal axiom footprint, decide that up front, because it's very hard to retrofit.

## Bottom line

The expressiveness question has a reassuring answer. The real costs are generalized rewriting, up-to coinduction infrastructure, floats, and keeping an executable semantics alive so the port stays honest.
