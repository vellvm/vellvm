# Series X: design log

The design concerns that came up while the relations of the proofs
were indexed by a world and the implementation by late binding was
proved to refine the model (C36).  Each entry says what came up, the
options, and what was done; where Steve decided, the entry ends with
the decision and its date.  The work took the most general option each
time, so that any other choice is a restriction of what is there.

The entries were written while the files were drafts outside the build,
and name them as they were then.  Where they are now, under
`src/rocq/Theory/`:

| In the entries | Now |
|---|---|
| `WSimK*.v` | `WSimK/` |
| `World.v`, `RefTotalK.v` | `World.v`, `RefTotal.v` |
| `DenotationRelationsK.v`, `DenotationRulesK.v`, `FreezeMonotoneK.v`, `ExpMonotoneK.v`, `InstrMonotoneK.v`, `IntrinsicsMonotoneK.v`, `HandlersMonotoneK.v`, `TopLevelMonotoneK.v` | the file of the same name without `K`, which also keeps what stayed of the file of series V |
| `OneWorld.v` | `ModelMonotone.v` |
| `ModelInvariant.v` | `MemoryInvariant.v`; its last lemma in `ImplRefinesModel/HeapObject.v` |
| `ProvenanceLaws.v` | `ImplRefinesModel/ProvenanceLaws.v` |
| `MemRelK.v` | `ImplRefinesModel/LateRel.v` |
| `HandlersLateK.v` | `ImplRefinesModel/HandlersLate.v` |
| `AngelWorld.v` | `ImplRefinesModel/AngelWorld.v`, `LockstepMemory.v`, `MemoryEventsLate.v`, `IntrinsicsLate.v`, `ImplRefinesModel.v` |
| `C36Bottom.v` | `ImplRefinesModel/InterpreterRefinesModel.v` |

## 1. Metadata and attributes on an answer that is not of its type (2026-12-22, `InstrMonotone.v`)

**Where.** Two places in the denotation rewrite a value that an event
answered and then hand it on without testing it against its type:

- a load: `value_metadata_range` (`!range`), then `apply_value_attrs`
  (`!nonnull`, `!align`, `!noundef`), then `lwrite`;
- the result of a call: `check_call_return` does the same with the
  return attributes.

**What goes wrong.** With `ref_to` as `test_at` ("the target's value
refines the source's, and is of the type if the source's is"), these
rewrites keep the refinement but do not keep the second half.  At
`<2 x i32>`, with a range that excludes `n`:

- the source's answer `<i64 n, poison>` is not of the type; `!range`
  makes its first lane poison, the vector is then all poison, and
  `canonicalize_agg` gives `poison`, which is of the type;
- the target's answer `<i64 n, ptr p>` refines it; `!range` gives
  `<poison, ptr p>`, which is not of the type.

The pair goes in related by `test_at` (vacuously) and comes out not
related: the source's local later passes `assert_typed` and the target's
fails.  So monotonicity itself fails on this pair of answers, not only
its proof.  The example is argued by hand from the definitions
(`Attributes.v:250-262`, `DynamicValues.v:960`); it is not checked in
Rocq.  `nofpclass` on an aggregate rebuilds with `canonicalize_agg` in
the same way, so I expect it to fail likewise (not worked out).

Series V did not meet this: its `ref_to` was "related at the type, or
the same value", and the second case made the two sides the same tree
(`apply_attrs_same`, the second case of `load_metadata_mono`).  That
case went with `EP`.

**What the drafts do.** `InstrMonotone.v` states the two facts it needs
as hypotheses at the head of its section, marked NOT TRUE:
`range_test` (`value_metadata_range` keeps `ref_to`) and `attrs_test`
(`value_attrs_poison` keeps `ref_to`).  They are used by
`denote_load_monoK` and `check_call_return_monoK` only, and reach
`denote_function_monoK`.  Everything else in the file is proved without
them.  They must go before anything moves to `src/`.

**Options.**

1. *The denotation tests an answer before it uses it.*  Add
   `assert_typed (Some dt)` after `load` in `INSTR_Load` and on the
   value in `check_call_return`, as is already done after `Conv`,
   after `InBounds`, and in `cmpxchg`/`atomicrmw`/`va_arg`.  Then the
   source fails or the two are related at the type, and the lemmas of
   series V on `vat` apply.  A change of `Denotation.v` and
   `Attributes.v` (two lines); both hypotheses disappear.  This is what
   I would do.  It also makes "what is loaded is tested" uniform.
2. *The rewrites leave a value that is not of the type alone.*
   `value_metadata_range` and `value_attrs_poison` return their
   argument when `dvalue_has_dtyp` fails.  Same effect on the proofs,
   but the test is hidden inside pure functions, twice.
3. *A stronger relation on these answers.*  I found none that is total
   on the target's side and is not "same value" again: "of the type on
   both sides or on neither" fails on the same example.
4. *Handlers only answer values of the type*, and the relation on
   answers says so.  Then it is not total on the target's side, which
   the simulation asks of it (decided 2026-12-21: a related answer is
   asked at every event).

**Decided (Steve, 2026-12-22): option 1.**  `INSTR_Load` tests the
answer of `load`, and `check_call_return` tests the value, with
`assert_typed`, before metadata and attributes are applied.  The two
hypotheses are gone from the drafts; `denote_load_monoK` and
`check_call_return_monoK` go through `assert_typed_testK` and the
lemmas on `vat`.  The test found that `putchar` and `puts` return an
`i8` where the call names `i32` (tests `ll/hello.ll`, `ll/printf.ll`);
both now return an `i32`, and the suite is at its baseline, 4200 of 4227.

## 2. What is stored need not be of the type (2026-12-22, `store_monoK`) — SUPERSEDED by entry 14

`ask_Memory` relates the two stored values by `ref_to`, so `store_monoK`
takes `ref_to dt v' v`, not `vat dt v' v`: the target may store a value
where the source stores one that is not of the type.  Every use in the
denotation has `vat` and weakens it.  This is the general choice and
matches "the target's `store p', 5` refines the source's
`store p, poison`".  The handlers have not been ported, so whether the
memory can honour this question is untested.

## 3. Order of worlds for the trees with calls (2026-12-22, `WSimKRec.v`, `WSimKCatch.v`)

The three rules ported from ctrees (`wsimK_interp_mrecS`,
`wsimK_catch_ev`, `wsimK_iterS`) take the order of worlds as a
parameter, with the same order before and after.  The denotation uses
them at `Logic.eq`, as `mono_topK` and `mono_cfgK` do.  The alternative
was to state them at `Logic.eq` only; the general statement cost
nothing.

The body of a call asked at `w` is related from `w` and returns in the
world that the relation on answers allows for that call (`call_ans`).
For the denotation that is "a later world, results related there",
which `mono_call_bodyK` gives.

## 4. An iteration of the block loop starts in a later world (2026-12-22, `denote_ocfg_map_monoK`)

The addresses of the variadic arguments are related at the world the
body starts in.  The loop invariant is "the same block, in a world
later than the start", so the relation on the addresses is carried by
`RP_mono`.  Nothing to decide, but note that this uses that `ext` is a
preorder under which `RP` grows; a world structure where a pointer
relation can be withdrawn would need the addresses re-established at
each iteration.

## 5. The table of functions is keyed by allocation id (2026-12-22, `mono_call_bodyK`, `TopLevelMonotone.v`)

**Where.** `function_entry` files a function under
`prov_key (ptr_provenance p)`, the allocation id of its object, and
`Callee` answers such a key.  Series V had one table for the two sides:
`ptr_refine` gave "one provenance, or the source's is nil and the source
fails".  The drafts so far keep that shape: `ans_Memory` relates the two
answers of `Callee` by `Logic.eq`, and `mono_call_bodyK` and
`denote_mcfg_monoK` take one table (`table_monoK`, which does not
mention the world).

**The concern.** This is right for the world of C36 (the angel's
answers: both sides have the same ids).  It is wrong for series F,
where the ids of the two sides are in a bijection: the two tables then
have different keys, and `Callee` answers related keys.

**What the drafts do.** Here I did NOT take the most general option,
because it is not a local change (see below).  `TopLevelMonotone.v`
asks one more fact of the world, at the head of its section:

    key_same : RP K w p' p ->
      prov_key (ptr_provenance p) = None \/
      prov_key (ptr_provenance p') = prov_key (ptr_provenance p)

("the source's pointer names no object, or the two name the same").
It is used once, in `function_entry_monoK`.

**Options.**

1. *Keep one table* (what is there).  `key_same` becomes a law of
   `world_laws`, or stays a hypothesis of the top level.  Series F then
   cannot use `denote_mcfg_monoK` as it is.
2. *A relation on keys in the world.*  `world` gets
   `RK : W -> Z -> Z -> Prop`; `Callee` answers are related by it; the
   two sides have two tables, related at a world: "keys related by `RK`
   hold the same monotone function, or neither holds one".  What this
   costs:
   - a totality hypothesis for keys, as `ref_total` for values;
   - the relation on tables depends on the world, and
     `wsimK_interp_mrecS` asks the bodies related at every world where
     a call may be asked.  So either the label relation says "in a
     world later than the start" (a variant of `wsimK_later` for
     questions), or the relation on tables is asked at all worlds;
   - to build the relation on tables from the addresses at start-up,
     and keep it at later worlds, `RK` must stay functional and
     injective on the keys of functions, and must agree with the sign
     test of `fn_table_of_list`.  These are laws of F's world, which is
     not designed yet.
   One world (`RK := eq`) would recover option 1.
3. *Key the table by address, not by allocation id.*  Related pointers
   have the same address (`RP_addr`), so one table serves both sides at
   every world.  A change of the semantics (`function_entry`, `Callee`),
   and it gives up "a call through a pointer with the wrong provenance
   is not a call of the function".

My recommendation is to decide between 2 and 3 when F's world is
designed, and to keep 1 until then.

**Added 2026-12-22, from the angel's world.** `key_same` is false
there too, and not only for F: where the source's pointer has the
provenance of a function and the target's is a variable that stands
for it, the two have different keys.  The pointers the table is built
from are those the allocation of the functions gave, which are no
variables, but the relation on the global environment (`RP w` at each
entry) does not say so.  A way out that needs no law of the world:
`function_entry` asks the memory for the key (`Callee`, which is what
a call does already) in place of reading it off the provenance; the
two keys are then equal by the memory's triple (`Function_key_mono`,
proved in `AngelWorld.v`).  That is a change to `TopLevel.v`, to show
you first.  For F the keys would still be related by the bijection.

## 6. External calls after interpretation (2026-12-22, `HandlersMonotone.v`)

This is the question you set aside on 2026-12-21 ("the bottom of C36:
to discuss when it is reached").  It is reached.

**Where.** After the states are interpreted an external call carries
an observation of the state, and is answered with an observation and a
value; `fused_ext` puts the observation back.  Series V related the
two calls by `Ro` on the observations and answered them the same on
both sides (C26), which used that a value refines itself.

**The concern.** Before interpretation the drafts relate the two
answers of an external call by `ref_to`, in a later world (decided: a
related answer at every event, no "same value").  After interpretation
three things have to be chosen together, and they pull apart:

- "the same answer, the same world" (the plan's sentence for C36)
  needs `vref (RP K w) v v` for whatever the environment answers,
  which is reflexivity: true of the angel's world, false of F's;
- "related answers, in a later world" has every answer of the target
  matched (by `ref_total`), but then the states must be related in
  that later world, and the relation on memories is not asked to go
  to later worlds.  With `no_obs` this is exactly "the memories stay
  related when the world grows at an answer";
- how the two observations of the answer are related, which series V
  had as equality.

**What the drafts do.** The relation on external calls after
interpretation is a parameter of `HandlersMonotone.v` (`ask_call`, formerly `ask_ext`,
`rcv_call`, the second with the world the answer leads to), and so is
the fact that `fused_ext` is monotone for it (`fused_ext_monoK`).  The
label relations `L_botK` and `L_angelK` are built from the parameter.
So nothing is decided, and each world gives its own reading.

**Options**, each an instance of the parameter.

1. *The same answer, the same world,* for a world with a reflexive
   `RP` (the angel's).  `ObsOK` of series V carries over at each world.
   This is C36 as the plan describes it.
2. *Related answers, a later world, and a law that the states follow*:
   the instance proves that the world it picks for an answer keeps the
   memories related.  For F this is "the bijection grows by the ids
   the answer introduces", and is where the return of a call is
   handled.
3. *The relation at the bottom does not mention a world* (addresses
   only, as the plan suggests for the final statement of C36): a last
   step, from `L_botK` to a relation without worlds, by "`RP w` gives
   one address at every `w`".  It can follow 1 or 2 and does not
   replace them.

**DECIDED (2026-12-22).** "Related answers, in a later world" (option
2) is what will be needed in the end, and it waits for series F.
Until then the external calls are read as in option 1: the same
answer, the same world, at a world whose `RP` is reflexive (the
angel's).  The parameter stays, so nothing has to be undone for F.

## 7. The memory is asked of the world, as hypotheses (2026-12-22, `HandlersMonotone.v`)

**Where.** Stage 6 of the plan: "`RS` and the memory at `mem_krel`".

**What the drafts do.** `HandlersMonotone.v` takes a relation on
memories `SRK : K -> state -> state -> Prop` as a parameter, with no
law, and two hypotheses: the handlers of the memory events and of the
memory intrinsics are monotone for it, from the world of the question
to a later world of their choosing (`memory_monoK`, `intrinsic_monoK`;
the results are `st_refK`: memories related there, the world later,
the answers related there).  Everything else is proved at any world:
the globals, the locals, the stack (which return in the world they
were asked in), the pass of the states (`interp_state_angel_monoK`),
the model (`interp_mcfg_angel_monoK`) and, with the top level,
`model_angel_monoK`.  The environments go to a later world by
`RP_mono`; only the memory does not.

So `World.v` still has no `RS`: the relation on memories is a
parameter of the handlers' file, not a field of the world.

**The concern.** The plan says stage 6 is done at an arbitrary world
structure, by restating `MemoryMonotone.v` and
`MemIntrinsicsMonotone.v` (1,800 lines) from `mem_rel` at `SR` to
`mem_krel` at `RS w`.  For that, `RS` needs laws that make the
operations of the memory monotone for every world at once: how the
bytes are related (at `RP w`), how the allocation records and the
counters are related, and which operations may grow the world.  I do
not see laws that serve the three worlds without being designed
against each: the angel's `RS` orders the counters and constrains the
tables of candidates, F's relates ids by the bijection, M's has blocks
with no address.

**Options.**

1. *Keep the hypotheses, and prove them per world* (what is there).
   The 1,800 lines are then ported once per instance; the angel's
   first, for C36, from `AngelTrial.v`.
2. *A structure for `RS` with laws*, and the memory proved once.  More
   reuse, and it needs the design above first.
3. *In between:* prove the operations that keep the world (load,
   store, free, the conversions other than `inttoptr`) once, from laws
   on the bytes only, and leave the ones that grow it (allocation,
   `inttoptr`) to each instance.

I would start with 1 for the angel's world and see what 3 can share
once a second world exists.

**DECIDED (2026-12-22).** Option 1: stage 6 is done for the angel's
world first, then the angel's world itself (stage 7); no structure for
`RS` before a second world exists.

## 8. How the well-formedness of lifetime markers enters C36 (2026-12-22, `HandlersLateK.v`)

**Where.** Stage 6 for the angel's world, which is C36: the target
reads `inttoptr` by late binding (`memM_model`), the source asks the
angel (`memM_angel`).  `HandlersLateK.v` brings the whole statement,
`interp_mcfg` against `interp_mcfg_angel` at a world
(`interp_mcfg_lateK`), down to triples of `mem_rel model_sem angel_sem`
for the operations of the memory, by `mem_rel_late_angelK`
(`MemRelK.v`).

**The concern.** Decision 34 as amended says that no dynamic rule
makes the two levels agree on a marker through a cast pointer, so "the
theorem that the interpreter refines the model assumes
well-formedness".  This is where that assumption has to be given a
form.  The triple is asked of `Set_lifetime` at every pair of related
pointers, and it is false at a pair made by `inttoptr`: the target's
pointer has the key of a provenance variable, which is the key of no
object, so `alloc_of_ptr` finds nothing and the marker is a failure;
the source's has the key of the object the angel answered.  (I ran the
interpreter on `alloca; ptrtoint; inttoptr; lifetime.start` to be
sure: it fails, where the model with the angel goes on.)  A failure of
the target is not cut at the bottom, so the hypothesis cannot be
dropped.  `Seal_object` has the same shape: it also finds its object
by `alloc_of_ptr` and fails without one.

The predicate of C51 is on the syntax.  The triple is about two
pointers.  Between them is an invariant of the run, "a local that an
`alloca` defines holds a pointer with the provenance of an object",
which no part of the development states.

The other operations that find an object by the provenance look fine
by reading (none of this is proved yet): `Free` falls back on the
block at the address and `check_access`; `Expose` has nothing to
expose, since what a variable can stand for is exposed already;
`Object_bounds` answers none, and `InBounds` then lets the target's
result stand, which refines the source's result or poison.  `Free`
will need the states to be well formed (the byte at the base of a
heap object carries its id).

**What the drafts do.** Nothing is decided.  `HandlersLateK.v` takes
the triples as hypotheses for every operation.  The angel's world is
to prove them operation by operation, and to leave `Set_lifetime` and
`Seal_object` as two named hypotheses, so the theorem says what it
rests on until the assumption has its form.

**Options.**

1. *The triple for these two is asked only of pointers that are not
   variables*: the relation on the questions (`ask_Memory`, for the
   marker and for `Seal`) is strengthened, at this layer only, to "the
   target's pointer has the provenance of an object".  Then the
   hypothesis of C36 is on the tree: every marker it asks is of that
   kind.  That is a property of the run, to be derived from C51 by the
   invariant above, later.
2. *The failure moves out of the memory*: the denotation is given the
   set of locals that an `alloca` defines and fails on any other
   marker, on both sides, before either memory is asked.  The
   semantics is then told the result of the check, which decision 34
   as amended chose not to do.
3. *`Set_lifetime` reads a variable as `Free` does* (the object of the
   byte at the address, `check_access`).  Then the triple holds with no
   hypothesis; but it gives a marker through a cast pointer a meaning,
   against decision 34.

I would take 1: it keeps decision 34, and it puts the hypothesis where
the proof uses it.  `Seal` is asked only by the initialization of a
constant global, of the pointer its allocation gave, so for it the
hypothesis of 1 is provable at the top level.

## 9. The operations that find an object by the provenance (2026-12-22, `AngelWorld.v`)

**Where.** The triples of the angel's world.  `AngelWorld.v` has the
world (the answers given to the angel), its relation on pointers
(`ptr_relK`: one address; the provenances are the same, or the
source's has no member, or the target's has a member and every member
stands for the one object the source's allows), the laws of a world,
`ref_total`, the relation on states (`SRa`: that of series V at the
pointers of the world, the target's counter of provenances not behind
the source's, the source without candidates, the angel's answers still
candidates in the target), and the triples for `inttoptr`
(`Inttoptr_prov_lateK`, the only one that moves the world), the access
check (`check_access_lateK`), reads and writes of bytes and of values,
calls through a pointer, allocation, and the frames.  Nothing is
admitted.

What is left is `Free`, `Expose` (so `ptrtoint`), `Object_bounds` (so
`InBounds`), then the conversions, `handle_memoryM` and the memory
intrinsics on top of them, and the two of entry 8.  The first three
are where I stopped, because each needs something that is yours to
decide.

**The concern, in two parts.**

*Laws of provenances.*  The proofs so far assume, as hypotheses of the
section, the laws the trial assumed (`key_total`, `key_inj`,
`prov_keys_one`, `one_not_wildcard`, `nil_not_wildcard`,
`access_keys`) and six more: `wildcard_dec`, `access_no_key` (an id
without a key may be accessed by every provenance with a member), and
four on `prov_join` (the wildcard is its unit; otherwise the result is
no wildcard, has no member if either has none, and has the members of
both).  All hold of `ProvenanceV`; I checked them by reading, not by a
proof.  The three operations left read the object off
`prov_allocation_id`, and nothing connects that to `prov_keys`.  The
law wanted is "a provenance is based on the object with key `k`
exactly when its keys are `[k]`".  It holds of `ProvenanceV`.  But it
is not enough: to know that a target provenance whose members all
stand for `k` is either *the* provenance of `k` or holds a variable, I
need the keys to be a set (no repetition), and `ProvenanceV`'s type,
`option (list N)`, has lists with repetitions that no operation
produces.  So either the type is a set by construction, or "the keys
have no repetition" becomes part of the relation and a law of
`prov_join`.  You said the provenance model will change, so I did not
choose.

*Invariants of the state.*  With a variable in the target and the
object in the source the two sides take different branches, and they
agree only on states that are well formed:

- a variable is the key of no allocation record, in the target (so
  `alloc_of_ptr` finds nothing through it; this needs "the keys of the
  records are provenances already used");
- what the angel answered is exposed in the source for as long as it
  has a record (so the source's `Expose` through such a pointer
  changes nothing, where the target's does nothing);
- for `Free`: the byte at the base of a heap object of positive size
  carries the id of the object, the block of the heap at that address
  holds that byte, and at most one heap object with no byte starts at
  an address.

The first two are about the two states together and go into `SRa`.
The third is about one state, is true of every state the model
reaches, and is stated nowhere: it is a well-formedness of the memory,
to be proved preserved by every operation.

**What the drafts do.** They stop before these.  `HandlersLateK.v`
still takes the triples of all operations as two hypotheses.

**Options.**

1. *Go on with hypotheses*: add the law on `prov_allocation_id` and
   "keys are a set" as hypotheses, the two joint invariants to `SRa`,
   and the well-formedness of one state as a predicate carried by
   `SRa` for the source, with its preservation proved operation by
   operation.  All of it in the drafts; the largest part is the
   well-formedness (I expect it to be as long as what is there now).
2. *Settle the provenance interface first*, with these laws as its
   requirements, and return to the three operations after.
3. *`Free` through a variable is left out for now* (a named
   hypothesis, like the two of entry 8), and `Expose`,
   `Object_bounds`, the conversions and the handler are done with the
   two joint invariants only.  This gets `handle_memoryM` and C36
   stated end to end with three named gaps, and puts off the
   well-formedness.

I would take 3 next, then 1's well-formedness as a piece of its own.

## 10. The split of the model from the implementation, and transitivity (2026-12-22, `WSimKTrans.v`)

**Decided in conversation (2026-12-22), not yet in any file but this.**

- Entry 9, question 1: the law "a provenance is based on the object
  with key `k` exactly when its keys are `[k]`" is fine as a
  hypothesis; "keys without repetition" is avoided by changing the
  relation (the third case asks for a variable among the target's
  members).
- A member of a provenance is to be an object or a variable, as two
  constructors.
- Provenance variables belong to the implementation only, and the
  semantics should say so by construction: the access check becomes a
  question of the model, like the angel's; the table of candidates
  and the supply of variables leave the memory state and become the
  state of a handler of the implementation; the spec answers the
  access question purely.  The value type keeps the variable
  constructor; a spec type without it (different `Params` on the two
  sides) is not for now.
- There are then two statements: refinement at the model level (both
  sides the model with the angel, no angel's world; what a
  transformation is proved against), and "the implementation refines
  the model" (one program, the two handlers, at the angel's world).
  They compose by transitivity of `wsimK`.

**What was done.** `wsimK_trans` (`WSimKTrans.v`, nothing admitted):
for three trees over three signatures, `wsimK` at `w1` between the
first two and at `w2` between the last two give `wsimK` between the
first and the last.  The composite relation on labels is "a label of
the middle tree is related to both".  It asks what the library's
`wsim_trans` asks of the cuts (the relation on questions reflects
`oom` and preserves `ub`, no event of the middle is both, an event of
`ub` is not angelic), that the two orders of worlds are preorders,
and that the middle tree's angelic events are the same in the two
simulations.  It does not ask the relations to be transitive or
functional.

**One thing to look at.** The composite world is not the pair
`(w1, w2)` but the pair with a third component: the question the
middle tree is waiting on, if any.  It is needed because the middle
label of an answer must answer the middle tree's question, and the
composite relation on answers cannot see the tree.  The proof sets
the component when the middle tree asks, and the order on composite
worlds ignores it.  The library avoids this by asking that an answer
be related to at most one answer, which our relations are not (a
value is refined by many).  If the third component is unwelcome in
the final statement, an alternative is to ask of one of the two
relations that the answer relation determine the middle question;
I did not find a form of that which the relations at the bottom
satisfy.

**DECIDED (2026-12-22).** Keep the third component of the composite
world.  To revisit if it causes trouble later (for instance in the
final statement, or when a composite is composed again); the
alternative above is the fallback.

**Not done.** The split itself (definitions in `src/`, to be shown
first); restating the two theorems in the split form; the lemma that
brings the composite world back to a statement without worlds, if one
is wanted at the very end.


## 11. The implementation as a wrapper around an unchanged model (2026-12-22)

**DECIDED (2026-12-22, Steve).** This replaces the form of the split
sketched in entry 10 (a `Var` constructor for members and a question
`Astands` of the model).  The model has neither.  It knows the
provenance of an object, the wildcard and "none", and its access
check is `access_allowed` or undefined behaviour.  Its one angelic
question stays as it is.  Correctness and fidelity of the model are
the main concern; the implementation is justified against it by one
theorem.

The implementation is a wrapper around the model's memory handler.
It answers the angel with a provenance reserved from the model's own
supply, which to the model is the provenance of an object that is
never allocated.  It keeps the table of candidates as its own state.
Before a memory event that accesses memory through a pointer, it
looks up the object at the pointer's address; if the table lets every
member of the pointer's provenance stand for that object, it narrows
the table and gives the model the event with the pointer re-labelled
as that object's.  Otherwise it gives the model the event unchanged,
and the model's own check decides.  The design itself is in
`split-design.md`.

**Terminology fixed in the same conversation.** "Late binding" names
only what the implementation does with the angel's answer.  The
model does not delay addresses today: an object gets its address at
allocation, by a demonic choice.  Addresses given on observation are
series M (decisions 26, 29, 30, 36), not implemented.

**Series M (checked by reasoning only; M has no sketch).** No blocker
found.  A candidate of a variable is an object that was exposed, and
exposing it observes its address, so a candidate always has one.  The
pointer the wrapper resolves came from an integer, so it has an
address.  A block realized later at that address was not exposed when
the pointer was made, so it is not a candidate, and the model has
undefined behaviour under every answer.  What M will revise: the
lookup "object at an address" (memory indexed by block), what
"reserved" means on M's pointers, and the world of the
implementation theorem, which becomes a product if the implementation
goes on choosing addresses at allocation.  To redo when M has a
sketch.

**DECIDED (2026-12-22, Steve), on `split-design.md` open point 2.**
The implementation's reading tells the table by the event `Reserve`,
handled inside the implementation's memory handler; `memM_tree` keeps
its `reading` parameter, which is the one hook the model leaves for
the implementation.  Handling the model's own event `ExposedProv` in
the implementation was considered and set aside: a reserved
provenance is not a legal answer of that event (its type says
"exposed object"), and a handler of it does not see the supply of
provenances.

**DECIDED (2026-12-22, Steve), on `split-design.md` open point 1.**
Empty heap blocks stay as decision 35 has them: placed as a block of
one byte, holding no byte, freed like any other.  (Considered and set
aside: `malloc(0)` allocating one real byte, and a guard byte.)  The
wrapper finds such a block by its key, so the provenance interface
gains a function from a key to the provenance of the object with
that key.  Steve: it may be needed for other features anyway.


## 12. The split is made in `src/` (2026-12-22, uncommitted)

Steve: "We should restate the monotonicity proofs against the model
as part of the split.  Go ahead and make changes 1-4 in src."

**What `src/` now says.**

- `Interfaces/Provenance.v`: `key_to_prov`, with the law
  `key_to_prov_key`.
- `Implementations/Memory.v`: the model.  `State` has no table;
  `check_access` is `access_allowed` or undefined behaviour; `Free`
  has no branch for a provenance that names no object.
  `empty_heap_block_at` stays there, unused by the model.
- `Handlers/MemoryLate.v` (new): the implementation, from
  `LateImpl.v`.
- `InterpretationStack.v`: the fused pass is defined once
  (`fused_h`), for a memory state of which the model's is a part and
  for the signature of the events left in the tree.  **`interp_mcfg`
  is now the model** (what was `interp_mcfg_angel`), with trees over
  `MCFGEmodel := ProvE +' MCFGEbot obs`.  `interp_mcfg_late` is the
  implementation, over `MCFGEbot obs` and the state `FusedL`.
  `interp_mcfg_exec` is the implementation with the scheduler.
- The relations of the bottom signature (`oom_bot`, `ub_bot`,
  `refine_bot`, `mono_bot`, `F2I_bot`) are those of the model, with
  the angel's event angelic on both sides (`ang_bot`).  What was
  `mono_angel` is `mono_bot`.

**A choice I made that Steve has not seen.**  The unqualified names
(`interp_mcfg`, `stepping_h`, `interp_vellvm_h`, `mono_bot`) went to
the model, and the implementation got the suffix `_late`.  Series V
was already stated at the angel (`mono_angel`, `interp_mcfg_angel`),
so "restating against the model" was a renaming plus the removal of
the detour through `translate inr1`.

**What was removed, and is owed back.**

- `F2I_interpreter_gen`, `F2I_interpreter_main` (the interpreter in
  finite memory refines the model in infinite memory).  They went
  through "the interpreter refines the model", which was true by
  construction when the model was late binding.  Now it is C36.
- `interpreter_gen_refines` is stated against `interp_mcfg_late`, not
  `model_gen`, for the same reason.
- From `MemRelModel.v`: `model_sem`, `exec_sem` and their adequacy
  (`mem_rel_model`, `mem_rel_exec`, `mem_rel_angel_model`,
  `mem_rel_angel_exec`).  From `MemoryExec.v`: `mem_run` and
  `refine_memM_model`.  They were about late binding as a reading of
  the memory monad with the table in the state, and nothing used them
  but each other.  What C36 needs in their place is about
  `late_memory`.

**Checked.**  The whole of `src/rocq` builds; the interpreter builds.
The test suite passes 4200 of 4227, the baseline recorded in the
implementation plan, with the same 27 failures (attributes of calls,
and a store before `lifetime.start`), none about `inttoptr`.

**Not done.**  The drafts of this directory build up to
`IntrinsicsMonotone.v`.  `HandlersMonotone.v` and
`TopLevelMonotone.v` need the port that `HandlersMonotone.v` got
(the model's signature directly, no `translate inr1`).  The drafts
about the old pairing (`MemRelK.v`'s adequacy, `HandlersLateK.v`,
`AngelWorld.v`) are to be rewritten for the new one, and `LateImpl.v`
is superseded by `Handlers/MemoryLate.v`.  C36 is to be restated:
`interp_mcfg_late t (late_init σ)` against `interp_mcfg t σ`.
`build.sh` reports OK over a stale `.vo`; remove the `.vo` files to
see the true state.


## 13. C36 restated against the split: the layers, and what is proved (2026-12-22)

C36 is now `interp_mcfg_late t (late_init σ)` against `interp_mcfg t σ`.
The proof has three layers, and the first two are done.

**The pass (done).** `HandlersMonotone.v` was generalized: its
section `Target` takes any instance of the fused pass as the target (a
memory state `M'`, a signature `F'`, two handlers of the memory) and
keeps the model as the source.  The globals, the locals, the stack,
the events the pass does not interpret and the pass itself are proved
once (`mono_fusedK`).  The model against itself (`mono_interp_mcfgK`)
and the implementation against the model (`interp_mcfg_lateK`,
`HandlersLateK.v`) are its two instances.  What the target's signature
is asked: that it relates the uninterpreted events as the model does,
cuts running out of memory, and has none of them angelic (`ask_inj`,
`oom_inj`, `nang_inj`).  `interp_mcfg_lateK` rests on three
hypotheses: the implementation's handlers of the memory and of the
intrinsics refine the model's (`memory_lateK`, `intrinsic_lateK`), and
the external calls (`fused_ext_lateK`).

**From computations to trees (done).** `MemRelK.v` has `late_rel`:
`mem_rel` between a computation run by the implementation and one run
by the model, with the table of candidates beside the target's state.
The table changes at one rule, `LR_ans_l`: an angelic node of the
target is answered with any provenance the state has not used, and
the table gets the exposed objects as its candidates.
`late_rel_adequateK` turns it into `wsimK` for `late_run (memM_tree
late_reading m)` against `memM_angel m`.  `lock_late` brings a
lockstep pair to it with the table unchanged.  In `HandlersLateK.v`,
`late_memory_relK` and `late_intrinsic_relK` reduce the two
hypotheses to `late_rel` on the event after `resolve_memory`.

*Why a relation of its own.*  `mem_rel` takes the meaning of a choice
as a function of the monad's state, and the table is not in it.  The
alternatives were to lift the computation to a monad over `LateS`
(every operation would have to be pushed through the lifting) or to
prove syntactically that an operation has no angelic node.  The copy
is twelve rules and two lemmas.

**The angel's world (begun).** `AngelWorld.v`, rewritten for the
split.  Done, nothing admitted:

- the world and its laws, with the third case of `prov_relK` asking
  for a variable among the target's members (entry 10);
- `SRa w` between two states of the model (series V's relation at the
  pointers of the world; the target's counter not behind; variables
  among the provenances used) and `table_ok w tb` for the table (the
  angel's answers are still candidates; only variables have
  candidates); `SRL w (σ', tb) σ` is the two;
- `Inttoptr_prov_late`: the one place the world grows;
- `resolve_spec`: after `resolve`, the pointer has the source's
  address, the table is unchanged unless `bind`, and either the
  target's pointer may access whatever the source's may (`ptr_acc`)
  and the table is still good, or the source's pointer may not access
  what is at its address (`dead`);
- the model's operations in lockstep at a world (`lk`): allocation,
  the frames, and, for an address operand in `ptr_acc`, the access
  check, reads and writes of bytes and values, and a call through a
  pointer.

**DECIDED (2026-12-22, Steve): the four choices below, and `late_rel`
as a relation of its own, are accepted.**

**Choices made here.**

1. *The relation on the address operand of an access is `ptr_acc`*:
   one address, and every allocation id the source's provenance may
   access, the target's may.  It is weaker than `ptr_relK` and says
   nothing of the world.  I took it because after the resolution the
   target's pointer has the object's own provenance, which need not
   be the source's provenance as a term, and because it is exactly
   what `check_access` uses.
2. *A `dead` source pointer is handled as a second case*, not by the
   relation.  When the table lets the variable stand for the object at
   the address and the angel answered another, the target accesses
   and the source must be shown to have undefined behaviour.  That
   needs, per event, "the first thing the source does with the
   operand is check an access at its own address".  Not proved yet:
   it is the next piece (`Load`, `Store`, `Callee`, `memcpy`,
   `memmove`, `memset`).
3. *Three more laws of provenances as hypotheses*: the wildcard has
   no key; the provenance of a keyed allocation id has that one key
   and is no wildcard.  They hold of `ProvenanceV`.
4. *An invariant that is stated nowhere*: `resolve_spec` assumes that
   the byte at the address carries an allocation id with a key.  A
   byte with the wildcard's id would be accessed by a variable in the
   target with no resolution.  The model never writes such a byte, as
   far as I can see; the invariant belongs in `mem_relK` and has to be
   kept by `set_byte_raw` and `add_block`.  Not done.

**What is left of C36.**

- the `dead` case and the assembly per event (2 above), then
  `handle_memoryM` and `handle_intrinsicM` as `late_rel`, which
  discharges `memory_lateK` and `intrinsic_lateK`;
- `Conv` for `inttoptr` (from `Inttoptr_prov_late`), `ptrtoint`
  (`Expose`), `InBounds` (`Object_bounds`) and `free`: the invariants
  of entry 9 (a variable is the key of no record; what the angel
  answered stays exposed in the source; for `free`, the
  well-formedness of the heap);
- the lifetime markers and `Seal` (entry 8, open);
- `fused_ext_lateK`: an external call observes the model's part of
  the state (`late_upd`), so it should follow from the model's;
- the statement at the top: `mono_topK` of a program with itself at
  the angel's world.  `ref_total` holds there; `key_same` does not
  (entry 5, addendum, open).


## 14. C36, the events of the memory; the question of `Store` is too weak (2026-12-22)

**Done.**  The invariant of entry 13, choice 4, is in the relation:
`cell_relK` asks that the allocation id of a byte has a key, and
`resolve_spec` no longer assumes it.  What writes a byte shows it: a
write keeps the id it finds, and a new block has the id of a fresh
provenance (`key_total`).

The case of a pointer that may not access what is at its address
(`dead`) is proved for the three events that resolve an operand.
`dies σ m` says that the source's computation fails from `σ` without
changing it; `Read_byte_dies`, `Write_byte_dies` and
`Function_key_dies` give it for an access through a `dead` pointer,
and `consecutive_head` says that the pointers of a block that is not
empty start at the operand.  With them, for the implementation after
`resolve_memory` against the model (`late_rel`, the postcondition at
the same world): `Load_late`, `Store_late`, `Callee_late`, and the
events with no address operand, `MemPush_late`, `MemPop_late`,
`Alloca_late`.  A block of no bytes is not resolved and not accessed.

**OPEN, for Steve: the memory cannot honour the question of `Store`.**
Entry 2 left this untested.  `ask_Memory` relates the two stored
values by `ref_to`, which is `test_at`: the target's refines the
source's, and is of the type if the source's is.  When the source's
value is not of the type the model does not fail: the serializer
accepts, for instance, an array with the wrong number of elements and
writes them all.  The target then writes other bytes, and the two
memories are not related.  So `memory_monoK` is false for such a pair,
for the model against itself as much as for the implementation.

`Store_late` is therefore stated for values of the type on the two
sides (`dvalue_refine_at`).  Every `store` in the denotation of the
instructions has that.  Three at the top level do not
(`TopLevelMonotone.v`): the initial value of a global (it has it, and
weakens it), the string of an argument of `main`, and the array of the
addresses of the arguments, which holds answers of `alloca`, related
by `ref_to` only.

Options:

1. *The handler tests the value.*  `Store t a v` is an error when `v`
   is not of `t`.  Then the source fails where the question is
   vacuous, and `test_at` is honoured.  One line of `handle_memoryM`,
   a test at every store when the interpreter runs.  It is entry 1's
   decision again ("what is used is tested"), at the handler.
2. *The denotation tests it*: `assert_typed` before each `store` that
   takes an answer, which is the one in `allocate_args`; the question
   becomes "of the type on the two sides".  No cost at the stores of
   the instructions, and the question changes in the drafts
   (`ask_Memory`, `store_monoK`, `t_store`).
3. *The answer of `alloca` is a pointer by its relation.*  Not total
   on the target's side, which the simulation asks (as option 4 of
   entry 1).

**Decided (Steve, 2026-12-22): option 2**, as the other dynamic tests
of types in the semantics.  In `Semantics/TopLevel.v`, `allocate_args`
tests the array of addresses with `assert_typed` before it stores it,
and `initialize_global` tests the poison of a global with no
initializer (its type is not known to be without `void`).  The string
of an argument is of its type (`i8_array_typed`), so `allocate_arg` is
unchanged.  `Theory/TopLevelMonotone.v` and `Theory/I2F/I2FTopLevel.v`
are repaired; the suite is at its baseline, 4200 of 4227.  In the
drafts the question of `Store` is `vat` (`ask_Memory`, `store_monoK`,
`top_storeK`, `t_store`).  The change of `src/` is not committed.

**Left of the events of the memory**: `Conv`, `InBounds`, `Seal`
(entries 8 and 9), then the intrinsics (`memcpy`, `memmove`, `memset`
with the `dead` case and a frame lemma for the read before the write;
`malloc`, `free`, the lifetime markers).


## 15. C36 stated end to end; what was chosen while Steve was away (2026-12-22)

**FOR REVIEW.**  Steve asked me to go on with what is left of series X
for an hour, to take the most general option at each choice, and to
log the choices.  They are numbered below.  Entry 14's change of
`src/` is committed (`0a9c96e5`).  What follows is not committed.

**The statement.**  `AngelWorld.v` ends with

    late_refines_model_main args prog :
      mono_lateK angel_world ask_call rcv_call
        (res_refK angel_world SRL (ref_toK angel_world i32)) no_answers
        (interp_mcfg_late (denote_gen i32 "main" (build_main_args args) prog)
                          (late_init initial_fused_state))
        (model_gen i32 "main" (build_main_args args) prog)

The implementation by late binding, from the state with no variable,
refines the model from the initial state, at the world with no
answer.  It is proved (nothing admitted) from the hypotheses of the
section, which are the list of what C36 still owes:

- the laws of provenances (entries 9 and 13);
- `Conv_late`, `InBounds_late`, `Seal_late`: the three events of the
  memory not proved, each in the form the proof uses (`late_rel` of
  the model's computation on the two sides, at the question of the
  event);
- `Intrinsic_late`: the intrinsics, whole;
- `ext_late`: the external calls (the hypothesis `fused_ext_lateK` at
  this world), for the parameters `ask_call` and `rcv_call`.

On the way: `memory_late_angel` (the hypothesis `memory_lateK` of
`HandlersLateK.v` at this world, from the six events proved and the
three assumed), `intrinsic_late_angel`, `late_refines_model` (two
related trees, related states), `initial_late_ref` (the initial states
are related at `no_answers`), and in `TopLevelMonotone.v`
`denote_gen_monoK` and `denote_main_monoK` (a program is related to
itself at every world).

**Choice 1 (a change of `src/`, not committed): the table of functions
asks the memory for the key.**  `key_same` was false at the angel's
world (entry 5, addendum), so a program was not related to itself
there and C36 had no statement about programs.  I took the way out
that entry 5 proposed:

    Definition function_entry fid p den : MCFGtop (Z * function_denotation) :=
      k <- callee (DVALUE_Base (DVALUE_Pointer p));;
      ret (k, den).

in place of reading `prov_key (ptr_provenance p)`.  The key is then
the same on the two sides by the answer of `Callee`, at any world.
`key_same` is gone from `TopLevelMonotone.v` (both sections).  What
changes in the semantics: start-up asks the memory once per function,
and a function whose address is no function object is undefined
behaviour of the memory where it was an error of start-up ("should
not happen" in both).  `fid` is no longer used by `function_entry`; I
left the parameter.  Repaired: `Theory/TopLevelMonotone.v`
(`t_callee`, `function_entry_mono`), `Theory/I2F/I2FTopLevel.v`
(`F2I_t_callee`, `F2I_function_entry`),
`Theory/Progress/DenotationProgress.v` (`good_function_entry`).  The
tree builds; the suite is at its baseline, 4200 of 4227.  For series
F the keys will be related by the bijection, and `Callee`'s answer
relation (`Logic.eq` today) is where that goes.

**Choice 2: the events not proved are hypotheses per event, in
`late_rel` form** (entry 8 option 1 in spirit, entry 9 option 3).
`Seal_late` is asked at every pair of related pointers, which entry 8
says is false at a pair made by `inttoptr`: its hypothesis has to be
weakened to "the target's pointer has the provenance of an object"
when it is proved, and the question of `Seal` with it.  I did not
make that change; the hypothesis as stated is the too-strong one and
is marked here so that it is not mistaken for a theorem to come.

**Choice 3: `Intrinsic_late` is one hypothesis for all intrinsics.**
The lifetime markers have the problem of entry 8 and `free` that of
entry 9; `memcpy`, `memmove`, `memset` and `malloc` do not, and are
the next to prove (the `dead` case needs a lemma that the read of
`memcpy` changes nothing before the write fails).

**Choice 4: `ext_late` stays a hypothesis of the theorem, with
`ask_call` and `rcv_call` parameters; it is proved for the
interpreter's lens.**  `ext_late_no_obs` gives it for `no_obs`, with
`ask_call0` ("the same call, arguments related") and `rcv_call0`
("the answer related in the same world").  The world must not grow at
an external call: `SRa` is not kept by a later world, since a new
variable must be a provenance already used.  The theorem has not been
instantiated at `no_obs` (its other hypotheses would be restated).
For a lens that shows the memory, the two observations are of
different states and need a relation on observations that is not
designed.

**Choice 5: the theorem is at the world with no answer, from
`initial_fused_state`.**  `late_refines_model` is the general form
(any world, any related states).

**Not done, in order of what I would do next.**

1. `memcpy`, `memmove`, `memset`, `malloc` for the implementation.
2. (done: `ext_late_no_obs`)
3. `Conv`: `inttoptr` from `Inttoptr_prov_late`; `ptrtoint` needs the
   invariant "what the angel answered stays exposed in the source".
4. `InBounds`, `free`: the invariants of entry 9.
5. `Seal` and the lifetime markers: entry 8, with the weakened
   question.
6. The laws of provenances as laws of the interface, or proved of
   `ProvenanceV`.
7. From `mono_lateK` to the statement on behaviours (adequacy of
   `wsimK`), and composition with `exec_sched`.

## 16. The memory intrinsics of the implementation (2026-12-22)

`memcpy`, `memmove`, `memset` and `malloc` are proved for the
implementation.  `Intrinsic_late`, which entry 15 had as one
hypothesis for all intrinsics, is now a lemma of `AngelWorld.v`; what
is still asked is `Intrinsic_rest_late`, the same statement restricted
to the calls whose name looks up `Intr_free`, `Intr_lifetime_start` or
`Intr_lifetime_end`.  The `function_entry` change of entry 15 is
committed (`dfe0ac69`).  The drafts build from clean, 19 files,
nothing admitted.

The proof follows `Theory/MemIntrinsicsMonotone.v`, with one thing
that file does not have.  The implementation resolves the two pointers
of a copy before it runs, and a resolution may give up: the pointer is
then passed unchanged, and `resolve_spec` says that the source's
pointer is dead, that is, the source fails when it first accesses the
address.  For a load or a store that first access is the whole event.
For a copy it is not: the source reads through the first pointer and
only then writes through the second, so when the destination is the
dead one the source fails after a read that the target also makes.
The read must therefore be shown to leave both memories as they were,
so that "dead" is still true at the write.  `MemRelK.v` has a
predicate for this, `reads Q m` (a computation that only gets the
state and fails or returns), and `late_rel_reads`, which strengthens a
`late_rel` between two such computations with "the states and the
table are those at the start".  `reads_read_bytes` gives it for
`read_bytes`, with the fact that a read of a positive length returns
at least one byte; that fact is what makes the write that follows
reach its access check.

**Choice 1: one lemma for a write, `fill_late`, with three cases.**
The bytes are none and nothing happens; or the target's pointer may
access what the source's does; or the source's pointer is dead and
there is at least one byte.  `transfer_late` (both copies) and
`memset_tail_late` are built on it.  The third case asks for a
non-empty write because a dead pointer written through zero times
fails nowhere.

**Choice 2: the table is known to be good only where it is used.**
When the length is positive the implementation resolves with binding,
and the table after the two resolutions is good only if neither gave
up; when one gives up the source fails, and nothing is owed.  The
lemmas carry this as a proposition next to `ptr_acc` (`Ps`, `Pd` in
`transfer_late`, `P` in `fill_late`) and not as a fact about the table
alone.  When the length is zero nothing binds (`resolve_nobind`) and
the table is the one at the start.

**Choice 3: `resolve_b`, the resolution of an operand as a base
value.**  The handlers of the copies match on base values, and
`resolve_dv` works on values.  `resolve_dv_b` relates the two, so the
handler lemmas are stated on `resolve_b` and V's case analysis on the
shapes of the arguments (`batw`, `bat_ptrw`, `bat_samew`, `bat_intw`,
restated over `ptr_relK w`) goes through as it did.

**Choice 4: `malloc` is at the same world.**  It resolves nothing and
allocates poison bytes; `lk_allocate_bytes` is the lockstep lemma.

**What this does not settle.**  The remaining hypotheses of
`late_refines_model_main` are the laws of provenances, `Conv_late`,
`InBounds_late`, `Seal_late` (too strong as stated, entry 8),
`Intrinsic_rest_late` and `ext_late`.  Entry 15's list from item 3 on
is unchanged.

## 17. The laws of provenances (2026-12-22)

The sixteen facts about provenances that `AngelWorld.v` assumed as
hypotheses of its section are now one class, `ProvenanceLaws`, in the
new draft `ProvenanceLaws.v`, and the class is proved of
`ProvenanceV`.  `AngelWorld.v` takes an instance of the class and
restates each law as a lemma under the name its proofs already used,
so no proof changed.  The instance is found at `ParamsV`, whatever the
data layout and the pointer-sized integers.  None of the sixteen was
false of `ProvenanceV`, and none needed a change to `src/`.  The
drafts build from clean, 20 files, nothing admitted.

The laws say one thing, in four parts: the provenance of a pointer is
the wildcard or a set of keys of objects.

- *Objects.*  Every object provenance has a key (`pl_key_total`), the
  key names it (`pl_key_inj`), and a pointer to the object has that
  key as its one member (`pl_prov_keys_one`, `pl_aid_prov_keys`).
- *The wildcard.*  It is decidable, has no members, and is neither no
  provenance nor the provenance of an object.
- *Access.*  For a provenance other than the wildcard, an object with
  a key may be accessed when there is a member and every member is
  that key (`pl_access_keys`); an id with no key may be accessed when
  there is a member (`pl_access_no_key`).
- *Join.*  The wildcard is the unit; the join of two others is not
  the wildcard, has no member if either has none, and otherwise has
  the members of both (`pl_join_keys`).

**Choice 1: a class beside `ProvenanceTheory`, not new fields of it.**
The drafts cannot change `src/`, so the class is separate for now.
When the laws move to `src/` they can be fields of `ProvenanceTheory`
or stay a second class; the second keeps the laws that read a
provenance as a set of keys apart from the older ones, which a model
without that reading (series F or M, if their provenances differ)
could still satisfy.  DECIDED by Steve, 2026-12-22: a second class
when the laws move to `src/`; the change to fields of
`ProvenanceTheory` is mechanical if that is wanted later.

**Choice 2: the class is in `Type`.**  `pl_wildcard_dec` is a
decision, used to take cases in `prov_relK`'s lemmas.  The alternative
is a boolean test with a specification; I kept the form the proofs
had.

**Choice 3: membership, not equality of lists, for the join.**
`pl_join_keys` says which keys are members of a join and nothing of
their order or repetition, as Steve asked in entry 10 (no "keys are a
set").  `ProvenanceV` keeps sorted lists without repetition, which the
law does not use.

**What the laws do not cover.**  The law of entry 9, "based on object
`k` iff the keys are `[k]`" (`prov_allocation_id` against
`prov_keys`), is not among them: nothing proved so far uses
`prov_allocation_id`.  It is needed for `free`, `Expose` and
`Object_bounds`, and is true of `ProvenanceV` by its definition; it
is to be added with those proofs.

The hypotheses of `late_refines_model_main` are now `Conv_late`,
`InBounds_late`, `Seal_late` (too strong as stated, entry 8),
`Intrinsic_rest_late` and `ext_late`.

## 18. `Conv`: `inttoptr`, `ptrtoint`, `ptrtoaddr` (2026-12-22)

`Conv_late` is a lemma of `AngelWorld.v` and no longer a hypothesis:
the implementation's conversions between pointers and integers refine
the model's, at scalar and at vector types.  It rests on the laws of
provenances only.  The drafts build from clean, 20 files, nothing
admitted.  The hypotheses left in `late_refines_model_main` are
`InBounds_late`, `Seal_late` (too strong as stated, entry 8),
`Intrinsic_rest_late` (`free` and the two lifetime markers) and
`ext_late`.

The proof follows `convert_impure_mono` of `Theory/MemoryMonotone.v`
case by case, and differs from it in three places.

*`inttoptr`, both sides ask.*  This is `Inttoptr_prov_late`, which
was there: the implementation reserves a variable, the angel answers
the model, and the world maps the variable to the answer.  Because
the world grows, a conversion of a vector, which converts lane by
lane, needs a rule for a list of computations whose worlds follow one
another (`late_map_monad`, with `postA_bind`).

*The source's operand is poison, the target's is not.*  The model
returns poison and does nothing.  The implementation converts: it
reserves a variable that no angel answers for, or exposes an object.
For the first the world maps the new variable to "no object"
(`reserve_SRL` with the answer `None`, `Inttoptr_prov_tgt`); a
variable must be in the world, since only variables may have
candidates in the table.  For the second the target has exposed more
than the source, which the relation on records allows (`tgt_Expose`).

*`ptrtoint`, both sides expose (`Expose_late`).*  This is the case
entry 9 stopped at.  When the two pointers have the same provenance
they expose the same object.  Otherwise the source's pointer is based
on an object `o` and the target's has a variable among its members,
every member standing for `o`.  The source marks `o` exposed; for the
records to stay related, `o` must be exposed in the target, and the
target, whose pointer is based on no object, exposes nothing.  Both
facts need an invariant that the relation on states did not have.

**Choice 1: a new field of `SRa`, `alloc_inv`, in three parts.**
Stated of the implementation's records and its supply of provenances:

- the key of a record is the key of a provenance already used;
- an object the angel answered was used, and is exposed while it has
  a record;
- a variable is the key of no record.

The second is entry 9's "the angel's answers stay exposed", stated of
the target (the source's follows by the relation on records).  The
third is entry 9's "variables are keys of no record"; with it the
target's pointer in the case above cannot be based on an object: its
one key would be the variable.  The first is there to keep the other
two: a new record must not land on an answered key or on a variable,
and that is so because its key is that of a provenance taken fresh.

**Choice 2: allocation is no longer proved in lockstep.**  The
lockstep relation relates the states at each step and nothing else,
so it cannot say, where the record is added, that the provenance
chosen several steps earlier is new.  `allocate_bytes_late` is proved
in `late_rel`: the choice of the provenance is taken there, with what
its freshness gives (it is no answer and no variable), and the rest
runs in lockstep under the relation on states strengthened with "this
provenance is among those used".  `MemRelK.v` has the means: `stays Q
m` (every state the target puts has `Q` if those it gets have) and
`lock_stays`.  `lk_allocate_bytes` and `lk_allocate_dtyp` are gone;
`Alloca_late` and `malloc` use the new lemmas.  `lk_app_allocs` asks
in addition that the change adds no record and hides none again,
which holds of dropping records (`drop_allocs_of_keeps`).

**Choice 3: one more law of provenances, `pl_prov_aid_keys`.**  A
pointer based on one object, by `prov_allocation_id`, is not the
wildcard and has that object's key as its only member.  It is one
direction of the law of entry 9 (Steve agreed to that law as a
hypothesis in entry 10); it is proved of `ProvenanceV`.  The other
direction, and "keys without repetition", were not needed: the third
part of `alloc_inv` does that work.

Choices 1 to 3 were accepted by Steve on 2026-12-22.

**For `free`, `InBounds` and the markers.**  They find the object by
`prov_allocation_id` as `Expose` does, so the case analysis of
`Expose_late` is the pattern: same provenance, or a variable among
the target's members and then the target is based on no object.  For
`Expose` that was harmless, since the target may expose less.  For
`free` it is not: the target would fail to find the object the source
frees.  The implementation's resolution before the event is what has
to supply the object there, as it does for an access; whether
`resolve_memory` does so for `free` and `InBounds` is the first thing
to check.

## 19. `free`, proved under a premise about the model's memory (2026-12-22)

`Free_late` and `handle_free_late` are in `AngelWorld.v`: the
implementation's `free`, after it has bound the pointer to the block
at its address, refines the model's.  The drafts build from clean, 20
files, nothing admitted.  The lemmas take one premise that nothing
proved so far supplies, `heap_wf σ'`, and for that reason `free` is
not yet removed from `Intrinsic_rest_late`: the hypothesis is as it
was.

**Why a premise.**  The model's `Free` finds the block by the
provenance of the pointer: the record of the object it is based on
must be of a heap object whose base is the pointer's address.  The
implementation cannot rely on the provenance, which may be a variable,
so before the event it looks at the address (`block_at`: the object
with a byte there, or the heap block with no bytes that starts there)
and gives the pointer that object's provenance.  For an access the two
ways of finding the object agree by construction, since the model's
access check also goes by the byte at the address.  For `free` they
agree only if the memory is well formed:

    heap_wf σ := for every record of a heap object, with key o,
                 block_at σ (its base) is the object o.

When the source's pointer has the object's own provenance this is not
needed: whatever the resolution does, the target's pointer is based on
the same object.  It is needed in the other case, the source's pointer
based on `o` and the target's holding a variable that stands for `o`.
Without it the resolution could bind the variable to another object,
or to none, and the target's `free` would be undefined where the
source's is not.

**Is the premise true of the model?**  I believe so, by reading the
definitions, and have not proved it.  A heap object of positive size
has its bytes, tagged with its id, from its base on; one of size 0 is
in the heap map at its base, it is placed as a block of one byte so
that no other heap block starts there, and a later object cannot be
placed over the start of a heap block (`addr_free`).  The proof needs
more than `heap_wf` itself as its invariant: that the bytes of an
object carry its id over its whole extent, that a heap record and an
entry of the heap map come and go together, and that the frames of
the stack hold no address of a heap block (so that `mempop` frees
none).  It is an invariant of one state, with no relation and no
world in it.

**Another law of provenances, `pl_aid_prov_aid`** (18 now): the
provenance of an object is based on that object
(`prov_allocation_id (allocation_id_to_prov aid) = Some aid` when
`aid` has a key).  Proved of `ProvenanceV`.

**FOR STEVE: how the premise is to be supplied.**

1. *A field of `SRa`.*  `heap_wf σ'`, with the facts its proof needs,
   becomes part of the relation on states and every lemma about an
   operation keeps it, as was done for `alloc_inv` in entry 18.  It
   puts a property of the model alone into the refinement relation,
   and the same proofs would be owed again for every other
   refinement that needs the memory well formed.

2. *An invariant of the model, proved once, beside the refinement.*
   A predicate on states of the model, with a theorem that the
   handlers keep it (a Hoare-style statement on `memM`, no relation),
   and a rule that adds a kept predicate of the target's state to a
   `late_rel`.  The state relation of C36 then asks it of the target
   next to `SRa`.  This is my recommendation: the well-formedness of
   the memory is a fact about the model that series F and M will want
   too, and `Seal` and the lifetime markers (entry 8) are likely to
   need facts of the same kind.

3. *Leave it as the stated gap for now* and go on to `InBounds`,
   which needs none of it.

DECIDED by Steve, 2026-12-22: option 2, the invariant of the model
proved once beside the refinement.  Not started.

Under 1 or 2 the work is the same in substance: state the invariant
in full and prove that allocation, `free`, `mempop` and the writes
keep it.  That is a development of its own, of the size of the
lockstep part of `AngelWorld.v`.

## 20. The invariant of the model's memory; `free` is proved (2026-12-22, `ModelInvariant.v`)

Option 2 of entry 19 is done.  `ModelInvariant.v` is a new draft
(in `build.sh` after `MemRelK`); the drafts build from clean, 21
files, nothing admitted.  `free` has left `Intrinsic_rest_late`: the
hypothesis now names the two lifetime markers only.

**The invariant.**  `mem_inv σ` is three facts about the bytes, the
heap map and the records of one state:

1. the bytes of an object that has a record are there over its whole
   extent, and each carries an id with the object's key;
2. a heap block with no bytes has no byte at its address, and the
   address is in the heap map;
3. no two heap blocks with no bytes are at the same address.

`mem_inv_heap_wf` gets `heap_wf` (entry 19) from it: for a block with
bytes the first byte names it, by 1; for one without, no byte is in
the way, by 2, and the search of the records finds this block and no
other, by 3.  `heap_wf` moved from `AngelWorld.v` to this file.

**It asks less than entry 19 expected.**  I wrote there that the proof
would need the frames of the stack to hold no address of a heap block,
so that `mempop` frees none, and that a record and an entry of the
heap map come and go together.  Neither is needed.  When a frame or a
block is freed, `drop_allocs_of` drops the record of every object
that has a byte among the addresses freed, before the bytes go.  So
whatever a frame holds, an object that loses a byte loses its record,
and fact 1 has nothing left to say of it (`minv_drop`).  The invariant
therefore says nothing of the frames, and nothing of the provenance
counter; a key that is used again would replace the record and is
harmless to it.  The price is that the invariant does not say that a
heap object outlives the frames; nothing here needs that.

For `free` itself (`minv_free`) the one point is that removing the
entry of the heap map at the block's address takes it from no other
empty block: an empty block there is the block freed, by 3, or the
block freed has a byte there, against 2.  For allocation
(`minv_allocate`) the new bytes fall on no byte and on no start of a
heap block, which is what `addr_free` says; that is where fact 2's
second half is used, and where the footprint of one byte for an empty
heap block (decision 35) is used.  The markers of a lifetime write the
bytes of the object again with its id (`minv_fill`).

**How it is stated of computations.**  `holds Ψ m σ` (in `MemRelK.v`)
is a Hoare-style reading of one computation of `memM` from a state:
the answers to the demonic choices are those `choice_ok` allows, and
the angel's node is read in both ways the handlers have, the state
unchanged (the model's event) or with another last provenance (the
implementation's reserved one, as in `LR_ans_l`).  `keeps m` says
that `m` keeps `mem_inv`.  The theorems are `handle_memoryM_keeps`
and `handle_intrinsicM_keeps`: every event of the memory and every
memory intrinsic keeps the invariant.  They are about the model
alone, with no relation and no world.  `stays` (entry 18) is a weaker
predicate of the same kind, which cannot use `choice_ok`; I left it as
it is.

**How a refinement uses it.**  `late_rel_holds` (`MemRelK.v`) adds
what `holds` gives of the target's computation to the postcondition
of a `late_rel`.  In `AngelWorld.v` the relation on states of C36 is
now

    SRLi w m' σ := SRL w m' σ /\ mem_inv (fst m')

and `late_postA_inv` turns a lemma about an event, stated with `SRL`
as before, into one with `SRLi`.  So no lemma about an event was
restated, and none proves the invariant again: `memory_late_angel`
and `intrinsic_late_angel` apply `late_postA_inv` once each.
`Intrinsic_late` takes `mem_inv σ'` as a premise and uses it in the
case of `free` (`handle_free_late`).  The initial state has the
invariant (`mem_inv_initial`).  The hypothesis `ext_late`, and
`ext_late_no_obs` which proves it for the interpreter's lens, are
stated with `SRLi`; their proofs did not change.

**FOR STEVE.**

1. *The invariant is on the target only.*  `SRLi` asks `mem_inv` of
   the implementation's state.  The source's state is a state of the
   model too and has the invariant as well; nothing so far needs it
   there, so I did not ask it.  It can be added in the same way.

2. *Where it goes in `src/`.*  It is about `Handlers/Memory.v` and
   `Implementations/Memory.v` alone and uses none of series X, so it
   could be a file of `Theory/` on its own (with `holds`), ahead of
   the rest of the series.  `block_at` is the one thing it takes from
   `MemoryLate.v`, for `heap_wf`; that lemma could stay with C36.

3. *What else it could carry.*  Entry 8 (`Seal` and the markers) and
   the two joint invariants of entry 9 were candidates for "facts of
   the same kind".  I have not tried them against `mem_inv`; the
   markers need a fact about pointers made by `inttoptr`, which is
   not a fact about one state of the memory.

Remaining hypotheses of `late_refines_model_main`: `InBounds_late`,
`Seal_late` (too strong as stated, entry 8), `Intrinsic_rest_late`
(the two lifetime markers), `ext_late`.

**DECIDED by Steve, 2026-12-23.**  (1) `SRLi` stays as it is: the
invariant on the target only.  (2) The invariant is a file of
`Theory/` of its own.  Done, uncommitted: `src/rocq/Theory/MemoryInvariant.v`
(listed in `src/_RocqProject` after `MemoryMonotone.v`) has `holds`
with its three lemmas, `minv`, `mem_inv`, `mem_inv_initial`, `keeps`
and the two theorems; it imports nothing of `MemoryLate.v` or of the
drafts.  The draft `ModelInvariant.v` keeps `heap_wf` and
`mem_inv_heap_wf` (they need `block_at`) and re-exports the new file;
`MemRelK.v` keeps `late_rel_holds`.

## 21. `InBounds` is proved; the implementation does not resolve it (2026-12-22)

`InBounds_late` is a lemma of `AngelWorld.v` now, stated as the
hypothesis was.  The implementation sends the event to the model with
the base as it is (`resolve_memory` has no case for it), and the proof
shows that this is sound.

**The argument.**  A bounds check answers the result it was handed or
poison, so what has to be excluded is poison in the target where the
source keeps its result.  The proof follows the three cases of
`prov_relK` for the two bases, which are at one address.

When the provenances are the same the two pointers are the same, the
records of the object agree on its base and size (`allocs_refine`), and
the two checks are one check.  This is the case of series V
(`inbounds_mono`).

When the source's provenance has no member, it is `nil_prov` (the law
below).  The source then has no object and answers poison as soon as a
step moves the pointer; where no step moves it, `gep_in_bounds` holds
of any object, so the target's check passes whatever its base is based
on.  This too is as in series V.

The third case is the new one: the target's provenance has a variable
among its members.  Then the target's base is based on no object on
record, because a variable is the key of no record (`ai_var`, from
entry 18), and it is not a pointer without provenance, because it has
a member.  For such a pointer the model checks nothing and answers the
result.  The target's result refines the source's result and it
refines poison, so either answer of the source is fine.  The two facts
about the target's base are `variable_no_object`; the first half is
the argument `Expose_late` already made in line.

**A law.**  `pl_no_keys_nil`: a provenance that is not the wildcard
and has no member is `nil_prov`.  It is the 19th law of
`ProvenanceLaws` and is proved of `ProvenanceV`.  The relation on
provenances says "the source's has no member", and the bounds check
asks `ptr_no_provenance`, which is equality with `nil_prov`; the law
joins the two.  Without it the lemma is false: a source base with no
member that is not `nil_prov` would keep its result where the target's
is poison.  The law says there is one provenance based on nothing.  A
provenance of several objects has members, so it is still told from
none, as the plan asks.

**Why not resolve.**  I looked at whether the implementation should
resolve the base first, as it does for a load, so that its check is as
strict as the model's.  It should not; that would be unsound, and no
choice of `bind` repairs it.  The base of a `getelementptr inbounds`
may be one past the end of its object, where the byte at the address
belongs to a neighbour.  Take `X` and `Y` adjacent and both exposed,
and a pointer made by `inttoptr` at the end of `X`.  The angel may
answer `X`, and a step backwards is then in bounds in the model.
Resolution would re-label the pointer as `Y`'s, since `Y` is at the
address and is a candidate, and the same step is out of the bounds of
`Y`: poison in the target alone.  An access does not have this
problem, since it is undefined unless the object is at the address.

**FOR STEVE.**

1. *The cost in fidelity.*  The implementation never answers poison
   for `inbounds` through a pointer made by `inttoptr` that no access
   has bound yet, where the model may.  The refinement allows it and
   the example above says the check cannot be made at that point.  A
   program that the model makes undefined through such a poison runs
   in the interpreter without a complaint.  I see no sound way to be
   stricter short of remembering the check and making it when the
   variable is bound; I did not try that.

2. *The law* is one more for the list of entry 17; it goes into the
   second class with the others unless you say otherwise.

Drafts build clean, 21 files, nothing admitted.  Remaining hypotheses
of `late_refines_model_main`: `Seal_late` (too strong as stated, entry
8), `Intrinsic_rest_late` (the two lifetime markers), `ext_late`.

**DECIDED by Steve, 2026-12-23: the loss of fidelity is accepted**, as
an example of where the interpreter is not complete with respect to
the semantics, with a test that records it:
`tests/memory/inbounds-inttoptr-incomplete.ll` (passes, 3 assertions;
not committed).

*A correction that the test brought out.*  Question 1 above says the
gap is for a pointer "that no access has bound yet".  It is wider.
An access re-labels the pointer in its own event and narrows the
table; the value in the register keeps the variable.  So a later
`inbounds` through the same register still finds a pointer based on
no object, and checks nothing: the second program of the test, with a
load before the step, returns 0 as the first does.  The proof of
`InBounds_late` is not affected (it never used the table).  After the
variable is narrowed to one object a check against that object looks
sound, since the access is defined in the model only if the angel
answered that object; I have not tried to prove it, and it would be a
change to `resolve_memory`.  `notes/langref-questions.md` entry 9 is
corrected to say this.

**Recorded, not to be implemented yet (Steve, 2026-12-23): `inbounds`
after narrowing.**  *The change:* in `resolve_memory`
(`Handlers/MemoryLate.v`), a case for `InBounds`: when every variable
of the base's provenance has exactly one candidate in the table, and
it is the same object for all of them, re-label the base with that
object's provenance before the model's check; otherwise pass the base
unchanged, as now.  The table is read and not narrowed.  *Why it
should be sound:* a variable has one candidate only after an access
through it was resolved with `bind`, and that access is defined in the
model only if the angel answered that object, so the source's base is
based on the same object and the two checks are one.  *What it would
take:* an invariant that says this of a narrowed variable (the table
relation `table_ok` says an answer is still a candidate, which with
one candidate gives the object, when the angel answered an object at
all; the case where the angel answered none has to be excluded by the
access having been defined, which the relation does not record
today), and a third route through the proof of `InBounds_late`.  Not
checked beyond this reading.  *What it would close:* the second
program of the test (`inbounds_bound`); the first stays.

**Also decided:** the law `pl_no_keys_nil` joins the second class
with the others.

## 22. `Seal` is proved; the world has a relation on the pointers that name an object (2026-12-22)

`Seal_late` is a lemma of `AngelWorld.v`.  It is not the statement
that was the hypothesis: that one asked the triple at every pair of
related pointers and was false (entry 8).  The question of `Seal` is
stronger now, and the tree layer proves the stronger question.  This
is a change to the world structure, made in the drafts only, and it is
**for Steve to accept or roll back**.

**Why something had to change.**  Sealing a pointer based on no object
fails.  A target pointer with a variable among its members is based on
none, so at such a pair the target fails where the source seals, and a
failure of the target is not cut.  The pair cannot arise: the only
`Seal` is in `initialize_global`, on the pointer read back from the
table of globals, which the allocation of the global wrote there.  But
nothing in the tree layer said so.  The answer of an allocation and
the table of globals were related at `ref_to`, which is refinement at
the relation `RP` of the world, and in the angel's world `RP` relates
a pointer with a variable to the pointer of the object the angel
answered.  The fact that was missing is "the table holds what the
allocation gave", and it has to be a fact of the relation, since no
single state knows it.

**What was done.**  The world has a second relation on pointers:

    RG : W -> ptr -> ptr -> Prop

read "the two pointers name one object".  It has two laws: it is kept
in later worlds (`RG_mono`), and every pointer of the target names an
object with some pointer of the source, which it also refines, in a
later world (`RG_total`; this is what keeps the relation on answers
total on the target's side).  `gref`, which was a name for `ref_to` at
the type of pointers and was used for the globals only, is now

    gref v' v := ref_to ptr v' v /\ (both are pointers -> RG p' p)

and it is the relation in three places: what `Alloca` answers, what
the table of globals holds (`GlobalWrite` asks it, `GlobalRead`
answers it), and what `Seal` asks.  It implies `ref_to`
(`gref_ref_to`), so every use of an allocated pointer or of a global
as a value goes on as before.  Where the source's value is poison and
the target's is a pointer, `gref` holds and says nothing more; the
source's `Seal` then fails, which is a cut.

In the angel's world `RG` is equality: the implementation's
allocations are the model's.  `Alloca_late` already proved the two
answers equal, so nothing was restated there.  `Seal_late` takes
`gref`; the two pointers are then one, the two records refine, and the
two computations are in step (`SRa_seal`).

At one world with a fixed relation (`one_world`), `RG` is the relation
itself, which is what series V has.

**The cost.**  Mechanical: `ask_Memory`, `ans_Memory`, `ask_Global`,
`ans_Global`, `ask_top`, `ans_top` and `gref` take `RG` beside `RP`
(a dozen sites), one totality lemma (`gref_totalK`), one instance of
`Later`, and five places in `TopLevelMonotone.v` that weaken a `gref`
to a `ref_to`.  No hypothesis was added to a theorem.

**FOR STEVE.**

1. *Is this the `EP` you removed?*  In the angel's world it is an
   equality, and you ruled out "same value" (2026-12-22, entry on
   `EP`).  I think it is a different thing and took it for that
   reason, but it is your call.  `EP` related values that the program
   computes, where you want refinement throughout.  `RG` relates only
   the names of objects, in the three places where a name is made or
   kept by the semantics and not computed by the program, and it is a
   component of the world: series F would put its bijection on ids
   there, which is what entry 5 asked of the table of functions, and
   series M its realized blocks.  Equality is what the angel's world
   has, not what the structure asks.

2. *`RG_total` is a law and `ref_total` is a hypothesis.*  They are
   facts of the same kind.  I made the new one a law because the class
   of laws is already in every section, which saved the plumbing.  One
   of the two should move; I would make `ref_total` a law too.

3. *The lifetime markers are not helped by this.*  The operand of a
   marker comes from a local, and locals are related at `RP`: a local
   that an `alloca` defined may hold poison in the source, and nothing
   says it holds the allocation's pointer in the target.  That is the
   invariant of the run that entry 8 names, and it needs the
   well-formedness predicate (C51).  `Intrinsic_rest_late` stays a
   hypothesis for the two markers.  If locals defined by an `alloca`
   were tracked at `gref`, the markers would go the way of `Seal`; I
   have not looked at what that takes.

Entry 8 is settled for `Seal` by this entry and stays open for the
markers.

Drafts build clean, 21 files, nothing admitted.  Remaining hypotheses
of `late_refines_model_main`: `Intrinsic_rest_late` (the two lifetime
markers) and `ext_late`.

**DECIDED by Steve, 2026-12-23: `RG` stays.**  It is not the `EP` he
removed, or is sufficiently more general.  (Question 2 was answered by
entry 23; question 3 by the decision on entry 24.)

## 23. `ref_total` is a theorem (2026-12-22, `RefTotal.v`)

Steve asked whether `ref_total` should be a law, and then to try
deriving it from `RG_total`.  It derives.  `RefTotal.v` (new, after
`DenotationRules` in `build.sh`) proves

    ref_totalK : forall (w : K) t v',
        exists w' v, ext K w w' /\ ref_to (RP K w') t v' v

from the laws of the world, and the hypothesis `ref_total` is gone
from the six files that had it (`ExpMonotone`, `InstrMonotone`,
`IntrinsicsMonotone`, `HandlersMonotone`, `TopLevelMonotone`,
`HandlersLateK`).  `ref_total_angel` and `ref_total_one`, which
discharged it, are removed.  The tree layer now has no hypothesis
beyond the laws of the world.

**The proof** is by induction on the target's value, and builds a
source value of the same shape (`tot_all`).  A pointer has the one the
law gives.  The fields of an aggregate are done in turn, each in the
world the one before it reached, and what was found is carried to the
last world by `RP_mono`.  Every base value that holds no pointer
answers for itself.  What is carried beside refinement (`tot_ok`) is
that the source's value is poison exactly where the target's is, which
keeps the test for an aggregate of poisons the same on the two sides,
and that the source's is of a type only if the target's is.

The one case that is not as I said it would be is a byte value
(`DVALUE_B`).  Its bits may be bits of pointers, and replacing each by
its partner does not keep the canonical form: the law gives a relation
and not a function, so two occurrences of one pointer may get two
partners, and a byte that was not canonical in the target could become
canonical in the source, which would then be of a type the target's is
not.  The proof avoids the question.  The source's byte is the one of
the same width whose bits are all poison, written as a `BYTE_Mixed`.
Every bit refines a poison bit, and that byte is in no canonical form
(the canonical all-poison value is `DVALUE_Poison`), so it is of no
type and the condition on types holds with nothing to prove.

**What the proof uses of the law** is only the half about `RP`: every
pointer of the target refines some pointer of the source in a later
world.  The half about `RG` is used by `gref_totalK` alone.

**FOR STEVE.**

1. *The source value is an odd one at bytes.*  It is a legitimate
   witness, and it is never typed, so a source that receives it fails
   the next test of a type.  That is the same situation as any
   ill-typed answer and the statement allows it.  If a later proof
   wants the witness to be typed where the target's value is, the law
   would have to give a function on pointers, or an injective
   relation; nothing asks for that today.

2. *Entry 22, question 2 is answered by this*: neither is a
   hypothesis now, and the only totality assumption is the law on
   pointers.

Drafts build clean, 22 files, nothing admitted.  Remaining hypotheses
of `late_refines_model_main`: `Intrinsic_rest_late` (the two lifetime
markers) and `ext_late`.

**DECIDED by Steve, 2026-12-23: the witness stays as it is for now.**

**Recorded for a later series: a typed witness may be needed.**  A
proof may want, for a target value of a type, a source value of the
same type that it refines, also where the value is a byte with
pointer bits; a later series of the plan may bring that requirement.
`ref_totalK` does not give it: at a byte value its witness is of no
type.  What it would take is a stronger law on pointers than
`RG_total`.  The proof replaces each pointer by a partner, and a byte
is of a type only in canonical form, so the replacement has to keep
canonical forms: the same pointer must get the same partner at each
of its occurrences (a function, chosen per world), and I expect
distinct pointers to need distinct partners as well, so that a byte
that is not canonical does not become so (not worked out).  The
angel's world can give a function (a pointer is its own partner,
`ptr_relK` being reflexive); for the bijection of series F and the
realized blocks of series M it has to be checked when their worlds
exist.  Nothing in series X uses a typed witness.

## 24. The lifetime markers: proved for one pointer; what is left is where the pointer comes from (2026-12-22)

`Intrinsic_rest_late` is gone.  It was false as stated, for the reason
of entry 8: at a pair of pointers made by `inttoptr` the
implementation's marker fails (the pointer has a variable and is based
on no object) and the model's takes effect.  What replaces it is a
lemma and a smaller hypothesis.

**Proved.**  `Set_lifetime_late`: through the same pointer on the two
sides, `Set_lifetime` is in step.  The records of the object agree on
kind, base and size, so the two take the same branch; the record is
set on both sides (`SRa_set`, which also serves for what `SRa_seal`
did) and the bytes written are poison under the object's id
(`memrelK_add_all`).  `handle_lifetime_late` and `Lifetime_late` carry
it to the handler of the intrinsic, at both signatures of a marker,
from arguments related by `targs` and the premise that the pointer
among them is one pointer on the two sides.  `Intrinsic_late` uses it
for the two markers; the implementation does not resolve their
arguments.

**The hypothesis that is left** is that premise and nothing else:

    marker_named : marker name ->
      ask_Intrinsic (ptr_relK w) (Intrinsic t name args' va') (Intrinsic t name args va) ->
      forall p' p, In (ptr p') (map snd args') -> In (ptr p) (map snd args) -> p' = p

It says nothing of the memory.  **It is still false as a statement
about all related arguments**, so `late_refines_model_main` still
rests on a hypothesis that no one can prove in this form, exactly as
it did with `Intrinsic_rest_late` and, before entry 22, with
`Seal_late`.  It is true of the arguments a well-formed program asks a
marker with.  To use that, the fact has to come with the question, as
it now does for `Seal`: the question of a marker would ask `gref` of
its pointer, and the tree layer would have to prove it where the call
is denoted.

**Why the tree layer cannot prove it today.**  The operand of a marker
is read from a local.  Locals are related at `RP`: the answer of
`LocalRead` is `ref_opt`, and the environments of the two sides are
related entry by entry at the same.  That the local was defined by an
`alloca`, and so holds the allocation's pointer on both sides, is
known to the syntax and not to the relation.  For `Seal` the
corresponding fact was about the table of globals, which only
allocations write; locals are written by every instruction.

**The ways I see.**

1. *The locals that an `alloca` defines are related at `gref`.*  The
   relation on local events and on environments takes, per function,
   the set of those locals; `LocalWrite` to one asks `gref`,
   `LocalRead` of one answers it.  The tree layer then needs two facts
   of the syntax, both clauses of C51: a marker's operand is such a
   local (decision 34), and no other instruction defines it (SSA).
   Each frame of the stack carries the set of its function.  This
   keeps decision 34 as it is: the check is static and the semantics
   is not told.  It is the most work: `DenotationRelations`,
   `InstrMonotone` (every instruction that writes a local),
   `HandlersMonotone` (the frames), and the two clauses as
   hypotheses on the function until series W has the predicate.
2. *The semantics tags the local.*  The environment already keeps an
   optional type beside each value.  An `alloca` would write its local
   with a mark, and the denotation of a marker would read its operand
   asking for the mark and fail without it.  The relation on tagged
   entries is `gref`, with no set and no hypothesis on the syntax.
   This is a change to `src/` and it moves the rule for markers from
   the memory into the denotation as a dynamic check; decision 34 as
   amended chose not to tell the semantics the result of the static
   check, and this is near to that.
3. *The implementation resolves the marker's pointer*, as it does for
   `free`.  I do not recommend it: it gives a marker through a cast
   pointer a meaning, against decision 34, and I expect it to be
   unsound for an empty stack object that shares its address with a
   neighbour (not checked).
4. *Leave `marker_named` as the stated assumption of C36 until series
   W*, which is what the design's table says of C36.  Then the theorem
   stays conditional on a hypothesis of this false-in-general form
   until 1 is done; W would have to do 1 in any case to discharge it.

I would do 1, in two steps: the mechanism in the tree layer now, with
the two facts of the syntax as hypotheses on the function, and their
proof from the predicate when series W exists.  The hypotheses of step
one are true of real programs, which `marker_named` is not.

Drafts build clean, 22 files, nothing admitted.  Remaining hypotheses
of `late_refines_model_main`: `marker_named` and `ext_late`.

**DECIDED by Steve, 2026-12-23: option 4.**  `marker_named` stays the
stated assumption of C36 until series W.  Series W then owes its
discharge, which needs the mechanism of option 1 (locals that an
`alloca` defines related at `gref`) or another way to bring the fact
to the question; nothing of that is started.

## 25. C36 without a world, and the interpreter (2026-12-23, `WSimKForget.v`, `C36Bottom.v`)

Done while entry 24 waits; nothing here depends on the choice there.

`late_refines_model_main` is a statement at the angel's world, in
`wsimK`.  The theorems of the library are about `wsim`: composition
with a strong simulation on the left, which is how the scheduler
enters, and the traces.  So the world has to be forgotten at the end.

**The lemma** (`wsimK_wsim`, `WSimKForget.v`).  A simulation at a
world, for a label relation `L` that reads the world, is a `wsim` for
a label relation `Lf` that does not, under four conditions.  Results
and questions related at some world are related by `Lf`.  For an
answer the target receives, the source can receive one that `Lf`
relates to it.  And what `Lf` relates as answers, every world relates,
going on in some world.  The last is the one that costs: `Lf` on
answers has to be a relation every world accepts, since at the answer
nothing is known of the world but that the run is in it.  The order of
worlds plays no part.  The proof is the induction of `wsFK_ind'` and
is short.  At the world `unit` it gives the link to the library that
stage 3 of the plan asks for, in the direction that is used.

**C36 at the interpreter's lens** (`C36Bottom.v`).  The label relation
`L_bottom`: results and questions are related when they are at some
world; the answer to an external call is the same answer on the two
sides (the relation of series V, `DenotationRelations.ans_ExternalCall`),
which every world accepts because `ptr_relK w` is reflexive.  With it

    late_refines_model_bottom :
      wsim L_bottom oom_ext ub_bot no_ang ang_bot
        (interp_mcfg_late (denote_gen i32 "main" ...) (late_init initial_fused_state))
        (model_gen i32 "main" ...)

    interpreter_refines_model ss :
      wsim L_bottom oom_ext ub_bot no_ang ang_bot
        (interpreter_gen ss i32 "main" ...) (model_gen i32 "main" ...)

The second is the first after `interpreter_gen_refines` and the
library's `ssim_wsim_trans`.  It is what was owed back when the split
removed `interpreter_gen_refines` against the model (entry 12).  Both
take `marker_named` and nothing else; `ext_late` is discharged by
`ext_late_no_obs`.

**What I chose, for Steve.**

1. *Questions "related at some world".*  The question side of
   `L_bottom` is `exists w, ask_lateK ... w`: the arguments of an
   external call refine at `ptr_relK w` for some `w`.  The plan says
   the bottom relation should relate the arguments by their addresses.
   That is a weaker relation, which this one implies only once
   `ptr_relK w` is known to keep addresses for all values (I expect
   so from its three cases; not checked, and not stated as a lemma).  I took the relation that
   needs no new fact.  Replacing it is one hypothesis of
   `wsimK_wsim`.
2. *Results.*  Likewise "related at some world", states included
   (`res_refK ... SRLi`).  A statement for a user of the theorem
   would rather say the returned `i32` refines and drop the states.
3. *Only `no_obs`.*  For a lens that shows the call some of the state,
   `ext_late` is still a hypothesis, and the answer relation of
   entry 6 (a related answer in a later world) would not pass the
   fourth condition of the lemma as it stands, I expect: the
   condition would have to be asked only at the worlds where the
   question was asked (not tried).

**What is not done: the traces.**  The library's reference definition,
`tref`, does not know of angelic events, and `wsim_tref` is proved
only where neither side has one.  The model has the angel, so
`interpreter_refines_model` does not yet say anything about traces.
What a behaviour of the model is, when a question to the angel is
part of the run, is a definition that does not exist: either a
`tref` in which the source's angelic events are answered (for all
answers, as `wsim` reads them), or the model with the angel
interpreted away before traces are taken.  I did not pick one; it
belongs with the question of where `tref` lives (series O).

Drafts build clean, 24 files, nothing admitted.  Remaining hypothesis
of `interpreter_refines_model`: `marker_named` (entry 24).

*Added 2026-12-23:* by Steve's decision on entry 24, `marker_named` is
the standing assumption of C36 until series W; no hypothesis of
series X is left to prove.

**DECIDED by Steve, 2026-12-23**, as recommended.  (1) Questions stay
"related at some world" in the drafts; the statement in `src/` relates
them by addresses, which needs the lemma that `ptr_relK w` keeps
addresses.  (2) Results likewise in the drafts; the statement in
`src/` says only that the returned `i32` refines.  (3) Only `no_obs`;
other lenses are for series F.  (4) The traces wait for series O,
which owes the definition of a behaviour of the model with the angel.

The review of entries 20 to 25 is complete.

*Added 2026-12-23, after stage 3:* Steve decided that as much as
possible is stated in `wsimK`.  The two theorems of this entry are
stated at the world `unit` (`wsim_unit L_bottom`), which is `wsim` by
`wsim_unit_wsim`; their proofs still go through `wsim`, for
`wsimK_wsim` and `ssim_wsim_trans`.

*Added 2026-12-23:* points (1) and (2) are done, with Steve's
approval of the statement.  `L_bottom` relates questions at
`same_addr` (two pointers are one address), which every world of the
angel implies (`ptr_relK_same_addr`), and of the two results says
only that the returned value refines at `i32`
(`ref_to same_addr i32`); the final states are not related.  The
result is `ref_to`, not "equal, or the model's is poison": that is
false when the model returns an ill-typed value that holds a pointer.
Both are weakenings of the statement at a world, by the lemmas that
the relations grow with the relation on pointers
(`dvalue_refine_sub` in `ValueRefinement.v`, `ask_ExternalCall_sub`
and the others in `DenotationRelations.v`).
