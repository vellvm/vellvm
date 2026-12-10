# Porting Vellvm from itrees to ctrees: plan

Goals: (1) use the choice nodes of ctrees to model the nondeterminism in the
LLVM IR semantics; (2) obtain the executable semantics as a ctrees refinement
of the model.

## The first port

Written 2026-12-07. The branch `ctrees` is the port of Vellvm to ctrees
and nothing more: it ends with the infinite-to-finite proof. This
section says what it contains and what it changes relative to `main`.

State: builds with no error against the ctrees library (`rocq9.3`) at
`6895441` or later; tests 4040 of 4068 in the infinite model. The 28
failures predate the port.

### Branches

- `ctrees`: this port.

### 1. The port itself (no intended change of behaviour)

- Rocq 9.3, with the coinduction-based `rocq-itree`; `rocq-ctree`.
- The denotation, handlers and interpreter produce ctrees. Block jumps
  use `iterS`, calls use the library's `mrecS`.
- `interp_mcfg` is the model. The interpreter is the model with its
  choices resolved by a scheduler, not a separate set of handlers.
- The table of function denotations is a trie of its own (`fn_table`),
  to keep the universe of the memory state apart from that of the
  trees.

### 2. Changes to the semantics

Nondeterminism is in the tree:

- `freeze` of poison is a branch over every acceptable value (`DrawB`),
  not an event. At a type with no default value it raises an error.
- The choices of address and provenance of the memory model are
  branches (`MemB`); `memM_interp` is gone.

Silent steps:

- A `Step` on every block jump and at every internal call: a program
  that loops forever is a tree that steps forever, not a stuck one.
- A `Step` after every interpreted event, in both interpretation
  passes. Interpretation is monotone for the refinement because of it.

Allocation:

- A stack allocation has two outcomes: placed, or failure (out of
  memory). Stack objects of size 0 and allocations of the bottom frame
  are always placed.
- `malloc` has two outcomes: placed, or a null return.
  `free(malloc(0))` is now defined.
- Ghost allocations (a third outcome: an object that takes no memory,
  with `Stuck` on access) were removed on the branch `no-ghosts`; the
  branch `ctrees` and `notes/ghost-allocations.md` have them.
- In the finite model, placement is at addresses that exist, the one
  past the end included.

Allocation records (for each allocation: base, size, kind, writable,
alive):

- Constant globals are sealed after initialization; a write is UB.
- `llvm.lifetime.start` and `llvm.lifetime.end` are built in: a store
  outside the lifetime is UB, and the contents are reset to poison.
- `getelementptr inbounds` gives poison unless the base and every
  intermediate address stay within the object.

Data layout:

- Sizes and alignments come from the `target datalayout` of the program
  (the first module that declares one decides). A big-endian or
  malformed layout is rejected.
- Layout uses the ABI alignment.
- A load or store with no `align` is checked against the ABI alignment
  of its type.
- The finite pointer type has the index width of the layout
  (`IPBit sz`); it was 64 bits.
- Fixed: the overflow check of `mmul` in the finite model used 64 bits
  whatever the width.

### 3. Theorems

- Refinement: `wsim` of the ctrees library, weak and
  divergence-sensitive, with cuts for UB in the source and running out
  of memory in the target. The denotation and the model are monotone
  for it (`Theory/Refinement/InterpRefinement.v`).
- The interpreter refines the model: `interpreter_gen_refines`
  (`Theory/Refinement/ExecRefinement.v`), a strong simulation, for
  every setting of the scheduler. No angel: no choice here is angelic.
- Progress: `interpreter_progress`
  (`Theory/Progress/DenotationProgress.v`). For every program and every
  setting of the scheduler, the tree the driver runs has no reachable
  `Stuck`. The memory model has no stuck computation; the only `Stuck`
  of the model is the filter after `freeze`'s draw.
- Infinite to finite (`Theory/I2F`, see its README): `F2I_model_gen`,
  the finite model refines the infinite model, with no hypothesis;
  `F2I_interpreter_gen`, the finite interpreter refines the infinite
  model, from the two above by `ssim_wsim_trans`.
- `Equational.v`, ported, up to `equ` and strong bisimilarity.
  `default_dvalue_draw_ok` (`FreezeFacts.v`): the value the scheduler
  picks for `freeze` is one the model accepts.
  `interp_mcfg_exec_fold`: the interpreter as one fold.

### 4. Not carried over from `main`

- The finite interpreter against the infinite *interpreter*
  (`I2F_interpreter_param`, with `ruttc`). The theorems at the model
  replace it. It would need "resolving the choices by related
  schedulers preserves `wsim`", and is not planned. The proofs on
  interaction trees that were in `Theory/I2F` are removed.
- The structural lemmas of the handlers (`interp_global_bind`, `_ret`,
  ...) are not restated: they are instances of the library's
  `interp_state_*`.
- Still in the build and only about itrees: `Utils/rutt_cutoff.v`
  (can be removed), `Utils/ITreeUtil.v`. The runtime message
  "ILL-FORMED itree ERROR" is unchanged. `ITreeDefinition.ml` is still
  extracted.

### 5. Driver, tests, layout

- Driver: `-finite`, `-fail-allocas`, `-fail-mallocs`.
- Harness: `ASSERT STUCK`, `OOM`, `NOSTACK`, `NOHEAP`, `FINITE`. New: `tests/datalayout`.
- With `-finite`: 41 failures of 4068 when last run (2026-12-03).
- `make perf`: 44.0 s before the step after every event, about 50 s
  after.

