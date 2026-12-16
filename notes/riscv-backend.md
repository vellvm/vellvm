# Verified RISC-V Backend: Design Notes

Brainstorming notes on a verified compiler backend from Vellvm's LLVM IR
semantics to the RV64GC / Linux process semantics in
`/Users/stevez/Code/rocq-linux-process-semantics` (called "LPS" below).

Status: brainstorming (2026-11-22). Nothing is designed or built. This
document is a first reading of the two semantics side by side, a list of the
places where they do not line up, and a tentative architecture.

How this was produced: the Vellvm effectful layer, memory interfaces and
implementation, `TopLevel.v` and the I2F refinement statement were read
directly. On the LPS side, `Riscv/Sem.v`, `Riscv/Instr.v`,
`LinuxProcessSem/RiscvSemantics.v`, `MemImageType.v`, the `sstep` relation in
`Run.v`, the top of `Equivalence.v`, `OmniRun.v`'s header, the README and the
head of `SCOPE.md` were read. `State.v` (10.9K lines), most of `Run.v`, the
syscall specs under `Sys/` and the proof library under `Common/` were only
skimmed or grepped, so claims about them are marked "not checked" where they
matter.

## Summary

The two developments are closer than they might be, for one reason: Vellvm's
memory is already a flat, integer-addressed map with provenance layered on
top, not a CompCert-style block model. That makes it plausible to prove the
backend with source and target addresses *equal* rather than related by an
injection. Most of the rest of this document is about what stands in the way.

The sticking points, roughly in order of how much they constrain the design:

1. **The proof must be against a nondeterministic source model that does not
   exist yet.** Today's executable handlers pick allocation addresses with a
   bump allocator starting at address 1 and resolve `freeze` to a default. No
   target can reproduce those choices. The backend theorem therefore depends
   on the ctrees refactor (or some other propositional model), and puts
   requirements on it. See "Requirements on the ctrees refactor".
2. **Memory models** differ in what a byte is, who chooses addresses, what
   is finite, and what counts as an access violation. See "Memory".
3. **The two semantics have different shapes.** Vellvm is a denotation into
   coinductive trees related by (weak) bisimulation or `ruttc`; LPS is a
   small-step relation whose observable is a set of finite trace prefixes.
   Something has to bridge them. See "Shape of the semantics".
4. **Observables do not match.** Vellvm observes `IO_stdout` byte lists,
   external calls and a returned `dvalue`. LPS observes per-byte channel
   reads and writes, exit with the final file system, and death by signal.
   LPS has no notion of an external call at all: libc is bytes in the image.
5. **LPS executes bytes, and has a decoder but no encoder.** A verified
   backend needs an encoder, layout, and an image builder, plus a runtime
   (`_start`, `puts`, `malloc`) that has to come from somewhere.
6. **Resource exhaustion.** The target's stack and allocation budget are
   finite and exhaustion shows up as the same error transition as a wild
   store. Vellvm's `OOM` treatment is the right idea but needs extending.
7. **Two integer libraries, two float formalizations**, and a NaN-payload
   policy in Vellvm that disagrees with RISC-V.

## The two semantics, side by side

| | Vellvm (this repo) | LPS |
|---|---|---|
| Style | Denotational: `denote_vellvm : MCFGtop dvalue`, an itree over `MCFGEtop`, then `interp_intrinsics` and one fused `interp_state` pass (`InterpretationStack.v`) | Operational: `Sem.exec : word -> instr -> core -> eff` (a finite effect tree per instruction), `RiscvSemantics.step` (a function), and `Run.sstep : config -> list event -> step_to -> Prop` |
| Program | AST (`mcfg dtyp`) | Bytes: `Image` = list of `Segment` (base, size, perms, hex chunks) + `init_pc` + `PhdrInfo`, produced from an ELF by `tools/elf_snapshot.py` |
| State | `FusedS` = memory state × (locals × stack) × globals | `config` = `machine_state` (registers, FP registers, pc, fcsr, LR/SC reservation, `ms_mem` overlay, `ms_rom`) × `Model` (fds, VM maps, IO streams, file system, process state, limits, clock) |
| Values | `dvalue`: pointers with provenance, `iN` for any N, `iptr`, float, double, poison, structs, arrays/vectors | `bv 64` registers, `bv 8` bytes |
| Memory | `IntMap (memory_byte * allocationId)`; `memory_byte` is 8 bits each of which is an integer bit, a bit of a pointer, or poison | `word -> option byte` overlay over read-only segment images; permissions from segment flags and the kernel's VM ledger |
| Nondeterminism | Reified but resolved deterministically: `Mchoose` (`Cnext_key`, `Cfresh_prov`, `Cexposed_prov`) in `memS`, `DrawE` for `freeze` | Machine is deterministic. All nondeterminism is in the environment: syscall outcomes (`choose`/`alt` in `Monad.v`), the launch (sp, brk base, mmap base, `AT_RANDOM`), vDSO leftovers |
| Failure modes | `UBE`, `OOME`, `FailureE`, `LLVMExcE` (void events) | `MachineFault` (process really dies), `MachineUnmodeled` (model declines); both drive `SError`, but are tracked apart |
| Observables | `ExternalCallE`: `ExternalCall`, `IO_stdout`, `IO_stderr`; final `dvalue` | `event`: `ReadEv ch b`, `WriteEv ch b`, `ExitEv code fs`, `KillEv sig fs` |
| Top-level statement | `I2F_interpreter_param`: `ruttc cutUB cutOOM ...` between the infinite and finite instances | `strong_universal_T`: for two images, `modeled source /\ (all source runs error \/ (trace-prefix sets equal /\ target never errors))` |
| Threads | One | One (SCOPE.md: "The model has one thread") |
| Libraries | CompCert-style `Integers` (`bit_int sz`), Flocq via CompCert `Floats`, ext-lib, itree, rocq-coinduction | stdpp `bv n`, Flocq (`SpecFloat`, `binary_round_aux`) |
| Build | `rocq makefile`, Rocq 9.3 | dune, Rocq 9.2+ (CI covers 9.3) |

## Sticking points

### 1. Shape of the semantics

**The problem.** A Vellvm program denotes one tree; a compiled program is a
relation on machine configurations whose "call stack" is bytes in memory. A
compiler-correctness proof needs a simulation between them, and a tree with
`bind` continuations and `mrec` has no explicit stack to relate to `sp`.

**Options.**

- **A. Give RISC-V assembly a tree denotation too (recommended).** Define an
  abstract assembly language (labels, the `instr` type from `Riscv/Instr.v`,
  maybe pseudo-instructions) and denote it into the same kind of tree as
  Vellvm, in the style of the itree tutorial's Imp-to-Asm compiler. Prove
  the compiler at the tree level, where `bind`, `iter` and `mrec` reasoning
  and the existing Vellvm proof idioms apply. Then prove once, independent
  of any program, an *adequacy* theorem: the tree denotation of an assembly
  program is refined by `Run.sstep` running the assembled image. This
  isolates all the byte-level, fetch/decode and `Model` reasoning in one
  place.
- **B. Go to an LTS on the source side.** CTrees come with an LTS. Derive a
  small-step semantics for Vellvm programs from it and do a classical
  CompCert-style simulation against `sstep`. This throws away
  compositionality where it would help most (calls).
- **C. Embed the whole LPS machine as a tree** (`iter` of `step`, with
  syscall nondeterminism as branches) and relate the two trees. This is
  close to A's adequacy theorem, but stated for raw images instead of
  structured assembly, which makes it less useful as a proof target.

A still leaves one hard lemma: relating a function's tree denotation, called
through `mrec`, to code that pushes a frame, jumps, and returns through `ra`.
The natural form is a per-function contract ("entered at its address with the
ABI precondition, it refines the denotation and returns to `ra` with the ABI
postcondition") composed coinductively through `mrec`. LPS already has
omni-big-step judgments (`OmniRun.exec`, `coexec`, `cosafe`) that may be the
right vehicle on the machine side of the adequacy theorem.

**The observable on the LPS side is weaker than what we need.** `run` yields
finite trace *prefixes* plus error facts. `Equivalence.equiv` gets liveness
from set *equality* between two binaries; the file itself notes that prefix
inclusion alone is satisfied by a target that diverges silently. A compiler
theorem is an inclusion (the compiler resolves source nondeterminism), so it
cannot use `equiv` as is and needs an explicit divergence clause. Likely the
theorem is stated directly as a simulation over `sstep`, with trace-set
corollaries derived from it.

### 2. Nondeterminism and which source model to prove against

- **The interpreter is the wrong specification.** `memM_interp` answers
  `Cnext_key` with "greatest key in the map, plus one, padded"
  (`Handlers/Memory.v`), so the first allocation is at address 1 and
  addresses mostly grow upward. Compiled code puts allocas at `sp`-relative
  addresses near the top of the address space. A theorem relating compiled
  code to the interpreter is false as soon as the program prints or compares
  an address.
- **So the proof needs the model**, where `Cnext_key` may return any
  suitable free address and `Draw` any value. The stub for it is commented
  out in `Handlers/Memory.v` ("Same signature for the model, but branching
  based on ctrees instead"). This is the main scheduling dependency of the
  whole project.
- **Direction of simulation.** With internal nondeterminism in the source, a
  forward simulation from source to target does not work: the target cannot
  follow every source choice. The proof has to be a backward simulation, or
  a forward one in which the prover picks the source's choices as the target
  runs. CompCert sidesteps this with a determinate source; we cannot.
- **Two kinds of choice must stay distinguishable.** Internal choice
  (allocation address, provenance, `freeze`) is resolved by the compiler.
  Environment choice (how many bytes `read` returns, whether `mmap` fails)
  is resolved against us on the target and must be matched by the source
  for every outcome. In ctrees the first should be `br` and the second the
  answer to a visible event. If the refactor collapses them, the backend
  theorem cannot be stated.

### 3. Memory

This is where the reading turned up the most, so it is split up.

#### 3a. What is in good shape

- **Flat addresses on both sides.** `ptr = iptr * prov` and
  `memory = IntMap (memory_byte * allocationId)`, keyed by `ptr_to_int`.
  `ptrtoint` is just the address. There is no block/offset structure to
  inject.
- **Identity-on-addresses simulation looks feasible.** If the model lets
  the prover choose every allocation address, the invariant can be: every
  source-allocated byte at address `a` is refined by the target byte at the
  same `a`. Target memory that the source has not allocated (spill slots,
  saved `ra`, callee-saved registers, code, the argv strings before `main`
  claims them) is private to the compiler *because* any source access to an
  unallocated address is already UB (`read_byte_raw` raises `Mub`).
- **Byte refinement is definable.** A source `memory_byte` refines to a
  `bv 8`: `Bit_bit b` to `b`, `Bit_ptr p i` to bit `i` of `ptr_to_int p`,
  `Bit_psn` to anything. Provenance and poison are erased; that is sound in
  the refinement direction since the target has neither.
- **Layout.** Vellvm's `dvalue_to_memory_bytes` and `Sizeof` are
  parameterized (`Params`); instantiating them with the riscv64 data layout
  (`e-m:e-p:64:64-i64:64-i128:128-n32:64-S128`) should make the byte images
  agree. Not checked in detail.

#### 3b. Sticking points

Note (per Steve, 2026-11-22): a planned upgrade of Vellvm's LLVM IR
provenance model will add read-only memory and the UB that goes with it.
That is expected to resolve the `constant`-globals item below and should
be the place to resolve the function-blocks item. The upgrade may itself
need some of the nondeterminism that comes with the move to ctrees, so it
is not independent of that work. The items are kept here as requirements
to check the new model against, not as changes for the backend to make.

- **Requirements on `Cnext_key`.** The model has to allow reuse of freed
  addresses (stack slots are reused on every call), must never return 0,
  and must allow any free aligned range in the 64-bit space. The
  interpreter's rule allows none of the layouts a real target uses.
- **Functions are data blocks.** `allocate_declaration` does
  `alloca DTYPE_Pointer 1` for every function, so a function's "address" is
  an 8-byte, readable, writable allocation full of poison. In the target it
  is code in an `r-x` segment. Choosing the source address to be the code
  address makes indirect calls and pointer comparison work, but a *store*
  through a function pointer is defined in the source (provenance matches)
  and a fault in the target. The source semantics should make these blocks
  inaccessible, or at least read-only. The same applies to `blockaddress`
  (1-byte allocas). Read-only is enough for stores; *loads* through a
  function pointer would still read poison in the source and code bytes
  in the target, which is a sound refinement. To confirm: that the
  planned read-only memory covers these blocks and not only globals.
- **`constant` globals.** Nothing under `Semantics/` reads `g_constant`, so
  a store to a constant global is defined in the source. A backend that
  puts constants in `.rodata` would then miscompile. This is true of the
  semantics as it stands; the planned read-only memory makes such stores
  UB, which is what the backend needs. Until then every global would have
  to go in `.data`.
- **Globals are allocated in the initial stack frame and initialized by
  running IR** (`build_global_environment`). In the target they are ELF
  segment bytes present before the first instruction. The proof has to show
  that the initialization tree, with addresses chosen to match the image
  layout, ends in a state the image already refines. Initializers that
  refer to other globals' addresses make this a relocation argument.
- **Stack exhaustion.** In the infinite model recursion never fails. In LPS
  the stack is a zero-mapped window bounded by `RLIMIT_STACK` and the guard
  gap above the mmap region; a store below it fails `store_ok` and is a
  `MachineFault`. See sticking point 6 for how to account for that. Two
  extra hazards:
  - *Stack clash.* A frame larger than the guard gap can step over it into
    mapped memory without faulting. The compiler needs stack probes, or a
    static bound on frame size, or dynamic allocas that touch each page.
  - *The window's depth depends on the launch* (the comment on `store_ok`
    explains a 4080-to-4096-byte variation with the ASLR pad). Any theorem
    must be robust to that.
- **Lazy materialization and the allocation budget.** Every instruction
  reports its accessed ranges and `Run.mi_account_step` charges first
  touches of lazy pages against a budget; over budget is a `MachineFault`.
  So even a plain stack push can be the step that dies. The simulation has
  to carry the `Model`'s VM state, not just the machine state.
- **Heap.** `malloc` and `free` are memory-handler intrinsics with ideal
  semantics: a fresh block, never null. On the target they must be real
  code over `brk`/`mmap`, whose LPS specs can return `-ENOMEM` by
  environment choice. Options: a small verified allocator written for this
  project, or musl's, verified against a spec. `Common/` has `MallocDefs`,
  `AllocSim` and `MmapSim`, which suggest prior work on this on the LPS
  side (not checked).
- **Dynamic and non-entry-block allocas** are freed at `MemPop` in the
  source. The target needs a frame pointer and dynamic `sp` adjustment.
- **Sub-byte and odd-width values.** Vellvm tracks poison per bit and
  supports `iN` for any N. The target stores whole bytes. This is fine as
  a refinement but legalization of wide and odd integers is real compiler
  work.
- **Address-space width.** `IP64Bit` admits any 64-bit address; a riscv64
  process has an Sv39/48/57 user range (LPS has `*_sv39`/`*_sv57` statement
  variants). Not a soundness problem with identity addresses, but
  `inttoptr` of a non-canonical address is "unallocated, hence UB" in the
  source and a fault in the target, which is consistent.
- **`Cexposed_prov`** is unimplemented (`memM_interp` answers `None`, with
  a TODO). The planned provenance upgrade will presumably change this.
  The erasure argument is unaffected by any provenance model, but the
  "private target memory" argument must be rechecked against the new one:
  `inttoptr` currently yields `wildcard_prov`, which can access every
  *allocated* byte, and that is all the invariant relies on. The property
  to preserve is that no source pointer, however obtained, can access an
  address the source has not allocated.

### 4. Undefined behaviour, poison, failure

- **UB.** The target has none; the theorem lets a source UB be refined by
  anything. Vellvm's current relation cuts on `ThrowUB` on the left
  (`cutUB` in `Refinement.v`). How UB is treated after the ctrees port is
  open (see the 2026-10-08 meeting notes).
- **LPS's own escape hatch is different and should not be reused.**
  `equiv` frees the target only if *every* source execution errors. For a
  compiler we want the per-execution reading: this target execution is
  matched by a source execution, or by one that reaches UB.
- **`FailureE`.** `raise` covers ill-formed programs and unsupported
  features. The compiler theorem needs a position: assume the source never
  fails, or have the compiler reject (or statically check) programs that
  could. There is no verified type checker that rules failures out.
- **Poison and `freeze`.** Poison in a register is just some bit pattern;
  `freeze` compiles to a move. Both rely on the `Draw` branch being
  resolvable by the prover.
- **Division.** `sdiv`/`udiv` by zero and signed overflow are UB in the
  source and defined in RISC-V (`Sem.mul_div`), so no checks are needed.
  Shifts by at least the width are poison in the source and masked in the
  target, likewise fine.

### 5. Observables, I/O and the runtime

- **No external calls on the target.** `ExternalCall t f args` has no
  counterpart: in LPS every interaction is a syscall made by code in the
  image. A first version should reject programs with undefined external
  functions other than a fixed runtime set.
- **Output.** `puts` and `putchar` are tree denotations that emit
  `IO_stdout bytes` and cannot fail (`Libraries.v`). On the target they
  are a `write(1, ...)` loop. LPS observes `WriteEv 1 b` per byte and
  deliberately does not observe how output is chunked, which matches
  `IO_stdout` well. But the `write` spec permits short writes and
  environment failures, and a write to a pipe with no reader is
  `Unmodeled` rather than a death (README, SIGPIPE row). So either
  Vellvm's output primitives learn to fail (as C's do), or the theorem is
  restricted to inputs where they cannot, or failure maps to a designated
  abort.
- **Input.** Vellvm has no input primitive; LPS has stdin, files and
  sockets. Not needed at first.
- **Exit.** The source ends with a `dvalue` (`i32` from `main`); the target
  ends with `ExitEv code fs`, which carries the final file system. The
  runtime turns the first into `exit_group`. The theorem has to say what
  `fs` is (presumably unchanged from the input, for programs that only
  write to stdout).
- **Startup.** LPS enters at `init_pc` with all registers zero except `sp`,
  and `argc`/`argv`/`envp`/auxv on the stack (`StackLayout.v`).
  `build_main_args` instead *allocates* the argument strings and the
  `argv` array as source allocas. With identity addresses the source
  allocations are chosen to sit exactly on the kernel-built strings. Note
  that Vellvm's `argv` array has no terminating null entry and there is no
  `envp`; harmless, since the extra target memory is unallocated in the
  source.
- **The `modeled` obligation.** LPS statements require that the run never
  reaches a configuration the model declines. For compiled code this
  should be a *theorem* about the compiler's output (it emits only decoded
  instructions and modeled syscalls with modeled arguments), under
  hypotheses on the input. It is a second proof obligation beside
  refinement, not a side condition.
- **Where the runtime comes from.**
  - *Option 1: write it ourselves*, in assembly with raw `ecall`s:
    `_start`, `puts`/`putchar`, exit, a bump or free-list `malloc`. Small,
    and verified once against the syscall specs. Recommended for a first
    version.
  - *Option 2: link musl.* Realistic, but then the theorem depends on a
    machine-level specification of unverified libc code. `Common/` has
    `MuslCall`, `MuslStrlen` and `StartupTac`, so some of this exists on
    the LPS side (not checked how general it is).

### 6. Resource exhaustion

- **What Vellvm has.** `I2F_refine` lets the finite side raise `OOM` at any
  point (`cutOOM` on the right). That is the right shape: the target may
  give up for lack of memory anywhere.
- **What is missing.** In `IP64Bit`, OOM arises only when an address
  computation overflows 64 bits. The target runs out far earlier (8 MiB
  stack by default, the allocation budget, `-ENOMEM`), and not at a
  dedicated event: stack exhaustion is the same `MachineFault`/`SError` as
  a wild store.
- **Consequence for the theorem.** Something like: every target execution
  either is matched by the source, or follows a source execution up to a
  point and then takes the error transition *at a stack-limit or budget
  fault*. Showing that those are the only faults compiled code can take
  (given no source UB) is part of the simulation invariant.
- **Decision needed:** whether heap exhaustion surfaces as `malloc`
  returning null (requires changing the source semantics of `malloc`) or
  as an abort in the runtime.

### 7. Calls and the ABI

- **Calls are `mrec` over `CallE`,** dispatched through a table keyed by
  `ptr_to_int` of the function's address (`denote_vellvm`). With identity
  addresses an indirect call is a `jalr` to the same number.
- **Locals are an unbounded environment of `dvalue`s** (`LocalE`,
  `StackE`). The simplest correct backend gives every SSA name a stack
  slot ("-O0 style"); phi nodes become parallel moves at block ends.
  Rather than hard-wiring that, treat it as the trivial output of a
  validated register allocator; see "Register allocation".
- **psABI lowering.** Integer arguments in `a0`–`a7`, floats in
  `fa0`–`fa7`, the rest on the stack, large aggregates by reference, small
  ones split across registers, `i128` pairs, sign/zero extension of narrow
  integers. Since the first version only calls its own output and its own
  runtime, it can start with a private convention and adopt the psABI when
  linking with foreign code matters.
- **Calling-convention mismatch and calling a non-function** are UB in the
  source (`Call` carries `cconv`), so no dynamic checks are needed.
- **Varargs.** `INSTR_VAArg` and the vararg handling in `denote_function`
  allocate the variadic arguments in memory. Out of scope initially.
- **Exceptions.** `invoke`/`landingpad`/`resume` are modeled with
  `StackRaise`/`LLVMExcE`. A target implementation needs an unwinder and
  CFI tables. Out of scope; reject such programs.
- **Atomics.** `cmpxchg`/`atomicrmw` are sequential in Vellvm and LPS is
  single-hart, so plain load/store sequences are a correct lowering. The
  LR/SC reservation (cleared by `ecall`, invalidated by stores) only
  matters if the backend emits `lr`/`sc`.

### 8. Code as bytes: encoder, layout, image

- **LPS fetches from segment bytes** stored as hex `PrimString` chunks,
  finds the segment by linear scan, and decodes with `DecodeC.decode_any`.
  There is **no encoder** in `theories/Riscv/` (grep for `encode` found
  only syscall-side uses).
- **Needed:**
  - an encoder for the subset the backend emits, with
    `decode (encode i) = Some i`. Skipping the C extension avoids
    `DecodeC` entirely;
  - label resolution and branch relaxation (conditional branches reach
    ±4 KiB, `jal` ±1 MiB);
  - an image builder producing an LPS `Image` directly, with a lemma of
    the form "if the bytes at `pc` in an `r-x` segment are `encode i`,
    then `step` is `interp_eff (exec 4 i core)`";
  - `IMAGE_WF`-style well-formedness of the image we build.
- **Keep code immutable.** For an executable, non-writable segment, fetch
  reads the static image and stores into it are faults, so no reasoning
  about self-modifying code is needed. Never emit `w+x` segments.
- **ELF is outside the theorem.** The theorem is about an `Image`. An
  unverified printer writes the ELF file; running `elf_snapshot.py` on it
  and comparing with the `Image` we proved things about is a cheap
  translation-validation check. The kernel also maps the vDSO and vvar
  pages (`Run.vdso_segments`); compiled code must simply never touch them.
- **The LPS proof library is aimed at concrete binaries.** `Common/`
  (`StepTac`, `SymExec`, per-image fetch lemmas checked by `vm_compute`)
  is built for symbolically executing one given image. A compiler proof is
  parametric in the code. Expect to write new lemmas rather than reuse the
  tactics; the node rules for `write` loops (`CatSim`, `WallSim`) may be
  reusable for the runtime.

### 9. Numerics

- **Integers.** Vellvm uses CompCert-style `bit_int sz`; LPS uses stdpp
  `bv n`. Both are a `Z` with a range proof. A bridge library has to
  relate every operation the backend uses (`add`, `sub`, `mul`, the four
  division flavours, shifts, comparisons, extensions, the `*W` 32-bit
  forms). Mechanical, but it touches every instruction-selection lemma.
- **Floats: two formalizations.** Vellvm has CompCert's `Floats.v` over
  Flocq `binary_float`; LPS has `Riscv/Fpu.v` over raw bit patterns using
  `SpecFloat` and `binary_round_aux`, returning the value *and* the five
  exception flags. Both rest on Flocq, so a correspondence is provable,
  but it is a project in itself.
- **NaN payloads disagree.** `Numeric/Archi.v`'s `choose_nan_64` returns
  the first NaN payload among the operands and falls back to a default;
  RISC-V always produces the canonical quiet NaN. LLVM permits either. To
  compile to RISC-V, Vellvm's float semantics must either be made
  nondeterministic in the payload or be parameterized by a RISC-V `Archi`
  (CompCert has one).
- **Rounding mode.** Emit the static round-to-nearest-even `rm` field
  rather than the dynamic one, so compiled code does not depend on `fcsr`.
  The accrued flags are then dead state.
- **Conversions.** RISC-V `fcvt` saturates; LLVM `fptosi`/`fptoui` out of
  range is poison. Fine in the refinement direction.
- **Vectors.** LPS models RV64GC only (no V), so vectors are scalarized.
- **Recommendation:** integers only in the first version; floats are a
  separable later phase.

### 10. Engineering

- **Library coexistence.** stdpp redefines a great deal of notation and
  several names (the LPS README warns about `filter` and about numerals
  being read in `bv_scope`). Vellvm uses ext-lib and itree monad notation.
  Keep the files that import both to a thin bridge layer.
- **Depend on a slice of LPS.** The backend needs `Riscv/`,
  `RiscvSemantics`, `Run`, `State` and the specs of a handful of syscalls.
  It is all one opam package (`rocq-linux-process-semantics-core`), with a
  45 CPU-minute build.
- **LPS is a moving target** with a very specific trust story (one kernel
  version, fail-closed `unmodeled`). Pin a commit.
- **Testing the compiled code.** LPS explicitly does not model QEMU
  user mode and lists the differences. Running compiled binaries under
  `qemu-riscv64` is still a useful smoke test, but a discrepancy there is
  not automatically a compiler bug.

## Requirements on the ctrees refactor

The backend is probably the most demanding client the ctrees port will have.
Collected from the sections above:

1. **A model handler for `memM`** in which `Cnext_key` branches over every
   free, aligned, non-null range, including previously freed ones.
2. **Internal choice as `br`, environment interaction as visible events**,
   kept distinct through every interpretation layer.
3. **A refinement that is termination-sensitive, transitive, and
   compatible with `bind`, `iter`, `mrec` and `interp`.** The meeting notes
   record that `Guard^ω` is below everything under strong simulation, and
   that the termination-sensitive alternative may not respect strong
   bisimilarity. A compiler theorem that permits a silently diverging
   target is not worth having, so this question cannot stay parked for the
   backend the way it can for the refactor itself.
4. **UB as the top of the refinement order and OOM as its dual**, with OOM
   allowed at any point on the target side.
5. **A trace or LTS reading of the final tree**, so that the top-level
   theorem can be connected to `sstep` and to LPS's trace-prefix
   statements.
6. **The layered handlers kept available.** `InterpretationStack.v`
   already says a propositional model stack "can (and should) stay
   layered". The backend proof wants to relate locals to registers and
   slots, and memory to memory, as separate invariants.
7. **Whatever nondeterminism the provenance upgrade needs.** The planned
   provenance model (with read-only memory) may rely on ctree branching,
   for example for exposed provenance. The backend only erases
   provenance, so any such branch is one more internal choice for the
   prover to resolve; it adds no new obligation as long as it stays a
   `br` (requirement 2).

On the two refactor paths described in `lean-port.md`: the backend cares
mainly about the memory and `draw` handlers and about the final refinement,
so option 2 (itrees early, ctrees where nondeterminism enters) costs it
nothing and would let instruction-selection lemmas be written against today's
`Denotation.v`.

## Changes the backend would ask of the Vellvm semantics

Already planned, as part of the provenance-model upgrade (which may in
turn depend on ctrees):

- read-only memory, making stores to `constant` globals UB;
- to confirm: that function and block-address allocations become
  read-only or inaccessible under the same mechanism.

Not known to be planned, and each worth a separate discussion:

- decide the NaN-payload policy (nondeterministic, or per-architecture);
- let `puts`/`putchar` fail, or fix what failure means;
- decide whether `malloc` can return null;
- extend the OOM story from "address overflow" to "the target may run out
  of stack or heap anywhere".

## Tentative architecture

```
 mcfg dtyp ─────────────────────────────── Vellvm model (ctree)
    │  legalize: reject/expand unsupported types and instructions
    │  instruction selection, phi elimination
    ▼
 RV code over virtual registers (one word or one float each) ─ tree denotation
    │  register allocation: untrusted allocator + verified validator
    │  frame layout (spill slots, saved registers, allocas)
    ▼
 RV abstract assembly (labels, Riscv.Instr, per-function)  ── tree denotation
    │  layout, relaxation, encoding
    ▼
 LPS Image (segments, init_pc, phdrs) + runtime ───────────── Run.sstep
```

- **Theorem 1 (compiler, tree level):** the denotation of the generated
  assembly refines the Vellvm model, under a state relation that is the
  identity on addresses and erases provenance and poison.
- **Theorem 2 (adequacy, program-independent):** `sstep` on the assembled
  image refines the tree denotation of the assembly, including the fetch,
  decode, access-accounting and syscall-dispatch steps.
- **Theorem 3 (runtime):** `_start`, the output routines and the allocator
  meet their tree-level specifications against the LPS syscall specs.
- **Top level:** composition, stated over `Run.run` for every valid launch
  and input, with the `modeled` property as a separate conclusion.

An alternative to keep in mind for comparison only: target CompCert's
RISC-V `Asm` instead of LPS. It has an existing assembly-level semantics
and proof infrastructure, but a block-based memory model, which would give
up the identity-on-addresses argument that makes Vellvm's flat memory
attractive here, and it stops at assembly rather than at a process running
on Linux.

## Register allocation

Assessment (2026-11-22): moderately difficult, and much less so than the
rest of the backend, provided it is done by translation validation. A
rough guess is a few person-months for the validator and its proof once
the surrounding infrastructure exists. That figure is by analogy with
CompCert, not grounded in this codebase.

### Approach: validate, do not verify

- **The allocator is untrusted OCaml** (linear scan, or graph colouring
  with coalescing). A verified checker confirms, per function, that the
  allocated code computes the same values as the code over virtual
  registers. Allocator quality then costs no proof effort.
- **Precedent.** CompCert does this, with a dataflow-based validator and
  a proof of a few thousand lines.
- **Verifying the allocator itself is not worth it.** The verified
  iterated-register-coalescing work for CompCert was a major effort on
  its own and yields code no faster than a validated allocator.
- **The validator's expressiveness is the real limit.** CompCert's
  handles spilling, coalescing and live-range splitting.
  Rematerialization, or anything else that changes what is computed,
  would need a richer checker.

### What is specific to this project

- **It cannot run on Vellvm IR directly.** Locals hold `dvalue`s
  (aggregates, arbitrary-width integers, vectors). Allocation happens on
  an intermediate language after legalization, in which every virtual
  register is one machine word or one float. That language needs its own
  tree denotation.
- **Proof style is the main uncertainty.** CompCert's argument is a
  small-step simulation with an invariant at each program point. Here it
  would be a relational argument over `iter` across blocks, with the
  invariant indexed by block label. We know of no existing
  register-allocation proof over interaction trees (not surveyed), so
  expect some technique-building.
- **Calls are the hardest piece.** Callee-saved registers surviving a
  call through `mrec` needs the per-function contract that the backend
  already needs for the stack discipline (sticking point 1), so the cost
  is shared.
- **Spilling is cheaper than in CompCert.** With the identity-on-addresses
  memory relation, spill slots are more addresses the source never
  allocated. The frame-layout pass has to establish that anyway.

### Build the validator in from the start

"Every virtual register lives in a stack slot" is the trivial allocation
that the validator accepts. If the first backend is structured that way,
a good allocator is later a swap of untrusted code with no new proof.
This is why the validator sits in phase 3 below rather than under
"later".

### What "decently performing" depends on

- **Feed the backend optimized IR.** The theorem is about whatever IR the
  backend is given, so the input can be `clang -O2` output. LLVM's own
  optimizations are on the source side of the theorem and cost nothing
  to trust.
- **Given optimized SSA,** register allocation plus reasonable
  instruction selection gets most of the available performance; the gap
  from all-in-slots is typically several-fold.
- **On unoptimized IR** full of allocas, the allocator alone gains
  little, since the values live in memory by construction.

## Phasing

0. **Spike.** A toy source (i64 arithmetic, alloca/load/store, branches,
   direct calls, `putchar`) compiled all the way to an LPS `Image`, with
   the top-level theorem proved. Purpose: find out whether the
   tree-to-machine adequacy theorem, the identity-address memory relation
   and the write-loop runtime are as tractable as hoped, before building
   anything general. The source model for the spike can be a hand-written
   nondeterministic memory, without waiting for ctrees.
1. **Bridges.** `bit_int`/`bv` correspondence; encoder and round trip;
   image builder and fetch lemmas; abstract assembly and its denotation;
   adequacy.
2. **Source model.** The nondeterministic memory model and the refinement
   it is stated with (shared with the ctrees work), the upgraded
   provenance model with read-only memory, plus the remaining semantic
   changes listed above. The backend's memory invariant should be
   written against the upgraded model, so the general backend (phase 3)
   waits for it; the spike and the bridges do not.
3. **Integer backend.** Scalar integers up to 64 bits, pointers, GEP,
   memory, control flow, direct and indirect calls, globals. This phase
   includes the virtual-register intermediate language, the
   register-allocation validator and its proof, and frame layout. The
   allocator itself is the trivial one: every virtual register in a
   stack slot.
3b. **A real allocator.** Replace the trivial allocator with linear scan
   or graph colouring. Untrusted code only; no new proof unless the
   validator has to be extended (for example for rematerialization). Can
   happen any time after phase 3 and in parallel with phase 4.
4. **Runtime and top level.** Startup, output, exit, allocator; the
   end-to-end statement.
5. **Later.** Aggregates and wide integers, floats (which add a second
   register class to the allocator and validator), psABI and linking
   with foreign code, validator extensions, backend optimizations,
   varargs, exceptions.

A differential-testing harness (compiled binary versus the Vellvm
interpreter on the existing `tests/`, restricted to programs that do not
observe addresses) is cheap and should exist from phase 3 on, well before
the proofs are finished.

## Open decisions

- **Bridge between tree and machine:** option A (assembly with a tree
  denotation plus adequacy) versus a direct LTS simulation. Tentative: A,
  to be confirmed by the spike.
- **Source of truth for the source semantics:** wait for the ctrees model,
  or build a stand-in propositional memory model now. Tentative: stand-in
  for the spike only.
- **Top-level statement:** a new refinement statement over `sstep`, or an
  attempt to fit LPS's `strong_universal_T` family. Tentative: new
  statement; derive what corollaries we can.
- **How resource exhaustion appears in the theorem** (sticking point 6).
- **Runtime:** own assembly versus musl. Tentative: own.
- **ABI:** private convention first versus psABI from the start.
- **Register allocation:** validator built into the first backend, with
  a trivial allocator, versus hard-wired stack slots first and a
  validator later. Tentative: validator from the start (see "Register
  allocation").
- **Unsupported input:** whether the compiler is partial (returns an
  error) or total over a verified well-formedness predicate, and how
  `FailureE` is treated.
- **Where the code lives:** in this repo next to `Theory/`, or a separate
  package depending on both `rocq-vellvm` and LPS. The stdpp/ext-lib
  friction argues for a separate package.

## Things to check next

- Read `Run.v`'s initial-state construction, `valid_entry`/`valid_input`,
  and the `write`, `exit_group`, `brk` and `mmap` specs closely enough to
  write the runtime's contracts.
- Confirm how `KillEv` and `SError` divide the fatal signals (the comment
  on `event` says only `SIGABRT` reaches `KillEv`).
- Look at `Common/Hoare.v`, `OmniRun.v` and `MallocDefs.v` for reusable
  machinery.
- Check Vellvm's `Sizeof` instance and `dvalue_to_memory_bytes` against
  the riscv64 data layout.
- Survey prior art for the tree-to-machine step: the itree Imp-to-Asm
  tutorial, the HELIX-to-VIR proof, DimSum, and CompCert's RISC-V backend
  for the ABI and relaxation details.
