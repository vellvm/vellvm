# Where the sources on LLVM IR are ambiguous or disagree

*Begun 2026-12-18.* Vellvm takes the meaning of LLVM IR from three
sources: the LangRef, the provenance RFC as `provenance.md` summarizes
it, and what `clang` and `opt` do to a program. This file records the
places where one of them is ambiguous, or where two of them disagree,
as they are met. It is a list to add to, and to raise upstream from.

Each entry says what the sources say, why that is a problem, what
Vellvm does about it, and how the entry was established. The last
matters: some entries were read in the sources on the day given, and
others are carried over from the design notes and were not read again.
The LangRef is the one in the local clone, `~/Research/llvm-project`
at `66cc20a0b435` (2026-10-08), file `llvm/docs/LangRef.md`.

## 1. An observation of an address may move; may an allocation?

*The sources.* The LangRef, under "Object Lifetime", says that
operations that do not dereference an object that is not alive, "such
as `getelementptr`, `ptrtoint` and `icmp`, return a valid result. This
explains code motion of these instructions across operations that
impact the object's lifetime." Under `llvm.lifetime.start` it says
that a second call "does not change the address of the object". LLVM
itself, in `llvm/lib/Transforms/Utils/CodeExtractor.cpp` ("Sinking
alloca"), moves an `alloca` into an outlined region, later than where
it was.

*The problem.* The two motions are duals, and no model justifies
both. Take a block `q` that is allocated and freed while `p` is alive,
with the address of `q` saved as an integer:

```
p = alloca
q = malloc(8)
x = ptrtoaddr q
free(q)
y = ptrtoaddr p
```

If the address of `p` is fixed when `p` is allocated, `x == y` is
impossible, and `y` may be computed anywhere. If the `alloca` is sunk
below the `free`, a machine can give `p` the address `q` had, and
`x == y` is possible after the pass though it never was before. So
either the observation may move and the allocation may not, or the
reverse.

*What Vellvm does.* It follows the LangRef: the address of a block is
fixed, as far as any observation can tell, from its allocation
(decision 36 of `vellvm-refinement.md`, the coexistence constraint).
Sinking an allocation past a deallocation is then a refinement only
when the address of the block is not observed.

*Established:* the LangRef passages and the comment in
`CodeExtractor.cpp` were read on 2026-12-18. The conditions under
which `CodeExtractor` sinks an `alloca` were not read, so whether it
can reach the corner above is not known. Stack colouring raises the
same question; it is a pass of code generation and was not examined.

## 2. Is a stack object dead before its first `lifetime.start`?

*The sources.* The LangRef, under `llvm.lifetime.start`: "the
stack-allocated object that `ptr` points to is initially marked as
dead. After `llvm.lifetime.start`, the stack object is marked as
alive". Under "Object Lifetime": "Unless stated otherwise, an
allocated object is alive since its allocation".

*The problem.* An object with no lifetime markers is alive from its
allocation; an object with markers is dead until the first. Read as a
rule of execution, the state of the object at its allocation depends
on whether a marker will be executed on it later. Read as a rule of
syntax ("an `alloca` that is the argument of some `lifetime.start` in
the function"), it is definite, but the text does not say that.

*What Vellvm does.* Not examined for this entry: what `Set_lifetime`
and `alloca` take the initial state to be should be checked against
both readings.

*Established:* the two passages were read on 2026-12-18; the problem
is an inference from them.

## 3. A dead `ptrtoint` exposes, by the RFC, and `-O2` removes it

*The sources.* By the RFC as `provenance.md` summarizes it, `ptrtoint`
exposes the object its argument is based on, whether or not its result
is used. `clang -O2` removes a `ptrtoint` whose result is dead.

*The problem.* In the function `dead_plus_addr` (section 12 of
`vellvm-refinement.md`; `tests/memory/exposure.ll`), the exposure is
what makes a later store through an `inttoptr` pointer defined. With
it the function returns 2; after `-O2` it returns the constant 1. So
either the RFC's rule is not final, or the pass is not a refinement.

*What Vellvm does.* It follows the RFC, and reports that
transformation as not a refinement (decision 24).

*Established:* carried over from the design notes, which say that the
reading "2 expected" rests on their summary of the RFC, and that the
RFC's treatment of `inttoptr` and `ptrtoint` was still open in the
working-group notes. Neither was read again.

## 4. Objects of size 0

*The sources.* The LangRef, under `alloca`: "Allocating zero bytes is
legal, but the returned pointer may not be unique."

*The problem.* It says this of stack objects only. Nothing was found
on a heap block of size 0, where the question has a consequence: `free`
of a pointer made from an integer has to find one block at that
address.

*What Vellvm does.* An empty stack object may share its address; an
empty heap block is placed as a block of size 1, so that no two live
heap blocks start at the same address (decision 35).

*Established:* the sentence on `alloca` was read on 2026-12-18. That
the LangRef is silent on the heap is from the design notes; a search
for it was not made again.

## 5. Can `alloca` fail?

*The sources.* The LangRef does not say what `alloca` does when there
is no room.

*What Vellvm does.* The placement of any allocation may answer
"nowhere"; an `alloca` then ends in out-of-memory, and `malloc`
returns null (decision 25).

*Established:* carried over from the design notes (O10, "LangRef is
silent"); not searched again.

## Not ambiguous, but Vellvm departs from it

One place where the LangRef is clear and Vellvm does otherwise on
purpose belongs beside these, because it was met as if it were a
contradiction.

*Defining an intrinsic.* The LangRef, under "Intrinsic Functions":
the prefix `llvm.` "is reserved in LLVM for intrinsic names",
"you cannot define the body of intrinsic functions", and "it is
illegal to take the address of an intrinsic function". The library
`src/libll` defines `llvm.dbg.declare`, `llvm.expect.i1` and
`llvm.fmuladd` as LLVM IR functions. That is how Vellvm supports an
intrinsic that can be written in LLVM IR without making it part of the
semantics, and of every proof about the semantics. A call to an
intrinsic is looked for in Rocq, then among the definitions of the
program, and fails otherwise (C24). Read on 2026-12-18.
