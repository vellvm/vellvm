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

*The consequence: the denotation of `alloca` is not local.* Under
either reading, what an `alloca` does depends on something outside
the instruction. If the object of an `alloca` with markers is dead
from its allocation, then the state in which the instruction leaves
the memory is fixed by the markers of the function, or by the ones
that will run: a store through the result, before any marker, is
undefined in a function that has a `lifetime.start` for it and defined
in one that has none, and the two `alloca` instructions are the same
text. A denotation that gives a meaning to each instruction by itself
cannot say that. It would need the instruction to be told, from the
syntax of the function around it, whether it has markers, which is a
pass over the function before the denotation, or a well-formedness
fact that the denotation takes as given (C51 has the clause that the
argument of a marker is an `alloca`; this would be its converse, from
the `alloca` to its markers).

*What Vellvm does.* The denotation of `alloca` is local, and so
follows neither reading where there are markers: an allocation makes
its record alive (`mkAllocRecord ... true true false` in the
allocation of `Implementations/Memory.v`), whether or not the function
has a marker for it. An object is dead only between a `lifetime.end`
and the next `lifetime.start`. `Set_lifetime` marks the record alive
or dead and resets the bytes to poison in both cases, so that a load
from a dead object is poison without a check at each read; a store to
a dead object is undefined. The argument of a marker is checked when
it runs: it must be poison, for which the marker does nothing, or a
pointer with the provenance of a stack object, at its start, and
anything else is a failure. The markers are therefore not monotone in
their argument (at a pointer the bytes are reset, at poison nothing
is), and the lemma about them is stated for equal arguments; that the
argument is the `alloca` itself is to come from C51, and C36 needs it.

*Established:* the two passages were read on 2026-12-18; the problem
is an inference from them. What Vellvm does was read from
`Implementations/Memory.v` on 2026-12-21; no program with a store
before its first `lifetime.start` was run.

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

## 6. What may take the place of a poison bit?

*The sources.* The LangRef, under poison values: "It is correct to
replace a poison value with an undef value or any value of the type."
Under the byte type it lists three kinds of bit, an integer bit, part
of a pointer value, and `poison`, and says nothing of what may replace
a poison bit. The paper that introduces the byte type (Lobo et al.,
PLDI 2026, "Towards Removing Undef Values from LLVM IR") gives the
order of refinement for integers only (its Fig. 1). Its `freeze` on a
poison bit yields "a non-det non-poison bit" (Fig. 3), which read
literally may be a pointer bit, though an integer bit is probably
meant. For the refinement of memory it refers to Alive2. There, the
comparison of a source byte with a target byte accepts any target byte
when the source byte is poison, also a pointer byte for a poison
integer byte (`ir/memory.cpp`).

*The problem.* Whether a poison bit of the source may become a pointer
bit of the target, which has provenance, is said nowhere for bits. At
the level of values it follows from the LangRef's sentence: folding
`select i1 %c, ptr poison, ptr %p` to `%p` is an instance. If the
value is then stored, the source writes poison bits and the target
pointer bits, so a relation on memory that forbids it is not preserved
by `store`.

*What Vellvm does.* Any bit refines a poison bit (`bit_refine`,
series V). The consequence, that the target may expose provenance
where the source has poison, is an open question of the implementation
plan, for C36.

*`freeze` of a poison bit.* The LangRef, under `freeze`: "Values of
the byte type are frozen on a per-bit basis." It does not say what a
frozen poison bit becomes; the paper's "a non-det non-poison bit" was
first read here as an integer bit, and `freeze` drew an integer and
took its bits. With that reading `freeze` is not monotone for the
relation above. Two programs show it; they differ in one line.

The source:

```llvm
define i32 @main() {
  %q = alloca i32
  %p = alloca i64
  store i8 7, ptr %p
  %b = load b64, ptr %p
  %f = freeze b64 %b
  %i = bitcast b64 %f to i64
  %c = icmp eq i64 %i, 12345
  br i1 %c, label %t, label %e
t:
  ret i32 1
e:
  ret i32 0
}
```

The target is the same with `store ptr %q, ptr %p` before the store
of the `i8`. Up to the load the target refines the source: the store
that was added puts bytes of a pointer where the source's slot is not
initialized. The value loaded has, in its 56 high bits, poison in the
source and bits 8 to 63 of `%q` in the target, and these are related,
since any bit refines a poison bit. After `freeze` the source has
integer bits there, those of the integer drawn, and the target, which
had no poison bit, has what it had. A pointer bit against an integer
bit is no case of `bit_refine`: related operands, results that are not
related.

What the two programs do does not differ. Both were run and both
return 0; and in a variant of the target that returns `%i` xor
`ptrtoint ptr %q`, the result is 35, so that the cast of pointer bits
to an integer gives the bits of the address, and the source can draw
the integer that agrees with the target. No pair of programs was found
whose behaviours differ. It is the relation on the values in between
that fails, and a proof of monotonicity goes through it.

Two repairs were considered. The first leaves `freeze` alone and adds
a case to `bit_refine`: a pointer bit refines the integer bit that its
address has at that index. Every lemma about bytes and every operation
on byte values would have to be checked against the new case, and none
was; a cast of integer and pointer bits together to a pointer is one
place where it may fail. The second leaves the relation alone and
changes `freeze`: for the poison bits it draws a byte value in place
of an integer, of the same width, and bit `i` of it takes the place of
poison bit `i`. The value drawn is one that `freeze` may give to
poison at the byte type: no poison bit, and its pointer bits are those
of pointers without provenance. The source can then draw the bit of
the pointer without provenance at the address of the target's pointer,
and what is asked of the relation on pointers is what `freeze` of a
poison pointer asks already, that a pointer refines the pointer
without provenance at its address.

*Decided* (Steve, 2026-12-21): the second. In Vellvm `freeze` of a
poison bit may give a pointer bit, of a pointer without provenance;
the frozen byte value with a poison bit agrees with the frozen poison
of a byte type, which could be a byte of a pointer before. It is the
literal reading of the paper's figure. The interpreter draws the byte
value of zeros, as it drew the integer zero.

*Established:* the two programs and the variant were run in the
interpreter on 2026-12-19, before the change to `freeze`, and not
since. The LangRef and the paper were read on 2026-12-18. The
copy of Alive2 read is `~/Research/alive2` at `fcf72f8` (2020-11-18),
older than the byte type; its present code was not read.

## 7. `nocreateundeforpoison`, checked at a call, is not monotone

*The sources.* The LangRef, under the function attributes: "This
attribute indicates that the result of the function (prior to
application of return attributes/metadata) will not be undef or poison
if all arguments are not undef and not poison. Otherwise, it is
undefined behavior." Under poison values: "It is correct to replace a
poison value with an undef value or any value of the type."

*The problem.* Take a function that returns poison whatever it is
given, and a call of it with the attribute:

    define i32 @f(i32 %a) {
      %x = add i32 poison, 0
      ret i32 %x
    }

    %r = call i32 @f(i32 %a) nocreateundeforpoison

Where `%a` is poison the attribute asks nothing, and the call returns
poison. Where `%a` is `5` the arguments are well defined and the result
is poison, which is undefined behaviour. So to put `5` in the place of
a poison argument, which the second sentence allows, turns a program
that returns into one that is undefined. The two sentences agree only
if the attribute is read as a claim about the function at every
argument, so that the first program is undefined too; a semantics that
checks the attribute when the call returns sees one argument and
cannot tell.

*What Vellvm does.* It checked the attribute as written, at each
return of a call, and the denotation was then not monotone in the
order of refinement on values: a target whose values refine the
source's could be undefined where the source is not. No test on the
values of one call repairs that: the check is undefined behaviour for
arguments that are more defined, and a monotone check can be
undefined for less defined ones only.

*Decided* (Steve, 2026-12-21): the attribute is not checked
(`check_call_result` in `Semantics/Attributes.v`). A program that
relies on a wrong `nocreateundeforpoison` is then defined in Vellvm
where the LangRef calls it undefined; the attribute is a promise to
the optimizer, and Vellvm proves nothing from it.

*Established:* the two programs (`ncp_poison.ll`, `ncp_5.ll` in
`notes/hand-run-pairs/`) were run in the interpreter on 2026-12-21,
before the change: the first returned and the second stopped with "a
nocreateundeforpoison function returned undef or poison for
well-defined arguments". The LangRef was read the same day. What
`opt` does with the attribute was not looked at.

## 8. A lifetime marker on "a poison value": the literal, or any value that is poison?

The LangRef, of `llvm.lifetime.start` and `llvm.lifetime.end`: "The
argument is either a pointer to an alloca instruction or a poison
value." Read as a rule of syntax, the operand is a variable defined by
an `alloca` or the constant `poison`, and a marker on the constant
does nothing. Read of values, a marker would do nothing on any operand
that is poison when the call is made, and that is not monotone: with a
pointer in the place of the poison the marker resets the object, so
the refined program has less defined memory.

*Decided* (Steve, 2026-12-21): the first reading. The denotation
skips a marker on the literal `poison`; the handler fails on a value
that is poison, as on any argument that is not the result of an
`alloca`. The alternative, which keeps the handler a no-op on poison
and takes a hypothesis from the well-formedness of the program, is in
`refinement-implementation-plan.md` ("The alternative for the marker")
and is to be looked at again with C51.

*Established:* the pair `mem_life_poison.ll`, `mem_life_0.ll` of
`notes/hand-run-pairs/` was run on 2026-12-21 before the change: the
first returned the stored 3 and the second poison. Whether the
verifier of LLVM rejects an operand that is neither an `alloca` nor
the constant was not checked.

## 9. `getelementptr inbounds` on a pointer made by `inttoptr`

*The sources.* The LangRef, of `inbounds` with an index that is not
zero: "The base pointer has an *in bounds* address of the allocated
object that it is based on. This means that it points into that
allocated object, or to its end." The provenance RFC, as
`provenance.md` summarizes it: `inttoptr` picks a provenance from the
exposed set, the choice is angelic, and it "is fixed once the pointer
is used in a provenance-restricted operation".

*The problem.* The rule of `inbounds` needs the object the base is
based on, and for a pointer made by `inttoptr` that is the angel's
choice. Neither source says whether `getelementptr inbounds` is one of
the operations that fix the choice. The address does not settle it as
it does for an access. An access is undefined unless the object is at
the address, so the address names the one object the angel can have
meant. The base of an `inbounds` may be one past the end of its
object, and the same address is then the start of a neighbour:

```
x = alloca i8            ; at address a
y = alloca i8            ; at address a + 1, say
ptrtoint x ; ptrtoint y  ; both exposed
p = inttoptr (a + 1)
q = getelementptr inbounds i8, p, -1
```

With `x` chosen, `q` is in bounds; with `y` it is poison. Both objects
are exposed and nothing at this point tells them apart.

*What Vellvm does.* The two levels differ here, and the difference is
allowed by the refinement between them and is a loss of fidelity all
the same.

In the model the angel answers when `inttoptr` runs, so `p` has the
provenance of one object, or none, and the check is made against it:
`q` is poison for an answer of `y`, and the program is defined only
through the answers that survive what follows.

The interpreter defers the angel: `p` gets a provenance variable, and
the first access through it decides the object. The decision is kept
in the interpreter's table; the value of `p` keeps the variable. A
bounds check on a pointer with a variable checks nothing and keeps its
result, whether the variable is decided or not, so the interpreter
never answers poison for `inbounds` through a pointer made by
`inttoptr`. Before the variable is decided it cannot do better. Deciding the variable from the address, as an
access does, would take `y` in the example, and answer poison where
the model, with `x`, does not; that would not be a refinement.

So a program that every answer of the angel makes undefined through
such a poison runs in the interpreter without a complaint. An example
is the one above with a base that is out of the bounds of every
exposed object after the step, and a branch on a comparison of `q`.
The interpreter would have to remember the check and make it when the
variable is decided; that is not done and was not tried. Once the
variable is decided the check could consult the table; that is not
done either, and its soundness is not proved. Steve accepted the loss
on 2026-12-23. `tests/memory/inbounds-inttoptr-incomplete.ll` records
it: two programs that are undefined in the model and return 0 in the
interpreter, before and after an access decides the variable, and the
same step from the `alloca` itself, where the interpreter reports the
undefined behaviour.

*Established:* the LangRef was read on 2026-12-22 (line 12895 of the
clone); the RFC is quoted from `provenance.md` and was not read again.
The soundness of the interpreter's rule is proved in series X
(`InBounds_late`, `Theory/ImplRefinesModel/ImplRefinesModel.v`;
`notes/series-x-design-log.md`, entry 21). That the stricter rule is unsound is an argument on paper,
on the example above; no pair of programs was run.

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
