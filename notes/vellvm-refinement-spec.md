# Refinement of LLVM IR programs: the specification

*Part I of the refinement design. Second draft, 2026-12-16, rewritten
after Steve's review of the first. The decisions behind it, with their
reasoning, are in `vellvm-refinement.md`; where the two disagree, the
decisions are right. Parts of the semantics described here do not exist
in Vellvm yet; the last section says which.*

## 1. What this document defines

A compiler is organized as a sequence of passes, each of which rewrites
a program into another one that is meant to behave the same and run
better. Constant propagation replaces a variable by the value it is
known to have. Dead-code elimination deletes instructions whose results
are never used. Store-to-load forwarding replaces a load from memory by
the value that was last stored there. Loop-invariant code motion moves
a computation out of a loop. In each case there is a program `S` before
the pass, the *source*, and a program `T` after it, the *target*, and
the pass is correct if `T` can be used wherever `S` was.

"Can be used wherever" is made precise by a relation between programs
called refinement, written `T ⊑ S`: whatever can be observed of a run
of `T` could also have been observed of some run of `S`. The relation
is not symmetric, because a compiler leaves some things open (a program
may have several possible results, or no defined result at all) and a
program-transformation pass is allowed to narrow the possibilities but not to add new ones.

This document defines that relation for whole programs and calls it
*observational refinement*. It has to answer two questions: what can be
observed of a run, and when do two observations agree. The short
answers are that a program is observed only through the calls it makes
to functions it does not define, and that two observations agree when
the calls agree, allowing the target's data to be more defined than the
source's. The rest of the document fills this in.

The proposed definitions are intended for use as s specification of LLVM IR and its Rocq formalization in the Vellvm project. 

## 2. A running example

The LLVM IR program below reads a character, hands a buffer containing it to an
external function `@log`, and then prints a number computed from the
buffer.

```llvm
declare i32 @getchar()
declare i32 @putchar(i32)
declare void @log(ptr)

define i32 @main() {
  %buf = alloca i32
  %cnt = alloca i32
  store i32 0, ptr %cnt
  %c = call i32 @getchar()
  store i32 %c, ptr %buf
  call void @log(ptr %buf)
  %n = load i32, ptr %cnt
  %v = load i32, ptr %buf
  %d = sdiv i32 100, %v
  %s = add nsw i32 %d, %n
  %r = call i32 @putchar(i32 %s)
  ret i32 0
}
```

Three things about it will matter. It interacts with the outside world
exactly three times, through `@getchar`, `@log` and `@putchar`, and
nothing else it does can be seen by anyone. It has two pieces of
memory, and they stand differently towards the outside world: the
address of `%buf` is given to `@log`, which may therefore read and
overwrite it, while the address of `%cnt` never leaves `@main`. And
what it does after `@log` returns depends on what `@log` did: if `@log`
wrote 0 into the buffer, the division is undefined.

## 3. The parts of LLVM IR that matter

**Values and poison.** Besides ordinary integers, floats and pointers,
LLVM IR has a value called *poison*, which stands for the result of an
operation that went wrong in a recoverable way. In the example,
`add nsw` promises that the addition does not overflow; if it does, the
result is poison instead of a number. Poison spreads through most
operations and becomes a real error only at certain uses, such as
dividing by it or branching on it. A value may also be partly poison: a
byte in memory, one field of a struct. The instruction `freeze` turns
poison into an ordinary value, an arbitrary one of the type, and leaves
other values alone. (LLVM also has `undef`; here it is treated as
poison.)

We write `v ⊑ w` when `v` is *at least as defined* as `w`: either they
are the same value, or `w` is poison, and for structured values the
same holds part by part. A pass may replace a value by a more defined
one, for example by computing the sum without `nsw`.

**Memory and pointers.** Memory consists of blocks, created by `alloca`
on the stack, by `malloc` on the heap, or as global variables. Each
block has an address, and its bytes hold values. A pointer has an
address and, in addition, a *provenance* that records which block it
was derived from; an access is permitted only through a pointer whose
provenance covers the block. The instruction `ptrtoint` turns a pointer
into the integer that is its address, and `inttoptr` goes back, which
raises the question of what provenance the new pointer has. LLVM's
answer is that `ptrtoint` *exposes* the block, and that `inttoptr` may
take the provenance of any block that has been exposed.

**Undefined behaviour.** Some operations have no defined result at all:
division by zero, an access outside a block or through a pointer with
no right to it. A run that performs one has *undefined behaviour* (UB),
and the language makes no promise about what happens from then on. This
is the freedom that optimizations rely on, so the definition of
refinement has to say exactly how far it extends.

**Two kinds of choice.** A run of a program is not determined by the
program and its inputs. The address at which `alloca` or `malloc` puts
a block is chosen freely among those that are currently unused and suitably
aligned, and the value `freeze` gives for poison is chosen freely among
the values of the type. These choices are *demonic*: a correct program
must work whichever way they go, and a pass may resolve them as it
likes. An allocation may also fail, in which case `malloc` returns null
and a stack allocation ends the run for lack of memory. The provenance
that `inttoptr` gives its result is chosen the other way round, in the
program's favour: the cast is fine provided *some* exposed block makes
the rest of the run well defined. Such a choice is called *angelic*.

## 4. What is observed

### Runs

A program is run in an environment that supplies the functions it
declares and does not define. The program can affect its environment,
and learn anything from it, only by calling those functions; output,
for instance, happens by calling `@putchar`. So what we observe of a
run is the sequence of its external calls, together with the way the
run ends. Nothing else is observed. In particular, the instructions
executed between two calls leave no trace, and neither does the
contents of memory when the program stops.

A run can end in five ways. The entry function may return a value. The
run may go on forever without making another call, which we call silent
divergence. An external call may fail to return, because the function
exits or loops, in which case the run ends with that call pending. The
run may reach undefined behaviour. Or it may run out of memory. (A run
that makes infinitely many calls has no ending at all.) We also count
as UB, for the purposes of this definition, a run that fails because
the program is not well-formed LLVM IR or uses a feature the semantics
does not cover.

In the example, one run is: `@getchar` returns 53; `@log` is called and
returns without touching the buffer; `@putchar` is called with 1; and
`@main` returns 0. Another is: `@getchar` returns 53; `@log` is called
and writes 0 into the buffer; the run ends in UB at the division.

### What a call shows, and what it can do

An external call is observed as a question and, if the call returns, an
answer.

The question is what the callee is given: which function is called,
its arguments, and the part of memory the callee can reach. That part
is the set of *exposed* blocks, together with whatever the arguments
point to. A block becomes exposed when its address is given away:
by `ptrtoint`, or because a pointer to it is passed to an external
function or stored somewhere an external function can reach. Global
variables visible outside the program are exposed from the start. A
block that is not exposed is *private*, and the environment can neither
see nor change it.

The answer is the returned value together with the new contents of the
memory the callee could reach, including any blocks it allocated or
freed. We call this a *snapshot*. Since nothing is known about the
callee, every snapshot is a possible answer to every question.

In the example, the call to `@log` shows the callee the block of `%buf`
with the character in it, and the snapshot may put anything there. The
block of `%cnt` is private: the call does not show it, and a snapshot
that pretends to change it is not one the callee was entitled to
produce. We treat such a snapshot as an error of the environment and
let the run end in UB there.

The environment knows nothing of provenance, which is a notion internal
to LLVM IR. A question therefore shows pointers as plain addresses, and
a pointer that arrives in an answer is given a provenance only when the
program uses it, by the same angelic choice as for `inttoptr`.

## 5. The behaviours a program allows

A *behaviour* is what one run shows: a sequence of external calls, each
with its answer, and an ending. For a program `P` we now define the set
of behaviours that `P` *allows*, which is slightly more than the set of
its runs, because of UB.

Start from the runs of `P`, for every answer the environment may give
and every outcome of the demonic choices. A run that does not end in UB
contributes itself. A run that ends in UB after the calls `c1 ... cn`
contributes every behaviour that begins with `c1 ... cn`, whatever
follows: once the program has gone wrong, anything is allowed. What
came before stands, however. A program that has printed something and
then divides by zero has still printed it.

Angelic choices work in the opposite direction from demonic ones: `P`
allows only what it allows under *every* outcome of an angelic choice.
An outcome that leads to UB allows everything and so takes nothing
away; the effect is that the program is held to what it does under the
outcomes that work, and is undefined only if none does.

For the example, the behaviours allowed include the first run of
section 4. They also include every behaviour that starts with
"`@getchar` returns 53; `@log` is called and writes 0", for instance
one that goes on to print 42, since the source is undefined from there.

## 6. Refinement

Refinement compares a behaviour of the target with a behaviour the
source allows. The two need not be identical, because the target's data
may be more defined.

Two questions *match* when they call the same function and the target's
arguments are at least as defined as the source's, and when every block
the source shows is also shown by the target, at the same address, with
contents at least as defined. Two answers match when they are the same
snapshot. Two endings match when they are of the same kind and, for a
returned value, the target's is at least as defined as the source's. A
behaviour of the target is *matched by* a behaviour of the source when
their calls match one for one, in order, and their endings match.
There is one exception, for memory: a target behaviour that ends by
running out of memory is matched by any source behaviour whose first
calls match the calls it made.

> **Observational refinement.** `T ⊑ S` when every behaviour that `T`
> allows is matched by some behaviour that `S` allows.

Here is what this says about some rewritings of the example.

*Replacing `%n` by the constant 0* is a refinement. The block of `%cnt`
is private, so no acceptable snapshot changes it, and the load always
yields 0; a snapshot that does change it ends the source's run in UB,
after which nothing is required.

*Replacing `%v` by `%c`*, on the theory that the buffer still holds
what was stored, is not a refinement. For the snapshot in which `@log`
writes 7, the source prints `100/7` and the rewritten program prints
`100/53`.

*Deleting the call to `@log`* is not a refinement, even if nothing
after it depended on the buffer. The call is part of every behaviour of
the source and would be missing from the target's.

*Dropping the `nsw` flag* is a refinement. Where the flagged addition
overflows, the source calls `@putchar` with poison and the target calls
it with a number, which is more defined; elsewhere they agree.

*Doing anything at all after `@log` has written 0* is permitted, since
the source is undefined from that point. But the target must still have
called `@getchar` and `@log` first, with matching questions. Undefined
behaviour excuses what comes after it, not what came before. It does
reach back over the program's own invisible steps: a pass may, for
example, move the division ahead of the load from `%cnt`.

*Replacing a loop that never ends and calls nothing by a return* is not
a refinement, and neither is the reverse. Silent divergence is an
ending like any other and has to be matched.

Three features of the definition deserve a remark. First, both sides
are given the same snapshot. Nothing is assumed about how the
environment's behaviour depends on what it is shown, so the question a
call poses serves only as something to be compared, and each side then
merges the common snapshot into its own memory. Second, the target may
show the environment more than the source does, but not less: a pass
may not turn an exposed block into a private one. Third, addresses in
matching questions are equal, because the environment can read an
address as a number. This costs nothing where addresses are concerned,
since the source's allocator is a demonic choice and the definition
only asks for *some* matching behaviour of the source.

## 7. Refinement of program parts

Passes are not proved correct by reasoning about behaviours of whole
programs. The proofs relate parts of programs, such as a function body
before and after the pass, by relations that can see much more than the
environment does: the private memory, the values of local variables, an
invariant connecting the two sides. We call these *open refinements*,
and there may be several, suited to different passes. This document
does not define them. It imposes one requirement: an open refinement
must imply observational refinement of every whole program assembled
from related parts. That is what lets a user of a verified pass read
only the definition of section 6.

## 8. Scope and limits

**What the semantics must provide.** The definition would be empty for
a program that allowed no behaviour at all, since such a program
refines everything. Two properties of the semantics rule this out, and
they are obligations to be proved about it: a program can always take a
step unless its run has ended, and angelic choices never contradict one
another, in the sense that two outcomes that both work lead to
compatible behaviours.

**Finite memory.** Everything above concerns an idealized machine whose
memory is unbounded, so that an allocation can always succeed. That is
the right setting for passes. Real machines are finite, and the same
definition covers them: the target is run on a finite machine, where a
run may end for lack of memory at any moment, and the exception for
memory in section 6 says that such a run is acceptable provided it did
nothing wrong before stopping. The source is always read on the
idealized machine.

**Departures and gaps.** `undef` is treated as poison, so nothing is
claimed about programs that rely on the difference. Because `malloc`
may return null at any time, a program that uses its result without
testing it is undefined from the first such use. The following are not
modelled: `volatile` accesses; the attributes `mustprogress` and
`willreturn`, which make some infinite runs undefined; external
functions that call back into the program; threads. Attributes that
the semantics does not interpret may be removed by a pass but not
added.

**Known limits.** A target that immediately runs out of memory refines
every program; excluding it would require bounds on memory use, which
the definition does not have. Removing an allocation altogether, as
`mem2reg` does when it turns `%cnt` into a register, is not yet
justified: the definition permits it, but in the present memory model
the removed block still occupies an address in the source that the
target is free to reuse. This is the main goal of the memory model that
is to follow.

**Relation to Vellvm today.** Vellvm has poison, UB, out-of-memory and
failure as distinct outcomes, demonic choice for addresses and
`freeze`, and a refinement that preserves divergence. It does not yet
have exposure and private blocks (at present every block is in effect
exposed), snapshots as the answers of external calls, value refinement
in the matching of calls, or failure treated as UB; and it still
compares final memories. The list of changes is section 11 of
`vellvm-refinement.md`.
