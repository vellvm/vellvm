# Infinite to finite

By infinite and finite we mean the space of addresses of the memory
model. The semantics is parameterized by `Params` (the type class
`IPtr` among others), with two instances over one data layout:
`ParamsInfinite dl`, where neither an allocation nor `ptrtoint` fails
for lack of addresses, and `ParamsFinite dl`. One reasons in the
infinite model as much as possible; this folder proves that lowering to
the finite one is sound.

## The theorems

For every program, with no hypothesis (`I2FTopLevel.v`):

- `F2I_model_gen`, `F2I_model_main`: the model in the finite memory
  refines the model in the infinite one.
- `F2I_interpreter_gen`, `F2I_interpreter_main`: the interpreter in the
  finite memory refines the model in the infinite one. It is the first
  theorem after `interpreter_gen_refines` (the interpreter resolves the
  choices of its model).

"Refines" is the weak, divergence-sensitive simulation indexed by a
world (`wsimK`, `Theory/WSimK/`) at the world `unit`, where it is
`wsim` of the ctrees library, with the finite side as the target: the finite program
may run out of memory at any point (the cut of the target), the
infinite one may have undefined behaviour (the cut of the source), and
otherwise events, answers and results are related by the injection of
the finite integers and addresses into the infinite ones, lifted to
values (`F2I_dvalue`), to events and to states.

## The files, bottom up

- `I2FRelations.v`: the relations on values, events and trees at the
  three levels of the interpretation stack, and how the refinement goes
  through the knot of the calls and the interpreters.
- `I2FBasics.v`: totality (every finite value has an infinite
  counterpart), first rules.
- `I2FValues.v`: the pure part, in `EOU`: arithmetic, comparisons,
  conversions, aggregates, addresses, bytes. Most of the work.
- `I2FExp.v`, `I2FFreeze.v`, `I2FAttributes.v`, `I2FInstr.v`,
  `I2FDenotation.v`: expressions, `freeze`, the checks of attributes,
  instructions and terminators, then blocks, functions and
  `denote_mcfg`.
- `I2FMemS.v`, `I2FMemory.v`: computations of the memory monad, and
  each operation of the memory model.
- `I2FInterp.v`, `I2FIntrinsics.v`: the handlers of the states and the
  pass of the intrinsics.
- `I2FTopLevel.v`: the initial state, the arguments of `main`, the
  theorems.

## History

This development replaces one on interaction trees, which related the
two interpreters by `ruttc` (`rutt` with cut-offs); it is in the
history of the repository before the port to ctrees.
