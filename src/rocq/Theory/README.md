This folder contains the meta-theory of VIR: reasoning principles about the
denotation of programs, and refinement results relating the instantiations of the
semantics to one another.

- `Equational.v`  the equational theory of the representation function, transported
  by interpretation.
- `I2F/`          soundness of the lowering from the infinite to the finite memory
  model, established from the denotation up to the top level: the finite model, and
  the finite interpreter, refine the infinite model. See `I2F/README.md`.
- `Refinement/`   refinement of VIR trees (`wsim` of the ctrees library, with the
  cuts for undefined behaviour and running out of memory) and its rules through the
  interpretation stack (`InterpRefinement.v`); the interpreter refines the model
  (`ExecRefinement.v`, `MemoryExec.v`); examples (`RefinementExamples.v`).
- `WSimK/`        the simulation indexed by a world (`wsimK`): `wsim` of the ctrees
  library with a world that grows during a run and that the label relation reads.
  Its rules, and the theorems about interpretation, translation, recursion, loops
  and catching that VIR uses (`WSimK.v` and the files named for each); composition
  (`WSimKTrans.v`); and the way back to `wsim`, with which it coincides at the world
  `unit` (`WSimKForget.v`).
- `Progress/`     no program gets stuck: the
  denotation (`DenotationProgress.v`), the interpreter (`ExecProgress.v`,
  `interpreter_progress`).
- `FreezeFacts.v`, `MemoryBytesFacts.v`  facts about `freeze` and about the
  serialization of values.

Facts about ctrees that are not about VIR are in the ctrees library
(`Eq/IterSFacts.v`, `Eq/HasPost.v`, `Interp/NoStuck.v`, `Interp/WSimCatch.v`).
