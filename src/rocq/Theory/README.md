This folder contains the meta-theory of VIR: reasoning principles about the
denotation of programs, and refinement results relating the instantiations of the
semantics to one another.

- `Equational.v`  the equational theory of the representation function, transported
  by interpretation.
- `I2F/`          soundness of the lowering from the infinite to the finite memory
  model, established from the denotation up to the top level: the finite model, and
  the finite interpreter, refine the infinite model. See `I2F/README.md`.
- `Refinement/`   refinement of VIR trees (`wsimK` at the world `unit`, with the
  cuts for undefined behaviour and running out of memory) and its rules through the
  interpretation stack (`InterpRefinement.v`); the interpreter refines the model
  (`ExecRefinement.v`, `MemoryExec.v`); examples (`RefinementExamples.v`).
- `WSimK/`        the simulation indexed by a world (`wsimK`): `wsim` of the ctrees
  library with a world that grows during a run and that the label relation reads.
  Its rules, and the theorems about interpretation, translation, recursion, loops
  and catching that VIR uses (`WSimK.v` and the files named for each); composition
  (`WSimKTrans.v`); and the way back to `wsim`, with which it coincides at the world
  `unit` (`WSimKForget.v`).
- `World.v`, `DenotationRelations.v` … `TopLevelMonotone.v`, `ModelMonotone.v`
  the model refines itself: two runs of one program, on values of which the
  target's refine the source's, are related.  The relations are indexed by a world
  (`World.v`): what the relation between the two sides knows at a moment of the run
  and neither state holds.  The relations on events (`DenotationRelations.v`), the
  rules (`DenotationRules.v`), then `freeze`, expressions, instructions, the
  intrinsics, the handlers and the top level, each in the file named for it, at any
  world; `ModelMonotone.v` is the instance at the structure with one world, for
  `ptr_refine`.  The memory is in `MemoryMonotone.v` and `MemIntrinsicsMonotone.v`, and
  `MemoryInvariant.v` has an invariant of the model's memory.
- `ImplRefinesModel/`  the implementation of the angel by late binding refines the
  model, and so does the interpreter (`InterpreterRefinesModel.v`).  The world is
  the answers given to the angel so far (`AngelWorld.v`); the memory of the
  implementation against the model's at that world (`LockstepMemory.v`,
  `MemoryEventsLate.v`, `IntrinsicsLate.v`); the theorem (`ImplRefinesModel.v`).
  It assumes that a lifetime marker is asked on the same pointer on the two sides.
- `Progress/`     no program gets stuck: the
  denotation (`DenotationProgress.v`), the interpreter (`ExecProgress.v`,
  `interpreter_progress`).
- `FreezeFacts.v`, `MemoryBytesFacts.v`  facts about `freeze` and about the
  serialization of values.

Facts about ctrees that are not about VIR are in the ctrees library
(`Eq/IterSFacts.v`, `Eq/HasPost.v`, `Interp/NoStuck.v`, `Interp/WSimCatch.v`).
