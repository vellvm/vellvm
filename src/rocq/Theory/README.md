This folder contains the meta-theory of VIR: reasoning principles about the
denotation of programs, and refinement results relating the instantiations of the
semantics to one another.

- `Equational.v`  the equational theory of the representation function, transported
  by interpretation.
- `I2F/`          soundness of the lowering from the infinite to the finite memory
  model, established from the denotation up to the top level: the finite model, and
  the finite interpreter, refine the infinite model. See `I2F/README.md`.
- `CTree/`        refinement and progress of the semantics on ctrees
  (`InterpRefinement.v`, `ExecRefinement.v`, `DenotationProgress.v`,
  `ExecProgress.v`, ...), and a few facts about ctrees that are not about VIR
  (`HasPost.v`, `IterS.v`, `NoStuck.v`).
