# Vellvm Refinement Definitions

Given the type `dvalue` we need to define a notion of "ovalue", that type of "observable values".

- `ovalue` is basically `dvalue` without any reference to `poison` or `provenance` (i.e. it is pure bit values)


The top-level notion of refinement is defined between two types:

```
StateT FusedS (ctree (MCFGEbot full_obs) ModelB) R1     (* the "true" execution according to Vellvm's model *)

StateT obs (ctree (MCFGEbot obs) ModelB) R2             (* the observed executtion *)
```

Here `obs` is defined via a typeclass:

```
  Class ExtObs := {
      obs : Type;
      obs_get : FusedS -> obs;
      obs_put : obs -> FusedS -> FusedS
    }.
```

The type `FusedS` is the fully-informative version of the Vellvm model's state:

```
  Definition FusedS := (state * ((stack_frame * stack) * global_env))%type.
```


