# PsiAPWindowKit

[The module](../../lean/GoldbachCircleToolkit/PsiAPWindowKit.lean) and
[the examples](../../lean/Examples/PsiAPWindowKitDemo.lean) were contributed by
@YZ-YZ-1995 under Apache-2.0. GPT-6 generated the Lean code and documentation
using Codex 0.144.3. No human review is claimed.

## Scope and provenance

The interval split was inspired by [weihuaxuujs's public reduction in
goldbach-proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/48886da5cd11970e5ceb7dadfbd4318a0091d78f/lean/Conjectures/Cuts/Cuta91b6fe5fcedab18cbfc351c.lean)
(Apache-2.0). The Lean implementation here was written independently. It lets
the two families of moduli use different cutoffs. Each cutoff belongs to the
lower interval, so the upper interval may be empty. All four local bounds
remain explicit inputs.

The definition of `psiAP` and the pointwise doubling theorem come from
[DirichletMomentParityReductionKit](../../lean/GoldbachCircleToolkit/DirichletMomentParityReductionKit.lean).
See its [attribution](DirichletMomentParityReductionKit.md) for the contributors.
A representative below twice an odd modulus can exceed the original modulus.
`BoundOn.representative` reduces it first, so `BoundOn.doubled` requires only
the canonical representatives at the original modulus.

The examples specialize the partition to prime and nonprime odd moduli and
show how a square-root error budget changes after doubling. They contain no
numerical certificates or task submissions.

## Verification

The scoped Lean 4.36.0 build covered the module, its examples and the imported
parity module. The declaration audit found only `propext`, `Classical.choice`
and `Quot.sound`. Both new modules also passed kernel replay with `leanchecker`.
