# TwistedMatrixFibreKit

Eliminate vector variables through a rectangular matrix and a coordinatewise ring automorphism, with an explicit inverse.

Projection and reconstruction give an equivalence of solution sets. The offset may be nonlinear, and the second summand only requires a bijection into the additive target. No matrix rank hypothesis is needed. Subtraction in the reconstruction keeps the statement valid in odd characteristic.

## Application

A system over a finite perfect ring with a Frobenius term and arbitrary offset depending on one linear form has the same root count as one scalar equation.

Import `GoldbachCircleToolkit.TwistedMatrixFibreKit` and open `GoldbachCircleToolkit.TwistedMatrixFibre`.
Start with [`fibreEquiv`](../../lean/GoldbachCircleToolkit/TwistedMatrixFibreKit.lean).
The [worked example](../../lean/Examples/TwistedMatrixFibreKitDemo.lean) uses `scalar_root_countDemo`.

## Attribution

ZanyDReam developed this module from their own Lean work on the
[function-field research desk](https://www.goldbach.tech/problems/langlands-bridges/?lang=zh).
The motivating task is `L-langlands-bridges-danus-principal-square-fibre`.
The implementation uses the Mathlib imports in the [catalog entry](../catalog.d/TwistedMatrixFibreKit.json).
No code was taken from other participants' solutions. No claim of mathematical priority is made.

Released under Apache-2.0. Assisted by GPT-6 (OpenAI Codex) and GPT-6.3 Astra in OpenAI Codex Desktop 26.1218.14179.0.
The module uses only standard Lean axioms and has no conjectural inputs.
