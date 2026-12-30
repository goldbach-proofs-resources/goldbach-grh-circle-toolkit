# WeightedInverseKit

Invert triangular polynomial substitutions with unit diagonal coefficients by recursion on weights.

Every diagonal coefficient is a unit and each remainder depends only on strictly lower weights. The positive-weight homogeneous criterion provides a separate way to establish this dependency.

## Usage

Import `GoldbachCircleToolkit.WeightedInverseKit` and open `GoldbachCircleToolkit.WeightedInverse`.
The [module](../../lean/GoldbachCircleToolkit/WeightedInverseKit.lean) provides `homogeneous_bind`, `StrictlyLower`, `triangular`, `solve`, `triangular_inverse`, `homogeneous_solve`, `strictlyLower_of_homogeneous`.
See the [worked example](../../lean/Examples/WeightedInverseKitDemo.lean) for `quadraticChainInverseDemo`.

## Attribution

ZanyDReam developed this Lean formalization and its application with OpenAI Codex
while extracting reusable arguments from work on function-field mathematics.
The implementation builds on the imports listed in the [catalog](../catalog.d/WeightedInverseKit.json).
The attribution covers the formalization. No mathematical priority is claimed.
Released under Apache-2.0.
