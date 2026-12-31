# CharThreeJacobianKit

Prove algebraic independence from evaluated derivations in characteristic three and detect linear independence by a minor.

The first test uses an algebraically closed base and a domain with a rational point. The minor test works over any field.

## Usage

Import `GoldbachCircleToolkit.CharThreeJacobianKit` and open `GoldbachCircleToolkit.DerivationRank`.
The [module](../../lean/GoldbachCircleToolkit/CharThreeJacobianKit.lean) provides `indep`, `minor`.
See the [worked example](../../lean/Examples/CharThreeJacobianKitDemo.lean) for `dualDerivationsDemo`.

## Attribution

ZanyDReam developed this Lean formalization and its application with OpenAI Codex
while extracting reusable arguments from work on function-field mathematics.
The implementation builds on the imports listed in the [catalog](../catalog.d/CharThreeJacobianKit.json).
The attribution covers the formalization. No mathematical priority is claimed.
Released under Apache-2.0.
