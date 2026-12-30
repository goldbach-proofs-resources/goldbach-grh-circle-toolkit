# UnitGapInterpolationKit

Interpolate arbitrary tables over a commutative ring exactly when all pairwise node differences are units.

Distinctness alone is insufficient over general rings. Under the unit condition the product of the monic linear factors describes the ambiguity.

## Usage

Import `GoldbachCircleToolkit.UnitGapInterpolationKit` and open `GoldbachCircleToolkit.UnitGapInterpolation`.
The [module](../../lean/GoldbachCircleToolkit/UnitGapInterpolationKit.lean) provides `interpolate`, `surjective_eval_iff`, `eq_on_nodes_iff_dvd`.
See the [worked example](../../lean/Examples/UnitGapInterpolationKitDemo.lean) for `idempotentRelationDemo`.

## Attribution

ZanyDReam developed this Lean formalization and its application with OpenAI Codex
while extracting reusable arguments from work on function-field mathematics.
The implementation builds on the imports listed in the [catalog](../catalog.d/UnitGapInterpolationKit.json).
The attribution covers the formalization. No mathematical priority is claimed.
Released under Apache-2.0.
