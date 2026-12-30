# ConstructibleFibersKit

Bound affine dimension from above or below using every fiber of a coordinate projection.

Over an algebraically closed field the upper estimate requires a constructible set. The lower estimate needs only the lower bound on every fiber.

## Usage

Import `GoldbachCircleToolkit.ConstructibleFibersKit` and open `GoldbachCircleToolkit.AffineFiber`.
The [module](../../lean/GoldbachCircleToolkit/ConstructibleFibersKit.lean) provides `dim`, `dim_union`, `upper`, `lower`.
See the [worked example](../../lean/Examples/ConstructibleFibersKitDemo.lean) for `constantFibersDemo`.

## Attribution

ZanyDReam developed this Lean formalization and its application with OpenAI Codex
while extracting reusable arguments from work on function-field mathematics.
The implementation builds on the imports listed in the [catalog](../catalog.d/ConstructibleFibersKit.json).
The attribution covers the formalization. No mathematical priority is claimed.
Released under Apache-2.0.
