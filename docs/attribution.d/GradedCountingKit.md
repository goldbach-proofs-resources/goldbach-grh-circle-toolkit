# GradedCountingKit

Recover signed rank counts from a rational polynomial identity on natural numbers.

The sign is indexed by rank, while the coefficient is indexed by complementary degree. The identity must hold for every natural input.

## Usage

Import `GoldbachCircleToolkit.GradedCountingKit` and open `GoldbachCircleToolkit.GradedCounting`.
The [module](../../lean/GoldbachCircleToolkit/GradedCountingKit.lean) provides `interp`.
See the [worked example](../../lean/Examples/GradedCountingKitDemo.lean) for `oneEdgeDemo`.

## Attribution

ZanyDReam developed this Lean formalization and its application with OpenAI Codex
while extracting reusable arguments from work on function-field mathematics.
The implementation builds on the imports listed in the [catalog](../catalog.d/GradedCountingKit.json).
The attribution covers the formalization. No mathematical priority is claimed.
Released under Apache-2.0.
