# TwoSidedDescentKit

Descend functions invariant under left and right translations to a labeled quotient.

Supply the criterion identifying fibers with two-sided translates. Surjectivity of the label map gives uniqueness and the linear equivalence.

## Usage

Import `GoldbachCircleToolkit.TwoSidedDescentKit` and open `GoldbachCircleToolkit.TwoSidedDescent`.
The [module](../../lean/GoldbachCircleToolkit/TwoSidedDescentKit.lean) provides `Invariant`, `invariant_iff`, `unique_descent`, `invariantSpace`, `pullbackEquiv`.
See the [worked example](../../lean/Examples/TwoSidedDescentKitDemo.lean) for `displacementDemo`.

## Attribution

ZanyDReam developed this Lean formalization and its application with OpenAI Codex
while extracting reusable arguments from work on function-field mathematics.
The implementation builds on the imports listed in the [catalog](../catalog.d/TwoSidedDescentKit.json).
The attribution covers the formalization. No mathematical priority is claimed.
Released under Apache-2.0.
