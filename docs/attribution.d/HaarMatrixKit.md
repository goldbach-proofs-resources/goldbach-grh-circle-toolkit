# HaarMatrixKit

Compute the Haar multiplier of an invertible matrix on a finite coordinate space via its determinant.

Use a second countable locally compact Hausdorff field with continuous ring operations. No particular Haar normalization is needed.

## Usage

Import `GoldbachCircleToolkit.HaarMatrixKit` and open `GoldbachCircleToolkit.HaarMatrix`.
The [module](../../lean/GoldbachCircleToolkit/HaarMatrixKit.lean) provides `mulVecEquiv`, `character_eq`, `integral_mulVec`.
See the [worked example](../../lean/Examples/HaarMatrixKitDemo.lean) for `triangularSubstitutionDemo`.

## Attribution

ZanyDReam developed this Lean formalization and its application with OpenAI Codex
while extracting reusable arguments from work on function-field mathematics.
The implementation builds on the imports listed in the [catalog](../catalog.d/HaarMatrixKit.json).
The attribution covers the formalization. No mathematical priority is claimed.
Released under Apache-2.0.
