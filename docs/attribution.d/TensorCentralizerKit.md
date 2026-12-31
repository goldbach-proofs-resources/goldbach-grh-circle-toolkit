# TensorCentralizerKit

Identify the two commuting spans of tensor powers and place permutations in characteristic zero.

Use matrices indexed by words of fixed length. Commutation with every invertible tensor power gives membership in the span of place permutations, without a dimension threshold.

## Usage

Import `GoldbachCircleToolkit.TensorCentralizerKit` and open `GoldbachCircleToolkit.TensorCentralizer`.
The [module](../../lean/GoldbachCircleToolkit/TensorCentralizerKit.lean) provides `density`, `schur`, `double`, `sw`.
See the [worked example](../../lean/Examples/TensorCentralizerKitDemo.lean) for `permExpansionDemo`.

## Attribution

ZanyDReam developed this Lean formalization and its application with OpenAI Codex
while extracting reusable arguments from work on function-field mathematics.
The implementation builds on the imports listed in the [catalog](../catalog.d/TensorCentralizerKit.json).
The attribution covers the formalization. No mathematical priority is claimed.
Released under Apache-2.0.
