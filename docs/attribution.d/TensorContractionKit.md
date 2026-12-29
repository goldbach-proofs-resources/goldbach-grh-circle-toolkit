# TensorContractionKit

Recover the span of a finite module-valued array from products of slotwise tests.

A uniform expansion in each slot suffices. The scalar semiring may have zero divisors and the test families may vary with the slot.

## Usage

Import `GoldbachCircleToolkit.TensorContractionKit` and open `GoldbachCircleToolkit.TensorContraction`.
The [module](../../lean/GoldbachCircleToolkit/TensorContractionKit.lean) provides `contract`, `expand_slot`, `contract_delta`, `span_eq`.
See the [worked example](../../lean/Examples/TensorContractionKitDemo.lean) for `binaryArrayDemo`, `emptyProductDemo`.

## Attribution

ZanyDReam developed this Lean formalization and its application with OpenAI Codex
while extracting reusable arguments from work on function-field mathematics.
The implementation builds on the imports listed in the [catalog](../catalog.d/TensorContractionKit.json).
The attribution covers the formalization. No mathematical priority is claimed.
Released under Apache-2.0.
