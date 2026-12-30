# NilpotenceBoundKit

Extract finite fiber dimension tests over a Noetherian base and a uniform exponent from finite truncations.

In each applicable field fiber some truncation of order d must have dimension below d. The chosen generators must map into the target Jacobson radical. The exponent is independent of the field.

## Usage

Import `GoldbachCircleToolkit.NilpotenceBoundKit` and open `GoldbachCircleToolkit.NilpotenceBound`.
The [module](../../lean/GoldbachCircleToolkit/NilpotenceBoundKit.lean) provides `exists_presentation_matrix`, `exists_fiber_bound`, `finite_fiber_tests`, `finite_truncation`, `pow_eq_zero_of_fiber`, `exists_uniform_exponent`.
See the [worked example](../../lean/Examples/NilpotenceBoundKitDemo.lean) for `vanishingOfPowerRecurrenceDemo`, `uniformOverIntegersDemo`.

## Attribution

ZanyDReam developed this Lean formalization and its application with OpenAI Codex
while extracting reusable arguments from work on function-field mathematics.
The implementation builds on the imports listed in the [catalog](../catalog.d/NilpotenceBoundKit.json).
The attribution covers the formalization. No mathematical priority is claimed.
Released under Apache-2.0.
