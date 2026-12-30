# IdealComparisonKit

Characterize inclusion modulo the square of a finitely generated ideal by all maps carrying it into a Jacobson radical.

Finite generation is imposed on the ideal being compared. The target rings vary, so the test also detects the original inclusion modulo the square.

Apply Mathlib’s Nakayama multiplier directly when comparing two systems of generators after specialization.

## Usage

Import `GoldbachCircleToolkit.IdealComparisonKit` and open `GoldbachCircleToolkit.IdealComparison`.
The [module](../../lean/GoldbachCircleToolkit/IdealComparisonKit.lean) provides `map_le_of_le_sup_mul`, `le_sup_sq_iff_map_le`.
See the [worked example](../../lean/Examples/IdealComparisonKitDemo.lean) for `generatorsModuloSquareDemo`.

## Attribution

ZanyDReam developed this Lean formalization and its application with OpenAI Codex
while extracting reusable arguments from work on function-field mathematics.
The implementation builds on the imports listed in the [catalog](../catalog.d/IdealComparisonKit.json).
The attribution covers the formalization. No mathematical priority is claimed.
Released under Apache-2.0.
