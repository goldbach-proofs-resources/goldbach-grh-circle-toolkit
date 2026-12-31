# AlternatingTowerKit

Descend alternating vectors through successive restrictions with injective lifts.

The test group has no nonzero two-torsion. Each step supplies a lift on the common kernel and the initial vanishing result is a separate hypothesis.

## Usage

Import `GoldbachCircleToolkit.AlternatingTowerKit` and open `GoldbachCircleToolkit.AlternatingTower`.
The [module](../../lean/GoldbachCircleToolkit/AlternatingTowerKit.lean) provides `Alternating`, `Step`, `descend`, `vanish_of_steps`.
See the [worked example](../../lean/Examples/AlternatingTowerKitDemo.lean) for `reflectionsDemo`.

## Attribution

ZanyDReam developed this Lean formalization and its application with OpenAI Codex
while extracting reusable arguments from work on function-field mathematics.
The implementation builds on the imports listed in the [catalog](../catalog.d/AlternatingTowerKit.json).
The attribution covers the formalization. No mathematical priority is claimed.
Released under Apache-2.0.
