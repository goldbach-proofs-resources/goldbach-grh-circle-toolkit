# AlternatingCollisionKit

Build nonzero invariant tensors from compatible pairings or a determinant-one action on an exterior square.

For the pairing supply a bijective matrix preserved by the two actions and dimension at least two. Reindexing and finite products transport the witnesses.

## Usage

Import `GoldbachCircleToolkit.AlternatingCollisionKit` and open `GoldbachCircleToolkit.AlternatingCollision`.
The [module](../../lean/GoldbachCircleToolkit/AlternatingCollisionKit.lean) provides `wedge`, `wedge_mul`, `wedge_one`, `wedge_det`, `good_pair`, `good_volume`, `good_reindex`, `good_sigma`, `good_repeat`.
See the [worked example](../../lean/Examples/AlternatingCollisionKitDemo.lean) for `volumeTriplesDemo`.

## Attribution

ZanyDReam developed this Lean formalization and its application with OpenAI Codex
while extracting reusable arguments from work on function-field mathematics.
The implementation builds on the imports listed in the [catalog](../catalog.d/AlternatingCollisionKit.json).
The attribution covers the formalization. No mathematical priority is claimed.
Released under Apache-2.0.
