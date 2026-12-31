# OpenInterpolationKit

Interpolate polynomial slices away from a hypersurface and glue polynomial representatives on a principal open set.

The grid avoids the excluded locus through a chosen base point. The patching step uses a uniform univariate degree bound on each coordinate line in characteristic zero.

## Usage

Import `GoldbachCircleToolkit.OpenInterpolationKit` and open `GoldbachCircleToolkit.OpenInterpolation`.
The [module](../../lean/GoldbachCircleToolkit/OpenInterpolationKit.lean) provides `grid`, `patch`, `glue`.
See the [worked example](../../lean/Examples/OpenInterpolationKitDemo.lean) for `partitionUnityDemo`.

## Attribution

ZanyDReam developed this Lean formalization and its application with OpenAI Codex
while extracting reusable arguments from work on function-field mathematics.
The implementation builds on the imports listed in the [catalog](../catalog.d/OpenInterpolationKit.json).
The attribution covers the formalization. No mathematical priority is claimed.
Released under Apache-2.0.
