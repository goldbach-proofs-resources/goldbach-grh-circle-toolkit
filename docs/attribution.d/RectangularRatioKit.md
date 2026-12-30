# RectangularRatioKit

Bound a rectangular factorial ratio after subtracting a square-root exponential error.

Fix a width b of at least two. The power loss and threshold are uniform in the positive multiplier u, with size q = bu.

Use the factorial bound and the error estimate separately when a counting argument has a different lower-order correction.

## Usage

Import `GoldbachCircleToolkit.RectangularRatioKit` and open `GoldbachCircleToolkit.RectangularRatio`.
The [module](../../lean/GoldbachCircleToolkit/RectangularRatioKit.lean) provides `factorial_lower`, `absorb_error`, `uniform`.
See the [worked example](../../lean/Examples/RectangularRatioKitDemo.lean) for `positivePairDemo`.

## Attribution

ZanyDReam developed this Lean formalization and its application with OpenAI Codex
while extracting reusable arguments from work on function-field mathematics.
The implementation builds on the imports listed in the [catalog](../catalog.d/RectangularRatioKit.json).
The attribution covers the formalization. No mathematical priority is claimed.
Released under Apache-2.0.
