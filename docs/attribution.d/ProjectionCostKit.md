# ProjectionCostKit

Bound the clipped spectral peak by every two-sided compression cost and attain the minimum over orthogonal projections.

[Lean module](../../lean/GoldbachCircleToolkit/ProjectionCostKit.lean) · [Worked example](../../lean/Examples/ProjectionCostKitDemo.lean)

All declarations are in `GoldbachCircleToolkit.TripleCompression`.

This file defines `peak`, `cost` and `orthSet`. Projections are expressed
with Mathlib's `IsStarProjection`. Compactness uses
`LinearMap.isStarProjection_toContinuousLinearMap_iff` and
`IsStarProjection.norm_le`. For `mass` and `hs2` see
[SingularComparisonKit](SingularComparisonKit.md).

For a complex-linear family A, `peak z A` takes the supremum of the
clipped mass over the closed unit ball. `cost z A L R` charges z
times the sum of the ranks plus the supremum of the squared
Hilbert–Schmidt norm of (I−L) A(x) (I−R) over that same ball.

For positive z, `peak_le_cost` allows arbitrary endomorphisms.
`cost_min` gives an actual minimizing pair among self-adjoint
idempotents, even for an arbitrary real rank price. Its proof uses
compactness of the projection sets, continuity of rank there via
trace, and continuity of the supremum over the compact input ball.

## Attribution

ZanyDReam, Apache-2.0. Original Lean implementation and examples developed
with OpenAI Codex (GPT-6 family, including GPT-6.3 Astra). The argument
uses rank inequalities, the trace of an idempotent and compact optimization.
No mathematical priority is claimed. No third-party proof code was copied
or adapted. Dependencies are Mathlib and the toolkit's pure Mathlib modules.
No independent human verification is claimed.
