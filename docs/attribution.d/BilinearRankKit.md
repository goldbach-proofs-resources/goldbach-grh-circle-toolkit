# BilinearRankKit

Control the rank of a bilinear form pulled back by two independent maps via the codimensions of their images.

The two spaces supporting the original form are finite-dimensional over a field. The source spaces may be infinite-dimensional. In equal dimensions, left nondegeneracy makes preservation of full rank equivalent to surjectivity of both maps.

## Usage

Import `GoldbachCircleToolkit.BilinearRankKit` and open `GoldbachCircleToolkit.BilinearRank`.
The [module](../../lean/GoldbachCircleToolkit/BilinearRankKit.lean) provides `rankLossExact`, `rankLoss`, `rankUpper`, `fullRank_iff`.
For rank–nullity on a single subspace, see `RankDefectRecovery.restricted_rank` in [RankDefectRecoveryKit](../../lean/GoldbachCircleToolkit/RankDefectRecoveryKit.lean).
See the [worked example](../../lean/Examples/BilinearRankKitDemo.lean) for `diagonalPullbackDemo`, `sharpLossDemo`.

## Attribution

ZanyDReam developed this Lean formalization and its application with OpenAI Codex
while extracting reusable arguments from work on function-field mathematics.
The implementation builds on the imports listed in the [catalog](../catalog.d/BilinearRankKit.json).
The attribution covers the formalization. No mathematical priority is claimed.
Released under Apache-2.0.
