# SingularComparisonKit

Compare singular values under low-rank or operator-norm perturbations and bound orthonormal minors for complex rectangular maps.

[Lean module](../../lean/GoldbachCircleToolkit/SingularComparisonKit.lean) · [Worked example](../../lean/Examples/SingularComparisonKitDemo.lean)

All declarations are in `GoldbachCircleToolkit.TripleCompression`.

This file defines `sqv` (squared singular values), `phi` (scalar potential),
`mass` (clipped sum), `pot` (sum of potentials), `hs2`, `proj` and `corner`.
For the associated unit-ball suprema see [ProjectionCostKit](ProjectionCostKit.md).

`proj_eq_starProjection` applies Mathlib's
`OrthonormalBasis.starProjection_eq_sum_rankOne` on the span of the
frame. The projection predicate and rank then follow from Mathlib's
projection and range theorems.

Use `sqv_bound` and `exists_sqv_bound` for the subspace formulation of
the minimax principle. Indices start at zero and the squared singular
values continue by zero. A perturbation of rank at most k shifts the
comparison by k. A perturbation of operator norm δ moves each singular
value by at most δ.

`minor_bound` controls the square of the absolute determinant of a block
between two arbitrary orthonormal frames by the corresponding product of
squared singular values. `singular_frames_std` constructs paired frames on
a positive prefix, retaining a full basis on the source. `pack_sq`
identifies the column representation with the squared Hilbert–Schmidt
norm. See [the Schur application](SchurSupportKit.md).

## Attribution

ZanyDReam, Apache-2.0. Original Lean implementation and examples developed
with OpenAI Codex (GPT-6 family, including GPT-6.3 Astra). The argument
uses the finite-dimensional spectral theorem, the minimax principle and orthonormal coordinates.
No mathematical priority is claimed. No third-party proof code was copied
or adapted. Dependencies are Mathlib and the toolkit's pure Mathlib modules.
No independent human verification is claimed.
