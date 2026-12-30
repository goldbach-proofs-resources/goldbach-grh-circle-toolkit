# MatchingSamplingKit

Estimate a sparse array total by observing the cells on one random affine graph.

[Lean module](../../lean/GoldbachCircleToolkit/MatchingSamplingKit.lean) · [Worked example](../../lean/Examples/MatchingSamplingKitDemo.lean)

Over a finite field K of size q, choose a nonzero slope and an arbitrary
intercept uniformly. For any finite set I of cells in K × K and real
coefficients A, `estimate I A` multiplies the total observed on the graph
by q. Apply `estimate_mean I A` for unbiasedness and
`estimate_variance_le I A` for a mean squared error at most
q²/(q−1) times the sum of squared coefficients. The example
`missedCellsDemo` bounds the fraction of graphs avoiding every cell in I
by q²/((q−1)|I|) for nonempty I, with a division-free version for empty I.

The proof uses the sharp two-transitivity of the affine group.
`two_hits` solves the two-point interpolation problem over a field.
`hit_pair` handles all pairs of cells. The product of the two scaled
observations has expectation q on the diagonal, zero for distinct
cells sharing a row or column, and q/(q−1) otherwise.

For other sampling designs supply the pair matrix in `matching_second`.
Writing S for the total, E for the sum of squares, and R and C for
the sums of squared row and column totals, the result is
(N+L)E + L(S²−R−C). Use `SignedCollisionKit.collision_energy` to convert
each ordered-pair sum into a sum over labels. With N > 1 rows and L = N/(N−1),
`matching_variance_le` bounds the second moment minus S². To interpret
this difference as a variance, check normalization and unbiasedness.
For the affine sampler, `estimate_variance_eq` gives that step explicitly.

## Attribution

ZanyDReam, Apache-2.0. Original Lean implementation and worked example
developed for this project with OpenAI Codex (GPT-6.3 Astra).
The methods are classical inverse-probability weighting, affine
interpolation, finite second moments and Cauchy–Schwarz.
No mathematical priority is claimed. No third-party proof code was
copied or adapted. Alongside Mathlib this module reuses the toolkit’s
[SignedCollisionKit](../../lean/GoldbachCircleToolkit/SignedCollisionKit.lean)
by @Asaiuta for the ordered collision sets, the column energy identity
and the row bound via `collision_cauchy`. It uses only the standard kernel axioms.
No independent human verification is claimed.
