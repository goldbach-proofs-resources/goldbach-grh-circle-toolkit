# SoftMaskOverlapKit

Convert pairwise overlap and class estimates into half-coverage bounds for soft masks. Includes noisy active-count bounds, collision estimates and recovery from truncated moments.

[Lean module](../../lean/GoldbachCircleToolkit/SoftMaskOverlapKit.lean) · [Worked example](../../lean/Examples/SoftMaskOverlapKitDemo.lean)

For probability weights w on labels and μ on observations, let h be
the weighted coverage by masks in [0,1]. If each distinct pair has
product moment at least θ, `LocalOverlap.off_diagonal` gives
θ(1 − ∑w²) ≤ E[h²]. The two half-coverage bounds compare E[h²] with
1/4 or E[h]/2, charging the mean positive excess above 1/2 with
coefficients 3/2 or 1. The product moment is computed on the same
sample space for both labels.

`LocalThreshold.absolute` and `relative` additionally require a
decomposition of the excess, a bound on every subset of classes and
a classwise inequality with penalty Ar/40. Here A is the mass above
half coverage and r is the class radius. These hypotheses give
an excess bound E + √(3200(∑q + u)), with additive error E,
class budgets q and noise u. Obtain the hypotheses separately.
`TestGram.test_le` and `FiberSplit.heavy_le` can help estimate
collisions when a pair of label maps separates the indices.

For a nonnegative count L and a comparison R ≥ mL, the inequality
E[R²] ≤ E[L] + u(E[L²] − E[L]) with 0 < m ≤ 1 and u < m² gives
E[L² − L] ≤ c(c−1), where c = (1−u)/(m²−u). The demos give the
value 2 for m² = 1/2 and u = 0 and a four-label example of
`AllHits.recovery`. The latter requires a separate upper bound
for the truncated factorial moment.

## Attribution

ZanyDReam, Apache-2.0. Original Lean implementation and example developed
for this project with OpenAI Codex (GPT-6.3 Astra). No mathematical
priority is claimed. No third-party proof code was copied or adapted.
The module uses Mathlib's `Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul`
for both weighted Cauchy bounds and the toolkit's
`SignedFoldedLagsKit.FrequencyBlocks.sq_weighted_sum_le_weighted_sum_sq`
for the normalized second moment. It uses only the standard kernel
axiom allowance. No independent human verification is claimed.
