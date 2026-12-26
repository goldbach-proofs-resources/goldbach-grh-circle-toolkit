# ProductFiberVarianceKit

The product identity splits total complex variance along ordered multiplication fibers in a finite group. The discrepancy bound controls deviations of weighted subsets.

[Lean module](../../lean/GoldbachCircleToolkit/ProductFiberVarianceKit.lean) · [Worked example](../../lean/Examples/ProductFiberVarianceKitDemo.lean)

For a table T on G × G let n be the order of G, C(y) the sum of
T(a,a⁻¹y) over a, and m the sum of C. The identity separates deviations
from m/n² into deviations from C(ab)/n and the variation of C around
m/n. The latter energy has weight 1/n when the former has weight one.
The example bounds the energy of the product totals by n times the
centered input energy. Center.pairwise_energy converts the within-fiber
term to squared differences.

Fit.empirical_energy allows a different complex multiplier of norm at most
one in each row, provided the multiplier matches row totals. Weighted.variance
handles rows of zero mass. Prediction.gain_clipped bounds the improvement
in squared loss by 2tτ − t²B − δ from below for responses in [−1,1],
correlation at least τ, predictor energy at most B and baseline gain at
most δ, with nonnegative scale t. For a probability vector with mean T and variance
E, discrepancy bounds the squared difference of a subset sum from pT by
p(1−p)E, including empty and full subsets. This last estimate requires
nonnegative masses and no division by p.

## Attribution

ZanyDReam, Apache-2.0. Original Lean implementation and worked example developed
with OpenAI Codex (GPT-6.3 Astra). No third-party proof code was copied or
adapted. The module imports only Mathlib. No mathematical priority or
independent human verification is claimed.
