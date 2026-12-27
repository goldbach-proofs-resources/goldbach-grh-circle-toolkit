# ConditionalMatrixTestKit

Transfer finite conditional second moments to selected complex matrix tests and bound Gram perturbations.

[Lean module](../../lean/GoldbachCircleToolkit/ConditionalMatrixTestKit.lean) · [Worked example](../../lean/Examples/ConditionalMatrixTestKitDemo.lean)

For an ordered set of selected pairs, `ExchangeGram.exchange_gram` uses
a uniform second-moment bound only on those pairs. For pair-specific
observations, supply the conditional inequality to `Cylinder.cylinder_bound`
and a pointwise squared label norm at most one. The resulting bound sums
the conditional costs without another factor for the label count.

In `adaptive_boundDemo` the direction can depend on the observed row.
A Frobenius bound cE + Gγ on each matrix, with nonnegative right side
and G ≥ 0, gives an integrated bound c∑μE + Gδ under a subprobability μ
when ∑μγ² ≤ δ² and δ ≥ 0. The matrix bound must hold before the averaging
step. The demo does not estimate the error for any specific observation law.

`GramPerturb.stability` bounds squared Gram error by twice the weighted
perturbation energy times the sum of the two energies. Use
`ProjectiveMinor.weighted` to separate squared minors from a scalar mass
defect, or `TwoSided.mixed` to transfer vector estimates on different index
sets. `DivisorSecond.lcm_factor` gives a signed application to positive
integer labels when the indexing set covers their divisors.

In `MismatchCover.pair_sum`, every pair leaves at least r > 0 axes
uncovered. On each such axis b, its norm is bounded by c(b) times
the two degree weights. Summing these inequalities before the triangle
inequality gives the factor (∑ c(b))/r. A few costly axes can therefore
be offset by many inexpensive ones.

## Attribution

ZanyDReam, Apache-2.0. Original Lean implementation and examples developed
by this project with OpenAI Codex (GPT-6.3 Astra). No mathematical priority
is claimed. No third-party proof code was copied or adapted. The module
imports only Mathlib and uses only the standard kernel axiom allowance.
No independent human verification is claimed.
