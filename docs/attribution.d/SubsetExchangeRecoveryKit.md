# SubsetExchangeRecoveryKit

Recover mass after random subset updates from a reciprocal-product moment and marginal inclusion bounds.

[Lean module](../../lean/GoldbachCircleToolkit/SubsetExchangeRecoveryKit.lean) · [Worked example](../../lean/Examples/SubsetExchangeRecoveryKitDemo.lean)

Use `ExchangeKernel.variance` for a nonnegative joint weight on two finite types.
The conditional mean on a row of zero mass is zero. For independent uniform
integer splits, `SplitSpectrum.eigenvalue` gives a product of factors 1/(k+1)
without cancelling possibly zero basis values. Orthogonality and gains for a
specific operator must be supplied when using `ProductTower`.

In `simultaneousDemo`, the masses e are nonnegative with total D > 0. The factors
x lie in (0,1], and B bounds the e-weighted sum of the reciprocal products.
A probability law on subsets with each inclusion probability at most θ ≥ 0
retains at least D (B/D)^(-θ) in average product mass. The same data bound
the sum of the weighted coordinate losses by D log(B/D). The proof combines
`SubsetExchange.subset_exchange`, `PowerRecovery.recover_of_exp_le` and
`LogExchange.product_loss`. The subset choices may be dependent.
The exponential comparison in `subset_exchange` uses Mathlib's
`convexOn_exp.map_sum_le` directly.
`DegreeCost.weighted` pays for a factor of two per selected coordinate,
which gives a 2^(-k) tail once the corresponding moment is bounded.

## Attribution

ZanyDReam, Apache-2.0. Original Lean implementation and examples developed
by this project with OpenAI Codex (GPT-6.3 Astra). No mathematical priority
is claimed. No third-party proof code was copied or adapted. The module
imports only Mathlib and uses only the standard kernel axiom allowance.
No independent human verification is claimed.
