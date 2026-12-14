# MobiusTotientConvolutionKit

Original Lean formalization by `@Asaiuta`, contributed under Apache-2.0.

## Scope

The [module](../../lean/GoldbachCircleToolkit/MobiusTotientConvolutionKit.lean)
provides exact arithmetic-function convolution and divisor-decoupling identities:

- **Multiplicative kernel `mobiusTotientKernel m`**: defined on prime powers `p ^ j`
  (`j ≥ 1`) by `p ^ (-j)` for `p ∣ m` and `-((p - 1) * p ^ j)⁻¹` for `¬ p ∣ m`,
  together with `mobiusTotientKernel_isMultiplicative` and `abs_mobiusTotientKernel_prime_pow_le`.
- **Exact Möbius–totient Dirichlet convolution**: `coprimeMobiusDivTotient_eq_mul` and
  `coprime_mobius_div_totient_eq_sum_divisors` prove
  `(1_{(·, m) = 1} * μ / φ) = mobiusTotientKernel m * (μ / id)`.
- **Local Euler-factor sums and limits**: `mobiusTotientKernel_prime_power_partial_sum_dvd`,
  `mobiusTotientKernel_prime_power_partial_sum_not_dvd`,
  `mobiusTotientKernel_prime_power_hasSum_dvd` (`p / (p - 1)`), and
  `mobiusTotientKernel_prime_power_hasSum_not_dvd` (`1 - 1 / (p - 1) ^ 2`).
- **Smooth–rough truncated divisor-sum decoupling**: `smooth_rough_divisor_sum_eq_left`.

The [examples](../../lean/Examples/MobiusTotientConvolutionKitDemo.lean)
instantiate the convolution at `(m, n) = (2, 3)`, the local Euler series at `p = 3 ∤ 2`,
and smooth–rough decoupling on `6 * 7` at cutoff `Y = 6`.

## Provenance and checks

Self-contained pure-Mathlib formalization; no external proof code was adapted.
Drafted with AI assistance and packaged for contribution by `@Asaiuta`.
Compilation and standard-axiom checks (`propext`, `Classical.choice`, `Quot.sound`)
are automated on Lean 4.36.0. No manual human proof review is claimed.
