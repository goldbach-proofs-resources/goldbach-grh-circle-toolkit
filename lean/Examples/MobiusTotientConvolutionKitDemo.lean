/- Copyright (c) 2026 Asaiuta. Released under Apache-2.0. -/
import GoldbachCircleToolkit.MobiusTotientConvolutionKit

/-!
# Examples for MobiusTotientConvolutionKit

Concrete instantiations of the Möbius–totient Dirichlet convolution identity and local
Euler-factor series at `m = 2, p = 3` and smooth–rough divisor decoupling.
-/

open GoldbachCircleToolkit.MobiusTotientConvolution

namespace GoldbachCircleToolkit.MobiusTotientConvolutionDemo

/-- At `m = 2`, the coprime Möbius–totient convolution recovers `μ(3)/φ(3)` via divisors of `3`. -/
theorem mobiusTotientConvModTwoAtThreeDemo :
    (if Nat.Coprime 3 2 then (ArithmeticFunction.moebius 3 : ℝ) / (Nat.totient 3 : ℝ) else 0) =
      ∑ d ∈ (3 : ℕ).divisors,
        mobiusTotientKernel 2 d *
          ((ArithmeticFunction.moebius (3 / d) : ℝ) / ((3 / d : ℕ) : ℝ)) :=
  coprime_mobius_div_totient_eq_sum_divisors 2 3 (by omega)

/-- At `p = 3 ∤ 2`, the local Euler factor series sums to `1 - 1 / (3 - 1) ^ 2 = 3 / 4`. -/
theorem localEulerSeriesNotDvdDemo :
    HasSum (fun j : ℕ => mobiusTotientKernel 2 (3 ^ j)) (1 - 1 / ((3 : ℝ) - 1) ^ 2) :=
  mobiusTotientKernel_prime_power_hasSum_not_dvd 2 3 (by decide) (by decide)

/-- Smooth–rough divisor decoupling: truncating divisors of `6 * 7` at `Y = 6` keeps only
divisors of `6`. -/
theorem smoothRoughDecouplingDemo (v : ℕ → ℝ) :
    (∑ d ∈ (6 * 7 : ℕ).divisors.filter (· ≤ 6), v d) =
      ∑ d ∈ (6 : ℕ).divisors.filter (· ≤ 6), v d := by
  refine smooth_rough_divisor_sum_eq_left 6 7 6 (by omega) ?_ v
  intro p hp hdiv
  have hp7 : p = 7 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hdiv
  omega

end GoldbachCircleToolkit.MobiusTotientConvolutionDemo
