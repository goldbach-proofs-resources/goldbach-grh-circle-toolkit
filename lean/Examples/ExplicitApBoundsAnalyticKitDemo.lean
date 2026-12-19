import GoldbachCircleToolkit.ExplicitApBoundsAnalyticKit

/-!
# ExplicitApBoundsAnalyticKit Demo

Exercises all six theorem groups in `GoldbachCircleToolkit.ExplicitApBoundsAnalytic`:
1. Logarithmic error-bound comparison at `x ≥ 10^12` (`B_3361` vs `B_3360 - log x` and `1.745 √x`).
2. Quadratic smoothing kernel `K_δ(1)` bounds.
3. Prime-power average log conductor (`q = 9, 25, 27, 49`).
4. Monotone node-to-interval interpolation for `q = 105`.
5. One-sided rational log series & dyadic reduction for `log 10`.
6. Dirichlet convolution log-derivative, coprime filter, truncated Linnik identity (`m = 37, K = 8`),
   and log-binning product bounds.
-/

namespace GoldbachCircleToolkit.Examples.ExplicitApBoundsAnalyticKitDemo

open GoldbachCircleToolkit.ExplicitApBoundsAnalytic

/-- Section 1 demo: for `x ≥ 10^12`, `1.745 √x ≤ B_3360(x) - log x` and `B_3361(x) ≤ B_3360(x) - log x`. -/
theorem logBoundsAtLargeX {x : ℝ} (hx : (10 : ℝ) ^ 12 ≤ x) :
    (1745 / 1000 : ℝ) * Real.sqrt x ≤ logBound 3360 x - Real.log x ∧
      logBound 3361 x ≤ logBound 3360 x - Real.log x :=
  ⟨sqrt_1745_le_logBound_3360_sub_log hx, logBound_3361_le_3360_sub_log hx⟩

/-- Section 2 demo: smoothing kernel bounds at `δ = 1 / 1000`. -/
theorem smoothingAtOneThousandth :
    1 ≤ smoothKernelAtOne (1 / 1000 : ℝ) ∧
      smoothKernelAtOne (1 / 1000 : ℝ) ≤ 1 + (1 / 1000 : ℝ) ^ 2 / 8 ∧
      Real.exp (1 / 1000 : ℝ) * smoothKernelAtOne (1 / 1000 : ℝ) - 1 ≤
        (1 / 1000 : ℝ) * (1 + (6 / 5 : ℝ) * (1 / 1000 : ℝ)) :=
  ⟨one_le_smoothKernelAtOne (by norm_num),
   smoothKernelAtOne_le (by norm_num) (by norm_num),
   exp_mul_smoothKernelAtOne_sub_one_le (by norm_num) (by norm_num)⟩

/-- Section 3 demo: prime-power average log conductors for `q = 9 = 3^2`, `25 = 5^2`, `27 = 3^3`, `49 = 7^2`. -/
theorem primePowerConductors :
    avgLogConductorPrimePower 3 2 = (3 / 2 : ℝ) * Real.log 3 ∧
      avgLogConductorPrimePower 5 2 = (7 / 4 : ℝ) * Real.log 5 ∧
      avgLogConductorPrimePower 3 3 = (5 / 2 : ℝ) * Real.log 3 ∧
      avgLogConductorPrimePower 7 2 = (11 / 6 : ℝ) * Real.log 7 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [avgLogConductorPrimePower_eq (by decide) (by omega)]; norm_num
  · rw [avgLogConductorPrimePower_eq (by decide) (by omega)]; norm_num
  · rw [avgLogConductorPrimePower_eq (by decide) (by omega)]; norm_num
  · rw [avgLogConductorPrimePower_eq (by decide) (by omega)]; norm_num

/-- Section 4 demo: relative step interpolation on `[u, w]` with `q = 105` constants. -/
theorem relativeInterpolation105 {ψ : ℝ → ℝ} {u x w : ℝ}
    (hux : u ≤ x) (hxw : x ≤ w) (hstep : w ≤ (1 + (1 / 16380 : ℝ)) * u)
    (hψ_lo : ψ u ≤ ψ x) (hψ_hi : ψ x ≤ ψ w)
    (hEu : |ψ u - u / 48| ≤ (1 / 122000 : ℝ) * u)
    (hEw : |ψ w - w / 48| ≤ (1 / 122000 : ℝ) * w)
    (hx_pos : 0 < x) :
    |ψ x - x / 48| < (947 / 100000000 : ℝ) * x := by
  have h1 := monotone_ap_error_rel_step_le (by norm_num : (0 : ℝ) < 48)
    (by norm_num : (0 : ℝ) ≤ 1 / 122000) (by norm_num : (0 : ℝ) ≤ 1 / 16380)
    hux hxw hstep hψ_lo hψ_hi hEu hEw
  have h2 := mod105_node_interp_const_lt
  nlinarith

/-- Section 5 demo: dyadic reduction for `n = 10` (`2^3 ≤ 10 < 2^4`) at truncation order `N = 4`. -/
theorem dyadicLogTen :
    let z : ℝ := ((10 : ℝ) - (2 : ℝ) ^ 3) / ((10 : ℝ) + (2 : ℝ) ^ 3)
    0 ≤ z ∧ z ≤ 1 / 3 ∧
    (3 : ℝ) * Real.log 2 + 2 * (∑ j ∈ Finset.range 4, z ^ (2 * j + 1) / (2 * (j : ℝ) + 1)) ≤
      Real.log (10 : ℝ) ∧
    Real.log (10 : ℝ) ≤
      (3 : ℝ) * Real.log 2 + 2 * (∑ j ∈ Finset.range 4, z ^ (2 * j + 1) / (2 * (j : ℝ) + 1)) +
        2 * z ^ (2 * 4 + 1) / ((2 * (4 : ℝ) + 1) * (1 - z ^ 2)) :=
  dyadic_log_bounds 4 3 10 (by decide) (by decide)

open GoldbachCircleToolkit.TruncatedLinnikDirichlet
  (coprimeFilter coprimeFilterInv coprimeFilter_mul_inv)

/-- Section 6 demo: coprime filter and its logarithmic derivative. -/
theorem coprimeFilterIdentities (W : ℕ) :
    coprimeFilter W * coprimeFilterInv W = 1 ∧
      ExplicitApBoundsAnalytic.logDeriv (coprimeFilter W) * coprimeFilterInv W =
        pointwiseMul (coprimeFilter W) ArithmeticFunction.vonMangoldt :=
  ⟨coprimeFilter_mul_inv W, logDeriv_coprimeFilter_mul_inv W⟩

theorem linnikTruncation37 {A : ArithmeticFunction ℝ} (hA : ∀ n < 37, A n = 0) {n : ℕ} (hn : n < 37 ^ 9) :
    (ExplicitApBoundsAnalytic.logDeriv (1 + A) * ∑ k ∈ Finset.range 9, scaleAF ((-1 : ℝ) ^ k) (A ^ k)) n =
      ∑ k ∈ Finset.Icc (1 : ℕ) 8, ((-1 : ℝ) ^ (k - 1) / (k : ℝ)) * ExplicitApBoundsAnalytic.logDeriv (A ^ k) n :=
  truncated_linnik_conv_identity_37_8 hA hn

/-- Binning the logs of a nonempty finite product at unit scale. -/
theorem unitScaleLogBins (s : Finset ℕ) (hs : s.Nonempty)
    (b : ℕ → ℝ) (hb : ∀ j ∈ s, 0 < b j) :
    (∑ j ∈ s, (⌊Real.log (b j)⌋ : ℝ)) ≤ Real.log (∏ j ∈ s, b j) ∧
      Real.log (∏ j ∈ s, b j) < (∑ j ∈ s, (⌊Real.log (b j)⌋ : ℝ)) + (s.card : ℝ) := by
  simpa only [one_mul] using log_binning_prod_bounds (S := 1) s hs hb

end GoldbachCircleToolkit.Examples.ExplicitApBoundsAnalyticKitDemo
