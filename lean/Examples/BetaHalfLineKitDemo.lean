import GoldbachCircleToolkit.BetaHalfLineKit

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit MeasureTheory Set

/-- The `s = 1 / 2` case of the half-line Beta integral: the integral of
`x ^ (-1 / 2) / (1 + x)` over `(0, ∞)` is `π`. -/
theorem betaHalfLineDemo :
    ∫ x in Ioi (0 : ℝ), x ^ ((1 / 2 : ℝ) - 1) / (1 + x) = Real.pi := by
  have h := BetaHalfLine.integral_rpow_div_one_add_eq_pi_div_sin (s := (1 / 2 : ℝ))
    (by norm_num) (by norm_num)
  rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two, div_one] at h
  exact h

/-- The `a = b = 1` case: the integral of `1 / (1 + x) ^ 2` over `(0, ∞)` is the Beta value
`B(1, 1)`. -/
theorem betaHalfLineEqGammaDemo :
    ∫ x in Ioi (0 : ℝ), x ^ ((1 : ℝ) - 1) / (1 + x) ^ ((1 : ℝ) + 1)
      = Real.Gamma 1 * Real.Gamma 1 / Real.Gamma (1 + 1) :=
  BetaHalfLine.integral_rpow_div_one_add_rpow_eq_Gamma 1 1 (by norm_num) (by norm_num)

end GoldbachCircleToolkitExamples
