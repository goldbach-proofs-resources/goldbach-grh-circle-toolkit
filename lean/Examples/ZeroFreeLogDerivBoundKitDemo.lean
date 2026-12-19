import GoldbachCircleToolkit.ZeroFreeLogDerivBoundKit

/-!
# Examples for `ZeroFreeLogDerivBoundKit`

The statements below exercise the four public theorems of
`GoldbachCircleToolkit.ZeroFreeLogDerivBoundKit` and record the two arithmetic facts that pin
the constants: the disk factor `4 * (22/25 + 83/100) / (22/25 - 83/100) ^ 2` is `2736`, and
`2736 * (22/25)` is `60192 / 25`.

The concrete functions are `Complex.exp` (analytic and everywhere non-zero, with logarithmic
derivative `1`) and the constant function `1`.  For `Complex.exp` the bound of
`norm_logDeriv_le_of_zeroFree` reads `2736 * Real.log (Real.exp (22/25) / 1) = 2736 * (22/25)`;
for the constant function the normalized supremum is `1`, so the `79344 * Real.log 2` form
applies with `B = 2`.

Independently authored by @Dr-HeartBeat; Apache-2.0; Mathlib plus one repository module.
-/

noncomputable section

namespace GoldbachCircleToolkitExamples.ZeroFreeLogDerivBound

open GoldbachCircleToolkit.ZeroFreeLogDerivBound

/-- The disk factor of the bound at the radii `22/25` and `83/100` is exactly `2736`. -/
theorem disk_factor_eq_2736 :
    4 * (22/25 + 83/100) / (22/25 - 83/100) ^ 2 = (2736 : ℝ) := by
  norm_num

/-- The numerical value of the bound at the centre for a normalized function is `60192 / 25`. -/
theorem disk_factor_value : 2736 * (22/25) = (60192 / 25 : ℝ) := by
  norm_num

/-- `Complex.exp` is analytic on the unit disk and non-zero on the closed disk of radius `1/2`,
so it has a holomorphic logarithm on the open disk of radius `1/2`. -/
theorem exists_log_on_halfDisk :
    ∃ L : ℂ → ℂ, DiffContOnCl ℂ L (Metric.ball (0:ℂ) (1/2)) ∧
      ∀ z ∈ Metric.closedBall (0:ℂ) (1/2), Complex.exp (L z) = Complex.exp z := by
  refine exists_log_on_closedBall (g := Complex.exp) (r := 1/2) (R := 1)
    (by norm_num) (by norm_num) ?_ ?_
  · have hdiff : Differentiable ℂ Complex.exp :=
      fun z => (Complex.hasDerivAt_exp z).differentiableAt
    exact hdiff.differentiableOn.analyticOnNhd Metric.isOpen_ball
  · intro z _
    exact Complex.exp_ne_zero z

/-- For `Complex.exp` with `M = Real.exp (22/25)` the quotient `M / ‖g 0‖` is `Real.exp (22/25)`,
so the bound of `norm_logDeriv_le_of_zeroFree` is `2736 * (22/25)`. -/
theorem exp_logDeriv_bound {z : ℂ} (hz : ‖z‖ ≤ 83/100) :
    ‖logDeriv Complex.exp z‖ ≤ 2736 * (22/25) := by
  have h := norm_logDeriv_le_of_zeroFree (g := Complex.exp) (M := Real.exp (22/25))
    (Real.exp_pos _) ?_ ?_ ?_ hz
  · rwa [show Real.log (Real.exp (22/25) / ‖Complex.exp (0:ℂ)‖) = 22/25 by
      rw [Complex.exp_zero, norm_one, div_one, Real.log_exp]] at h
  · have hdiff : Differentiable ℂ Complex.exp :=
      fun z => (Complex.hasDerivAt_exp z).differentiableAt
    exact hdiff.differentiableOn.analyticOnNhd Metric.isOpen_ball
  · intro z _
    exact Complex.exp_ne_zero z
  · intro z hz'
    rw [Complex.norm_exp]
    have hre : z.re ≤ 22/25 := (Complex.re_le_norm z).trans (by simpa using hz')
    exact Real.exp_le_exp.mpr hre

/-- For the constant function `1` the normalized supremum is `1`, so the exponential-growth form
of the bound applies with `B = 2` and yields `79344 * Real.log 2`. -/
theorem const_one_bound {z : ℂ} (hz : ‖z‖ ≤ 83/100) :
    ‖logDeriv (fun _ : ℂ => (1:ℂ)) z‖ ≤ 79344 * Real.log 2 := by
  refine norm_logDeriv_le_of_zeroFree_log_bound (g := fun _ : ℂ => (1:ℂ)) (M := 1) (B := 2)
    one_pos ?_ ?_ ?_ ?_ hz
  · exact analyticOnNhd_const (𝕜 := ℂ) (v := (1:ℂ)) (s := Metric.ball (0:ℂ) 1)
  · intro z _
    exact one_ne_zero
  · intro z _
    simp
  · norm_num

/-- The numerical bound `79344 * Real.log 2` is positive, since `Real.log 2 > 0`. -/
theorem log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

end GoldbachCircleToolkitExamples.ZeroFreeLogDerivBound
