import GoldbachCircleToolkit.AnalyticEstimatesKit

/-!
# End-to-end demo for `AnalyticEstimatesKit`

Each estimate is used once, at a concrete parameter.
-/

namespace GoldbachCircleToolkit.AnalyticEstimatesDemo

open Finset Filter MeasureTheory AnalyticEstimates
open scoped FourierTransform

/-- The cube of the logarithm is eventually below the square root. -/
theorem analyticEstimatesDemo_log : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ (3 : ℝ) ≤ x ^ (1 / 2 : ℝ) :=
  eventually_log_rpow_le_rpow 3 (s := 1 / 2) (by norm_num)

/-- On `{1, 2, 3}` the function `n ↦ 1 / n` has a positive lower bound. -/
theorem analyticEstimatesDemo_finite :
    ∃ c : ℝ, 0 < c ∧ ∀ n ∈ ({1, 2, 3} : Finset ℕ), c ≤ (1 : ℝ) / n := by
  refine finite_positive_lower _ _ fun n hn => ?_
  norm_num [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl <;> norm_num

/-- The tail from `N = 3` of a power series with coefficients at most `1`, at `z = 1 / 2`, is a
geometric series with ratio `1 / 2`. -/
theorem analyticEstimatesDemo_tail (a : ℕ → ℝ) (ha : ∀ n, |a n| ≤ 1) :
    |∑' n : ℕ, a (n + 3) * ((1 : ℝ) / 2) ^ (n + 3)| ≤
      (1 : ℝ) * ((1 : ℝ) / 2) ^ 3 / (1 - (1 : ℝ) / 2) := by
  have h := power_series_tail_bound (a := a) (M := 1) (r := 1) (z := 1 / 2) (by norm_num)
    (by norm_num) (by norm_num) (fun n => by simpa using ha n) 3
  simpa using h

/-- With constant coefficients `1` the same bound is `1 / 4`. -/
theorem analyticEstimatesDemo_tail' : |∑' n : ℕ, (1 : ℝ) * ((1 : ℝ) / 2) ^ (n + 3)| ≤ 1 / 4 := by
  refine (analyticEstimatesDemo_tail (fun _ => 1) (fun n => by simp)).trans_eq ?_
  norm_num

/-- A function analytic everywhere is smooth along the imaginary axis. -/
theorem analyticEstimatesDemo_vertical (f : ℂ → ℂ) (h : ∀ z : ℂ, AnalyticAt ℂ f z) :
    ContDiff ℝ ⊤ (fun t : ℝ => f (Complex.I * t)) := by
  simpa only [zero_add] using
    vertical_contDiff (f := f) (z := 0) (a := Complex.I) fun t => h _

/-- Its derivatives along the axis are `i ^ n` times the derivatives of `f`. -/
theorem analyticEstimatesDemo_vertical_deriv (f : ℂ → ℂ) (h : ∀ z : ℂ, AnalyticAt ℂ f z)
    (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => f (Complex.I * t)) =
      fun t : ℝ => (Complex.I : ℂ) ^ n * iteratedDeriv n f (Complex.I * t) := by
  simpa only [zero_add] using
    vertical_iteratedDeriv (f := f) (z := 0) (a := Complex.I) (fun t => h _) n

/-- Zero-order Fourier decay: the transform is at most the `L ^ 1`-norm of the function. -/
theorem analyticEstimatesDemo_fourier (g : ℝ → ℂ) (hg : ContDiff ℝ ⊤ g)
    (hi : ∀ n : ℕ, Integrable (iteratedDeriv n g)) {u : ℝ} (hu : 0 < |u|) :
    ‖𝓕⁻ g u‖ ≤ (∫ t, ‖g t‖) / |u| ^ 0 :=
  fourierInv_decay hg hi 0 le_rfl hu

end GoldbachCircleToolkit.AnalyticEstimatesDemo
