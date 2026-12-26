/- Copyright (c) 2026 hoot22. Released under Apache-2.0. See LICENSE. -/
import GoldbachCircleToolkit.DyadicDigitFourthMomentKit

namespace GoldbachCircleToolkit.Examples
open Finset DyadicDigitFourthMoment

/-- Count nonconstant samples above a given amplitude threshold. -/
theorem dyadicDigitFourthMomentKitDemo (s : ℂ) (hs : 1 + s ≠ 0)
    (hz : ‖(1-s)/(1+s)‖ ≤ 1/100) (n : ℕ) (τ : ℝ) (hτ : 0 < τ) :
    (((range (2^n)).erase 0).filter fun j =>
      τ ≤ ‖polynomial s (root n j) n / (1+s)^n‖).card ≤
        (Real.exp (5*n*‖(1-s)/(1+s)‖^4) - 1) / τ^4 := by
  let A := (range (2^n)).erase 0
  let f (j : ℕ) := ‖polynomial s (root n j) n / (1+s)^n‖
  let B := A.filter fun j => τ ≤ f j
  apply (le_div_iff₀ (pow_pos hτ 4)).2
  calc
    (B.card : ℝ) * τ^4 = ∑ _j ∈ B, τ^4 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ B, f j ^ 4 :=
      sum_le_sum fun _ hj => pow_le_pow_left₀ hτ.le (mem_filter.mp hj).2 _
    _ ≤ ∑ j ∈ A, f j ^ 4 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ ≤ _ := digits_bound s hs hz n

end GoldbachCircleToolkit.Examples
