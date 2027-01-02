import GoldbachCircleToolkit.DivisorMomentKit

namespace GoldbachCircleToolkitExamples

open Finset GoldbachCircleToolkit.DivisorMoment

/-- Bound the reciprocal mass of integers with at least T positive divisors. -/
theorem divisorMomentDemo (N T k : ℕ) :
    (T : ℝ)^k * (∑ n ∈ (Icc 1 N).filter (fun n => T ≤ n.divisors.card), (1:ℝ)/n) ≤
      (1 + Real.log N)^(2^k) := by
  rw [mul_sum]
  refine le_trans ?_ (moment_le N k)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun n : ℕ => T ≤ n.divisors.card) (Icc 1 N))
    (fun _ _ _ => by positivity))
  apply sum_le_sum
  intro n hn'
  rw [← mul_div_assoc, mul_one]
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (mem_filter.mp hn').2) k)
    (by positivity)

end GoldbachCircleToolkitExamples
