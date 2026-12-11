import GoldbachCircleToolkit.EulerProductSecondOrderKit

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit

/-- `exp (-(1/4 + 1/16)) ≤ 1 - 1/4`. -/
theorem eulerProductSecondOrderScalarDemo :
    Real.exp (-((1 / 4 : ℝ) + (1 / 4 : ℝ) ^ 2)) ≤ 1 - (1 / 4 : ℝ) := by
  exact EulerProductSecondOrder.exp_neg_sub_sq_le_one_sub (by norm_num) (by norm_num)

/-- `exp (-(2 * (1/4 + 1/16))) ≤ (1 - 1/4)^2`. -/
theorem eulerProductSecondOrderProductDemo :
    Real.exp (-∑ _i ∈ ({0, 1} : Finset ℕ), ((1 / 4 : ℝ) + (1 / 4 : ℝ) ^ 2)) ≤
      ∏ _i ∈ ({0, 1} : Finset ℕ), (1 - (1 / 4 : ℝ)) := by
  exact EulerProductSecondOrder.exp_neg_sum_add_sq_le_prod_one_sub _ _
    (by intro i _; norm_num) (by intro i _; norm_num)

/-- The two-sided sandwich at `a = 1/4` on a two-element index set. -/
theorem eulerProductSecondOrderSandwichDemo :
    Real.exp (-∑ _i ∈ ({0, 1} : Finset ℕ), ((1 / 4 : ℝ) + (1 / 4 : ℝ) ^ 2)) ≤
        ∏ _i ∈ ({0, 1} : Finset ℕ), (1 - (1 / 4 : ℝ)) ∧
      ∏ _i ∈ ({0, 1} : Finset ℕ), (1 - (1 / 4 : ℝ)) ≤
        Real.exp (-∑ _i ∈ ({0, 1} : Finset ℕ), (1 / 4 : ℝ)) := by
  exact EulerProductSecondOrder.exp_sandwich _ _
    (by intro i _; norm_num) (by intro i _; norm_num)

/-- `|log ((1 - 1/4)^2) + 1/2| ≤ 1/8`. -/
theorem eulerProductSecondOrderLogDemo :
    |Real.log (∏ _i ∈ ({0, 1} : Finset ℕ), (1 - (1 / 4 : ℝ)))
        + ∑ _i ∈ ({0, 1} : Finset ℕ), (1 / 4 : ℝ)| ≤
      ∑ _i ∈ ({0, 1} : Finset ℕ), ((1 / 4 : ℝ) ^ 2) := by
  exact EulerProductSecondOrder.abs_log_prod_one_sub_add_sum_le_sum_sq _ _
    (by intro i _; norm_num) (by intro i _; norm_num)

/-- `sum 1/n^2 <= 1` for the index set `{2, 3}`. -/
theorem eulerProductSecondOrderSqDemo :
    ∑ n ∈ ({2, 3} : Finset ℕ), (1 / (n : ℝ)) ^ 2 ≤ 1 := by
  exact EulerProductSecondOrder.sum_one_div_sq_le_one _
    (by intro n hn; simp only [Finset.mem_insert, Finset.mem_singleton] at hn
        rcases hn with rfl | rfl <;> norm_num)

/-- The prime sandwich with the universal constant `1` at `{2, 3, 5}`. -/
theorem eulerProductSecondOrderPrimeSandwichDemo :
    Real.exp (-(1 + ∑ p ∈ ({2, 3, 5} : Finset ℕ), 1 / (p : ℝ))) ≤
        ∏ p ∈ ({2, 3, 5} : Finset ℕ), (1 - 1 / (p : ℝ)) ∧
      ∏ p ∈ ({2, 3, 5} : Finset ℕ), (1 - 1 / (p : ℝ)) ≤
        Real.exp (-∑ p ∈ ({2, 3, 5} : Finset ℕ), 1 / (p : ℝ)) := by
  refine EulerProductSecondOrder.prod_one_sub_inv_sandwich _ ?_
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl <;> norm_num

/-- `|log ((1 - 1/2)(1 - 1/3)(1 - 1/5)) + (1/2 + 1/3 + 1/5)| <= 1`. -/
theorem eulerProductSecondOrderPrimeLogDemo :
    |Real.log (∏ p ∈ ({2, 3, 5} : Finset ℕ), (1 - 1 / (p : ℝ)))
        + ∑ p ∈ ({2, 3, 5} : Finset ℕ), 1 / (p : ℝ)| ≤ 1 := by
  refine EulerProductSecondOrder.abs_log_prod_one_sub_inv_add_sum_le_one _ ?_
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl <;> norm_num

end GoldbachCircleToolkitExamples
