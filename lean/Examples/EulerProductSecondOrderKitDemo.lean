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

end GoldbachCircleToolkitExamples
