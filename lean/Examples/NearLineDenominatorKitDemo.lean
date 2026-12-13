import GoldbachCircleToolkit.NearLineDenominatorKit

/-!
# `NearLineDenominatorKit` 示例

本文件展示主定理的三类用法：

1. 在单位点 `z = w = 1 + I`、半径 `1/4` 处的完整实例；
2. 该实例给出的两个非零结论；
3. 常数对 `16` 与 `1/4` 的紧性：`16 * (M - 1/4)^2` 与 `(M + 2)^2` 之差分解为
   `3 * (5M + 1) * (M - 1)`，故 `M = 1` 时两式**同时取到 9**，这正是紧性所在。

注意紧性只属于这条**标量比较**：在主定理里范数一步是严格放大的。
取 `z = w = 1 + I`、`r = 1/4` 时左边为 `9`，而右边
`16 * ‖1 + I‖ * ‖2 + I‖ = 16 * √2 * √5 = 16 * √10 > 9`，
所以主不等式在该点严格成立，等号只出现在标量二次型这一层。
-/

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit.NearLineDenominator

/-- 主定理在 `z = w = 1 + I`、`r = 1/4` 处的实例：左边是 `9`，右边不小于 `21`。 -/
theorem near_line_at_unit_point :
    ((1 : ℂ) + Complex.I) ≠ 0 ∧ ((1 : ℂ) + Complex.I) + 1 ≠ 0 ∧
      (|((1 : ℂ) + Complex.I).im| + 2) ^ 2 ≤
        16 * ‖(1 : ℂ) + Complex.I‖ * ‖((1 : ℂ) + Complex.I) + 1‖ := by
  exact near_line_denominator (z := (1 : ℂ) + Complex.I) (w := (1 : ℂ) + Complex.I)
    (r := 1 / 4) (by simp) (by norm_num) (Metric.mem_closedBall_self (by norm_num))

/-- 同一实例的两个非零结论可以直接取出使用。 -/
theorem nonzero_at_unit_point :
    ((1 : ℂ) + Complex.I) ≠ 0 ∧ ((1 : ℂ) + Complex.I) + 1 ≠ 0 := by
  have h := near_line_denominator (z := (1 : ℂ) + Complex.I) (w := (1 : ℂ) + Complex.I)
    (r := 1 / 4) (by simp) (by norm_num) (Metric.mem_closedBall_self (by norm_num))
  exact ⟨h.1, h.2.1⟩

/-- 紧性来源：两个二次式之差对一切实数 `M` 都有这个因式分解。 -/
theorem scalar_gap_factor (M : ℝ) :
    16 * (M - 1 / 4) ^ 2 - (M + 2) ^ 2 = 3 * (5 * M + 1) * (M - 1) := by
  ring

/-- 取 `M = 1` 时两个二次式都等于 `9`，故常数 `16` 与 `1/4` 不能再改进。 -/
theorem constant_pair_tight_at_one :
    16 * ((1 : ℝ) - 1 / 4) ^ 2 = ((1 : ℝ) + 2) ^ 2 := by
  norm_num

/-- `M ≥ 1` 时标量比较成立，这是主定理第二支的核心估计。 -/
theorem scalar_bound_of_one_le {M : ℝ} (hM : 1 ≤ M) :
    (M + 2) ^ 2 ≤ 16 * (M - 1 / 4) ^ 2 := by
  have h2 : 0 ≤ M - 1 := by linarith
  have h3 : 0 ≤ 5 * M + 1 := by linarith
  have h4 : 0 ≤ 3 * (5 * M + 1) * (M - 1) := by nlinarith [mul_nonneg h3 h2]
  have h5 := scalar_gap_factor M
  linarith

end GoldbachCircleToolkitExamples
