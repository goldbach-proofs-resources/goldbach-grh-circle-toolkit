/-
Copyright (c) 2026 Dr-HeartBeat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dr-HeartBeat

Worked example for `CosQuarticBoundKit`: the quartic cosine bound is an equality at the origin,
and at `x = 1`, `x = 1 / 2` and `x = 2` it specialises to explicit rational bounds. The
two-sided remainder is instantiated at `x = 2`, where it sandwiches the cosine between `-5 / 3`
and `-1 / 3`.
-/
import GoldbachCircleToolkit.CosQuarticBoundKit

open GoldbachCircleToolkit.CosQuarticBound

namespace GoldbachCircleToolkitExamples

/-- At `x = 0` the quartic bound is an equality: both sides are `1`. -/
theorem cosQuartic_zero_eq : Real.cos 0 = 1 - 0 ^ 2 / 2 + 0 ^ 4 / 24 := by
  rw [Real.cos_zero]
  norm_num

/-- Numeric check at `x = 1`: `Real.cos 1 ≤ 13 / 24` (numerically `0.5403 ≤ 0.5417`). -/
theorem cosQuartic_one : Real.cos 1 ≤ 13 / 24 := by
  have h := cos_le_one_sub_sq_div_two_add_pow_four_div (x := 1) (by norm_num)
  norm_num at h
  exact h

/-- Numeric check at `x = 1 / 2`: `Real.cos (1 / 2) ≤ 337 / 384` (numerically
`0.877583 ≤ 0.877604`), the tightest of the sampled points. -/
theorem cosQuartic_half : Real.cos (1 / 2) ≤ 337 / 384 := by
  have h := cos_le_one_sub_sq_div_two_add_pow_four_div (x := 1 / 2) (by norm_num)
  norm_num at h
  exact h

/-- Numeric check at `x = 2`: `Real.cos 2 ≤ -1 / 3` (numerically `-0.4161 ≤ -0.3333`). -/
theorem cosQuartic_two : Real.cos 2 ≤ -1 / 3 := by
  have h := cos_le_one_sub_sq_div_two_add_pow_four_div (x := 2) (by norm_num)
  norm_num at h
  linarith [h]

/-- The two-sided remainder at `x = 2`: `|Real.cos 2 - (1 - 2 ^ 2 / 2)| ≤ 2 ^ 4 / 24`. -/
theorem cosQuartic_abs_two : |Real.cos 2 - (1 - 2 ^ 2 / 2)| ≤ 2 ^ 4 / 24 := by
  have h := abs_cos_sub_one_sub_sq_div_two_le (x := 2) (by norm_num)
  norm_num at h ⊢
  exact h

/-- Combining the two sides at `x = 2` sandwiches the cosine: `-5 / 3 ≤ Real.cos 2 ≤ -1 / 3`. -/
theorem cosQuartic_two_sandwich : -(5 / 3) ≤ Real.cos 2 ∧ Real.cos 2 ≤ -1 / 3 := by
  have h := abs_cos_sub_one_sub_sq_div_two_le (x := 2) (by norm_num)
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

/-- The quadratic majorant at `x = 1` reproduces the same value `13 / 24` as the quartic bound,
which is the consistency check that the absorption `x ^ 4 ≤ x ^ 2` is an equality there. -/
theorem cosQuartic_quadratic_one : Real.cos 1 ≤ 1 - 11 * 1 ^ 2 / 24 := by
  have h := cos_le_one_sub_eleven_div_twenty_four_mul_sq (x := 1) (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

end GoldbachCircleToolkitExamples
