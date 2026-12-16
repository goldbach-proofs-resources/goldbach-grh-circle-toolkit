import GoldbachCircleToolkit.RealProdSumBasicKit

/-!
# End-to-end demo for `RealProdSumBasicKit`

Five of the nine lemmas are read on small cases that `norm_num` or `decide` can check
outright, so that the kit's conclusion is compared with the computed value.

* `1 - (1/2 + 1/3) ≤ (1 - 1/2) (1 - 1/3)`: the Weierstrass form on two factors; the two
  sides are `1/6` and `1/3`.
* `(1/2) ^ 3 ≤ (3/4) ^ 3`: the pointwise comparison of nonnegative factors.
* A product of three signs, one of them negative, has absolute value at most one.
* `Nat.log 2 8 = 3` is at most `2 log 8`.
* `4 ^ 3 = (sqrt 4) ^ 6`: a real power through the square root.
-/

namespace GoldbachCircleToolkit.RealProdSumBasicDemo

open Finset RealProdSumBasic
open scoped BigOperators

/-- `1 - (1/2 + 1/3) ≤ (1 - 1/2) (1 - 1/3)`, through the kit and then factor by factor. -/
theorem realProdSumBasicDemo :
    1 - ∑ _i ∈ ({0, 1} : Finset ℕ), (1 : ℝ) / ((_i : ℝ) + 2) ≤
      ∏ _i ∈ ({0, 1} : Finset ℕ), (1 - (1 : ℝ) / ((_i : ℝ) + 2)) := by
  refine prod_one_sub_ge_one_sub_sum _ _ (fun i _ => by positivity) (fun i _ => ?_)
  have hi : (0 : ℝ) < (i : ℝ) + 2 := by positivity
  rw [div_le_one hi]
  linarith

/-- The same inequality with both sides computed: `1/6 ≤ 1/3`. -/
theorem realProdSumBasicDemoComputed :
    (1 - ∑ _i ∈ ({0, 1} : Finset ℕ), (1 : ℝ) / ((_i : ℝ) + 2) : ℝ) = 1 / 6 ∧
      ∏ _i ∈ ({0, 1} : Finset ℕ), (1 - (1 : ℝ) / ((_i : ℝ) + 2)) = 1 / 3 := by
  constructor <;> norm_num

/-- `(1/2) ^ 3 ≤ (3/4) ^ 3`: a pointwise comparison of nonnegative factors. -/
theorem realProdSumBasicProdDemo :
    ∏ _i ∈ ({0, 1, 2} : Finset ℕ), (1 / 2 : ℝ) ≤ ∏ _i ∈ ({0, 1, 2} : Finset ℕ), (3 / 4 : ℝ) := by
  exact prod_le_prod_nonneg (fun i _ => by norm_num) (fun i _ => by norm_num)

/-- A product of three signs, one of them negative, has absolute value at most one. -/
theorem realProdSumBasicAbsDemo :
    |∏ i ∈ ({0, 1, 2} : Finset ℕ), (if i = 1 then (-1 : ℤ) else 1)| ≤ 1 :=
  abs_finset_prod_le_one_int _ _ (fun i _ => by split_ifs <;> norm_num)

/-- `Nat.log 2 8 = 3` is at most `2 log 8`. -/
theorem realProdSumBasicNatLogDemo : (Nat.log 2 8 : ℝ) ≤ 2 * Real.log 8 :=
  nat_log_two_le (by norm_num)

/-- The left side of the previous line is `3`, so the bound reads `3 ≤ 2 log 8`. -/
theorem realProdSumBasicNatLogDemoValue : (Nat.log 2 8 : ℝ) = 3 := by
  norm_num [Nat.log]

/-- `4 ^ 3 = (sqrt 4) ^ 6`: a real power through the square root. -/
theorem realProdSumBasicSqrtDemo :
    (4 : ℝ) ^ (3 : ℝ) = (Real.sqrt 4) ^ (6 : ℝ) := by
  have h := rpow_eq_sqrt_rpow_mul_two (show (0 : ℝ) ≤ 4 by norm_num) (3 : ℝ)
  rw [show (2 * (3 : ℝ)) = (6 : ℝ) by norm_num] at h
  exact h

end GoldbachCircleToolkit.RealProdSumBasicDemo
