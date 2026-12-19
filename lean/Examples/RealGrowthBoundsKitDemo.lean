import GoldbachCircleToolkit.RealGrowthBoundsKit

/-!
# Worked instances of the growth bounds

Each example instantiates one bound of `RealGrowthBoundsKit` at concrete numbers;
closed numbers are checked with `norm_num`.
-/

open scoped BigOperators

namespace GoldbachCircleToolkit.RealGrowthBoundsDemo

open GoldbachCircleToolkit.RealGrowthBounds

/-- At `x = 4` the power `x ^ (1 + 1 / log x)` equals `e * x`. -/
theorem realGrowthBoundsDemo_rpow_one_add_inv_log :
    (4 : ℝ) ^ (1 + 1 / Real.log 4) = Real.exp 1 * 4 :=
  rpow_one_add_inv_log (by norm_num)

/-- `log 16 ≤ 2 * √16 = 8`. -/
theorem realGrowthBoundsDemo_log_le_two_sqrt : Real.log 16 ≤ (8 : ℝ) := by
  have hs : Real.sqrt 16 = 4 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  have h : Real.log 16 ≤ 2 * Real.sqrt 16 := log_le_two_sqrt (by norm_num)
  rw [hs] at h
  norm_num at h
  exact h

/-- `log 16 ≤ 4 * 16 ^ (1 / 4)`. -/
theorem realGrowthBoundsDemo_log_le_four_rpow_quarter :
    Real.log 16 ≤ 4 * (16 : ℝ) ^ (1 / 4 : ℝ) :=
  log_le_four_rpow_quarter (by norm_num)

/-- `(log n) ^ 2 / n ^ 2` is summable. -/
theorem realGrowthBoundsDemo_summable_log_rpow_div_rpow :
    Summable (fun n : ℕ => (Real.log n) ^ (2 : ℝ) / (n : ℝ) ^ (2 : ℝ)) :=
  summable_log_rpow_div_rpow 2 (by norm_num)

/-- Squares stay below `exp m` from an integer threshold on (`a = 2`, `c = 1`). -/
theorem realGrowthBoundsDemo_pow_le_exp_linear :
    ∃ M₀ : ℕ, 1 ≤ M₀ ∧ ∀ m : ℕ, M₀ ≤ m → (m : ℝ) ^ 2 ≤ Real.exp (1 * (m : ℝ)) :=
  exists_pow_le_exp_linear 2 one_pos

/-- `x ^ (3 / 2) ≤ 2 * exp x + 1` for `x ≥ 0`: the ceiling of `3 / 2` is `2` and `2! = 2`. -/
theorem realGrowthBoundsDemo_rpow_le_const_mul_exp (x : ℝ) (hx : 0 ≤ x) :
    x ^ ((3 : ℝ) / 2) ≤ (2 : ℝ) * Real.exp x + 1 := by
  have hceil : Nat.ceil ((3 : ℝ) / 2) = 2 :=
    (Nat.ceil_eq_iff (by decide)).2 ⟨by norm_num, by norm_num⟩
  have h : x ^ ((3 : ℝ) / 2) ≤
      ((Nat.ceil ((3 : ℝ) / 2)).factorial : ℝ) * Real.exp x + 1 :=
    rpow_le_const_mul_exp hx (by norm_num)
  rw [hceil] at h
  norm_num at h
  exact h

/-- `L ^ 3 ≤ exp (L ^ (1 / 2))` from a threshold on (`α = 1 / 2`, `P = 3`). -/
theorem realGrowthBoundsDemo_exists_rpow_le_exp_rpow :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, L ^ (3 : ℝ) ≤ Real.exp (L ^ ((1 : ℝ) / 2)) :=
  exists_rpow_le_exp_rpow (α := 1 / 2) (P := 3) (by norm_num) (by norm_num)

/-- Inverse squares shifted by `5` are summable. -/
theorem realGrowthBoundsDemo_summable_inv_sq_shift :
    Summable (fun n : ℕ ↦ (((n + 5 : ℕ) : ℝ) ^ 2)⁻¹) :=
  summable_inv_sq_shift 5

/-- The inverse squares from `3` on sum to at most `3 / 4`. -/
theorem realGrowthBoundsDemo_inv_sq_tail_le_three_fourths :
    (∑' n : ℕ, (((n + 2 : ℕ) : ℝ) ^ 2)⁻¹) ≤ (3 / 4 : ℝ) :=
  inv_sq_tail_le_three_fourths

end GoldbachCircleToolkit.RealGrowthBoundsDemo
