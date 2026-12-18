import GoldbachCircleToolkit.LogWeightedTailKit

/-!
# Worked examples for `GoldbachCircleToolkit.LogWeightedTailKit`

The tail bounds are used at small parameters.  The first example ends at a rational bound,
`9 / 2`, which uses the ten-digit enclosure of `log 2` that Mathlib provides; the others keep
the logarithm and show the shape of the bound handed to a caller.
-/

open scoped BigOperators

namespace GoldbachCircleToolkit.LogWeightedTailDemo

open GoldbachCircleToolkit.LogWeightedTail

/-- The tail from `N = 1` to `M = 4` at `q = 1`: the bound `6 * log 4 / 2 = 3 * log 4` is below
`9 / 2`, since `log 2 < 0.6931471808`. -/
theorem logWeightedTailDemo :
    (∑ k ∈ Finset.Icc (1 : ℕ) 4, Real.log (2 * ((k : ℝ) + 2)) / ((k : ℝ) + 1) ^ 2) ≤ 9 / 2 := by
  have h2 : Real.log 2 < 108304247 / 156250000 := by
    have h := Real.log_two_lt_d9
    norm_num at h
    exact h
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have h := log_tail_Icc_le (q := 1) (by norm_num) 1 4 (by norm_num) (by norm_num)
  norm_num at h ⊢
  linarith

/-- The one-step bound at `q = 1`, `j = 1` is `log 4 ≤ 2 * ((log 2 + 2) - (log 4 + 2) / 2)`,
that is, `2 * log 4 ≤ 2 * log 2 + 2`. -/
theorem logWeightedTailDemo_step : 2 * Real.log 4 ≤ 2 * Real.log 2 + 2 := by
  have h := log_tail_step (q := 1) (j := 1) (by norm_num) (by norm_num)
  norm_num at h
  linarith

/-- Weights bounded by `K * log (2 * q * (k + 2))` on `Icc 1 5`: the bound is `3 * K * log (4 * q)`. -/
theorem logWeightedTailDemo_weighted {q K : ℝ} (hq : 1 ≤ q) (hK : 0 ≤ K) (w : ℕ → ℝ)
    (hw : ∀ k ∈ Finset.Icc (1 : ℕ) 5, w k ≤ K * Real.log (2 * q * ((k : ℝ) + 2))) :
    (∑ k ∈ Finset.Icc (1 : ℕ) 5, w k / ((k : ℝ) + 1) ^ 2) ≤ 3 * K * Real.log (4 * q) := by
  have h := weighted_log_tail_Icc_le hq hK 1 5 (by norm_num) (by norm_num) w hw
  rw [show ((2 * q * (((1 : ℕ) : ℝ) + 1)) : ℝ) = 4 * q by ring,
    show (((1 : ℕ) : ℝ) + 1 : ℝ) = 2 by norm_num] at h
  exact h.trans_eq (by ring)

/-- Three times the logarithm at `q = 1` on `Icc 1 5` (so `K = 3`): the bound is `9 * log 4`. -/
theorem logWeightedTailDemo_concrete :
    (∑ k ∈ Finset.Icc (1 : ℕ) 5, (3 * Real.log (2 * ((k : ℝ) + 2))) / ((k : ℝ) + 1) ^ 2) ≤
      9 * Real.log 4 := by
  have h := weighted_log_tail_Icc_le (q := 1) (K := 3) (by norm_num) (by norm_num) 1 5
    (by norm_num) (by norm_num) (fun k => 3 * Real.log (2 * ((k : ℝ) + 2))) (fun k _ => by simp)
  norm_num at h ⊢
  linarith

/-- The left-open tail `Ioc 1 5` starts at `2`, so the bound is `6 * log 6 / 3 = 2 * log 6`. -/
theorem logWeightedTailDemo_Ioc :
    (∑ k ∈ Finset.Ioc (1 : ℕ) 5, Real.log (2 * ((k : ℝ) + 2)) / ((k : ℝ) + 1) ^ 2) ≤
      2 * Real.log 6 := by
  have h := log_tail_Ioc_le (q := 1) (by norm_num) 1 5
  norm_num at h ⊢
  linarith

/-- A free scale and an arbitrary index set: `x = 5`, `s = {3, 7}`, all at least `N = 3`, gives
the bound `6 * log 20 / 4 = 3 * log 20 / 2`. -/
theorem logWeightedTailDemo_subset :
    Real.log (5 * ((3 : ℝ) + 2)) / ((3 : ℝ) + 1) ^ 2 +
        Real.log (5 * ((7 : ℝ) + 2)) / ((7 : ℝ) + 1) ^ 2 ≤ (3 / 2 : ℝ) * Real.log 20 := by
  have h := log_tail_le_of_subset_of_two_le (x := 5) (by norm_num) 3 (by norm_num)
    ({3, 7} : Finset ℕ) (by simp)
  rw [Finset.sum_insert (by simp), Finset.sum_singleton] at h
  norm_num at h ⊢
  linarith

end GoldbachCircleToolkit.LogWeightedTailDemo
