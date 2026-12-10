import GoldbachCircleToolkit.ShiftedHarmonicSumKit

/-!
# Demo for `GoldbachCircleToolkit.ShiftedHarmonicSumKit`

Two ways to consume `sum_shifted_inv_one_add_abs_le`:

* `shiftedHarmonicSumDemo` — the general restatement, with the hypothesis passed through
  unchanged (useful when you have the distance bound in hand already);
* `shiftedHarmonicSumDemoRat` — a concrete non-integral shift (`y = 1/2`) with the
  distance hypothesis discharged by `norm_num`, plus the resulting explicit numerical
  comparison.

Kernel-checked end to end; every declaration below is fully proved.
-/

open Real Finset
open GoldbachCircleToolkit

/-- The uniform shifted harmonic bound, with the shift kept as a free real `y`. -/
theorem shiftedHarmonicSumDemo (S : Finset ℤ) {y : ℝ} {K : ℕ}
    (hS : ∀ n ∈ S, |(n : ℝ) - y| ≤ (K : ℝ)) :
    (∑ n ∈ S, 1 / (1 + |(n : ℝ) - y|)) ≤ 4 * (1 + Real.log ((K : ℝ) + 2)) :=
  sum_shifted_inv_one_add_abs_le S hS

/-- Concrete instance: four integer points around the non-integral frequency `1/2`. -/
theorem shiftedHarmonicSumDemoRat :
    (∑ n ∈ ({-1, 0, 1, 2} : Finset ℤ), 1 / (1 + |(n : ℝ) - 1 / 2|)) ≤
      4 * (1 + Real.log 4) := by
  have h :
      (∑ n ∈ ({-1, 0, 1, 2} : Finset ℤ), 1 / (1 + |(n : ℝ) - 1 / 2|)) ≤
        4 * (1 + Real.log (((2 : ℕ) : ℝ) + 2)) :=
    sum_shifted_inv_one_add_abs_le _ (by
      intro n hn
      rcases Finset.mem_insert.mp hn with rfl | hn
      · rw [abs_le]; norm_num
      rcases Finset.mem_insert.mp hn with rfl | hn
      · rw [abs_le]; norm_num
      rcases Finset.mem_insert.mp hn with rfl | hn
      · rw [abs_le]; norm_num
      rw [Finset.mem_singleton.mp hn, abs_le]; norm_num)
  have h4 : (((2 : ℕ) : ℝ) + 2) = (4 : ℝ) := by norm_num
  rw [h4] at h
  exact h
