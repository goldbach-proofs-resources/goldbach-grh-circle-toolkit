import Mathlib

/-! # Combining sixth moments with two additive weights

The members of the family may overlap in space and need not be orthogonal.
For instance, one weight can be the size of a block of coefficients and the
other a bound for its local loss. Both weights can vanish.
-/

open Finset MeasureTheory

namespace GoldbachCircleToolkit.SixthMomentPartition

variable {X E ι : Type*} [MeasurableSpace X] [NormedAddCommGroup E] {μ : Measure X}

/-- Combine individual sixth moment bounds by summing each weight separately.
Minkowski controls the sixth root, then Cauchy–Schwarz separates the weights. -/
theorem integral_sum_le (s : Finset ι) (f : ι → X → E) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i)
    (hf : ∀ i ∈ s, MemLp (f i) 6 μ)
    (h : ∀ i ∈ s, (∫ x, ‖f i x‖ ^ 6 ∂μ) ≤ (a i * b i) ^ 3) :
    (∫ x, ‖∑ i ∈ s, f i x‖ ^ 6 ∂μ) ≤ ((∑ i ∈ s, a i) * (∑ i ∈ s, b i)) ^ 3 := by
  have sixth (g : X → E) (hg : MemLp g 6 μ) :
      (lpNorm g 6 μ ^ 2) ^ 3 = ∫ x, ‖g x‖ ^ 6 ∂μ := by
    rw [← pow_mul, lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      hg.aestronglyMeasurable]
    have hn : 0 ≤ ∫ x, ‖g x‖ ^ 6 ∂μ := integral_nonneg fun _ => by positivity
    norm_num
    simpa [one_div] using Real.rpow_inv_natCast_pow hn (by decide : 6 ≠ 0)
  have hi (i : ι) (his : i ∈ s) : lpNorm (f i) 6 μ ^ 2 ≤ a i * b i := by
    apply (pow_le_pow_iff_left₀ (sq_nonneg _) (mul_nonneg (ha i his) (hb i his))
      (by decide : 3 ≠ 0)).mp
    rw [sixth _ (hf i his)]
    exact h i his
  have hcs := sum_sq_le_sum_mul_sum_of_sq_le_mul s ha hb hi
  have hsum := (pow_le_pow_left₀ lpNorm_nonneg (lpNorm_sum_le hf (by norm_num)) 2).trans hcs
  have hcube := pow_le_pow_left₀ (sq_nonneg _) hsum 3
  rw [sixth _ (memLp_finsetSum' s hf)] at hcube
  simpa only [Finset.sum_apply] using hcube

end GoldbachCircleToolkit.SixthMomentPartition
