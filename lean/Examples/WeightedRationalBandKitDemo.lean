import GoldbachCircleToolkit.WeightedRationalBandKit

open Finset GoldbachCircleToolkit.PrimeProductRatioFibers GoldbachCircleToolkit.WeightedRationalBand
open scoped Classical

namespace GoldbachCircleToolkit.Examples.WeightedRationalBandDemo

/-- Allowing slopes `1/2`, `1`, and `2` gives a width charge of `6*C*W`. -/
theorem two_multiplier_mass (S : Finset ℕ) (q W : ℕ) (w : ℕ → ℝ) (C E : ℝ)
    (hC : 0 ≤ C) (hw : ∀ t, 0 ≤ w t)
    (hlocal : ∀ c H : ℕ,
      (∑ t ∈ S.filter (fun t => max c t-min c t ≤ H), w t) ≤ C*(2*(H : ℝ)+1)+E) :
    (∑ t ∈ S.filter (ratioBand 2 W q), w t) ≤ 6*C*W+12*C+4*E := by
  have h := sum_ratioBand_le S q 2 W w C E hC hw hlocal
  rw [show Icc (1 : ℕ) 2 = {1,2} by decide, sum_insert (by decide), sum_singleton] at h
  exact h.trans_eq (by norm_num; ring)

theorem doubled_label_mem (q : ℕ) : ratioBand 2 0 q (2*q) := by
  refine ⟨2,by simp,1,by simp,?_⟩
  simp

end GoldbachCircleToolkit.Examples.WeightedRationalBandDemo
