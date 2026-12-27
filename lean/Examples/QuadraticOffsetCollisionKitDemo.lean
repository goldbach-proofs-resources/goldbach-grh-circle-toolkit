import GoldbachCircleToolkit.QuadraticOffsetCollisionKit

/-! A common measurement can hide distinct quadratic values.
Count the pairs yielding the same reading without assuming any spacing of the readings. -/

namespace GoldbachCircleToolkitExamples.QuadraticOffsetCollision

open GoldbachCircleToolkit.QuadraticOffsetCollision

/-- Each observation of 2m² − d² is accurate to within 1/2, but the errors can be
correlated. Equal readings then cost one unit of window, not two. -/
theorem roundedReadingsDemo {S : Finset Point} {M H : ℕ}
    (hM : 0 < M) (hS : Inside S M H) (hH : H ^ 4 ≤ M ^ 3)
    (reading : Point → ℝ)
    (herr : ∀ p ∈ S, |reading p - normValue (-1) p| ≤ 1 / 2) :
    ((S ×ˢ S).filter (fun t => reading t.1 = reading t.2)).card ≤
      S.card + 40 * (tauMax H + 1) * (M ^ 3).sqrt := by
  let v : Point → ℝ := fun p => reading p - normValue (-1) p
  have h := real_window_bound hM hS hH (u := fun _ => 0) (by simp)
    (v := v) (D := 1 / 2) herr 0 (-1) (Or.inr rfl) 0
  have hw : ⌈(0 : ℝ) + 2 * (1 / 2)⌉₊ = 1 := by
    rw [show (0 : ℝ) + 2 * (1 / 2) = 1 by ring]
    simp
  simp only [hw, add_zero, v, normValue, add_sub_cancel, abs_nonpos_iff, sub_eq_zero] at h
  exact h.trans_eq (by ring)

end GoldbachCircleToolkitExamples.QuadraticOffsetCollision
