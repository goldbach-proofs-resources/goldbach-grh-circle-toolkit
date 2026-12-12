import GoldbachCircleToolkit.SmoothDensityKit

namespace GoldbachCircleToolkitExamples
open GoldbachCircleToolkit.SmoothDensity

/-- At the square root cutoff the density has a uniform elementary lower bound. -/
theorem smoothSquareDensityDemo (s : ℕ) :
    (s:ℝ)^2 / 32^8 ≤ (smoothUpTo s (s^2)).card := by
  rw [div_le_iff₀' (by norm_num : (0:ℝ) < 32^8)]
  have h := smooth_density (s := s) (r := 2) (X := s^2) le_rfl
  norm_num at h ⊢
  exact h

end GoldbachCircleToolkitExamples
