/- Worked example for RectangularRatioKit by ZanyDReam with OpenAI Codex. Apache-2.0. -/
import GoldbachCircleToolkit.RectangularRatioKit

namespace GoldbachCircleToolkit.RectangularRatioExamples

/-- A uniform positive integer contribution for all large, even block lengths. -/
theorem positivePairDemo :
    ∃ M : ℕ, ∀ u : ℕ, 0 < u → M ≤ 2*u →
      let q := 2*u
      ∀ x : ℕ, ((Nat.factorial q : ℝ) *
        (∏ a ∈ Finset.range 2, (Nat.factorial a : ℝ) / (Nat.factorial (u+a) : ℝ)) -
        (q:ℝ) * Real.sqrt ((2:ℝ)^q)) / (q:ℝ) ≤ (x:ℝ) → 1 ≤ x := by
  obtain ⟨k, M, h⟩ := RectangularRatio.uniform 2 le_rfl
  refine ⟨M, ?_⟩
  intro u hu hm q x hx
  obtain ⟨h1, h2⟩ := h u hu hm
  norm_num only [Nat.cast_ofNat] at h1 h2
  have hx' : (1:ℝ) ≤ (x:ℝ) := (h1.trans h2).trans hx
  exact_mod_cast hx'
end GoldbachCircleToolkit.RectangularRatioExamples
