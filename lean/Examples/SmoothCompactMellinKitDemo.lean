import GoldbachCircleToolkit.SmoothCompactMellinKit

/-!
# End-to-End Demo for `SmoothCompactMellinKit`

Contributed by `@xiyveyveyve` under Apache-2.0.
-/

namespace GoldbachCircleToolkit.Examples

open Complex GoldbachCircleToolkit.SmoothCompactMellin

/-- Apply `norm_mellin_le_of_contDiff3` and `mellin_inversion_of_contDiff3`
to the explicit degree-8 `C^3` compactly supported bump `bump3 1 2`. -/
theorem smoothCompactMellinDemo (σ x : ℝ) (hx : 0 < x) :
    (∃ C : ℝ, 0 < C ∧ ∀ τ : ℝ,
      ‖mellin (fun t : ℝ => (bump3 1 2 t : ℂ)) (⟨σ, τ⟩ : ℂ)‖ ≤ C / (1 + |τ|) ^ 3) ∧
    (1 / (2 * Real.pi) : ℂ) *
      ∫ τ : ℝ, mellin (fun t : ℝ => (bump3 1 2 t : ℂ)) (⟨σ, τ⟩ : ℂ) * (x : ℂ) ^ (-(⟨σ, τ⟩ : ℂ)) =
      (bump3 1 2 x : ℂ) := by
  refine ⟨norm_mellin_le_of_contDiff3 zero_lt_one one_lt_two (contDiff_bump3 one_lt_two)
      (fun _t ht => bump3_eq_zero_of_not_mem ht) σ,
    mellin_inversion_of_contDiff3 zero_lt_one one_lt_two (contDiff_bump3 one_lt_two)
      (fun _t ht => bump3_eq_zero_of_not_mem ht) σ hx⟩

end GoldbachCircleToolkit.Examples
