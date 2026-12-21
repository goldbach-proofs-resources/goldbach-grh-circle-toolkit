/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.ProjectionCostKit

/-! Applications of the ProjectionCost module. -/

open Module LinearMap
open scoped ComplexInnerProductSpace

namespace GoldbachCircleToolkit.TripleCompression
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- One test input certifies a lower bound even against an optimizing pair. -/
theorem optimalCostTestDemo (A : V →ₗ[ℂ] E →ₗ[ℂ] F) {z : ℝ} (hz : 0 < z)
    (x : V) (hx : ‖x‖ ≤ 1) (P : F →ₗ[ℂ] F) (Q : E →ₗ[ℂ] E)
    (hp : IsStarProjection P) (hq : IsStarProjection Q) :
    ∃ (L : F →ₗ[ℂ] F) (R : E →ₗ[ℂ] E), IsStarProjection L ∧ IsStarProjection R ∧
      mass z (A x) ≤ cost z A L R ∧ cost z A L R ≤ cost z A P Q := by
  obtain ⟨L, R, hl, hr, h⟩ := cost_min z A
  exact ⟨L, R, hl, hr, (mass_le_peak z A x hx).trans (peak_le_cost A hz L R), h P Q hp hq⟩

end
end GoldbachCircleToolkit.TripleCompression
