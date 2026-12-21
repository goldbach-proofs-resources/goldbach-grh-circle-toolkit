/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.TripleCompressionKit

/-! Applications of the TripleCompression module. -/

open Module LinearMap
open scoped ComplexInnerProductSpace

namespace GoldbachCircleToolkit.TripleCompression
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- An obstruction to every compression forces a large response
at a single input. No maximizing input is given in advance. -/
theorem compressionObstructionDemo (A : V →ₗ[ℂ] E →ₗ[ℂ] F) {z t : ℝ} (hz : 0 < z)
    (h : ∀ (L : F →ₗ[ℂ] F) (R : E →ₗ[ℂ] E), IsStarProjection L → IsStarProjection R →
      3 * t < cost z A L R) :
    ∃ x : V, ‖x‖ ≤ 1 ∧ t < mass z (A x) := by
  obtain ⟨L, R, hl, hr, _, hu, _⟩ := triple_compression A hz
  by_contra! hn
  have : Nonempty (Metric.closedBall (0 : V) 1) := ⟨⟨0, by simp⟩⟩
  have hp : peak z A ≤ t := ciSup_le fun x =>
    hn x.val (by simpa only [Metric.mem_closedBall, dist_zero_right] using x.property)
  linarith only [hu, hp, h L R hl hr]

/-- Zero peak is allowed and the actual minimum then vanishes. -/
theorem zeroPeakDemo (A : V →ₗ[ℂ] E →ₗ[ℂ] F) {z : ℝ} (hz : 0 < z)
    (h : peak z A = 0) :
    ∃ (L : F →ₗ[ℂ] F) (R : E →ₗ[ℂ] E), IsStarProjection L ∧ IsStarProjection R ∧ cost z A L R = 0 := by
  obtain ⟨L, R, hl, hr, h1, h2, _⟩ := triple_compression A hz
  exact ⟨L, R, hl, hr, by linarith⟩

end
end GoldbachCircleToolkit.TripleCompression
