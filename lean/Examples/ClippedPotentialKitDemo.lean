/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.ClippedPotentialKit

/-! Applications of the ClippedPotential module. -/

open Module LinearMap
open scoped ComplexInnerProductSpace

namespace GoldbachCircleToolkit.TripleCompression
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- Dilation cannot improve the penalized value on a direction
whose clipped mass is already covered by the penalty. -/
theorem outwardDilationDemo (A : E →ₗ[ℂ] F) (c : ℂ) {z s : ℝ}
    (hz : 0 < z) (hc : 1 ≤ ‖c‖) (hs : mass z A ≤ s) :
    pot z (c • A) - s * ‖c‖ ^ 2 ≤ pot z A - s := by
  have h := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr (one_le_pow₀ hc (n := 2)))
  linarith only [pot_radial A c hz hc, h]

end
end GoldbachCircleToolkit.TripleCompression
