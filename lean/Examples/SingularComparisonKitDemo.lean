/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.SingularComparisonKit

/-! Applications of the SingularComparison module. -/

open Module LinearMap
open scoped ComplexInnerProductSpace

namespace GoldbachCircleToolkit.TripleCompression
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- Two-sided stability for each singular value under operator-norm error. -/
theorem singularStabilityDemo (A B : E →ₗ[ℂ] F) (i : ℕ) :
    |A.singularValues i - B.singularValues i| ≤ ‖(A - B).toContinuousLinearMap‖ := by
  have h := singular_le_add A B i
  have k := singular_le_add B A i
  rw [map_sub, norm_sub_rev] at k
  rw [map_sub] at h ⊢
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

end
end GoldbachCircleToolkit.TripleCompression
