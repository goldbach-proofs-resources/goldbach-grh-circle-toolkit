/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.SchurSupportKit

/-! Applications of the SchurSupport module. -/

open Module LinearMap
open scoped ComplexInnerProductSpace

namespace GoldbachCircleToolkit.TripleCompression
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- At unit cutoff a pivot of determinant modulus at least one
pays for its dimension and for the entire residual. -/
theorem unitPivotDemo {r : ℕ} (u : Fin r → E) (v : Fin r → F)
    (A : E →ₗ[ℂ] F) (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v)
    (hd : 1 ≤ ‖(block u v A).det‖) (hs : sqv (residual u v A) 0 < 1) :
    (r : ℝ) + hs2 (residual u v A) ≤ pot 1 A := by
  have he := norm_pos_iff.mp (zero_lt_one.trans_le hd)
  have h := schur_support u v A hu hv he zero_lt_one hs
  have hl := Real.log_nonneg (one_le_pow₀ hd (n := 2))
  rw [Real.log_one] at h
  linarith

end
end GoldbachCircleToolkit.TripleCompression
