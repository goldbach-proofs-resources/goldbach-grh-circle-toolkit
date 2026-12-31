/-
ZanyDReam with OpenAI Codex. Apache-2.0.

Diagonal pullback and sharpness of the doubled codimension bound.
-/

import GoldbachCircleToolkit.BilinearRankKit

namespace GoldbachCircleToolkitExamples.BilinearRankKit

open Module GoldbachCircleToolkit.BilinearRank

variable {K V X : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup X] [Module K X]

/-- A map onto a space carrying a nondegenerate form can have a large kernel.
Surjectivity is still detected by the rank of the pulled-back form. -/
theorem diagonalPullbackDemo (B : V →ₗ[K] V →ₗ[K] K) (hi : Function.Injective B)
    (f : X →ₗ[K] V) :
    finrank K V ≤ finrank K (B.compl₁₂ f f).range + 2 * finrank K (V ⧸ f.range) ∧
      (finrank K (B.compl₁₂ f f).range = finrank K V ↔ Function.Surjective f) := by
  constructor
  · have loss := rankLoss B f f
    rw [LinearMap.finrank_range_of_inj hi, add_assoc, ← two_mul] at loss
    exact loss
  · rw [fullRank_iff B f f hi rfl, and_self]

/-- On the hyperbolic space V × V*, the first summand is totally isotropic.
Its inclusion attains the doubled codimension bound over every field. -/
theorem sharpLossDemo (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] :
    let i := LinearMap.inl K V (Dual K V)
    ∃ B : (V × Dual K V) →ₗ[K] Dual K (V × Dual K V),
      Function.Injective B ∧ B.compl₁₂ i i = 0 ∧
      finrank K B.range = finrank K (B.compl₁₂ i i).range +
        2 * finrank K ((V × Dual K V) ⧸ i.range) := by
  intro i
  let e := (LinearEquiv.prodComm K V (Dual K V)).trans
    (((LinearEquiv.refl K (Dual K V)).prodCongr (evalEquiv K V)).trans
      (dualProdDualEquivDual K V (Dual K V)))
  have hz : e.toLinearMap.compl₁₂ i i = 0 := by
    ext x y
    change (0 : Dual K V) y + (0 : Dual K V) x = 0
    simp
  refine ⟨e.toLinearMap, e.injective, hz, ?_⟩
  have hd := i.range.finrank_quotient_add_finrank
  have hi : Function.Injective i := LinearMap.inl_injective
  rw [LinearMap.finrank_range_of_inj hi, finrank_prod, Subspace.dual_finrank_eq] at hd
  rw [LinearMap.finrank_range_of_inj e.injective, hz, LinearMap.range_zero, finrank_bot,
    finrank_prod, Subspace.dual_finrank_eq]
  omega

end GoldbachCircleToolkitExamples.BilinearRankKit
