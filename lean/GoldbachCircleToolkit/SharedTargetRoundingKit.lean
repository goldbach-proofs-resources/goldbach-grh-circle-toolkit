import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# One vector for a target and simultaneous linear tests

Theorem roundTarget preserves one positive target energy. The same vector works
for every linear test into a complex normed space. Absorb square roots of
nonnegative mixture weights in the input vectors. No compactness or
finite-dimensional assumption on the test space is needed.

Independent Mathlib implementation by ZanyDReam with OpenAI Codex assistance.
Released under Apache-2.0.
-/

namespace GoldbachCircleToolkit.SharedTargetRoundingKit

open scoped InnerProductSpace ComplexConjugate

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- One vector preserves the target energy and works for all tests at once. -/
theorem roundTarget (d : E) (v : I → E) {S : ℝ}
    (hs : (∑ i, ‖⟪d, v i⟫_ℂ‖ ^ 2) = S) (hS : 0 < S) :
    ∃ w : E, ‖⟪d, w⟫_ℂ‖ ^ 2 = S ∧
      ∀ (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] (L : E →ₗ[ℂ] F),
        ‖L w‖ ^ 2 ≤ ∑ i, ‖L (v i)‖ ^ 2 := by
  let u := ∑ i, conj ⟪d, v i⟫_ℂ • v i
  have hu : ⟪d, u⟫_ℂ = (S : ℂ) := by
    simp only [u, inner_sum, inner_smul_right, Complex.conj_mul']
    rw [← hs, Complex.ofReal_sum]
    simp only [Complex.ofReal_pow]
  refine ⟨(Real.sqrt S : ℂ)⁻¹ • u, ?_, ?_⟩
  · rw [inner_smul_right, hu, norm_mul, norm_inv, Complex.norm_of_nonneg hS.le,
      Complex.norm_of_nonneg (Real.sqrt_nonneg S), mul_pow, inv_pow,
      Real.sq_sqrt hS.le, sq, inv_mul_cancel_left₀ hS.ne']
  · intro F _ _ L
    have hb : ‖L u‖ ^ 2 ≤ S * ∑ i, ‖L (v i)‖ ^ 2 := by
      have ht : ‖L u‖ ≤ ∑ i, ‖⟪d, v i⟫_ℂ‖ * ‖L (v i)‖ := by
        simp only [u, map_sum, map_smul]
        apply (norm_sum_le _ _).trans_eq
        simp only [norm_smul, Complex.norm_conj]
      refine ((sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans ht)).mpr ht).trans ?_
      rw [← hs]
      exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    rw [map_smul, norm_smul, norm_inv, Complex.norm_of_nonneg (Real.sqrt_nonneg S),
      mul_pow, inv_pow, Real.sq_sqrt hS.le]
    exact (inv_mul_le_iff₀ hS).mpr hb

end GoldbachCircleToolkit.SharedTargetRoundingKit
