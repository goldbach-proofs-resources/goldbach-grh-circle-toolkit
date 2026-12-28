/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 dhw1225.

Original Lean development by dhw1225 with OpenAI GPT-6 in Codex.
-/
import Mathlib

/-!
# Functional calculus in a finite character basis

The functional calculus acts on every eigenvector, including
vectors in repeated eigenspaces. A character basis then turns the
quadratic form into an average over scalar transforms. -/
namespace GoldbachCircleToolkit.FiniteCharacterCalculus
open Finset Matrix
open scoped Classical MatrixOrder Matrix.Norms.L2Operator BigOperators Matrix ComplexConjugate
noncomputable section

variable {H : Type*} [Fintype H]

/-- Squared ℓ² norm with counting measure on the group. -/
def vecSq (u : H → ℂ) : ℝ := ∑ i, ‖u i‖^2

private lemma vecSq_dot (u : H → ℂ) : star u ⬝ᵥ u = (vecSq u : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
    vecSq, Complex.ofReal_sum, Complex.ofReal_pow]

private lemma vecSq_dot_re (u : H → ℂ) : (star u ⬝ᵥ u).re = vecSq u := by rw [vecSq_dot]; rfl

variable [DecidableEq H]

/-- The eigenvector need not be one of the chosen basis vectors.
No regularity assumption on the scalar function is needed in finite dimension. -/
theorem cfc_vector {A : Matrix H H ℂ} (hA : A.IsHermitian) (g : ℝ → ℝ)
    {u : H → ℂ} {r : ℝ} (hu : A *ᵥ u = (r:ℂ) • u) :
    cfc g A *ᵥ u = (g r:ℂ) • u := by
  let U := hA.eigenvectorUnitary
  let B := (U : Matrix H H ℂ)
  have hi : star B * B = 1 := U.property.1
  have hj : B * star B = 1 := U.property.2
  have hd (f : ℝ → ℝ) (i : H) :
      (star B *ᵥ (cfc f A *ᵥ u)) i = (f (hA.eigenvalues i) : ℂ) * (star B *ᵥ u) i := by
    rw [hA.cfc_eq,Matrix.IsHermitian.cfc,Unitary.conjStarAlgAut_apply,mulVec_mulVec,
      ← mul_assoc,← mul_assoc,hi,one_mul,← mulVec_mulVec,mulVec_diagonal]
    rfl
  have he : star B *ᵥ (cfc g A *ᵥ u) = star B *ᵥ ((g r:ℂ) • u) := by
    funext i
    rw [hd g,mulVec_smul,Pi.smul_apply,smul_eq_mul]
    by_cases hz : (star B *ᵥ u) i = 0
    · rw [hz,mul_zero,mul_zero]
    have hm := hd id i
    rw [cfc_id ℝ A hA.isSelfAdjoint,hu,mulVec_smul,Pi.smul_apply,smul_eq_mul] at hm
    have hr := Complex.ofReal_injective (mul_right_cancel₀ hz hm)
    rw [show r = hA.eigenvalues i from hr]
  have hk := congrArg (fun v => B *ᵥ v) he
  simp only [mulVec_mulVec,← Matrix.mul_assoc,hj,one_mul,one_mulVec] at hk
  exact hk

variable [AddCommGroup H]

/-- An additive character, viewed as a column indexed by the group. -/
def charVec (ψ : AddChar H ℂ) : H → ℂ := fun i => ψ i

omit [DecidableEq H] in
private lemma char_pair (ψ : AddChar H ℂ) (u v : H → ℂ) (i j : H) :
    conj (star (charVec ψ) i * u i) * (star (charVec ψ) j * v j) =
      ψ (i-j) * (star u i * v j) := by
  simp only [Pi.star_apply,charVec,Complex.star_def,map_mul,starRingEnd_self_apply,
    AddChar.map_sub_eq_div,div_eq_mul_inv,AddChar.inv_apply_eq_conj]
  ring

/-- Parseval pairing with counting measure on the group and uniform measure on its characters. -/
lemma char_parseval (u v : H → ℂ) :
    star u ⬝ᵥ v = 𝔼 ψ : AddChar H ℂ,
      conj (star (charVec ψ) ⬝ᵥ u) * (star (charVec ψ) ⬝ᵥ v) := by
  simp only [dotProduct,map_sum,sum_mul,mul_sum,char_pair,expect_sum_comm,
    ← expect_mul,AddChar.expect_apply_eq_ite,sub_eq_zero,ite_mul,one_mul,zero_mul,
    sum_ite_eq',mem_univ,ite_true]

/-- The average squared Fourier coefficient equals the total squared mass. -/
lemma char_mass (u : H → ℂ) :
    vecSq u = 𝔼 ψ : AddChar H ℂ, ‖star (charVec ψ) ⬝ᵥ u‖^2 := by
  rw [← vecSq_dot_re,char_parseval,Complex.re_expect]
  exact expect_congr rfl fun ψ _ => by
    rw [mul_comm,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

/-- The complex sesquilinear form is the uniform character average of
the transformed eigenvalue times the two Fourier coefficients. -/
theorem char_cfc_pair {A : Matrix H H ℂ} (hA : A.IsHermitian) (g : ℝ → ℝ)
    (r : AddChar H ℂ → ℝ) (h : ∀ ψ, A *ᵥ charVec ψ = (r ψ:ℂ) • charVec ψ)
    (u v : H → ℂ) :
    star u ⬝ᵥ (cfc g A *ᵥ v) =
      𝔼 ψ : AddChar H ℂ, (g (r ψ):ℂ) * conj (star (charVec ψ) ⬝ᵥ u) *
        (star (charVec ψ) ⬝ᵥ v) := by
  have hh : (cfc g A).IsHermitian := IsSelfAdjoint.cfc
  rw [char_parseval]
  refine expect_congr rfl fun ψ _ => ?_
  rw [← hh.star_dotProduct_mulVec_comm v (charVec ψ), ← star_dotProduct,
    cfc_vector hA g (h ψ), star_smul, smul_dotProduct, smul_eq_mul,
    Complex.star_def, Complex.conj_ofReal]
  ring

/-- Specialization to the real quadratic form. -/
theorem char_cfc {A : Matrix H H ℂ} (hA : A.IsHermitian) (g : ℝ → ℝ)
    (r : AddChar H ℂ → ℝ) (h : ∀ ψ, A *ᵥ charVec ψ = (r ψ:ℂ) • charVec ψ)
    (u : H → ℂ) :
    (star u ⬝ᵥ (cfc g A *ᵥ u)).re =
      𝔼 ψ : AddChar H ℂ, g (r ψ) * ‖star (charVec ψ) ⬝ᵥ u‖^2 := by
  rw [char_cfc_pair hA g r h, Complex.re_expect]
  refine expect_congr rfl fun ψ _ => ?_
  rw [mul_assoc, mul_comm (conj _), Complex.mul_conj, Complex.re_ofReal_mul,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]

end
end GoldbachCircleToolkit.FiniteCharacterCalculus
