/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import GoldbachCircleToolkit.ClippedPotentialKit
import GoldbachCircleToolkit.SingularComparisonKit

/-! The residual after elimination of a square compression. -/

open Module LinearMap
open scoped ComplexInnerProductSpace

namespace GoldbachCircleToolkit.TripleCompression
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- Subtract the correction built from the inverse of the pivot block. -/
def residual {r : ℕ} (u : Fin r → E) (v : Fin r → F) (A : E →ₗ[ℂ] F) : E →ₗ[ℂ] F :=
  A - ∑ i, ∑ j, (block u v A)⁻¹ i j •
    ((innerSL ℂ (v j)).toLinearMap.comp A).smulRight (A (u i))

end
end GoldbachCircleToolkit.TripleCompression

/-! Schur elimination for a linear map tested against two arbitrary families. -/

open Module LinearMap
open scoped ComplexInnerProductSpace

namespace GoldbachCircleToolkit.TripleCompression
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

variable {r k : ℕ} (u : Fin r → E) (v : Fin r → F) (A : E →ₗ[ℂ] F)

theorem residual_apply (x : E) :
    residual u v A x = A x - ∑ i, ∑ j, ((block u v A)⁻¹ i j * ⟪v j, A x⟫) • A (u i) := by
  simp only [residual, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.smulRight_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    innerSL_apply_apply, smul_smul]

/-- Testing the residual gives the Schur complement, even for rectangular test blocks. -/
theorem block_residual {ι κ : Type} (u' : ι → E) (v' : κ → F) :
    block u' v' (residual u v A) =
      block u' v' A - block u v' A * (block u v A)⁻¹ * block u' v A := by
  ext a b
  rw [Matrix.sub_apply, Matrix.mul_assoc]
  change ⟪v' a, residual u v A (u' b)⟫ = ⟪v' a, A (u' b)⟫ - _
  simp only [residual_apply, inner_sub_right, inner_sum, inner_smul_right, Matrix.mul_apply,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact mul_comm _ _

theorem residual_apply_u (h : IsUnit (block u v A).det) (i : Fin r) :
    residual u v A (u i) = 0 := by
  rw [residual_apply]
  simp_rw [← Finset.sum_smul]
  change A (u i) - ∑ l, ((block u v A)⁻¹ * block u v A) l i • A (u l) = 0
  rw [Matrix.nonsing_inv_mul _ h]
  simp [Matrix.one_apply]

theorem inner_residual (h : IsUnit (block u v A).det) (j : Fin r) (x : E) :
    ⟪v j, residual u v A x⟫ = 0 := by
  have he := block_residual u v A (fun _ : Unit => x) v
  rw [Matrix.mul_nonsing_inv _ h, Matrix.one_mul, sub_self] at he
  exact congrArg (fun M => M j ()) he

/-- A square extension factors into the pivot determinant and the residual determinant. -/
theorem det_block_sum (h : IsUnit (block u v A).det) (u' : Fin k → E) (v' : Fin k → F) :
    (block (Sum.elim u u') (Sum.elim v v') A).det =
      (block u v A).det * (block u' v' (residual u v A)).det := by
  let _ := Matrix.invertibleOfIsUnitDet _ h
  have he : block (Sum.elim u u') (Sum.elim v v') A =
      Matrix.fromBlocks (block u v A) (block u' v A) (block u v' A) (block u' v' A) := by
    ext i j
    cases i <;> cases j <;> rfl
  rw [he, Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv, block_residual]

end
end GoldbachCircleToolkit.TripleCompression

/-! Singular-frame products and Schur support for the clipped potential. -/

open Module LinearMap
open scoped ComplexInnerProductSpace

namespace GoldbachCircleToolkit.TripleCompression
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

variable {r : ℕ}

/-- A pivot taken along paired singular frames realizes the initial product. -/
theorem pivot_product (M : E →ₗ[ℂ] F) {u : Fin r → E} {v : Fin r → F}
    (hv : Orthonormal ℂ v) (huM : ∀ i, M (u i) = (M.singularValues i : ℂ) • v i) :
    ‖(block u v M).det‖ ^ 2 = ∏ i ∈ Finset.range r, sqv M i := by
  have h : block u v M = Matrix.diagonal (fun i : Fin r => (M.singularValues i : ℂ)) := by
    ext i j
    change ⟪v i, M (u j)⟫ = _
    rw [huM, inner_smul_right, orthonormal_iff_ite.mp hv, Matrix.diagonal_apply]
    by_cases hij : i = j <;> simp [hij]
  rw [h, Matrix.det_diagonal, norm_prod, ← Finset.prod_pow, ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (M.singularValues_nonneg _)]
  rfl

omit [FiniteDimensional ℂ E] in
private theorem join_frames {k : ℕ} {u : Fin r → E} {u' : Fin k → E}
    (hu : Orthonormal ℂ u) (hu' : Orthonormal ℂ u') (h : ∀ i j, ⟪u i, u' j⟫ = 0) :
    Orthonormal ℂ (Sum.elim u u') := by
  apply orthonormal_iff_ite.mpr
  rintro (i | i) (j | j)
  · simp [orthonormal_iff_ite.mp hu]
  · simp [h]
  · simpa using (inner_eq_zero_symm.mp (h j i))
  · simp [orthonormal_iff_ite.mp hu']

/-- Extend the pivot by the first positive singular directions of its Schur residual.
Both extended frames are orthonormal, so the minor bound applies. -/
theorem schur_prefix_product (u : Fin r → E) (v : Fin r → F) (A : E →ₗ[ℂ] F)
    (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v) (hd : (block u v A).det ≠ 0)
    (k : ℕ) (hp : ∀ i < k, 0 < sqv (residual u v A) i) :
    r + k ≤ finrank ℂ E ∧ ‖(block u v A).det‖ ^ 2 *
      (∏ i ∈ Finset.range k, sqv (residual u v A) i) ≤
      ∏ i ∈ Finset.range (r + k), sqv A i := by
  have hd' := isUnit_iff_ne_zero.mpr hd
  obtain ⟨w, t, hw, ht, hR, hR'⟩ := singular_frames (residual u v A) k hp
  have hne (j : Fin k) : ((residual u v A).singularValues j : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    intro h
    exact (hp j j.isLt).ne' (by rw [sqv, h, zero_pow (by decide : 2 ≠ 0)])
  have hu' : Orthonormal ℂ (Sum.elim u w) := by
    refine join_frames hu hw fun i j => ?_
    have h := (residual u v A).adjoint_inner_right (u i) (t j)
    rw [hR', inner_smul_right, residual_apply_u u v A hd', inner_zero_left] at h
    exact (mul_eq_zero.mp h).resolve_left (hne j)
  have hv' : Orthonormal ℂ (Sum.elim v t) := by
    refine join_frames hv ht fun i j => ?_
    have h := inner_residual u v A hd' i (w j)
    rw [hR, inner_smul_right] at h
    exact (mul_eq_zero.mp h).resolve_left (hne j)
  constructor
  · simpa only [Fintype.card_sum, Fintype.card_fin] using
      hu'.linearIndependent.fintype_card_le_finrank
  · have h := minor_bound A _ _ hu' hv'
    rw [det_block_sum u v A hd', norm_mul, mul_pow,
      pivot_product (residual u v A) ht hR, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin] at h
    exact h

/-- The log determinant of a nonsingular pivot and the squared Hilbert-Schmidt
norm of a small Schur residual give a lower support for the spectral potential. -/
theorem schur_support (u : Fin r → E) (v : Fin r → F) (A : E →ₗ[ℂ] F)
    (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v) (hd : (block u v A).det ≠ 0)
    {z : ℝ} (hz : 0 < z) (hsmall : sqv (residual u v A) 0 < z) :
    z * Real.log (‖(block u v A).det‖ ^ 2) + (r : ℝ) * (z - z * Real.log z) +
      hs2 (residual u v A) ≤ pot z A := by
  let R := residual u v A
  have ha : Antitone (sqv R) := fun _ j h =>
    pow_le_pow_left₀ (R.singularValues_nonneg j) (R.singularValues_antitone h) 2
  exact pot_of_products (sqv A) (sqv R) (finrank ℂ E) r (‖(block u v A).det‖ ^ 2) z
    (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    (fun i _ => (ha (Nat.zero_le i)).trans hsmall.le) ha (pow_pos (norm_pos_iff.mpr hd) 2)
    hz (fun k _ => schur_prefix_product u v A hu hv hd k)

end
end GoldbachCircleToolkit.TripleCompression

/-! Analytic elimination along complex lines through a paired singular frame. -/

open Module LinearMap Filter
open scoped ComplexInnerProductSpace Topology

namespace GoldbachCircleToolkit.TripleCompression
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {r : ℕ}

private theorem curve_det (C : ℂ → Matrix (Fin r) (Fin r) ℂ)
    (hC : ∀ i j, AnalyticAt ℂ (fun w => C w i j) 0) :
    AnalyticAt ℂ (fun w => (C w).det) 0 := by
  simp only [Matrix.det_apply']
  apply Finset.analyticAt_fun_sum
  intro σ _
  apply AnalyticAt.fun_mul analyticAt_const
  apply Finset.analyticAt_fun_prod
  exact fun i _ => hC (σ i) i

private theorem curve_inv (C : ℂ → Matrix (Fin r) (Fin r) ℂ)
    (hC : ∀ i j, AnalyticAt ℂ (fun w => C w i j) 0) (h : (C 0).det ≠ 0) (i j : Fin r) :
    AnalyticAt ℂ (fun w => (C w)⁻¹ i j) 0 := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  apply AnalyticAt.fun_mul ((curve_det C hC).inv h)
  apply curve_det
  intro k l
  by_cases hk : k = j
  · subst k
    simp only [Matrix.updateRow_self]
    exact analyticAt_const
  · simp only [Matrix.updateRow_ne hk]
    exact hC k l

variable (u : Fin r → E) (v : Fin r → F) (M B : E →ₗ[ℂ] F)

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
private theorem analyticAt_block_entry (i j : Fin r) :
    AnalyticAt ℂ (fun w : ℂ => block u v (M + w • B) i j) 0 := by
  simp only [block, LinearMap.add_apply, LinearMap.smul_apply, inner_add_right, inner_smul_right]
  exact analyticAt_const.add (analyticAt_id.mul analyticAt_const)

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
theorem analyticAt_block_det :
    AnalyticAt ℂ (fun w : ℂ => (block u v (M + w • B)).det) 0 :=
  curve_det _ (analyticAt_block_entry u v M B)

/-- The second-order Schur correction with both off-diagonal factors frozen at the
direction of the line. Only the inverse of the high block varies with the parameter. -/
def analyticR (w : ℂ) : E →ₗ[ℂ] F :=
  ∑ i, ∑ j, (block u v (M + w • B))⁻¹ i j •
    (((innerSL ℂ (v j)).toLinearMap.comp B).comp (LinearMap.id - proj u)).smulRight
      ((LinearMap.id - proj v : F →ₗ[ℂ] F) (B (u i)))

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
theorem analyticAt_analyticR (h : (block u v M).det ≠ 0) (x : E) :
    AnalyticAt ℂ (fun w => analyticR u v M B w x) 0 := by
  simp only [analyticR, LinearMap.sum_apply, LinearMap.smul_apply]
  apply Finset.analyticAt_fun_sum
  intro i _
  apply Finset.analyticAt_fun_sum
  intro j _
  apply AnalyticAt.fun_smul _ analyticAt_const
  exact curve_inv _ (analyticAt_block_entry u v M B) (by simpa using h) i j

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
private theorem curve_proj_apply (x : E) :
    proj u x = ∑ i, ⟪u i, x⟫ • u i := by
  simp only [proj, LinearMap.sum_apply, LinearMap.smulRight_apply, ContinuousLinearMap.coe_coe,
    innerSL_apply_apply]

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
private theorem curve_proj_fixed (hu : Orthonormal ℂ u) (i : Fin r) :
    (LinearMap.id - proj u : E →ₗ[ℂ] E) (u i) = 0 := by
  simp [LinearMap.sub_apply, curve_proj_apply, orthonormal_iff_ite.mp hu]

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
private theorem curve_inner_zero (hu : Orthonormal ℂ u) (i : Fin r) (x : E) :
    ⟪u i, (LinearMap.id - proj u : E →ₗ[ℂ] E) x⟫ = 0 := by
  simp [LinearMap.sub_apply, curve_proj_apply, inner_sub_right, inner_sum, inner_smul_right,
    orthonormal_iff_ite.mp hu]

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
theorem corner_residual (h : IsUnit (block u v M).det) :
    corner u v (residual u v M) = residual u v M := by
  ext x
  simp only [corner, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    curve_proj_apply, map_sub, map_sum, map_smul, residual_apply_u u v M h,
    smul_zero, Finset.sum_const_zero, sub_zero, inner_residual u v M h, zero_smul]

variable (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v)
  (huM : ∀ i : Fin r, M (u i) = (M.singularValues i : ℂ) • v i)
  (hvM : ∀ i : Fin r, M.adjoint (v i) = (M.singularValues i : ℂ) • u i)

include hu hv huM hvM

/-- Exact Schur expansion on the invertible locus. The two off-diagonal factors
each contribute one copy of the parameter. -/
theorem residual_curve (w : ℂ) (h : IsUnit (block u v (M + w • B)).det) :
    residual u v (M + w • B) =
      corner u v M + w • corner u v B - w ^ 2 • analyticR u v M B w := by
  let P := (LinearMap.id - proj u : E →ₗ[ℂ] E)
  let Q := (LinearMap.id - proj v : F →ₗ[ℂ] F)
  have hM (i : Fin r) : Q (M (u i)) = 0 := by
    rw [huM, map_smul, show Q (v i) = 0 from curve_proj_fixed v hv i, smul_zero]
  have hA (j : Fin r) (x : E) : ⟪v j, M (P x)⟫ = 0 := by
    rw [← M.adjoint_inner_left, hvM, inner_smul_left, curve_inner_zero u hu, mul_zero]
  rw [← corner_residual u v _ h]
  ext x
  change Q (residual u v (M + w • B) (P x)) =
    Q (M (P x)) + w • Q (B (P x)) - w ^ 2 • analyticR u v M B w x
  simp only [residual_apply, LinearMap.add_apply, LinearMap.smul_apply, map_sub,
    map_sum, map_add, map_smul, inner_add_right, inner_smul_right, hM, hA, zero_add,
    analyticR, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe, innerSL_apply_apply, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [smul_smul]
  congr 1
  ring

theorem residual_curve_eventually (h : (block u v M).det ≠ 0) :
    ∀ᶠ w : ℂ in 𝓝 0, residual u v (M + w • B) =
      corner u v M + w • corner u v B - w ^ 2 • analyticR u v M B w := by
  have he := (analyticAt_block_det u v M B).continuousAt.eventually_ne
    (y := 0) (by simpa using h)
  exact he.mono fun w hw => residual_curve u v M B hu hv huM hvM w (isUnit_iff_ne_zero.mpr hw)

end
end GoldbachCircleToolkit.TripleCompression

/-! Operator-norm continuity and persistence of the spectral cutoff for Schur residuals. -/

open Module LinearMap Filter
open scoped ComplexInnerProductSpace Topology

namespace GoldbachCircleToolkit.TripleCompression
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {r : ℕ} (u : Fin r → E) (v : Fin r → F) (M B : E →ₗ[ℂ] F)
  (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v)
  (huM : ∀ i : Fin r, M (u i) = (M.singularValues i : ℂ) • v i)
  (hvM : ∀ i : Fin r, M.adjoint (v i) = (M.singularValues i : ℂ) • u i)

include hu hv huM hvM

/-- Pointwise analyticity of the second-order term gives operator-norm continuity
because the source space is finite dimensional. -/
theorem continuousAt_residual (h : (block u v M).det ≠ 0) :
    ContinuousAt (fun w : ℂ => (residual u v (M + w • B)).toContinuousLinearMap) 0 := by
  apply continuousAt_clm_apply.mpr
  intro x
  have hc : ContinuousAt (fun w : ℂ => corner u v M x + w • corner u v B x -
      w ^ 2 • analyticR u v M B w x) 0 :=
    (continuousAt_const.add (continuousAt_id.smul continuousAt_const)).sub
      ((continuousAt_id.pow 2).smul (analyticAt_analyticR u v M B h x).continuousAt)
  apply hc.congr
  filter_upwards [residual_curve_eventually u v M B hu hv huM hvM h] with w hw
  rw [hw]
  rfl

/-- A strict bound on the leading squared singular value of the low corner
persists along the Schur curve in a neighborhood of zero. -/
theorem residual_sqv_eventually (h : (block u v M).det ≠ 0) {z : ℝ}
    (hz : sqv (corner u v M) 0 < z) :
    ∀ᶠ w : ℂ in 𝓝 0, sqv (residual u v (M + w • B)) 0 < z := by
  have heq (A : E →ₗ[ℂ] F) : A.toContinuousLinearMap.toLinearMap = A := rfl
  have hc := (continuous_sqv (E := E) (F := F) 0).continuousAt.comp
    (continuousAt_residual u v M B hu hv huM hvM h)
  simp only [Function.comp_def, heq] at hc
  apply hc.eventually_lt continuousAt_const
  have he := (residual_curve_eventually u v M B hu hv huM hvM h).self_of_nhds
  rw [he]
  simpa using hz

end
end GoldbachCircleToolkit.TripleCompression
