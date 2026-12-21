/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Squared singular values, clipped mass and compressions in orthonormal coordinates. -/

open Module LinearMap
open scoped ComplexInnerProductSpace

namespace GoldbachCircleToolkit.TripleCompression
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

def sqv (A : E →ₗ[ℂ] F) (i : ℕ) : ℝ := (A.singularValues i) ^ 2

def spectral (f : ℝ → ℝ) (A : E →ₗ[ℂ] F) : ℝ :=
  ∑ i ∈ Finset.range (finrank ℂ E), f (sqv A i)

def phi (z x : ℝ) : ℝ := if x ≤ z then x else z + z * Real.log (x / z)

def mass (z : ℝ) (A : E →ₗ[ℂ] F) : ℝ := spectral (fun x => min x z) A

def pot (z : ℝ) (A : E →ₗ[ℂ] F) : ℝ := spectral (phi z) A

def hs2 (A : E →ₗ[ℂ] F) : ℝ := spectral id A

def block {ι κ : Type} (u : ι → E) (v : κ → F) (A : E →ₗ[ℂ] F) :
    Matrix κ ι ℂ := fun i j => ⟪v i, A (u j)⟫

/-- The finite frame operator. For an orthonormal family this is the
orthogonal projection onto its span. -/
def proj {ι : Type} [Fintype ι] (u : ι → E) : E →ₗ[ℂ] E :=
  (∑ i, InnerProductSpace.rankOne ℂ (u i) (u i)).toLinearMap

omit [FiniteDimensional ℂ E] in
theorem proj_apply {ι : Type} [Fintype ι] (u : ι → E) (x : E) :
    proj u x = ∑ i, ⟪u i, x⟫ • u i := by
  simp only [proj, ContinuousLinearMap.coe_coe, sum_apply,
    InnerProductSpace.rankOne_apply]

/-- Identify the finite frame operator with Mathlib's projection on the span. -/
theorem proj_eq_starProjection {ι : Type} [Fintype ι] {u : ι → E} (hu : Orthonormal ℂ u) :
    proj u = (Submodule.span ℂ (Set.range u)).starProjection.toLinearMap := by
  classical
  have h := (OrthonormalBasis.span hu Finset.univ).starProjection_eq_sum_rankOne
  simp only [OrthonormalBasis.span_apply, Finset.coe_image,
    Finset.coe_univ, Set.image_univ] at h
  rw [Finset.sum_coe_sort (Finset.univ : Finset ι)
    (fun i => InnerProductSpace.rankOne ℂ (u i) (u i))] at h
  exact congrArg ContinuousLinearMap.toLinearMap h.symm

theorem isStarProjection_proj {ι : Type} [Fintype ι] {u : ι → E} (hu : Orthonormal ℂ u) :
    IsStarProjection (proj u) := by
  have := FiniteDimensional.completeSpace ℂ E
  rw [proj_eq_starProjection hu]
  exact LinearMap.isStarProjection_toContinuousLinearMap_iff.mp isStarProjection_starProjection

/-- The projection rank is the cardinality of the orthonormal frame. -/
theorem proj_finrank {ι : Type} [Fintype ι] {u : ι → E} (hu : Orthonormal ℂ u) :
    finrank ℂ (proj u).range = Fintype.card ι := by
  rw [proj_eq_starProjection hu, Submodule.range_starProjection,
    finrank_span_eq_card hu.linearIndependent]

def corner {ι : Type} [Fintype ι] (u : ι → E) (v : ι → F) (A : E →ₗ[ℂ] F) : E →ₗ[ℂ] F :=
  (LinearMap.id - proj v) ∘ₗ A ∘ₗ (LinearMap.id - proj u)

end
end GoldbachCircleToolkit.TripleCompression

/-! A subspace criterion for singular values, with rank and norm perturbation bounds. -/

open Module LinearMap
open scoped ComplexInnerProductSpace

namespace GoldbachCircleToolkit.TripleCompression
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

private def gramONB (A : E →ₗ[ℂ] F) : OrthonormalBasis (Fin (finrank ℂ E)) ℂ E :=
  A.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl

private theorem gram_expansion (A : E →ₗ[ℂ] F) (x : E) :
    ‖A x‖ ^ 2 = ∑ j, sqv A j.val * ‖⟪gramONB A j, x⟫‖ ^ 2 := by
  rw [← RCLike.ofReal_inj (K := ℂ), RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K,
    ← A.adjoint_inner_right, ← (gramONB A).sum_inner_mul_inner, RCLike.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : ⟪gramONB A j, adjoint A (A x)⟫ =
      (sqv A j.val : ℂ) * ⟪gramONB A j, x⟫ := by
    rw [sqv, A.sq_singularValues_fin rfl j, ← OrthonormalBasis.repr_apply_apply,
      ← OrthonormalBasis.repr_apply_apply]
    exact A.isSymmetric_adjoint_comp_self.eigenvectorBasis_apply_self_apply rfl x j
  rw [hj, ← inner_conj_symm x, mul_comm, mul_assoc, RCLike.mul_conj,
    RCLike.ofReal_mul, RCLike.ofReal_pow]
  rfl

private theorem omit_coords (A : E →ₗ[ℂ] F) (s : Finset (Fin (finrank ℂ E))) :
    ∃ S : Submodule ℂ E, finrank ℂ E ≤ finrank ℂ S + s.card ∧
      ∀ x ∈ S, ∀ j ∈ s, ⟪gramONB A j, x⟫ = 0 := by
  let p : E →ₗ[ℂ] (s → ℂ) :=
    LinearMap.pi fun j => (innerSL ℂ (gramONB A j.val)).toLinearMap
  refine ⟨p.ker, ?_, fun x hx j hj => ?_⟩
  · have h := p.range.finrank_le
    rw [finrank_pi, Fintype.card_coe] at h
    have := p.finrank_range_add_finrank_ker
    omega
  · exact congrFun (LinearMap.mem_ker.mp hx) (⟨j, hj⟩ : s)

private theorem sqv_anti (A : E →ₗ[ℂ] F) : Antitone (sqv A) :=
  fun _ j h => pow_le_pow_left₀ (A.singularValues_nonneg j) (A.singularValues_antitone h) 2

/-- A squared norm bound on a subspace of codimension at most i controls singular value i. -/
theorem sqv_bound (A : E →ₗ[ℂ] F) (i : ℕ) (S : Submodule ℂ E) {c : ℝ} (hc : 0 ≤ c)
    (hd : finrank ℂ E ≤ finrank ℂ S + i) (h : ∀ x ∈ S, ‖A x‖^2 ≤ c * ‖x‖^2) :
    sqv A i ≤ c := by
  by_cases hi : i < finrank ℂ E
  · obtain ⟨T, ht, ht0⟩ := omit_coords A (Finset.Ioi ⟨i, hi⟩)
    rw [Fin.card_Ioi] at ht
    change finrank ℂ E ≤ finrank ℂ T + (finrank ℂ E - 1 - i) at ht
    have hne : S ⊓ T ≠ ⊥ := by
      intro hbot
      have hdim := S.finrank_sup_add_finrank_inf_eq T
      rw [hbot, finrank_bot] at hdim
      have := (S ⊔ T).finrank_le
      omega
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    refine le_of_mul_le_mul_right (le_trans ?_ (h x hx.1))
      (pow_pos (norm_pos_iff.mpr hx0) 2)
    rw [gram_expansion, ← (gramONB A).sum_sq_norm_inner_right x, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : j.val ≤ i
    · exact mul_le_mul_of_nonneg_right (sqv_anti A hj) (sq_nonneg _)
    · simp [ht0 x hx.2 j (Finset.mem_Ioi.mpr (Fin.mk_lt_mk.mpr (lt_of_not_ge hj)))]
  · simpa [sqv, A.singularValues_of_finrank_le (le_of_not_gt hi)] using hc

/-- The bound is attained on the orthogonal complement of the first i Gram eigenvectors. -/
theorem exists_sqv_bound (A : E →ₗ[ℂ] F) (i : ℕ) :
    ∃ S : Submodule ℂ E, finrank ℂ E ≤ finrank ℂ S + i ∧
      ∀ x ∈ S, ‖A x‖^2 ≤ sqv A i * ‖x‖^2 := by
  by_cases hi : i < finrank ℂ E
  · obtain ⟨S, hd, h0⟩ := omit_coords A (Finset.Iio ⟨i, hi⟩)
    rw [Fin.card_Iio] at hd
    refine ⟨S, hd, fun x hx => ?_⟩
    rw [gram_expansion, ← (gramONB A).sum_sq_norm_inner_right x, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : i ≤ j.val
    · exact mul_le_mul_of_nonneg_right (sqv_anti A hj) (sq_nonneg _)
    · simp [h0 x hx j (Finset.mem_Iio.mpr (Fin.mk_lt_mk.mpr (lt_of_not_ge hj)))]
  · exact ⟨⊥, by omega, by simp⟩

/-- Interlacing after a perturbation of rank at most k. -/
theorem sqv_le_of_rank_sub_le (A B : E →ₗ[ℂ] F) (i k : ℕ)
    (hk : finrank ℂ (LinearMap.range (A - B)) ≤ k) : sqv A (i + k) ≤ sqv B i := by
  obtain ⟨S, hd, h⟩ := exists_sqv_bound B i
  apply sqv_bound A (i + k) (S ⊓ (A - B).ker) (sq_nonneg _)
  · have hsum := S.finrank_sup_add_finrank_inf_eq (A - B).ker
    have hle := (S ⊔ (A - B).ker).finrank_le
    have hdim := (A - B).finrank_range_add_finrank_ker
    omega
  · intro x hx
    have he : A x - B x = 0 := LinearMap.mem_ker.mp hx.2
    rw [sub_eq_zero.mp he]
    exact h x hx.1

/-- Singular values change by at most the operator norm of the perturbation. -/
theorem singular_le_add (A B : E →ₗ[ℂ] F) (i : ℕ) :
    A.singularValues i ≤ B.singularValues i + ‖(A - B).toContinuousLinearMap‖ := by
  obtain ⟨S, hd, h⟩ := exists_sqv_bound B i
  have hb := B.singularValues_nonneg i
  refine le_of_sq_le_sq (sqv_bound A i S (sq_nonneg _) hd ?_) (add_nonneg hb (norm_nonneg _))
  intro x hx
  have hbx : ‖B x‖ ≤ B.singularValues i * ‖x‖ := by
    apply le_of_sq_le_sq _ (mul_nonneg hb (norm_nonneg _))
    rw [mul_pow]
    exact h x hx
  rw [← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [add_mul]
  calc
    ‖A x‖ = ‖B x + (A - B) x‖ := by rw [LinearMap.sub_apply, add_sub_cancel]
    _ ≤ ‖B x‖ + ‖(A - B) x‖ := norm_add_le _ _
    _ ≤ _ := add_le_add hbx ((A - B).toContinuousLinearMap.le_opNorm x)

end
end GoldbachCircleToolkit.TripleCompression

/-! Paired singular frames obtained from one ordered eigenbasis of the Gram operator. -/

open Module LinearMap
open scoped ComplexInnerProductSpace

namespace GoldbachCircleToolkit.TripleCompression
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- The ordered right singular basis, including all zero singular directions. -/
def stdFrame (A : E →ₗ[ℂ] F) : OrthonormalBasis (Fin (finrank ℂ E)) ℂ E :=
  A.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl

theorem stdFrame_eigen (A : E →ₗ[ℂ] F) (i : Fin (finrank ℂ E)) :
    A.adjoint (A (stdFrame A i)) = (sqv A i : ℂ) • stdFrame A i := by
  have h := A.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis rfl i
  rw [LinearMap.comp_apply, ← A.sq_singularValues_fin rfl i] at h
  have hc (x : ℝ) : @RCLike.ofReal ℂ _ x = (x : ℂ) := rfl
  rw [hc] at h
  unfold stdFrame sqv
  -- Keep conversion of the complex scalar action from unfolding the chosen basis.
  generalize A.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl = B at h ⊢
  exact h

/-- The first positive directions have paired frames, with the right frame specified
as an initial segment of the full basis. No separation of successive values is needed. -/
theorem singular_frames_std (A : E →ₗ[ℂ] F) (r : ℕ) (hr : ∀ i < r, 0 < sqv A i) :
    ∃ (u : Fin r → E) (v : Fin r → F), Orthonormal ℂ u ∧ Orthonormal ℂ v ∧
      (∀ i : Fin r, A (u i) = (A.singularValues i : ℂ) • v i) ∧
      (∀ i : Fin r, A.adjoint (v i) = (A.singularValues i : ℂ) • u i) ∧
      (∀ i : Fin r, ∃ hi : i.val < finrank ℂ E, u i = stdFrame A ⟨i.val, hi⟩) := by
  have hne (i : Fin r) : A.singularValues i ≠ 0 := by
    intro hi
    exact (hr i i.isLt).ne' (by rw [sqv, hi, zero_pow (by decide : 2 ≠ 0)])
  have hdim (i : Fin r) : i.val < finrank ℂ E :=
    lt_of_not_ge fun h => hne i (A.singularValues_of_finrank_le h)
  let j : Fin r → Fin (finrank ℂ E) := fun i => ⟨i.val, hdim i⟩
  let u : Fin r → E := fun i => stdFrame A (j i)
  let v : Fin r → F := fun i => (A.singularValues i : ℂ)⁻¹ • A (u i)
  have hu : Orthonormal ℂ u :=
    (stdFrame A).orthonormal.comp j
      (fun _ _ h => Fin.ext (congrArg (@Fin.val (finrank ℂ E)) h))
  have hc (i : Fin r) : (A.singularValues i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hne i)
  have hA (i : Fin r) : A (u i) = (A.singularValues i : ℂ) • v i :=
    (smul_inv_smul₀ (hc i) (A (u i))).symm
  have hAdj (i : Fin r) : A.adjoint (v i) = (A.singularValues i : ℂ) • u i := by
    have he : A.adjoint (A (u i)) = (sqv A i : ℂ) • u i := stdFrame_eigen A (j i)
    dsimp only [v]
    rw [map_smul, he, sqv, Complex.ofReal_pow, sq, smul_smul, inv_mul_cancel_left₀ (hc i)]
  refine ⟨u, v, hu, ?_, hA, hAdj, fun i => ⟨hdim i, rfl⟩⟩
  apply orthonormal_iff_ite.mpr
  intro a b
  have h := A.adjoint_inner_right (u a) (v b)
  rw [hAdj, hA, inner_smul_right, inner_smul_left, Complex.conj_ofReal,
    orthonormal_iff_ite.mp hu] at h
  apply mul_left_cancel₀ (hc a)
  rw [← h]
  by_cases hab : a = b <;> simp [hab]

/-- Paired orthonormal singular frames of any length up to the rank. -/
theorem singular_frames (A : E →ₗ[ℂ] F) (r : ℕ) (hr : ∀ i < r, 0 < sqv A i) :
    ∃ (u : Fin r → E) (v : Fin r → F), Orthonormal ℂ u ∧ Orthonormal ℂ v ∧
      (∀ i : Fin r, A (u i) = (A.singularValues i : ℂ) • v i) ∧
      (∀ i : Fin r, A.adjoint (v i) = (A.singularValues i : ℂ) • u i) := by
  obtain ⟨u, v, hu, hv, hA, hAdj, _⟩ := singular_frames_std A r hr
  exact ⟨u, v, hu, hv, hA, hAdj⟩

end
end GoldbachCircleToolkit.TripleCompression

/-! Compression to orthonormal coordinates decreases each singular value. -/

open Module LinearMap
open scoped ComplexInnerProductSpace

namespace GoldbachCircleToolkit.TripleCompression
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Pulling back the small-norm subspace does not increase its codimension. -/
theorem sqv_block_le (A : E →ₗ[ℂ] F) (u : ι → E) (v : ι → F)
    (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v) (i : ℕ) :
    sqv (block u v A).toEuclideanLin i ≤ sqv A i := by
  let U : EuclideanSpace ℂ ι →ₗ[ℂ] E :=
    { toFun := fun x => ∑ j, x j • u j
      map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.smul_sum, smul_smul] }
  have hU (x : EuclideanSpace ℂ ι) : ‖U x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ E,
        @InnerProductSpace.norm_sq_eq_re_inner ℂ (EuclideanSpace ℂ ι)]
    congr 1
    change ⟪∑ j, x j • u j, ∑ j, x j • u j⟫ = _
    rw [hu.inner_sum x x Finset.univ, EuclideanSpace.inner_eq_star_dotProduct]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hB (x : EuclideanSpace ℂ ι) (k : ι) :
      (block u v A).toEuclideanLin x k = ⟪v k, A (U x)⟫ := by
    change (∑ j, ⟪v k, A (u j)⟫ * x j) = ⟪v k, A (∑ j, x j • u j)⟫
    simp [inner_sum, inner_smul_right, mul_comm]
  obtain ⟨S, hd, hS⟩ := exists_sqv_bound A i
  refine sqv_bound _ i (S.comap U) (sq_nonneg _) ?_ ?_
  · have hq := S.finrank_quotient_add_finrank
    have hr := (S.mkQ ∘ₗ U).range.finrank_le
    have he := (S.mkQ ∘ₗ U).finrank_range_add_finrank_ker
    rw [ker_comp, Submodule.ker_mkQ] at he
    omega
  · intro x hx
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [hB]
    exact (hv.sum_inner_products_le _).trans ((hS (U x) hx).trans_eq (by rw [hU]))

/-- The squared volume of a square compression is bounded by the product of the
largest squared singular values, also for the empty compression. -/
theorem minor_bound (A : E →ₗ[ℂ] F) (u : ι → E) (v : ι → F)
    (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v) :
    ‖(block u v A).det‖ ^ 2 ≤ ∏ i ∈ Finset.range (Fintype.card ι), sqv A i := by
  let B := (block u v A).toEuclideanLin
  have hdet : B.det = (block u v A).det := det_toLpLin 2 _
  rw [← hdet, ← B.normDet_eq_norm_det, B.normDet_eq_prod_singularValues,
    finrank_euclideanSpace, ← Finset.prod_pow]
  exact Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _)
    (fun i _ => sqv_block_le A u v hu hv i)

end
end GoldbachCircleToolkit.TripleCompression

/-! Realizing the Hilbert–Schmidt norm by evaluating on a fixed orthonormal basis. -/

open Module LinearMap
open scoped ComplexInnerProductSpace

namespace GoldbachCircleToolkit.TripleCompression
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- Evaluate the trace of the Gram operator in any orthonormal basis. -/
theorem hs_basis (A : E →ₗ[ℂ] F) (b : OrthonormalBasis (Fin (finrank ℂ E)) ℂ E) :
    hs2 A = ∑ i, ‖A (b i)‖ ^ 2 := by
  unfold hs2 spectral sqv
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [id_eq, A.sq_singularValues_fin rfl]
  rw [← A.isSymmetric_adjoint_comp_self.re_trace_eq_sum_eigenvalues rfl,
    trace_eq_sum_inner _ b, map_sum]
  simp only [comp_apply, adjoint_inner_right, ← norm_sq_eq_re_inner]

/-- The columns of a linear map as one vector in a finite Hilbert sum. -/
def pack (B : E →ₗ[ℂ] F) : PiLp 2 (fun _ : Fin (finrank ℂ E) => F) :=
  WithLp.toLp 2 (fun i => B (stdOrthonormalBasis ℂ E i))

theorem pack_sq (B : E →ₗ[ℂ] F) : ‖pack B‖ ^ 2 = hs2 B := by
  rw [PiLp.norm_sq_eq_of_L2, hs_basis B (stdOrthonormalBasis ℂ E)]
  rfl

omit [FiniteDimensional ℂ F] in
theorem pack_add (A B : E →ₗ[ℂ] F) : pack (A + B) = pack A + pack B := rfl

omit [FiniteDimensional ℂ F] in
theorem pack_sub (A B : E →ₗ[ℂ] F) : pack (A - B) = pack A - pack B := rfl

omit [FiniteDimensional ℂ F] in
theorem pack_smul (c : ℂ) (B : E →ₗ[ℂ] F) : pack (c • B) = c • pack B := rfl

omit [FiniteDimensional ℂ F] in
theorem pack_analytic (R : ℂ → E →ₗ[ℂ] F)
    (h : ∀ x : E, AnalyticAt ℂ (fun w => R w x) 0) :
    AnalyticAt ℂ (fun w => pack (R w)) 0 := by
  have hc : AnalyticAt ℂ (fun w (i : Fin (finrank ℂ E)) =>
      R w (stdOrthonormalBasis ℂ E i)) 0 :=
    AnalyticAt.pi (f := fun i w => R w (stdOrthonormalBasis ℂ E i))
      (fun i => h (stdOrthonormalBasis ℂ E i))
  exact ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (finrank ℂ E) => F)).symm.analyticAt
    _).comp hc

end
end GoldbachCircleToolkit.TripleCompression
