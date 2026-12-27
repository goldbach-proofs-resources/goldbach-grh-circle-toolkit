import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith

/-!
# Frobenius error of low-rank approximation

An independent formulation of the Frobenius part of Eckart–Young for
rectangular matrices over an RCLike field. Compare Blum, Hopcroft and Kannan,
*Foundations of Data Science*, author version of 2020-02-27, §3.5, Lemma 3.5
and Theorem 3.6, pp. 47–48. The identity case occurs in OpenAI, *Arithmetic
tensor geometry*, December 2026, proof of Theorem 2.1, p. 6.

Matrix norms in this module use `Matrix.Norms.Frobenius`.
The singular values in Mathlib are zero-indexed.
-/

namespace GoldbachCircleToolkit.FrobeniusApproximation

open Module Matrix
open scoped InnerProductSpace Matrix.Norms.Frobenius

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

-- Compare any orthonormal family with a full basis via Bessel's inequality.
private theorem frame_sum [DecidableEq m] {ι : Type*} [Fintype ι] (A : Matrix m n 𝕜)
    (v : ι → EuclideanSpace 𝕜 n) :
    ∑ j, ‖A.toEuclideanLin (v j)‖ ^ 2 =
      ∑ i, ∑ j, ‖⟪v j, LinearMap.adjoint A.toEuclideanLin
        (EuclideanSpace.single i 1)⟫_𝕜‖ ^ 2 := by
  classical
  rw [Finset.sum_comm (f := fun i j => ‖⟪v j, LinearMap.adjoint A.toEuclideanLin
    (EuclideanSpace.single i 1)⟫_𝕜‖ ^ 2)]
  simp_rw [LinearMap.adjoint_inner_right, ← EuclideanSpace.basisFun_apply,
    OrthonormalBasis.sum_sq_norm_inner_left]

private theorem frobenius_rows [DecidableEq m] (A : Matrix m n 𝕜) :
    ‖A‖ ^ 2 = ∑ i, ‖LinearMap.adjoint A.toEuclideanLin (EuclideanSpace.single i 1)‖ ^ 2 := by
  classical
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← (EuclideanSpace.basisFun n 𝕜).sum_sq_norm_inner_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.adjoint_inner_right, norm_inner_symm,
    ← EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_inner, Real.rpow_two]
  simp [toEuclideanLin, toLpLin_apply, EuclideanSpace.basisFun_apply]

private theorem kernel_bound (A B : Matrix m n 𝕜) :
    ∃ v : Fin (Fintype.card n - B.rank) → EuclideanSpace 𝕜 n,
      Orthonormal 𝕜 v ∧ ∑ j, ‖A.toEuclideanLin (v j)‖ ^ 2 ≤ ‖A - B‖ ^ 2 := by
  classical
  let K := LinearMap.ker B.toEuclideanLin
  have hr : B.rank = finrank 𝕜 (LinearMap.range B.toEuclideanLin) :=
    B.rank_eq_finrank_range_toLin (EuclideanSpace.basisFun m 𝕜).toBasis
      (EuclideanSpace.basisFun n 𝕜).toBasis
  have hd : Fintype.card n - B.rank = finrank 𝕜 K := by
    rw [hr, ← finrank_euclideanSpace (𝕜 := 𝕜),
      ← B.toEuclideanLin.finrank_range_add_finrank_ker, Nat.add_sub_cancel_left]
  rw [hd]
  let b := stdOrthonormalBasis 𝕜 K
  let v := fun j => (b j : EuclideanSpace 𝕜 n)
  have hv : Orthonormal 𝕜 v :=
    ⟨fun j => b.norm_eq_one j, fun _ _ hij => b.orthonormal.2 hij⟩
  refine ⟨v, hv, ?_⟩
  have h (i) : A.toEuclideanLin (v i) = (A - B).toEuclideanLin (v i) := by
    rw [map_sub, LinearMap.sub_apply, show B.toEuclideanLin (v i) = 0 from (b i).property,
      sub_zero]
  simp_rw [h]
  rw [frame_sum, frobenius_rows]
  exact Finset.sum_le_sum fun i _ => hv.sum_inner_products_le _

/-- An independent rectangular version of the kernel estimate from the proof
of Theorem 2.1 of *Arithmetic tensor geometry*, p. 6. Each direction lost
by `B` costs at least `c` in squared Frobenius error if `A` has squared norm
at least `c` on every unit vector. -/
theorem rank_defect_mul_le (A B : Matrix m n 𝕜) (c : ℝ)
    (h : ∀ x, ‖x‖ = 1 → c ≤ ‖A.toEuclideanLin x‖ ^ 2) :
    ((Fintype.card n : ℝ) - B.rank) * c ≤ ‖A - B‖ ^ 2 := by
  obtain ⟨v, hv, hle⟩ := kernel_bound A B
  rw [← Nat.cast_sub B.rank_le_card_width]
  refine le_trans ?_ hle
  simpa using (Finset.sum_le_sum (s := Finset.univ) fun i _ => h (v i) (hv.1 i))

private theorem sum_tail {d : ℕ} (k : ℕ) (f : ℕ → ℝ) :
    ∑ i : Fin d, (if k ≤ i.val then f i else 0) = ∑ i ∈ Finset.Ico k d, f i := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if k ≤ i then f i else 0), ← Finset.sum_filter]
  congr 1
  ext i
  simp [and_comm]

-- Distribute at least d-k units of weight, at most one per index.
-- Thresholding at a k avoids sorting the weights or dividing by a singular value.
private theorem tail_le_weighted {d : ℕ} (k : ℕ) (a : ℕ → ℝ) (w : Fin d → ℝ)
    (ha : Antitone a) (ha0 : 0 ≤ a k) (hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1)
    (hs : ((Finset.Ico k d).card : ℝ) ≤ ∑ i, w i) :
    ∑ i ∈ Finset.Ico k d, a i ≤ ∑ i : Fin d, a i * w i := by
  have h (i : Fin d) : (if k ≤ i.val then a i else 0) + a k * w i ≤
      a i * w i + (if k ≤ i.val then a k else 0) := by
    split_ifs with hi
    · linarith only [mul_nonneg (sub_nonneg.mpr (ha hi)) (sub_nonneg.mpr (hw i).2)]
    · simpa using mul_le_mul_of_nonneg_right (ha (le_of_not_ge hi)) (hw i).1
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hh
  rw [sum_tail k a, sum_tail k (fun _ => a k), Finset.sum_const, nsmul_eq_mul] at hh
  linarith only [hh, mul_le_mul_of_nonneg_left hs ha0]

section Singular

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [FiniteDimensional 𝕜 F]

private theorem norm_in_basis (T : E →ₗ[𝕜] F) {d : ℕ} (hd : finrank 𝕜 E = d) (x : E) :
    let e := T.isSymmetric_adjoint_comp_self.eigenvectorBasis hd
    ‖T x‖ ^ 2 = ∑ i : Fin d, T.singularValues i ^ 2 * ‖⟪x, e i⟫_𝕜‖ ^ 2 := by
  intro e
  have hx (i : Fin d) : ⟪e i, LinearMap.adjoint T (T x)⟫_𝕜 =
      ((T.singularValues i ^ 2 : ℝ) : 𝕜) * ⟪e i, x⟫_𝕜 := by
    rw [LinearMap.adjoint_inner_right, ← LinearMap.adjoint_inner_left,
      ← LinearMap.comp_apply, T.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis hd i,
      inner_smul_left, T.sq_singularValues_fin hd i, RCLike.conj_ofReal]
  rw [norm_sq_eq_re_inner (𝕜 := 𝕜), ← LinearMap.adjoint_inner_right,
    ← e.sum_inner_mul_inner, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hx, mul_left_comm, ← inner_conj_symm (e i) x, RCLike.mul_conj,
    RCLike.re_ofReal_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]

-- Prescribe the approximant on a complete system of right singular vectors.
omit [FiniteDimensional 𝕜 E] in
private theorem truncation_rank {d : ℕ} (T : E →ₗ[𝕜] F)
    (e : OrthonormalBasis (Fin d) 𝕜 E) (k : ℕ) :
    let P := e.toBasis.constr 𝕜 (fun i => if k ≤ i.val then 0 else T (e i))
    finrank 𝕜 (LinearMap.range P) ≤ k := by
  intro P
  let g : Fin k → F := fun j => if h : j.val < d then T (e ⟨j.val, h⟩) else 0
  have h : LinearMap.range P ≤ Submodule.span 𝕜 (Set.range g) := by
    rw [← Submodule.map_top, ← e.toBasis.span_eq, Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    rw [show P (e.toBasis i) = _ from e.toBasis.constr_basis 𝕜 _ i]
    split_ifs with hi
    · exact Submodule.zero_mem _
    · apply Submodule.subset_span
      exact ⟨⟨i.val, lt_of_not_ge hi⟩, by simp [g, i.isLt]⟩
  refine (Submodule.finrank_mono h).trans ?_
  simpa only [Fintype.card_fin] using! (finrank_range_le_card (R := 𝕜) g)

end Singular

/-- Independent lower-bound form of Blum–Hopcroft–Kannan, §3.5,
Theorem 3.6, p. 48. Even with repeated singular values, a rank budget `k`
forces squared error at least the sum of the squared singular values from
index `k` onwards. -/
theorem singular_tail_le_frobenius_sq (A B : Matrix m n 𝕜) (k : ℕ)
    (hk : B.rank ≤ k) :
    ∑ i ∈ Finset.Ico k (Fintype.card n), A.toEuclideanLin.singularValues i ^ 2 ≤
      ‖A - B‖ ^ 2 := by
  obtain ⟨v, hv, hle⟩ := kernel_bound A B
  let T := A.toEuclideanLin
  let e := T.isSymmetric_adjoint_comp_self.eigenvectorBasis finrank_euclideanSpace
  let w (i : Fin (Fintype.card n)) := ∑ j, ‖⟪v j, e i⟫_𝕜‖ ^ 2
  have hw (i) : w i ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨Finset.sum_nonneg fun j _ => sq_nonneg _, ?_⟩
    simpa only [e.norm_eq_one, one_pow] using
      (hv.sum_inner_products_le (e i) (s := Finset.univ))
  have hs : ∑ i, w i = ((Fintype.card n - B.rank : ℕ) : ℝ) := by
    unfold w
    rw [Finset.sum_comm]
    simp [e.sum_sq_norm_inner_left, hv.1]
  refine le_trans ?_ hle
  have expand (x) : ‖A.toEuclideanLin x‖ ^ 2 =
      ∑ i : Fin (Fintype.card n), T.singularValues i ^ 2 * ‖⟪x, e i⟫_𝕜‖ ^ 2 :=
    norm_in_basis T finrank_euclideanSpace x
  simp_rw [expand]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  refine tail_le_weighted k (fun i => T.singularValues i ^ 2) w ?_ (sq_nonneg _) hw ?_
  · exact fun i j hij =>
      pow_le_pow_left₀ (T.singularValues_nonneg j) (T.singularValues_antitone hij) _
  · rw [Nat.card_Ico, hs]
    exact_mod_cast Nat.sub_le_sub_left hk (Fintype.card n)

/-- Independent attainment form of Blum–Hopcroft–Kannan, Lemma 3.5 and
Theorem 3.6, pp. 47–48. A best rank-at-most-`k` approximant exists, with
exact squared error, including for zero and oversized budgets. -/
theorem exists_best_rank_le (A : Matrix m n 𝕜) (k : ℕ) :
    ∃ B : Matrix m n 𝕜, B.rank ≤ k ∧
      ‖A - B‖ ^ 2 = ∑ i ∈ Finset.Ico k (Fintype.card n), A.toEuclideanLin.singularValues i ^ 2 ∧
      ∀ C : Matrix m n 𝕜, C.rank ≤ k → ‖A - B‖ ≤ ‖A - C‖ := by
  classical
  let T := A.toEuclideanLin
  let e := T.isSymmetric_adjoint_comp_self.eigenvectorBasis finrank_euclideanSpace
  let f (i : Fin (Fintype.card n)) := if k ≤ i.val then 0 else T (e i)
  let P := e.toBasis.constr 𝕜 f
  let B := Matrix.toEuclideanLin.symm P
  have hB : B.toEuclideanLin = P := Matrix.toEuclideanLin.apply_symm_apply _
  have hr : B.rank ≤ k := by
    rw [B.rank_eq_finrank_range_toLin (EuclideanSpace.basisFun m 𝕜).toBasis
      (EuclideanSpace.basisFun n 𝕜).toBasis, ← Matrix.toEuclideanLin_eq_toLin_orthonormal, hB]
    exact truncation_rank T e k
  have herr : ‖A - B‖ ^ 2 =
      ∑ i ∈ Finset.Ico k (Fintype.card n), T.singularValues i ^ 2 := by
    have heq : ‖A - B‖ ^ 2 = ∑ i, ‖(A - B).toEuclideanLin (e i)‖ ^ 2 := by
      rw [frame_sum, frobenius_rows]
      simp_rw [e.sum_sq_norm_inner_right]
    rw [heq, ← sum_tail (d := Fintype.card n) k, map_sub, hB]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hp : P (e i) = if k ≤ i.val then 0 else T (e i) := by
      change P (e i) = f i
      rw [← e.coe_toBasis]
      exact e.toBasis.constr_basis 𝕜 f i
    rw [LinearMap.sub_apply, hp]
    change ‖T (e i) - _‖ ^ 2 = _
    split_ifs
    · rw [sub_zero, norm_sq_eq_re_inner (𝕜 := 𝕜), ← LinearMap.adjoint_inner_right,
        ← LinearMap.comp_apply, T.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis
          finrank_euclideanSpace i, inner_smul_right, inner_self_eq_norm_sq_to_K,
        T.sq_singularValues_fin finrank_euclideanSpace i]
      simp [e.norm_eq_one]
    · simp
  refine ⟨B, hr, herr, fun C hc => le_of_sq_le_sq ?_ (norm_nonneg _)⟩
  rw [herr]
  exact singular_tail_le_frobenius_sq A C k hc

end GoldbachCircleToolkit.FrobeniusApproximation
