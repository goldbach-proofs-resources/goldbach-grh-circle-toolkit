import GoldbachCircleToolkit.FrobeniusApproximationKit

/-! Relative identity errors and exact low-rank tolerance tests. -/

namespace GoldbachCircleToolkit.FrobeniusApproximation

open scoped Matrix.Norms.Frobenius

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- The identity-block estimate in the proof of Theorem 2.1 of
*Arithmetic tensor geometry*. The useful regime is `0 ≤ ε < 1`. -/
theorem identityRankDemo (B : Matrix n n 𝕜) (ε : ℝ)
    (h : ‖(1 : Matrix n n 𝕜) - B‖ ^ 2 ≤ ε ^ 2 * Fintype.card n) :
    (1 - ε ^ 2) * Fintype.card n ≤ (B.rank : ℝ) := by
  have hle := rank_defect_mul_le (1 : Matrix n n 𝕜) B 1 fun x hx => by
    rw [show (1 : Matrix n n 𝕜).toEuclideanLin = LinearMap.id from Matrix.toLpLin_one 2,
      LinearMap.id_apply, hx, one_pow]
  rw [mul_one] at hle
  linarith only [hle, h]

/-- Feasibility at a given nonnegative error tolerance reduces to a scalar test. -/
theorem approximationBudgetDemo (A : Matrix m n 𝕜) (k : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    (∃ B : Matrix m n 𝕜, B.rank ≤ k ∧ ‖A - B‖ ≤ ε) ↔
      ∑ i ∈ Finset.Ico k (Fintype.card n), A.toEuclideanLin.singularValues i ^ 2 ≤ ε ^ 2 := by
  constructor
  · rintro ⟨B, hk, h⟩
    exact (singular_tail_le_frobenius_sq A B k hk).trans
      (pow_le_pow_left₀ (norm_nonneg _) h _)
  · intro h
    obtain ⟨B, hk, heq, _⟩ := exists_best_rank_le A k
    exact ⟨B, hk, le_of_sq_le_sq (heq.le.trans h) hε⟩

end GoldbachCircleToolkit.FrobeniusApproximation
