import GoldbachCircleToolkit.HadamardDeterminantKit

/-! A unit disk bound and a perturbation of a non-principal identity minor. -/

namespace GoldbachCircleToolkit.HadamardDeterminant

open Matrix
open scoped Matrix.Norms.Frobenius

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- Theorem 1 of Browne et al., with the bound written as a natural power. -/
theorem unitDiskDemo (A : Matrix n n 𝕜) (h : ∀ i j, ‖A i j‖ ≤ 1) :
    ‖A.det‖ ≤ Real.sqrt (Fintype.card n) ^ Fintype.card n := by
  have hr (i : n) : Real.sqrt (∑ j, ‖A i j‖ ^ 2) ≤ Real.sqrt (Fintype.card n) := by
    apply Real.sqrt_le_sqrt
    simpa using Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      pow_le_pow_left₀ (norm_nonneg _) (h i j) 2
  refine (norm_det_le_prod_row_norm A).trans ?_
  simpa using (Finset.prod_le_prod₀ (s := Finset.univ)
    (fun i _ => Real.sqrt_nonneg _) (fun i _ => hr i))

/-- The upper bound for a minor of a perturbed identity in the proof of
Theorem 2.1 of *Arithmetic tensor geometry*. -/
theorem identityMinorDemo [DecidableEq m] [Nonempty n] (E : Matrix m m 𝕜)
    (r s : n ↪ m) (ε : ℝ) (hε : 0 ≤ ε) (hE : ‖E‖ ≤ ε * Real.sqrt (Fintype.card m)) :
    ‖(((1 : Matrix m m 𝕜) - E).submatrix r s).det‖ ≤
      (1 + ε * Real.sqrt ((Fintype.card m : ℝ) / Fintype.card n)) ^ Fintype.card n := by
  apply norm_det_submatrix_sub_le _ E r s 1 _ zero_le_one (by positivity)
  · intro i
    simp [Matrix.one_apply, apply_ite norm, ite_pow]
  · have hn : 0 < (Fintype.card n : ℝ) := by exact_mod_cast Fintype.card_pos
    rw [Real.sqrt_div (by positivity), mul_left_comm, mul_div_cancel₀ _
      (Real.sqrt_pos.mpr hn).ne']
    exact hE

end GoldbachCircleToolkit.HadamardDeterminant
