import GoldbachCircleToolkit.HermitianFormKit

/-!
# Examples for HermitianFormKit

Concrete instances on `Fin 2` and `Fin 3`, each calling one theorem of the kit and then
evaluating both sides numerically where they can be evaluated:

* `hermitianFormKitDemo`, `diagonalQuadraticFin2Demo`, `selfQuadraticFin2Demo`: the exact
  diagonal quadratic forms on `Fin 2`.
* `symmetricQuadraticFin2Demo`: the row-sum bound for a symmetric `2 × 2` kernel, where the
  left side evaluates to `6` and the bound is `3 · ∑‖u‖²`.
* `cauchySchwarzFin2Demo`, `matrixDualityFin2Demo`, `finsetDualityFin2Demo`: Cauchy--Schwarz
  and the two duality statements on a scalar matrix, where both sides evaluate.
* `matrixQuadraticNormFin2Demo`: the operator-norm bound for a diagonal matrix, with
  `‖diagonal ![2, 1]‖ ≤ 2` computed from `Matrix.l2_opNorm_diagonal`.
* `hermitianEigenvectorFin2Demo`, `hermitianCommutatorFin2Demo`: exact cancellation along an
  eigenvector of a diagonal Hermitian matrix.
* `skewKernelSquareFin3Demo`: the skew-kernel identity on `Fin 3` over the integers, where
  every hypothesis and both sides are decided.

`hermitian_norm_bound` is not instantiated numerically: its hypothesis is about
`Matrix.IsHermitian.eigenvalues`, whose value at a concrete index depends on the
eigenvector basis produced by the spectral theorem and does not reduce to a numeral.
-/

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace GoldbachCircleToolkit.HermitianFormDemo

/-- The diagonal quadratic form of `diagonal ![3, 2]` at `![I, 1]` is `3 · ‖I‖² + 2 · ‖1‖² = 5`. -/
theorem hermitianFormKitDemo :
    star (![Complex.I, 1] : Fin 2 → ℂ) ⬝ᵥ
      ((Matrix.diagonal (fun s => ((![3, 2] : Fin 2 → ℝ) s : ℂ))) *ᵥ (![Complex.I, 1] : Fin 2 → ℂ)) =
      ((5 : ℝ) : ℂ) := by
  rw [GoldbachCircleToolkit.HermitianForm.complex_diagonal_quadratic]
  norm_num [Fin.sum_univ_two, Complex.norm_I]

/-- The same left side evaluated directly, without the kit:
`conj(I) · (3 · I) + conj(1) · (2 · 1) = 3 + 2`. -/
theorem diagonalQuadraticFin2Demo :
    star (![Complex.I, 1] : Fin 2 → ℂ) ⬝ᵥ
      ((Matrix.diagonal (![3, 2] : Fin 2 → ℂ)) *ᵥ (![Complex.I, 1] : Fin 2 → ℂ)) =
      ((5 : ℝ) : ℂ) := by
  simp [Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two, Complex.conj_I]
  ring_nf
  norm_num [Complex.I_sq]

/-- The self-pairing of `![I, 1]` is `1 + 1 = 2`. -/
theorem selfQuadraticFin2Demo :
    star (![Complex.I, 1] : Fin 2 → ℂ) ⬝ᵥ (![Complex.I, 1] : Fin 2 → ℂ) = ((2 : ℝ) : ℂ) := by
  rw [GoldbachCircleToolkit.HermitianForm.complex_self_quadratic]
  norm_num [Fin.sum_univ_two, Complex.norm_I]

/-- For the symmetric kernel `![![0, 3], ![3, 0]]` the bound is `3 · ∑‖u‖²`, and at
`u = ![1, 1]` the left side is `6`, so the bound is attained. -/
theorem symmetricQuadraticFin2Demo :
    (∀ u : Fin 2 → ℂ, ‖star u ⬝ᵥ ((fun s t => ((![![0, 3], ![3, 0]] : Fin 2 → Fin 2 → ℝ) s t : ℂ)) *ᵥ u)‖ ≤
      (∑ s : Fin 2, ‖u s‖ ^ 2) * 3) ∧
    ‖star (![1, 1] : Fin 2 → ℂ) ⬝ᵥ ((fun s t => ((![![0, 3], ![3, 0]] : Fin 2 → Fin 2 → ℝ) s t : ℂ)) *ᵥ (![1, 1] : Fin 2 → ℂ))‖ = 6 := by
  refine ⟨fun u => ?_, ?_⟩
  · exact (GoldbachCircleToolkit.HermitianForm.real_symmetric_quadratic_upper (![![0, 3], ![3, 0]] : Fin 2 → Fin 2 → ℝ) (by
      intro s t
      fin_cases s <;> fin_cases t <;> norm_num) u).trans_eq (by
      simp [Fin.sum_univ_two]
      ring)
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num

/-- Cauchy--Schwarz on `Fin 2`: `‖star ![I, 1] ⬝ᵥ ![1, 0]‖² = 1` and the bound is `2 · 1 = 2`. -/
theorem cauchySchwarzFin2Demo :
    ‖star (![Complex.I, 1] : Fin 2 → ℂ) ⬝ᵥ (![1, 0] : Fin 2 → ℂ)‖ ^ 2 ≤
      (∑ i : Fin 2, ‖(![Complex.I, 1] : Fin 2 → ℂ) i‖ ^ 2) * ∑ i : Fin 2, ‖(![1, 0] : Fin 2 → ℂ) i‖ ^ 2 ∧
    ‖star (![Complex.I, 1] : Fin 2 → ℂ) ⬝ᵥ (![1, 0] : Fin 2 → ℂ)‖ ^ 2 = 1 ∧
      (∑ i : Fin 2, ‖(![Complex.I, 1] : Fin 2 → ℂ) i‖ ^ 2) * ∑ i : Fin 2, ‖(![1, 0] : Fin 2 → ℂ) i‖ ^ 2 = 2 := by
  refine ⟨GoldbachCircleToolkit.HermitianForm.finite_complex_cauchy_schwarz _ _, ?_, ?_⟩ <;>
  · norm_num [dotProduct, Fin.sum_univ_two, Complex.norm_I, sq]

/-- Finite matrix duality on `Fin 2` for the scalar matrix `diagonal ![2, 2]` with `K = 4`:
both sides equal `4 · ∑‖c‖²`. -/
theorem matrixDualityFin2Demo (c : Fin 2 → ℂ) :
    (∑ i : Fin 2, ‖((Matrix.diagonal (![2, 2] : Fin 2 → ℂ)) *ᵥ c) i‖ ^ 2) ≤ 4 * ∑ j : Fin 2, ‖c j‖ ^ 2 ∧
      (∑ i : Fin 2, ‖((Matrix.diagonal (![2, 2] : Fin 2 → ℂ)) *ᵥ c) i‖ ^ 2) =
        4 * ∑ j : Fin 2, ‖c j‖ ^ 2 := by
  refine ⟨?_, ?_⟩
  · apply GoldbachCircleToolkit.HermitianForm.finite_matrix_duality (Matrix.diagonal (![2, 2] : Fin 2 → ℂ)) 4 (by norm_num)
    intro b
    simp [Matrix.diagonal_conjTranspose, Matrix.mulVec_diagonal, mul_pow]
    linarith
  · simp [Matrix.mulVec_diagonal, mul_pow]
    ring

/-- Finite-set duality on `Fin 2` for the array `A j n = 2` if `j = n` and `0` otherwise, with
`C = 4`: both sides equal `4 · ∑‖a‖²`. -/
theorem finsetDualityFin2Demo (a : Fin 2 → ℂ) :
    (∑ j ∈ (Finset.univ : Finset (Fin 2)), ‖∑ n ∈ (Finset.univ : Finset (Fin 2)), a n * (if j = n then (2 : ℂ) else 0)‖ ^ 2) ≤
      4 * ∑ n ∈ (Finset.univ : Finset (Fin 2)), ‖a n‖ ^ 2 ∧
      (∑ j ∈ (Finset.univ : Finset (Fin 2)), ‖∑ n ∈ (Finset.univ : Finset (Fin 2)), a n * (if j = n then (2 : ℂ) else 0)‖ ^ 2) =
        4 * ∑ n ∈ (Finset.univ : Finset (Fin 2)), ‖a n‖ ^ 2 := by
  refine ⟨?_, ?_⟩
  · apply GoldbachCircleToolkit.HermitianForm.finite_finset_duality Finset.univ Finset.univ (fun j n => if j = n then (2 : ℂ) else 0) (by norm_num)
    intro b
    simp
    linarith
  · simp
    ring

/-- The L2 operator norm of `diagonal ![2, 1]` is at most `2` and the quadratic form at
`![1, 1]` is `2 + 1 = 3`, below the bound `2 · (1 + 1) = 8`. -/
theorem matrixQuadraticNormFin2Demo :
    ‖(Matrix.diagonal (![2, 1] : Fin 2 → ℂ))‖ ≤ 2 ∧
      star (![1, 1] : Fin 2 → ℂ) ⬝ᵥ ((Matrix.diagonal (![2, 1] : Fin 2 → ℂ)) *ᵥ (![1, 1] : Fin 2 → ℂ)) = (3 : ℂ) ∧
      ‖star (![1, 1] : Fin 2 → ℂ) ⬝ᵥ ((Matrix.diagonal (![2, 1] : Fin 2 → ℂ)) *ᵥ (![1, 1] : Fin 2 → ℂ))‖ ≤ 8 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)).mpr ?_
    intro i
    fin_cases i <;> norm_num
  · norm_num [Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two]
  · have h : ‖star (![1, 1] : Fin 2 → ℂ) ⬝ᵥ ((Matrix.diagonal (![2, 1] : Fin 2 → ℂ)) *ᵥ (![1, 1] : Fin 2 → ℂ))‖ ≤
        4 * ∑ i : Fin 2, ‖(![1, 1] : Fin 2 → ℂ) i‖ ^ 2 :=
      GoldbachCircleToolkit.HermitianForm.matrix_quadratic_norm_bound _ 4 (by
        rw [Matrix.l2_opNorm_diagonal]
        refine (pi_norm_le_iff_of_nonneg (show (0 : ℝ) ≤ 4 by norm_num)).mpr ?_
        intro i
        fin_cases i <;> norm_num) _
    exact h.trans_eq (by norm_num [Fin.sum_univ_two])

/-- The real diagonal matrix `diagonal ![1, 2]` is Hermitian with eigenvector `![1, 0]` for the
eigenvalue `1`, so pairing `A *ᵥ v` with it gives `conj (v 0)`; at `v = ![3, 4]` this is `3`. -/
theorem hermitianEigenvectorFin2Demo (v : Fin 2 → ℂ) :
    star (![1, 0] : Fin 2 → ℂ) ⬝ᵥ ((Matrix.diagonal (![1, 2] : Fin 2 → ℂ)) *ᵥ v) =
      (1 : ℂ) * star (![1, 0] : Fin 2 → ℂ) ⬝ᵥ v ∧
    star (![1, 0] : Fin 2 → ℂ) ⬝ᵥ ((Matrix.diagonal (![1, 2] : Fin 2 → ℂ)) *ᵥ (![3, 4] : Fin 2 → ℂ)) = (3 : ℂ) := by
  refine ⟨?_, ?_⟩
  · exact GoldbachCircleToolkit.HermitianForm.hermitian_eigenvector_left (by
      rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
      congr 1
      funext i
      fin_cases i <;> simp) _ 1 (by simp) v
  · norm_num [Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two]

/-- The commutator of `diagonal ![0, 5]` with `diagonal ![1, 2]` annihilates the pairing
with the eigenvector `![1, 0]`. -/
theorem hermitianCommutatorFin2Demo :
    star (![1, 0] : Fin 2 → ℂ) ⬝ᵥ (((Matrix.diagonal (![0, 5] : Fin 2 → ℂ)) * (Matrix.diagonal (![1, 2] : Fin 2 → ℂ)) -
      (Matrix.diagonal (![1, 2] : Fin 2 → ℂ)) * (Matrix.diagonal (![0, 5] : Fin 2 → ℂ))) *ᵥ (![1, 0] : Fin 2 → ℂ)) = 0 :=
  GoldbachCircleToolkit.HermitianForm.hermitian_eigenvector_commutator (by
    rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    fin_cases i <;> simp) _ _ 1 (by simp)

/-- The skew-kernel identity on `Fin 3` over the integers with
`h = ![![0, 2, 2], ![-2, 0, 2], ![-2, -2, 0]]` and `k = ![![0, 1, -1], ![-1, 0, 1], ![1, -1, 0]]`:
every hypothesis is decided, and both sides at `(s, t) = (0, 1)` are `4`. -/
theorem skewKernelSquareFin3Demo :
    (∑ r : Fin 3, (![![0, 2, 2], ![-2, 0, 2], ![-2, -2, 0]] : Fin 3 → Fin 3 → ℤ) r 0 *
      (![![0, 2, 2], ![-2, 0, 2], ![-2, -2, 0]] : Fin 3 → Fin 3 → ℤ) r 1) =
      (if (0 : Fin 3) = 1 then ∑ r : Fin 3, (![![0, 2, 2], ![-2, 0, 2], ![-2, -2, 0]] : Fin 3 → Fin 3 → ℤ) r 0 ^ 2 else 0) +
      (![![0, 2, 2], ![-2, 0, 2], ![-2, -2, 0]] : Fin 3 → Fin 3 → ℤ) 0 1 *
        ((∑ r : Fin 3, (![![0, 1, -1], ![-1, 0, 1], ![1, -1, 0]] : Fin 3 → Fin 3 → ℤ) r 0) -
          ∑ r : Fin 3, (![![0, 1, -1], ![-1, 0, 1], ![1, -1, 0]] : Fin 3 → Fin 3 → ℤ) r 1) +
      2 * (![![0, 2, 2], ![-2, 0, 2], ![-2, -2, 0]] : Fin 3 → Fin 3 → ℤ) 0 1 *
        (![![0, 1, -1], ![-1, 0, 1], ![1, -1, 0]] : Fin 3 → Fin 3 → ℤ) 0 1 ∧
      (∑ r : Fin 3, (![![0, 2, 2], ![-2, 0, 2], ![-2, -2, 0]] : Fin 3 → Fin 3 → ℤ) r 0 *
        (![![0, 2, 2], ![-2, 0, 2], ![-2, -2, 0]] : Fin 3 → Fin 3 → ℤ) r 1) = 4 := by
  refine ⟨GoldbachCircleToolkit.HermitianForm.skew_kernel_square_entry _ _ (by decide) (by decide) (by decide) (by decide) 0 1, ?_⟩
  decide

end GoldbachCircleToolkit.HermitianFormDemo
