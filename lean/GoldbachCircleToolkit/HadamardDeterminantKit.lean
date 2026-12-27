import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.MeanInequalities

/-!
# Determinants from row norms and squared error budgets

Independently reformulated after P. Browne, R. Egan, F. Hegarty and P. Ó Catháin,
*A Survey of the Hadamard Maximal Determinant Problem*, arXiv:2104.06756v4,
Theorem 1 and its proof, pp. 2–3, and OpenAI, *Arithmetic tensor geometry*,
December 2026, proof of Theorem 2.1, p. 6. We use AM–GM on a positive
semidefinite Gram matrix. No independence or nonsingularity is needed.

Matrix norms use `Matrix.Norms.Frobenius` throughout.
-/

namespace GoldbachCircleToolkit.HadamardDeterminant

open Matrix
open scoped Matrix.Norms.Frobenius ComplexOrder

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

private theorem prod_le_pow {c : ℝ} (x : n → ℝ) (hx : ∀ i, 0 ≤ x i)
    (h : ∑ i, x i ≤ (Fintype.card n : ℝ) * c) :
    ∏ i, x i ≤ c ^ Fintype.card n := by
  cases isEmpty_or_nonempty n with
  | inl _ => simp
  | inr _ =>
    have hn : 0 < (Fintype.card n : ℝ) := by exact_mod_cast Fintype.card_pos
    have hg := Real.geom_mean_le_arith_mean Finset.univ (fun _ : n => 1) x
      (fun _ _ => zero_le_one) (by simpa using hn) (fun i _ => hx i)
    simp only [Real.rpow_one, one_mul, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one] at hg
    have hp := Finset.prod_nonneg (s := Finset.univ) fun i _ => hx i
    have hle := hg.trans ((div_le_iff₀ hn).mpr (by rwa [mul_comm c]))
    simpa only [Real.rpow_inv_natCast_pow hp (Fintype.card_pos (α := n)).ne'] using
      pow_le_pow_left₀ (Real.rpow_nonneg hp _) hle (Fintype.card n)

private theorem frobenius_sq (A : Matrix m n 𝕜) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp only [Real.rpow_two]

variable [DecidableEq n]

/-- RMS form of the determinant bound used on p. 6 of *Arithmetic tensor
geometry*, Theorem 2.1. The budget is given without a denominator, so the
statement includes the empty determinant. Independently stated and proved. -/
theorem norm_det_le_pow_of_frobenius_le (A : Matrix n n 𝕜) (c : ℝ) (hc : 0 ≤ c)
    (h : ‖A‖ ≤ Real.sqrt (Fintype.card n) * c) :
    ‖A.det‖ ≤ c ^ Fintype.card n := by
  have hp := posSemidef_self_mul_conjTranspose A
  let x := hp.1.eigenvalues
  have hd : ‖A.det‖ ^ 2 = ∏ i, x i := by
    have he := congrArg norm hp.1.det_eq_prod_eigenvalues
    rw [det_mul, det_conjTranspose, norm_mul, norm_star, norm_prod] at he
    rw [sq, he]
    exact Finset.prod_congr rfl fun i _ =>
      (RCLike.norm_ofReal _).trans (abs_of_nonneg (hp.eigenvalues_nonneg i))
  have ht : ∑ i, x i = ‖A‖ ^ 2 := by
    have he := congrArg RCLike.re hp.1.trace_eq_sum_eigenvalues
    simp only [trace, diag_apply, map_sum, RCLike.ofReal_re] at he
    rw [frobenius_sq]
    refine he.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [Matrix.mul_apply]
    simp only [conjTranspose_apply, RCLike.star_def, RCLike.mul_conj, map_sum,
      ← RCLike.ofReal_pow, RCLike.ofReal_re]
  apply le_of_sq_le_sq _ (pow_nonneg hc _)
  rw [hd, pow_right_comm]
  apply prod_le_pow x hp.eigenvalues_nonneg
  rw [ht, ← Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (Fintype.card n)), ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h _

/-- Hadamard's row inequality. Independent formulation of the Gram bound
in Browne–Egan–Hegarty–Ó Catháin, arXiv:2104.06756v4, proof of Theorem 1,
pp. 2–3. The rows can have different lengths, including zero. -/
theorem norm_det_le_prod_row_norm (A : Matrix n n 𝕜) :
    ‖A.det‖ ≤ ∏ i, Real.sqrt (∑ j, ‖A i j‖ ^ 2) := by
  let r (i : n) := Real.sqrt (∑ j, ‖A i j‖ ^ 2)
  have hr (i) : 0 ≤ r i := Real.sqrt_nonneg _
  have hr2 (i) : r i ^ 2 = ∑ j, ‖A i j‖ ^ 2 := Real.sq_sqrt (by positivity)
  let N := diagonal (fun i => (r i : 𝕜)⁻¹) * A
  have hrow (i : n) : ∑ j, ‖N i j‖ ^ 2 ≤ 1 := by
    simp only [N, diagonal_mul, norm_mul, norm_inv, RCLike.norm_ofReal,
      abs_of_nonneg (hr _), mul_pow, ← Finset.mul_sum, inv_pow, ← hr2]
    by_cases hi : r i = 0
    · simp [hi]
    · rw [inv_mul_cancel₀ (pow_ne_zero _ hi)]
  have hb : ‖N.det‖ ≤ 1 := by
    have h : ‖N‖ ≤ Real.sqrt (Fintype.card n) * 1 := by
      rw [mul_one]
      apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt (by positivity), frobenius_sq]
      simpa using (Finset.sum_le_sum (s := Finset.univ) fun i _ => hrow i)
    simpa using norm_det_le_pow_of_frobenius_le N 1 zero_le_one h
  have hA : A = diagonal (fun i => (r i : 𝕜)) * N := by
    ext i j
    rw [diagonal_mul, show N i j = _ from diagonal_mul _ _ i j, ← mul_assoc]
    by_cases hi : r i = 0
    · have hz : ‖A i j‖ ^ 2 ≤ 0 ^ 2 := by
        rw [← hi, hr2]
        exact Finset.single_le_sum (f := fun l => ‖A i l‖ ^ 2)
          (fun l _ => sq_nonneg _) (Finset.mem_univ j)
      have h0 : A i j = 0 :=
        norm_eq_zero.mp (le_antisymm (le_of_sq_le_sq hz le_rfl) (norm_nonneg _))
      simp [h0]
    · rw [mul_inv_cancel₀ (by simpa using hi), one_mul]
  calc
    ‖A.det‖ = (∏ i, r i) * ‖N.det‖ := by
      rw [hA, det_mul, det_diagonal, norm_mul, norm_prod]
      simp only [RCLike.norm_ofReal, abs_of_nonneg (hr _)]
    _ ≤ ∏ i, r i := mul_le_of_le_one_right (Finset.prod_nonneg fun i _ => hr i) hb

omit [DecidableEq n] in
private theorem sum_embed_le (e : n ↪ m) (f : m → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ i, f (e i) ≤ ∑ j, f j := by
  rw [← Finset.sum_map Finset.univ e f]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hf i

/-- Independent extension of the minor estimate in the proof of Theorem 2.1
of *Arithmetic tensor geometry*, p. 6. Restrict a matrix of row norms at most
`c` after perturbing it by a matrix of bounded Frobenius norm. The row and
column embeddings are independent. -/
theorem norm_det_submatrix_sub_le {p : Type*} [Fintype p]
    (A E : Matrix m p 𝕜) (r : n ↪ m) (s : n ↪ p)
    (c δ : ℝ) (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (hA : ∀ i, ∑ j, ‖A i j‖ ^ 2 ≤ c ^ 2)
    (hE : ‖E‖ ≤ Real.sqrt (Fintype.card n) * δ) :
    ‖((A - E).submatrix r s).det‖ ≤ (c + δ) ^ Fintype.card n := by
  have hr : ‖A.submatrix r s‖ ≤ Real.sqrt (Fintype.card n) * c := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [frobenius_sq, mul_pow, Real.sq_sqrt (by positivity)]
    have h (i : n) : ∑ j, ‖A (r i) (s j)‖ ^ 2 ≤ c ^ 2 :=
      (sum_embed_le s (fun j => ‖A (r i) j‖ ^ 2) fun _ => sq_nonneg _).trans (hA _)
    simpa using (Finset.sum_le_sum (s := Finset.univ) fun i _ => h i)
  have he : ‖E.submatrix r s‖ ≤ ‖E‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [frobenius_sq, frobenius_sq]
    refine le_trans ?_ (sum_embed_le r (fun i => ∑ j, ‖E i j‖ ^ 2)
      fun i => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    exact Finset.sum_le_sum fun i _ =>
      sum_embed_le s (fun j => ‖E (r i) j‖ ^ 2) fun _ => sq_nonneg _
  apply norm_det_le_pow_of_frobenius_le _ _ (add_nonneg hc hδ)
  rw [mul_add]
  exact (norm_sub_le (A.submatrix r s) (E.submatrix r s)).trans (add_le_add hr (he.trans hE))

end GoldbachCircleToolkit.HadamardDeterminant
