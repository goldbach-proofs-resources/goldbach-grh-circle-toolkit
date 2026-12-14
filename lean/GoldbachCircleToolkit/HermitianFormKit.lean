import Mathlib

/-!
# Norm bounds for Hermitian and symmetric forms given by a finite complex matrix

Finite-index identities and estimates for the sesquilinear form
`u ↦ star u ⬝ᵥ (A *ᵥ u)` of a complex matrix `A` over an arbitrary `Fintype`:

1. `complex_self_quadratic`, `complex_diagonal_quadratic`: exact diagonal quadratic forms.
2. `real_symmetric_quadratic_upper`: row-sum bound for a real symmetric kernel.
3. `finite_complex_cauchy_schwarz`: Cauchy--Schwarz for `star u ⬝ᵥ v` in sum form.
4. `finite_matrix_duality` (matrix form) and `finite_finset_duality` (finite-set form):
   an `ℓ²` bound for every row functional of `F` yields the same bound for `F`.
5. `hermitian_norm_bound`: the L2 operator norm of a Hermitian matrix is at most the
   largest modulus of its eigenvalues.
6. `matrix_quadratic_norm_bound`: the quadratic form is bounded by the L2 operator norm.
7. `hermitian_eigenvector_left`, `hermitian_eigenvector_commutator`: exact cancellations
   along an eigenvector of a Hermitian matrix.
8. `skew_kernel_square_entry`: the algebraic square identity of a skew kernel.

Throughout, the norm of a matrix is the L2 operator norm of the scoped
`Matrix.Norms.L2Operator` namespace (`Matrix.instL2OpNormedAddCommGroup`).

Attribution. Items 1, 2, 3, 4 (matrix form), 5, 6, 7, 8 are adapted from the repository
CGAndGameEngineLearner/goldbach-proofs, commit 1e0dc60e, Apache-2.0, file
lean/Conjectures/Goldbach/CosetBlockModelL1.lean, whose header reads:
The general finite estimates below are from DFQDZZ, goldbach-proofs PR #316,
revision e4ab24712555ae8c2c926adf19d368a9fb392c35 (Apache-2.0).
Upstream modules there: SymmetricQuadraticBound (2), KernelEigenvalueBound (1),
HermitianNormBound (5, 6), FiniteMatrixDuality (3, 4 matrix form),
HermitianEigenvector (7), SkewKernelSquare (8). Item 4 (finite-set form) with its helper
`norm_sum_mul_sq_le` is adapted from lean/Conjectures/Goldbach/BlueKloostermanModulationV2/Pack14.lean
of the same repository, whose header reads: Machine-merged proof bundle for task
L-goldbach-blue-kloosterman-modulation-v2 (file 14 of 64). Contains source files adapted
from the repository github.com/Galuisss/erdos-287-lean at commit
5c8d4de04cfcc78f4fe458a526186930c3f3a6ef, licensed under the Apache License, Version 2.0.
Third-party copyright notices of the segments in this file:
  Copyright 2026 UyNewNas. Licensed under Apache-2.0; see LICENSE in this directory.
Source segment there: Erdos287/HolomorphicSieve/FiniteDuality.lean. Statements and proofs
are those of upstream; changes are the namespace, the module header, documentation, and
the name `finite_finset_duality` for the finite-set form (upstream reuses the name
finite_matrix_duality for it).

Related results in this toolkit: `GoldbachCircleToolkit.SwappedSquareAndCRT3.am_gm_factorized_bound`
(single-sum weighted AM-GM, the inequality behind the averaging step of item 2) and
`GoldbachCircleToolkit.BalancedMinorArcGram.bilinear_form_le_l2_mul_frobenius`
(Frobenius-type bound for a general complex bilinear form; item 2 is sharper for a
symmetric real kernel).
-/
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace GoldbachCircleToolkit.HermitianForm

/-! ## The algebraic square identity of a skew kernel -/

section SkewKernelSquare

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]

/-- Cancellation underlying the square of a skew-symmetric kernel with vanishing
diagonal: the `(s, t)` entry of `hᵀ * h` is the row sum of squares on the diagonal
and an explicit two-term correction off the diagonal.

Relation to existing results: `GoldbachCircleToolkit.DigitGateMomentsKit.FiberPairs.sum_translation_pairs`
is the different identity `∑_a ∑_x f x f (x + a) = (∑ f)²` on a group. -/
theorem skew_kernel_square_entry (h k : ι → ι → R)
    (hdiag : ∀ i, h i i = 0) (kdiag : ∀ i, k i i = 0)
    (kskew : ∀ i j, k i j = -k j i)
    (htriple : ∀ r s t, r ≠ s → r ≠ t → s ≠ t →
      h r s * h r t = h s t * (k r s - k r t)) (s t : ι) :
    (∑ r, h r s * h r t) =
      (if s = t then ∑ r, h r s ^ 2 else 0) +
        h s t * ((∑ r, k r s) - ∑ r, k r t) + 2 * h s t * k s t := by
  by_cases hst : s = t
  · subst t
    simp [hdiag, sq]
  · have he (r : ι) : h r s * h r t = h s t * (k r s - k r t) +
        (if r = s then h s t * k s t else 0) +
        (if r = t then h s t * k s t else 0) := by
      by_cases hrs : r = s
      · subst r
        simp [hdiag, kdiag, hst]
      · by_cases hrt : r = t
        · subst r
          rw [hdiag, kdiag, kskew t s]
          simp only [hrs, ↓reduceIte]
          ring
        · simp only [hrs, hrt, ↓reduceIte, add_zero]
          exact htriple r s t hrs hrt hst
    simp_rw [he]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [hst, ↓reduceIte, zero_add, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring

end SkewKernelSquare

/-! ## Exact diagonal quadratic forms -/

section Diagonal

variable {ι : Type*} [Fintype ι]

/-- The quadratic form of the identity in sum form.  Unrelated in content to
`GoldbachCircleToolkit.SwappedSquareAndCRT3.swapped_square_factorization`, which factors a
weighted double sum of squared norms; only the shape `star · ‖·‖ ^ 2` is shared. -/
theorem complex_self_quadratic (u : ι → ℂ) :
    star u ⬝ᵥ u = ((∑ s, ‖u s‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
  apply Finset.sum_congr rfl
  intro s _
  simpa only [Complex.star_def] using Complex.conj_mul' (u s)

variable [DecidableEq ι]

/-- The quadratic form of a real diagonal matrix in sum form. -/
theorem complex_diagonal_quadratic (d : ι → ℝ) (u : ι → ℂ) :
    star u ⬝ᵥ ((Matrix.diagonal (fun s => (d s : ℂ))) *ᵥ u) =
      ((∑ s, d s * ‖u s‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.mulVec_diagonal, dotProduct, Pi.star_apply, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_pow]
  apply Finset.sum_congr rfl
  intro s _
  rw [show star (u s) * ((d s : ℂ) * u s) = (d s : ℂ) * (star (u s) * u s) by ring,
    Complex.star_def, Complex.conj_mul']

end Diagonal

/-! ## Row-sum bound for a real symmetric kernel -/

section SymmetricQuadratic

variable {ι : Type*} [Fintype ι]

/-- For a real symmetric kernel `v` the quadratic form of `v` as a complex matrix is
bounded by the squared `ℓ²` norm of `u` times the total mass of `v` (the proof
averages the two AM-GM halves and uses `v s t = v t s`).

Relation to existing results.  `GoldbachCircleToolkit.SwappedSquareAndCRT3.am_gm_factorized_bound`
is the single-sum AM-GM step; here symmetry is what turns the two halves into one row sum.
`GoldbachCircleToolkit.CrossSchurKit.cross_nonneg` is the same symmetrisation for a
nonnegative symmetric majorant, and `cross_gram` there bounds an energy by an entrywise
bound on the Gram matrix (a different hypothesis from a row sum).
`GoldbachCircleToolkit.BalancedMinorArcGram.bilinear_form_le_l2_mul_frobenius` bounds the same
double sum by the Frobenius norm of the kernel without symmetry. -/
theorem real_symmetric_quadratic_upper (v : ι → ι → ℝ)
    (hv : ∀ s t, v s t = v t s) (u : ι → ℂ) :
    ‖star u ⬝ᵥ ((fun s t => (v s t : ℂ)) *ᵥ u)‖ ≤
      ∑ s, ‖u s‖ ^ 2 * ∑ t, |v s t| := by
  have he : star u ⬝ᵥ ((fun s t => (v s t : ℂ)) *ᵥ u) =
      ∑ s, ∑ t, star (u s) * (v s t : ℂ) * u t := by
    simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc]
  have hswap : (∑ s, ∑ t, |v s t| * ‖u t‖ ^ 2) =
      ∑ s, ∑ t, |v s t| * ‖u s‖ ^ 2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro t _
    rw [hv t s]
  have hfactor : (∑ s, ∑ t, |v s t| * ‖u s‖ ^ 2) =
      ∑ s, ‖u s‖ ^ 2 * ∑ t, |v s t| := by
    apply Finset.sum_congr rfl
    intro s _
    rw [← Finset.sum_mul, mul_comm]
  have havg : (∑ s, ∑ t, |v s t| * (‖u s‖ ^ 2 + ‖u t‖ ^ 2) / 2) =
      ∑ s, ‖u s‖ ^ 2 * ∑ t, |v s t| := by
    simp_rw [mul_add, add_div, Finset.sum_add_distrib, ← Finset.sum_div]
    rw [hswap]
    rw [hfactor]
    ring
  rw [he]
  calc
    _ ≤ ∑ s, ‖∑ t, star (u s) * (v s t : ℂ) * u t‖ := norm_sum_le _ _
    _ ≤ ∑ s, ∑ t, ‖star (u s) * (v s t : ℂ) * u t‖ :=
      Finset.sum_le_sum (fun s _ => norm_sum_le _ _)
    _ = ∑ s, ∑ t, |v s t| * ‖u s‖ * ‖u t‖ := by
      simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro t _
      ring
    _ ≤ ∑ s, ∑ t, |v s t| * (‖u s‖ ^ 2 + ‖u t‖ ^ 2) / 2 := by
      apply Finset.sum_le_sum
      intro s _
      apply Finset.sum_le_sum
      intro t _
      have hh := mul_le_mul_of_nonneg_left (sq_nonneg (‖u s‖ - ‖u t‖)) (abs_nonneg (v s t))
      nlinarith
    _ = _ := havg

end SymmetricQuadratic

/-! ## Cauchy--Schwarz in sum form and finite duality -/

section Duality

variable {ι : Type*} [Fintype ι]

/-- Cauchy--Schwarz for the `star`-dot product over a finite type, with both sides
written as sums of squared norms.  `GoldbachCircleToolkit.uncentered_crossModulus_cauchy_schwarz`
is the same inequality with a Gram double sum on the right for a two-level sum, and
`GoldbachCircleToolkit.CrossSchurKit.cross_gram` bounds an energy by a Gram majorant;
neither is the plain two-vector statement. -/
theorem finite_complex_cauchy_schwarz (u v : ι → ℂ) :
    ‖star u ⬝ᵥ v‖ ^ 2 ≤ (∑ i, ‖u i‖ ^ 2) * ∑ i, ‖v i‖ ^ 2 := by
  let U : EuclideanSpace ℂ ι := (EuclideanSpace.equiv ι ℂ).symm u
  let V : EuclideanSpace ℂ ι := (EuclideanSpace.equiv ι ℂ).symm v
  have hi : inner ℂ U V = star u ⬝ᵥ v := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    exact dotProduct_comm _ _
  have hh := pow_le_pow_left₀ (norm_nonneg (inner ℂ U V)) (norm_inner_le_norm U V) 2
  rw [hi, mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hh
  exact hh

/-- Finite duality for a complex matrix: if the adjoint `Fᴴ` has `ℓ²` operator norm
at most `√K`, then so does `F`.  The conclusion has the shape of the large-sieve
bounds `GoldbachCircleToolkit.RepeatedFrequencyParseval.integral_sq_le_multiplicity`,
`GoldbachCircleToolkit.CyclicDftMask.parseval` and
`GoldbachCircleToolkit.HaarFrequencyFiber.set_energy_le_of_multiplicity`, which prove it for
specific phase families from Parseval; here it is derived from an abstract bound on the adjoint. -/
theorem finite_matrix_duality {κ : Type*} [Fintype κ]
    (F : Matrix ι κ ℂ) (K : ℝ) (hK : 0 ≤ K)
    (hdual : ∀ b : ι → ℂ, (∑ j, ‖(Fᴴ *ᵥ b) j‖ ^ 2) ≤ K * ∑ i, ‖b i‖ ^ 2)
    (c : κ → ℂ) :
    (∑ i, ‖(F *ᵥ c) i‖ ^ 2) ≤ K * ∑ j, ‖c j‖ ^ 2 := by
  let b := F *ᵥ c
  have hE : 0 ≤ ∑ i, ‖b i‖ ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hC : 0 ≤ ∑ j, ‖c j‖ ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg _)
  by_cases hzero : (∑ i, ‖b i‖ ^ 2) = 0
  · change (∑ i, ‖b i‖ ^ 2) ≤ _
    rw [hzero]
    exact mul_nonneg hK hC
  have hEpos : 0 < ∑ i, ‖b i‖ ^ 2 := lt_of_le_of_ne hE (Ne.symm hzero)
  have hid : star (Fᴴ *ᵥ b) ⬝ᵥ c = star b ⬝ᵥ b := by
    rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec]
  have hcauchy := finite_complex_cauchy_schwarz (Fᴴ *ᵥ b) c
  rw [hid, complex_self_quadratic, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hE] at hcauchy
  have hmul := mul_le_mul_of_nonneg_right (hdual b) hC
  change (∑ i, ‖b i‖ ^ 2) ≤ _
  have hh : (∑ i, ‖b i‖ ^ 2) * (∑ i, ‖b i‖ ^ 2) ≤
      (K * ∑ j, ‖c j‖ ^ 2) * (∑ i, ‖b i‖ ^ 2) := by nlinarith
  exact (mul_le_mul_iff_left₀ hEpos).mp hh

/-- Cauchy--Schwarz for a finite sum of products in squared form.  The closest result on
main, `GoldbachCircleToolkit.RamareParity.cofactor_cauchy_schwarz_unit`, bounds `‖∑ c q * S q‖²`
by `|Q| · ∑‖S‖²` under `‖c‖ ≤ 1`; here both `ℓ²` norms appear on the right with no
hypothesis, and `GoldbachCircleToolkit.SignedFoldedLagsKit.SparseRows.sq_norm_sum_le_card_mul_sum_sq_norm`
is the unweighted version `‖∑ z‖² ≤ |s| ∑‖z‖²`. -/
theorem norm_sum_mul_sq_le {κ : Type*} (I : Finset κ) (a c : κ → ℂ) :
    ‖∑ n ∈ I, a n * c n‖ ^ 2 ≤ (∑ n ∈ I, ‖a n‖ ^ 2) * ∑ n ∈ I, ‖c n‖ ^ 2 := by
  calc
    _ ≤ (∑ n ∈ I, ‖a n‖ * ‖c n‖) ^ 2 := by
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      simpa only [norm_mul] using norm_sum_le I (fun n => a n * c n)
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq I (fun n => ‖a n‖) (fun n => ‖c n‖)

open scoped ComplexConjugate in
/-- Finite duality over finite index sets (no `Fintype` needed): if every functional
`b ↦ ∑_j b j * A j n` of the rows `A j` has `ℓ²` norm at most `√C`, then the column
functionals `a ↦ ∑_n a n * A j n` have `ℓ²` norm at most `√C` too.

`GoldbachCircleToolkit.LargeValuesRankinSieve.boas_bellman_bessel_sq` has this conclusion
under a row-sum bound on the Gram matrix, not an `ℓ²` bound on the adjoint; the matrix form
`finite_matrix_duality` above is the same statement for a `Fintype`-indexed matrix, with a
different proof. -/
theorem finite_finset_duality {κ ν : Type*} (I : Finset ν) (J : Finset κ)
    (A : κ → ν → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ b : κ → ℂ, (∑ n ∈ I, ‖∑ j ∈ J, b j * A j n‖ ^ 2) ≤
      C * ∑ j ∈ J, ‖b j‖ ^ 2) (a : ν → ℂ) :
    (∑ j ∈ J, ‖∑ n ∈ I, a n * A j n‖ ^ 2) ≤ C * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  let S : κ → ℂ := fun j => ∑ n ∈ I, a n * A j n
  let b : κ → ℂ := fun j => conj (S j)
  let d : ν → ℂ := fun n => ∑ j ∈ J, b j * A j n
  let s : ℝ := ∑ j ∈ J, ‖S j‖ ^ 2
  have hs : 0 ≤ s := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hb : (∑ j ∈ J, ‖b j‖ ^ 2) = s := by simp only [b, Complex.norm_conj, s]
  have hid : ∑ n ∈ I, a n * d n = (s : ℂ) := by
    simp only [d, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ = ∑ j ∈ J, S j * conj (S j) := by
        apply Finset.sum_congr rfl
        intro j hj
        change (∑ n ∈ I, a n * (b j * A j n)) =
          (∑ n ∈ I, a n * A j n) * conj (S j)
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro n hn
        dsimp only [b]
        ring
      _ = _ := by simp only [Complex.mul_conj', s, Complex.ofReal_sum, Complex.ofReal_pow]
  have hcs := norm_sum_mul_sq_le I a d
  rw [hid, Complex.norm_of_nonneg hs] at hcs
  have hd : (∑ n ∈ I, ‖d n‖ ^ 2) ≤ C * s := by simpa only [d, hb] using hbound b
  have hmul := hcs.trans (mul_le_mul_of_nonneg_left hd
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  change s ≤ _
  by_cases hz : s = 0
  · rw [hz] at hd ⊢
    exact mul_nonneg hC (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  · have hspos := lt_of_le_of_ne hs (Ne.symm hz)
    apply (mul_le_mul_iff_left₀ hspos).mp
    nlinarith [hmul]

end Duality

/-! ## Hermitian matrices: eigenvector cancellation and operator norm -/

section Hermitian

variable {ι : Type*} [Fintype ι]

/-- If `u` is an eigenvector of a Hermitian matrix `A` for a real eigenvalue `μ`, then pairing
`A *ᵥ v` with `u` is `μ` times pairing `v` with `u`: `u` is also an eigenvector of the adjoint
form. -/
theorem hermitian_eigenvector_left {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (u : ι → ℂ) (μ : ℝ) (heig : A *ᵥ u = (μ : ℂ) • u) (v : ι → ℂ) :
    star u ⬝ᵥ (A *ᵥ v) = (μ : ℂ) * (star u ⬝ᵥ v) := by
  have h := hA.star_dotProduct_mulVec_comm u v
  rw [heig, dotProduct_smul] at h
  apply star_injective
  rw [h]
  simp [dotProduct, mul_comm]

/-- The commutator `D * A - A * D` with a Hermitian matrix annihilates the pairing
with any of its eigenvectors. -/
theorem hermitian_eigenvector_commutator {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (D : Matrix ι ι ℂ) (u : ι → ℂ) (μ : ℝ) (heig : A *ᵥ u = (μ : ℂ) • u) :
    star u ⬝ᵥ ((D * A - A * D) *ᵥ u) = 0 := by
  rw [sub_mulVec, dotProduct_sub, ← mulVec_mulVec, ← mulVec_mulVec,
    heig, mulVec_smul, dotProduct_smul, hermitian_eigenvector_left hA u μ heig]
  simp only [smul_eq_mul, sub_self]

variable [DecidableEq ι]

/-- The L2 operator norm of a Hermitian matrix is at most the largest modulus of its
eigenvalues. -/
theorem hermitian_norm_bound {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (B : ℝ) (hB : 0 ≤ B) (heig : ∀ i, |hA.eigenvalues i| ≤ B) : ‖A‖ ≤ B := by
  rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg hB).mpr
  intro i
  simpa only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, Complex.norm_real,
    Real.norm_eq_abs] using heig i

/-- The quadratic form of a matrix is bounded by its L2 operator norm times the squared
`ℓ²` norm of the vector.  `GoldbachCircleToolkit.DIProposition3.norm_quadraticForm_le_card_mul_energy`
and `norm_quadraticForm_le_l1_sq` in the same module bound a quadratic form by a pointwise
kernel bound instead of the operator norm. -/
theorem matrix_quadratic_norm_bound (A : Matrix ι ι ℂ) (B : ℝ)
    (hB : ‖A‖ ≤ B) (u : ι → ℂ) :
    ‖star u ⬝ᵥ (A *ᵥ u)‖ ≤ B * ∑ i, ‖u i‖ ^ 2 := by
  let v : EuclideanSpace ℂ ι := (EuclideanSpace.equiv ι ℂ).symm u
  let w : EuclideanSpace ℂ ι := (EuclideanSpace.equiv ι ℂ).symm (A *ᵥ u)
  have hinner : inner ℂ v w = star u ⬝ᵥ (A *ᵥ u) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    exact dotProduct_comm _ _
  have hv : ‖v‖ ^ 2 = ∑ i, ‖u i‖ ^ 2 := EuclideanSpace.norm_sq_eq v
  have hw : ‖w‖ ≤ B * ‖v‖ := (Matrix.l2_opNorm_mulVec A v).trans
    (mul_le_mul_of_nonneg_right hB (norm_nonneg v))
  rw [← hinner]
  calc
    _ ≤ ‖v‖ * ‖w‖ := norm_inner_le_norm _ _
    _ ≤ ‖v‖ * (B * ‖v‖) := mul_le_mul_of_nonneg_left hw (norm_nonneg v)
    _ = B * ∑ i, ‖u i‖ ^ 2 := by rw [← hv]; ring

end Hermitian

end GoldbachCircleToolkit.HermitianForm
