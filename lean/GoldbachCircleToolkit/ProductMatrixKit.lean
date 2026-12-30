/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Matrix products indexed by dependent tuples

`product_mul` reduces composition to the factors. The consequences
`surjective_mulVec` and `reindexed_gram` handle rectangular matrices,
including arbitrary relabelings of the product column set.
Refactored from tensor invertibility and orthogonal contraction arguments.
-/

namespace GoldbachCircleToolkit.ProductMatrix

variable {ι : Type*} [Fintype ι] {A B C : ι → Type*} {R : Type*} [CommSemiring R]

/-- Entries are products of the corresponding local entries. -/
def product (L : ∀ i, Matrix (A i) (B i) R) :
    Matrix (∀ i, A i) (∀ i, B i) R :=
  Matrix.of fun x y => ∏ i, L i (x i) (y i)

/-- Transposition exchanges the two families of indices. -/
theorem product_transpose (L : ∀ i, Matrix (A i) (B i) R) :
    (product L).transpose = product (fun i => (L i).transpose) := rfl

variable [DecidableEq ι]

/-- Composition separates along the intermediate coordinates. -/
theorem product_mul [∀ i, Fintype (B i)] (L : ∀ i, Matrix (A i) (B i) R)
    (P : ∀ i, Matrix (B i) (C i) R) :
    product L * product P = product (fun i => L i * P i) := by
  ext x z
  simp only [product,Matrix.mul_apply,Matrix.of_apply,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i (y : B i) => L i (x i) y * P i y (z i))).symm

omit [DecidableEq ι] in
theorem product_scalar [∀ i, DecidableEq (A i)] (d : ι → R) :
    product (fun i => d i • (1 : Matrix (A i) (A i) R)) =
      (∏ i, d i) • (1 : Matrix (∀ i, A i) (∀ i, A i) R) := by
  ext x y
  simp only [product,Matrix.of_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,
    Finset.prod_mul_distrib,Fintype.prod_boole,← funext_iff]

omit [DecidableEq ι] in
theorem product_one [∀ i, DecidableEq (A i)] :
    product (fun i => (1 : Matrix (A i) (A i) R)) = 1 := by
  simpa using (product_scalar (A := A) (fun _ => (1 : R)))

/-- Choosing a right inverse at each coordinate gives a right inverse of the
whole product, with no hypothesis of square shape. -/
theorem surjective_mulVec [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    (L : ∀ i, Matrix (A i) (B i) R) (h : ∀ i, Function.Surjective (L i).mulVec) :
    Function.Surjective (product L).mulVec := by
  classical
  choose P hP using fun i => Matrix.mulVec_surjective_iff_exists_right_inverse.mp (h i)
  apply Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
  refine ⟨product P,?_⟩
  rw [product_mul]
  simp only [hP,product_one]

/-- A square product over a commutative ring also has injective action
as soon as each factor acts surjectively. -/
theorem bijective_mulVec {S : Type*} [CommRing S] [∀ i, Fintype (A i)]
    (L : ∀ i, Matrix (A i) (A i) S) (h : ∀ i, Function.Surjective (L i).mulVec) :
    Function.Bijective (product L).mulVec := by
  classical
  have hs := surjective_mulVec L h
  exact ⟨Matrix.mulVec_injective_of_isUnit (Matrix.mulVec_surjective_iff_isUnit.mp hs),hs⟩

/-- Orthogonal rows of equal squared length in each factor give orthogonal
product rows with the product length factor, in any column order. -/
theorem reindexed_gram [∀ i, DecidableEq (A i)] [∀ i, Fintype (B i)]
    {D : Type*} [Fintype D] (e : D ≃ (∀ i, B i))
    (L : ∀ i, Matrix (A i) (B i) R) (d : ι → R)
    (h : ∀ i, L i * (L i).transpose = d i • (1 : Matrix (A i) (A i) R)) :
    let T := (product L).submatrix id e
    T * T.transpose = (∏ i, d i) • (1 : Matrix (∀ i, A i) (∀ i, A i) R) := by
  intro T
  have he : T * T.transpose = product L * (product L).transpose := by
    ext x z
    exact e.sum_comp (fun y => product L x y * product L z y)
  rw [he,product_transpose,product_mul]
  simp only [h,product_scalar]

end GoldbachCircleToolkit.ProductMatrix
