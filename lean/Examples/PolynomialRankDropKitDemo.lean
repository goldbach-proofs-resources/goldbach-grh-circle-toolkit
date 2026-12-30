import GoldbachCircleToolkit.PolynomialRankDropKit

/-! Applications of rank defects to interpolation and to integer minors. -/

namespace GoldbachCircleToolkit.PolynomialRankDrop

open Polynomial

variable {m n k K : Type*} [Fintype n]

/-- The uniform form of Chen–Ye, Lemma 4.1, after clearing denominators.
The estimate is informative when the sample has more than `d` points. -/
theorem uniformRankDropDemo [Field K] [Fintype m] (M : Matrix m n K[X])
    (s : Finset K) (d b : ℕ) (hdeg : ∀ i j, (M i j).natDegree ≤ d)
    (h : ∀ a ∈ s, (M.map (eval a)).rank ≤ b) :
    (s.card - d) * (M.map (algebraMap K[X] (RatFunc K))).rank ≤ s.card * b := by
  let q := (M.map (algebraMap K[X] (RatFunc K))).rank
  have hsum : s.card * (q - b) ≤ q * d := by
    calc
      _ = ∑ _a ∈ s, (q - b) := by simp
      _ ≤ ∑ a ∈ s, (q - (M.map (eval a)).rank) :=
        Finset.sum_le_sum fun a ha => Nat.sub_le_sub_left (h a ha) _
      _ ≤ q * d := sum_rank_drop_le M s d hdeg
  rw [Nat.mul_sub, Nat.sub_le_iff_le_add, mul_comm q d, add_comm] at hsum
  rw [Nat.sub_mul, Nat.sub_le_iff_le_add]
  exact hsum

/-- After clearing a dyadic denominator, the ambient rank bounds the
power of two forced in every square minor, as in Theorem 2.1 of
*Arithmetic tensor geometry*. -/
theorem dyadicMinorDemo [Fintype k] [DecidableEq k] (A B : Matrix m n ℤ)
    (r : k → m) (c : k → n) (q b : ℕ) :
    (2 : ℤ) ^ ((q + b) * (Fintype.card k - A.rank)) ∣
      ((A + (2 : ℤ) ^ (q + b) • B).submatrix r c).det := by
  rw [pow_mul]
  refine dvd_trans (pow_dvd_pow _
    (Nat.sub_le_sub_left (A.rank_submatrix_le r c) _)) ?_
  apply pow_dvd_det_of_dvd_sub (RingHom.id ℤ) Function.injective_id (A.submatrix r c)
  intro i j
  simp [Matrix.submatrix_apply, Matrix.smul_apply]

end GoldbachCircleToolkit.PolynomialRankDrop
