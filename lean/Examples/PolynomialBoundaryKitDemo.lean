/-
ZanyDReam with OpenAI Codex. Apache-2.0.

Evaluating the next coefficient even if the nominal top coefficient vanishes.
-/

import GoldbachCircleToolkit.PolynomialBoundaryKit

namespace GoldbachCircleToolkitExamples.PolynomialBoundaryKit

open Polynomial GoldbachCircleToolkit.PolynomialBoundary

/-- The first correction for a product of affine factors, with no division by slopes. -/
theorem affineCorrectionDemo {R ι : Type*} [CommSemiring R] [DecidableEq ι]
    (s : Finset ι) (hs : s.Nonempty) (a b : ι → R) :
    (∏ i ∈ s, (C (a i) + C (b i) * X)).coeff (s.card - 1) =
      ∑ i ∈ s, (∏ j ∈ s.erase i, b j) * a i := by
  have h (i : ι) (_ : i ∈ s) : (C (a i) + C (b i) * X).natDegree ≤ 1 :=
    natDegree_add_le_of_degree_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le)
  simpa [coeff_C_mul_X] using coeff_prod_below_bound s
    (fun i => C (a i) + C (b i) * X) (fun _ => 1) h (by simpa using hs.card_pos)

/-- The weighted top formula permits different exponents and zero multiplicities. -/
theorem weightedFactorsDemo {R ι : Type*} [CommSemiring R]
    (s : Finset ι) (a : ι → R) (d e : ι → ℕ) (hd : ∀ i ∈ s, d i ≠ 0) :
    (∏ i ∈ s, (1 + C (a i) * X ^ d i) ^ e i).coeff (∑ i ∈ s, e i * d i) =
      ∏ i ∈ s, a i ^ e i := by
  rw [coeff_prod_powers_at_bound s (fun i => 1 + C (a i) * X ^ d i) d e (fun i _ =>
    natDegree_add_le_of_degree_le (by simp)
      ((natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _)))]
  refine Finset.prod_congr rfl fun i hi => ?_
  simp [coeff_one, hd i hi]

/-- Two different factors missing their bounds force both boundary coefficients
to vanish. The first correction cannot repair both defects at once. -/
theorem twoShortFactorsDemo {R ι : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → R[X]) (d : ι → ℕ)
    (h : ∀ i ∈ s, (f i).natDegree ≤ d i) (hd : 0 < ∑ i ∈ s, d i)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j)
    (zi : (f i).coeff (d i) = 0) (zj : (f j).coeff (d j) = 0) :
    (∏ k ∈ s, f k).coeff (∑ k ∈ s, d k) = 0 ∧
      (∏ k ∈ s, f k).coeff ((∑ k ∈ s, d k) - 1) = 0 := by
  classical
  rw [coeff_prod_at_bound s f d h, coeff_prod_below_bound s f d h hd]
  refine ⟨Finset.prod_eq_zero hi zi, Finset.sum_eq_zero fun k _ => ?_⟩
  have hz : (∏ l ∈ s.erase k, (f l).coeff (d l)) = 0 := by
    by_cases hk : i = k
    · subst k
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne.symm, hj⟩) zj
    · exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hk, hi⟩) zi
  rw [hz, zero_mul]

end GoldbachCircleToolkitExamples.PolynomialBoundaryKit
