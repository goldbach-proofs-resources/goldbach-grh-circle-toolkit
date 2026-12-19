import GoldbachCircleToolkit.WeightedSquarefreeIntervalKit

open Finset

namespace GoldbachCircleToolkit.WeightedSquarefreeIntervalDemo

/-- Unit prime weights give a bound on the reciprocal sum in a dyadic interval. -/
theorem dyadic_reciprocal_sum (D P : Finset ℕ) {X : ℝ} (hX : 1 < X)
    (prime : ∀ p ∈ P, p.Prime)
    (inside : ∀ d ∈ D, Squarefree d ∧ d.primeFactors ⊆ P ∧ X < (d : ℝ) ∧ (d : ℝ) ≤ X * 2) :
    ∑ d ∈ D, 1 / (d : ℝ) ≤
      4 * Real.log 4 * Real.exp (∑ p ∈ P, 1 / (p : ℝ)) / Real.log X := by
  have bound := WeightedSquarefreeInterval.weighted_squarefree_interval D P (fun _ => 1)
    (R := 2) (H := 1) hX (by norm_num) (by norm_num) prime (by intro p hp; norm_num) inside
  have log_two : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  simpa only [prod_const_one, one_mul, div_self log_two, one_add_one_eq_two, ← mul_assoc,
    show (2 : ℝ) * 2 = 4 by norm_num] using bound

end GoldbachCircleToolkit.WeightedSquarefreeIntervalDemo
