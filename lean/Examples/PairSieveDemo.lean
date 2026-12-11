import GoldbachCircleToolkit.PairSieve

/-!
# Examples for the two dimensional pair sieve

Three concrete evaluations: the trivial modulus `M = 1`, and the explicit CRT
count of solutions of `u = 0 mod 3`, `u = 10 mod 5` in `{0, ..., 10}` from both
sides.
-/

open Finset
open GoldbachCircleToolkit.SelbergSieve

namespace GoldbachCircleToolkit.PairSieve

/-- For `M = 1` the main term is `n` and the error is `1`. -/
theorem pairZeroModulusDemo (n : ℕ) : pairSiftedSum n 1 ≤ (n : ℝ) + 1 := by
  have h := pair_sift_bound n 1 squarefree_one (Nat.coprime_one_right n)
  simpa [Nat.primeFactors_one, Nat.divisors_one] using h

/-- The solutions of `u = 0 mod 3`, `u = 10 mod 5` in `{0, ..., 10}` are at most
`10/15 + 1`. -/
theorem pairUpperCountDemo :
    ((((range 11).filter (fun u => 3 ∣ u ∧ 5 ∣ (10 - u))).card : ℝ)
      ≤ (10 : ℝ) / ((3 : ℝ) * (5 : ℝ)) + 1) :=
  card_pair_count_le_real 10 3 5 (by norm_num) (by norm_num) (by norm_num)

/-- At least `10/15` of the eleven candidates satisfy both congruences. -/
theorem pairLowerCountDemo :
    ((10 : ℝ) / ((3 : ℝ) * (5 : ℝ))
      ≤ (((range 11).filter (fun u => 3 ∣ u ∧ 5 ∣ (10 - u))).card : ℝ) + 1) :=
  card_pair_count_ge_real 10 3 5 (by norm_num) (by norm_num) (by norm_num)

end GoldbachCircleToolkit.PairSieve
