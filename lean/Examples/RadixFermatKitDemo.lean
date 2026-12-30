import GoldbachCircleToolkit.RadixFermatKit

/-!
Examples by allezgavin with OpenAI Codex, Apache-2.0.
-/

namespace GoldbachCircleToolkit.RadixFermatKit

/-- The two block lists encode 101 and 11. Their difference is 90. -/
theorem mixed_example : ¬ Nat.Prime 91 := by
  apply not_prime (b := 2) (xs := [(2, 0, 1), (3, 2, 1), (10, 1, 1)]) (ys := [(2, 0, 11)])
  decide +kernel

/-- A base sharing a factor with the modulus is allowed. -/
theorem shared_example : ¬ Nat.Prime 21 := by
  apply not_prime (b := 3) (xs := [(10, 0, 2), (10, 1, 0)]) (ys := [])
  decide +kernel

/-- One block advances by 32 squarings after the initial digit. -/
theorem fermat_example : ¬ Nat.Prime (2^32 + 1) := by
  apply not_prime (b := 3) (xs := [(2, 0, 1), (2, 32, 0)]) (ys := [])
  decide +kernel

/-- A composite number can pass a test at one base. -/
theorem inconclusive_example :
    341 = 11 * 31 ∧ rejects 341 2 [(10, 0, 34), (10, 1, 0)] [] = false := by
  decide +kernel

/-- Without the shift, a zero exponent and a base divisible by the prime
    would give unequal residues even at congruent exponents. -/
theorem shift_needed :
    5 ^ 4 % 5 ≠ 5 ^ 0 % 5 ∧ rejects 5 5 [(2, 0, 4)] [] = false := by
  decide +kernel

/-- A mismatch alone proves nothing when the exponents are incongruent. -/
theorem congruence_needed :
    shifted 7 2 [(2, 0, 1)] ≠ shifted 7 2 [] ∧
      rejects 7 2 [(2, 0, 1)] [] = false := by
  decide +kernel

end GoldbachCircleToolkit.RadixFermatKit
