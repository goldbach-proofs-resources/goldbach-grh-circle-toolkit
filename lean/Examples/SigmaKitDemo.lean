import GoldbachCircleToolkit.SigmaKit

/-!
End-to-end demo for `SigmaKit`: the general lemmas are applied to concrete numbers, so
`σ(12) = 28 = σ(4)·σ(3)`, `σ(2^3) = 15`, and `rad(12) = 6` are all obtained from the main
lemmas `sumDivisors_mul_coprime`, `sumDivisors_prime_pow`, and the definition of `radical`.
-/

namespace GoldbachCircleToolkitExamples.Sigma

open GoldbachCircleToolkit.SigmaKit

/-- `σ(12) = 28 = σ(4)·σ(3)`, `σ(2^3) = 15`, and `rad(12) = 6`. -/
theorem sigmaDemo :
    sumDivisors 12 = 28 ∧
      sumDivisors (4 * 3) = sumDivisors 4 * sumDivisors 3 ∧
      sumDivisors (2 ^ 3) = 15 ∧
      radical 12 = 6 := by
  refine ⟨by decide, sumDivisors_mul_coprime (by decide : Nat.Coprime 4 3), ?_, ?_⟩
  · rw [sumDivisors_prime_pow (by decide : Nat.Prime 2)]
    decide
  · rw [radical, Nat.primeFactors_eq_to_filter_divisors_prime]
    decide

end GoldbachCircleToolkitExamples.Sigma
