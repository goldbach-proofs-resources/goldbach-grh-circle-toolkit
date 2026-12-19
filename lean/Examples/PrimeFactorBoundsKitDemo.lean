import GoldbachCircleToolkit.PrimeFactorBoundsKit

/-!
# Worked examples for `GoldbachCircleToolkit.PrimeFactorBounds`

Each example specialises one of the five public bounds of the kit to a small integer and checks the
arithmetic of that instance numerically: the primes up to `10`, the prime factors of `30`, the
divisors of `12`, and one value of `Nat.log 2`.
-/

open Finset
open scoped BigOperators

namespace GoldbachCircleToolkit.PrimeFactorBoundsDemo

/-- The primes up to `10` are `2, 3, 5, 7`. -/
theorem primesLE_ten : Nat.primesLE 10 = {2, 3, 5, 7} := by decide

/-- The prime factors of `30` are `2, 3, 5`. -/
theorem primeFactors_thirty : (30 : ℕ).primeFactors = {2, 3, 5} := by
  rw [show (30 : ℕ) = 2 * (3 * 5) by decide, Nat.primeFactors_mul (by decide) (by decide),
    Nat.primeFactors_mul (by decide) (by decide),
    Nat.Prime.primeFactors (by decide : Nat.Prime 2),
    Nat.Prime.primeFactors (by decide : Nat.Prime 3),
    Nat.Prime.primeFactors (by decide : Nat.Prime 5)]
  decide

/-- End to end: the weighted prime harmonic sum up to `10`,
`log 2 / 2 + log 3 / 3 + log 5 / 5 + log 7 / 7`, is at most `2 * log 10`. -/
theorem primeFactorBoundsKitDemo :
    (∑ p ∈ (10 : ℕ).primesLE, Real.log (p : ℝ) / (p : ℝ)) ≤ 2 * Real.log 10 :=
  GoldbachCircleToolkit.PrimeFactorBounds.weighted_harmonic 10 (by norm_num)

/-- `2 ^ ω 30 ≤ 30` from `two_pow_card_le`; numerically `ω 30 = 3`, so the bound is `8 ≤ 30`. -/
theorem twoPowCardLeDemo :
    2 ^ (30 : ℕ).primeFactors.card ≤ 30 ∧ (30 : ℕ).primeFactors = {2, 3, 5} :=
  ⟨GoldbachCircleToolkit.PrimeFactorBounds.two_pow_card_le 30 (by decide), primeFactors_thirty⟩

/-- `Nat.log 2 9 ≤ 4 * log 7` from `log2_le_four_log` at `n = 7`; numerically `Nat.log 2 9 = 3`. -/
theorem log2LeFourLogDemo :
    ((Nat.log 2 9 : ℕ) : ℝ) ≤ 4 * Real.log 7 ∧ Nat.log 2 9 = 3 :=
  ⟨GoldbachCircleToolkit.PrimeFactorBounds.log2_le_four_log 7 (by norm_num), by decide⟩

/-- `log 2 + log 3 + log 5 ≤ log 30` from `sum_log_primeFactors_le`. -/
theorem sumLogPrimeFactorsLeDemo :
    (∑ p ∈ (30 : ℕ).primeFactors, Real.log (p : ℝ)) ≤ Real.log 30 ∧ (30 : ℕ).primeFactors = {2, 3, 5} :=
  ⟨GoldbachCircleToolkit.PrimeFactorBounds.sum_log_primeFactors_le 30, primeFactors_thirty⟩

/-- `d(12) ≤ 2 * √12` from `divisors_card_le_two_sqrt`; numerically `d(12) = 6` and
`2 * √12 ≥ 2 * 3 = 6` because `12 ≥ 9`. -/
theorem divisorsCardLeTwoSqrtDemo :
    ((12 : ℕ).divisors.card : ℝ) ≤ 2 * Real.sqrt 12 ∧ (12 : ℕ).divisors.card = 6 :=
  ⟨GoldbachCircleToolkit.PrimeFactorBounds.divisors_card_le_two_sqrt 12 (by norm_num), by decide⟩

end GoldbachCircleToolkit.PrimeFactorBoundsDemo
