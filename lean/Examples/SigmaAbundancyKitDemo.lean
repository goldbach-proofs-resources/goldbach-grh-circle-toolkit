/-
Copyright (c) 2026 who123again. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GoldbachCircleToolkit.SigmaAbundancyKit

open scoped BigOperators
open SigmaAbundancyKit

namespace GoldbachCircleToolkitExamples

/-- Servais' bound, end to end: the smallest prime factor of a non-deficient number
is at most the number of its distinct prime factors. -/
theorem servaisDemo (n : ℕ) (hn : 0 < n) (hnd : 2 * n ≤ n.divisors.sum id)
    (hne : n.primeFactors.Nonempty) :
    n.primeFactors.min' hne ≤ n.primeFactors.card :=
  min_prime_le_card n hn hnd hne

/-- The abundancy ratio is strictly dominated by the radical product
`prod p / (p - 1)`. -/
theorem abundancyLtRadicalDemo (n : ℕ) (hn : 2 ≤ n) :
    (((n.divisors.sum id : ℕ)) : ℚ) / (n : ℚ)
      < ∏ p ∈ n.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) :=
  h_lt_H n hn

/-- Zelinsky's Theorem 2, end to end: a primitive non-deficient number has a prime
power below `2 * omega n * rad n`. -/
theorem zelinskyTheorem2Demo (n : ℕ) (hn : 0 < n)
    (hnd : 2 * n ≤ n.divisors.sum id)
    (hprim : ∀ d, d ∣ n → d < n → d.divisors.sum id < 2 * d) :
    ∃ p ∈ n.primeFactors,
      p ^ (n.factorization p + 1)
        < 2 * n.primeFactors.card * (∏ q ∈ n.primeFactors, q) :=
  zelinsky_theorem_2 n hn hnd hprim

end GoldbachCircleToolkitExamples
