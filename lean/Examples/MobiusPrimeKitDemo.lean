/-
Copyright (c) 2026 Moskaunia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moskaunia
-/
import GoldbachCircleToolkit.MobiusPrimeKit

open GoldbachCircleToolkit.MobiusPrime

namespace GoldbachCircleToolkitExamples

/-- Over a prime modulus the divisor table has two entries, and the divisor sum built from it
gives the two-term form `f 1 - f q`. -/
theorem mobiusPrimeDemo :
    (∀ q : ℕ, q.Prime → q.divisors = ({1, q} : Finset ℕ)) ∧
      (∀ (q : ℕ) (f : ℕ → ℤ), q.Prime →
        ∑ g ∈ q.divisors, (ArithmeticFunction.moebius g : ℤ) * f g = f 1 - f q) :=
  ⟨fun _q hq => prime_divisors_two hq, fun _q f hq => sum_divisors_prime hq f⟩

end GoldbachCircleToolkitExamples
