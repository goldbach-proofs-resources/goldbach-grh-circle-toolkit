/-
Copyright 2026 The GoldbachCircleToolkit Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Mathlib

/-!
# The number of divisors is odd exactly for squares

For a positive integer `n`, the number of divisors `#n.divisors` is odd if and only if `n` is a
perfect square.  The proof uses Mathlib's `Nat.card_divisors` (the divisor count is the product of
`n.factorization p + 1` over the prime factors) and `Nat.isSquare_iff_even_factorization` (a
number is a square exactly when all prime exponents are even).

*References:*
- [Wikipedia: Divisor function](https://en.wikipedia.org/wiki/Divisor_function)
-/

namespace GoldbachCircleToolkit.DivisorsOddCountKit

/-- A product of natural numbers is odd iff every factor is odd.  This is the arbitrary-index
version of `GoldbachCircleToolkit.EulerFormKit.odd_prod_iff` (stated there for `Finset ℕ`). -/
theorem prod_odd_iff {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    Odd (∏ i ∈ s, f i) ↔ ∀ i ∈ s, Odd (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Nat.odd_mul, Finset.forall_mem_insert, ih]

/-- `e + 1` is odd exactly when `e` is even. -/
theorem odd_add_one_iff {e : ℕ} : Odd (e + 1) ↔ Even e := by
  constructor
  · rintro ⟨k, hk⟩; exact ⟨k, by omega⟩
  · rintro ⟨k, hk⟩; exact ⟨k, by omega⟩

/-- The number of divisors of a positive integer is odd iff the integer is a square. -/
theorem card_divisors_odd_iff {n : ℕ} (hn : n ≠ 0) :
    Odd n.divisors.card ↔ IsSquare n := by
  rw [Nat.card_divisors hn, Nat.isSquare_iff_even_factorization, prod_odd_iff]
  constructor
  · intro h p hp
    by_cases hmem : p ∈ n.primeFactors
    · have := h p hmem
      rwa [odd_add_one_iff] at this
    · have hndvd : ¬ p ∣ n := by
        intro hdvd
        exact hmem (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hn⟩)
      have h0 : n.factorization p = 0 := by
        by_contra h
        exact hndvd (Nat.dvd_of_factorization_pos h)
      simp [h0]
  · intro h p hp
    rw [odd_add_one_iff]
    exact h p (Nat.prime_of_mem_primeFactors hp)

end GoldbachCircleToolkit.DivisorsOddCountKit
