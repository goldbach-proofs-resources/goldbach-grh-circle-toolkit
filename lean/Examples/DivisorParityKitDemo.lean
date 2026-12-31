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

import GoldbachCircleToolkit.DivisorParityKit
import GoldbachCircleToolkit.DivisorsOddCountKit

open Finset

namespace GoldbachCircleToolkitExamples.DivisorParity

open GoldbachCircleToolkit.DivisorParity
open GoldbachCircleToolkit.DivisorsOddCountKit

/-- `36 = 6²`, so `36` has an odd number of divisors. -/
theorem thirtySix_odd_divisors : Odd (Nat.divisors 36).card :=
  (card_divisors_odd_iff (by norm_num)).mpr ⟨6, by norm_num⟩

/-- `36` is a square, so its sum of divisors is odd. -/
theorem thirtySix_odd_sum_divisors :
    Odd (∑ d ∈ Nat.divisors 36, d) :=
  (odd_sum_divisors_iff (by norm_num)).mpr (Or.inl ⟨6, by norm_num⟩)

/-- `2 = 2 * 1²`, so the sum of divisors of `2` is odd. -/
theorem two_odd_sum_divisors :
    Odd (∑ d ∈ Nat.divisors 2, d) :=
  (odd_sum_divisors_iff (by norm_num)).mpr (Or.inr ⟨1, by norm_num⟩)

/-- The criterion fails for `n = 12`: the odd prime `3` occurs in `12` with the odd
exponent `1`, so `σ₁(12) = 28` is even. -/
theorem twelve_sigma_not_odd :
    ¬ Odd (ArithmeticFunction.sigma 1 12) := by
  rw [odd_sigma_one_iff_factorization (by norm_num)]
  intro h
  have h3 := h 3 (by norm_num) (by norm_num)
  norm_num [Nat.factorization] at h3

/-- End-to-end checks of the divisor-count and divisor-sum parity criteria. -/
theorem divisorParityDemo :
    Odd (Nat.divisors 36).card ∧
      Odd (∑ d ∈ Nat.divisors 36, d) ∧
      Odd (∑ d ∈ Nat.divisors 2, d) :=
  ⟨thirtySix_odd_divisors, thirtySix_odd_sum_divisors, two_odd_sum_divisors⟩

end GoldbachCircleToolkitExamples.DivisorParity
