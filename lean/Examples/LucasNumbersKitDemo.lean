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

import GoldbachCircleToolkit.LucasNumbersKit

open Finset

namespace GoldbachCircleToolkitExamples.LucasNumbers

open GoldbachCircleToolkit.LucasNumbers

/-- The Lucas–Fibonacci relation at `n = 10`. -/
theorem lucas_add_fib_ten : lucas 10 + Nat.fib 10 = 2 * Nat.fib 11 :=
  lucas_add_fib 10

/-- The product identity at `n = 10`: `L₁₀ * F₁₀ = F₂₀`. -/
theorem lucas_mul_fib_ten : lucas 10 * Nat.fib 10 = Nat.fib 20 :=
  lucas_mul_fib 10

/-- The sum of the first ten Lucas numbers. -/
theorem sum_lucas_ten :
    (∑ k ∈ Finset.range 10, lucas k) = lucas 11 - 1 :=
  sum_lucas_range 10

/-- The norm identity at `n = 10`: `L₁₀ ^ 2 - 5 * F₁₀ ^ 2 = 4`. -/
theorem lucas_ten_norm :
    (lucas 10 : ℤ) ^ 2 - 5 * (Nat.fib 10 : ℤ) ^ 2 = 4 := by
  simpa using lucas_sq_sub_five_mul_fib_sq 10

end GoldbachCircleToolkitExamples.LucasNumbers
