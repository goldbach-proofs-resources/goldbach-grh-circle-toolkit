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

import GoldbachCircleToolkit.FibonacciParityKit

namespace GoldbachCircleToolkitExamples.FibonacciParity

open GoldbachCircleToolkit.FibonacciParity

/-- The third Fibonacci number is even. -/
theorem fib_three_even : Even (Nat.fib 3) := by
  rw [even_fib_iff]

/-- The fourth Fibonacci number is odd. -/
theorem fib_four_odd : Odd (Nat.fib 4) := by
  rw [odd_fib_iff]
  norm_num

/-- The seventh Fibonacci number is odd modulo two. -/
theorem fib_seven_mod_two : Nat.fib 7 % 2 = 1 := by
  rw [fib_mod_two]
  norm_num

/-- End-to-end demo of the parity and period-three characterizations. -/
theorem fibonacciParityDemo (n : ℕ) :
    (Even (Nat.fib n) ↔ 3 ∣ n) ∧
      (Odd (Nat.fib n) ↔ ¬ 3 ∣ n) ∧
      (Nat.fib n % 2 = if n % 3 = 0 then 0 else 1) :=
  ⟨even_fib_iff n, odd_fib_iff n, fib_mod_two n⟩

end GoldbachCircleToolkitExamples.FibonacciParity
