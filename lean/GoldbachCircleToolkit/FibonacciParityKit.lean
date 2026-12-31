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
# Parity of the Fibonacci numbers

The Fibonacci numbers `Nat.fib n` are even exactly when `n` is divisible by three. The key
identity is `Nat.fib (n + 3) = Nat.fib n + 2 * Nat.fib (n + 1)`, which shows that the parity is
unchanged when the index advances by three. Hence `Nat.fib n % 2` is `0, 1, 1` according to
`n % 3`, and strong induction gives the periodic mod-two formula, together with
`Even (Nat.fib n) ↔ 3 ∣ n` and `Odd (Nat.fib n) ↔ ¬ 3 ∣ n`.

*References:*
- [OEIS A000045: Fibonacci numbers](https://oeis.org/A000045)
- [Wikipedia: Fibonacci sequence](https://en.wikipedia.org/wiki/Fibonacci_sequence)
-/
namespace GoldbachCircleToolkit.FibonacciParity

/-- Three steps of the Fibonacci recurrence increase the index by three while doubling a term. -/
theorem fib_add_three (n : ℕ) : Nat.fib (n + 3) = Nat.fib n + 2 * Nat.fib (n + 1) := by
  rw [Nat.fib_add_two, Nat.fib_add_two]
  ring

/-- The parity of the Fibonacci numbers has period three. -/
theorem fib_mod_two_period_three (n : ℕ) : Nat.fib (n + 3) % 2 = Nat.fib n % 2 := by
  rw [fib_add_three]
  omega

/-- The Fibonacci numbers have the mod-two pattern `0, 1, 1` with period three. -/
theorem fib_mod_two (n : ℕ) : Nat.fib n % 2 = if n % 3 = 0 then 0 else 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [Nat.fib]
    | 1 => simp [Nat.fib]
    | 2 => simp [Nat.fib]
    | n + 3 =>
      rw [fib_mod_two_period_three n, ih n (by omega)]
      have h : (n + 3) % 3 = n % 3 := by omega
      rw [h]

/-- A Fibonacci number is even exactly when its index is divisible by three. -/
theorem even_fib_iff (n : ℕ) : Even (Nat.fib n) ↔ 3 ∣ n := by
  rw [Nat.even_iff, fib_mod_two, Nat.dvd_iff_mod_eq_zero]
  by_cases h : n % 3 = 0 <;> simp [h]

/-- A Fibonacci number is odd exactly when its index is not divisible by three. -/
theorem odd_fib_iff (n : ℕ) : Odd (Nat.fib n) ↔ ¬ 3 ∣ n := by
  rw [← Nat.not_even_iff_odd, even_fib_iff]

end GoldbachCircleToolkit.FibonacciParity
