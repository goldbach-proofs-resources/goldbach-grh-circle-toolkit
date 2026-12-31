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
# The Tribonacci numbers

`tribonacci` is the Tribonacci sequence `0, 0, 1, 1, 2, 4, 7, 13, ...` defined by
`tribonacci (n + 3) = tribonacci (n + 2) + tribonacci (n + 1) + tribonacci n`. The module
proves the four-step identity
`tribonacci (n + 4) = 2 * tribonacci (n + 2) + 2 * tribonacci (n + 1) + tribonacci n`,
the resulting mod-two period four, and the exact pattern `0, 0, 1, 1` according to `n % 4`,
together with the corresponding even and odd characterizations.

*References:*
- [OEIS A000073: Tribonacci numbers](https://oeis.org/A000073)
- [Wikipedia: Tribonacci number](https://en.wikipedia.org/wiki/Tribonacci_number)
-/
namespace GoldbachCircleToolkit.Tribonacci

/-- The Tribonacci numbers: `tribonacci 0 = 0`, `tribonacci 1 = 0`, `tribonacci 2 = 1`, and
`tribonacci (n + 3) = tribonacci (n + 2) + tribonacci (n + 1) + tribonacci n`. -/
def tribonacci : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | n + 3 => tribonacci (n + 2) + tribonacci (n + 1) + tribonacci n

@[simp] theorem tribonacci_zero : tribonacci 0 = 0 := rfl

@[simp] theorem tribonacci_one : tribonacci 1 = 0 := rfl

@[simp] theorem tribonacci_two : tribonacci 2 = 1 := rfl

@[simp] theorem tribonacci_three : tribonacci 3 = 1 := rfl

/-- The Tribonacci recurrence. -/
theorem tribonacci_add_three (n : ℕ) :
    tribonacci (n + 3) = tribonacci (n + 2) + tribonacci (n + 1) + tribonacci n := rfl

/-- Advancing by four terms doubles the previous two terms and keeps the third. -/
theorem tribonacci_add_four (n : ℕ) :
    tribonacci (n + 4) =
      2 * tribonacci (n + 2) + 2 * tribonacci (n + 1) + tribonacci n := by
  rw [show n + 4 = (n + 1) + 3 by omega, tribonacci_add_three, tribonacci_add_three]
  ring

/-- The parity of the Tribonacci numbers has period four. -/
theorem tribonacci_mod_two_period_four (n : ℕ) :
    tribonacci (n + 4) % 2 = tribonacci n % 2 := by
  rw [tribonacci_add_four]
  omega

/-- The Tribonacci numbers have the mod-two pattern `0, 0, 1, 1` with period four. -/
theorem tribonacci_mod_two (n : ℕ) :
    tribonacci n % 2 = if n % 4 < 2 then 0 else 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => norm_num [tribonacci]
    | 1 => norm_num [tribonacci]
    | 2 => norm_num [tribonacci]
    | 3 => norm_num [tribonacci]
    | n + 4 =>
      rw [tribonacci_mod_two_period_four, ih n (by omega)]
      have h : (n + 4) % 4 = n % 4 := by omega
      rw [h]

/-- A Tribonacci number is even exactly when its index is `0` or `1` modulo four. -/
theorem even_tribonacci_iff (n : ℕ) : Even (tribonacci n) ↔ n % 4 < 2 := by
  rw [Nat.even_iff, tribonacci_mod_two]
  by_cases h : n % 4 < 2 <;> simp [h]

/-- A Tribonacci number is odd exactly when its index is `2` or `3` modulo four. -/
theorem odd_tribonacci_iff (n : ℕ) : Odd (tribonacci n) ↔ ¬ n % 4 < 2 := by
  rw [← Nat.not_even_iff_odd, even_tribonacci_iff]

end GoldbachCircleToolkit.Tribonacci
