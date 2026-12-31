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
# The Padovan numbers

`padovan` is the Padovan sequence `1, 1, 1, 2, 2, 3, 4, 5, 7, 9, 12, ...` defined by
`padovan (n + 3) = padovan (n + 1) + padovan n`. The module proves the seven-step identity
`padovan (n + 7) = padovan n + 2 * padovan (n + 1) + 2 * padovan (n + 2)`, hence the
parity has period seven, and gives the exact parity pattern: the sequence is even exactly at
indices congruent to 3, 4 or 6 modulo seven, with the corresponding even and odd
characterizations.

*References:*
- [OEIS A000931: Padovan sequence](https://oeis.org/A000931)
- [Wikipedia: Padovan sequence](https://en.wikipedia.org/wiki/Padovan_sequence)
-/
namespace GoldbachCircleToolkit.Padovan

/-- The Padovan numbers: `padovan 0 = padovan 1 = padovan 2 = 1` and
`padovan (n + 3) = padovan (n + 1) + padovan n`. -/
def padovan : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | n + 3 => padovan (n + 1) + padovan n

@[simp] theorem padovan_zero : padovan 0 = 1 := rfl

@[simp] theorem padovan_one : padovan 1 = 1 := rfl

@[simp] theorem padovan_two : padovan 2 = 1 := rfl

/-- The Padovan recurrence. -/
theorem padovan_add_three (n : ℕ) : padovan (n + 3) = padovan (n + 1) + padovan n := rfl

/-- Advancing seven terms preserves the value up to twice the next two terms. -/
theorem padovan_add_seven (n : ℕ) :
    padovan (n + 7) = padovan n + 2 * padovan (n + 1) + 2 * padovan (n + 2) := by
  rw [show n + 7 = (n + 4) + 3 by omega, padovan_add_three (n + 4),
    show n + 5 = (n + 2) + 3 by omega, padovan_add_three (n + 2),
    show n + 4 = (n + 1) + 3 by omega, padovan_add_three (n + 1), padovan_add_three n]
  ring

/-- The parity of the Padovan numbers has period seven. -/
theorem padovan_mod_two_period_seven (n : ℕ) : padovan (n + 7) % 2 = padovan n % 2 := by
  rw [padovan_add_seven]
  omega

/-- The Padovan numbers are even exactly for the residues 3, 4 and 6 modulo seven. -/
theorem padovan_mod_two (n : ℕ) :
    padovan n % 2 =
      if n % 7 = 3 ∨ n % 7 = 4 ∨ n % 7 = 6 then 0 else 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => norm_num [padovan]
    | 1 => norm_num [padovan]
    | 2 => norm_num [padovan]
    | 3 => norm_num [padovan]
    | 4 => norm_num [padovan]
    | 5 => norm_num [padovan]
    | 6 => norm_num [padovan]
    | n + 7 =>
      rw [padovan_mod_two_period_seven, ih n (by omega)]
      have h : (n + 7) % 7 = n % 7 := by omega
      rw [h]

/-- A Padovan number is even exactly at indices congruent to 3, 4 or 6 modulo seven. -/
theorem even_padovan_iff (n : ℕ) :
    Even (padovan n) ↔ n % 7 = 3 ∨ n % 7 = 4 ∨ n % 7 = 6 := by
  rw [Nat.even_iff, padovan_mod_two]
  by_cases h : n % 7 = 3 ∨ n % 7 = 4 ∨ n % 7 = 6 <;> simp [h]

/-- A Padovan number is odd exactly when its index is not congruent to 3, 4 or 6 modulo seven. -/
theorem odd_padovan_iff (n : ℕ) :
    Odd (padovan n) ↔ ¬ (n % 7 = 3 ∨ n % 7 = 4 ∨ n % 7 = 6) := by
  rw [← Nat.not_even_iff_odd, even_padovan_iff]

end GoldbachCircleToolkit.Padovan
