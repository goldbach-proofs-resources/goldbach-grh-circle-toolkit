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
# The Perrin numbers

`perrin` is the Perrin sequence `3, 0, 2, 3, 2, 5, 5, 7, 10, 12, 17, ...` defined by
`perrin (n + 3) = perrin (n + 1) + perrin n`. The module proves the seven-step identity
`perrin (n + 7) = perrin n + 2 * perrin (n + 1) + 2 * perrin (n + 2)`, hence the
parity has period seven, and gives the exact parity pattern: the sequence is even exactly at
indices congruent to 1, 2 or 4 modulo seven, with the corresponding even and odd
characterizations.

*References:*
- [OEIS A001608: Perrin numbers](https://oeis.org/A001608)
- [Wikipedia: Perrin number](https://en.wikipedia.org/wiki/Perrin_number)
-/
namespace GoldbachCircleToolkit.Perrin

/-- The Perrin numbers: `perrin 0 = 3`, `perrin 1 = 0`, `perrin 2 = 2`, and
`perrin (n + 3) = perrin (n + 1) + perrin n`. -/
def perrin : ℕ → ℕ
  | 0 => 3
  | 1 => 0
  | 2 => 2
  | n + 3 => perrin (n + 1) + perrin n

@[simp] theorem perrin_zero : perrin 0 = 3 := rfl

@[simp] theorem perrin_one : perrin 1 = 0 := rfl

@[simp] theorem perrin_two : perrin 2 = 2 := rfl

@[simp] theorem perrin_three : perrin 3 = 3 := by
  norm_num [perrin]

@[simp] theorem perrin_four : perrin 4 = 2 := by
  norm_num [perrin]

@[simp] theorem perrin_five : perrin 5 = 5 := by
  norm_num [perrin]

@[simp] theorem perrin_six : perrin 6 = 5 := by
  norm_num [perrin]

/-- The Perrin recurrence. -/
theorem perrin_add_three (n : ℕ) : perrin (n + 3) = perrin (n + 1) + perrin n := rfl

/-- Advancing seven terms preserves the Perrin number up to twice the next two terms. -/
theorem perrin_add_seven (n : ℕ) :
    perrin (n + 7) = perrin n + 2 * perrin (n + 1) + 2 * perrin (n + 2) := by
  rw [show n + 7 = (n + 4) + 3 by omega, perrin_add_three (n + 4),
    show n + 5 = (n + 2) + 3 by omega, perrin_add_three (n + 2),
    show n + 4 = (n + 1) + 3 by omega, perrin_add_three (n + 1), perrin_add_three n]
  ring

/-- The parity of the Perrin numbers has period seven. -/
theorem perrin_mod_two_period_seven (n : ℕ) : perrin (n + 7) % 2 = perrin n % 2 := by
  rw [perrin_add_seven]
  omega

/-- The Perrin numbers are even exactly for the residues 1, 2 and 4 modulo seven. -/
theorem perrin_mod_two (n : ℕ) :
    perrin n % 2 = if n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 4 then 0 else 1 := by
  have hshift : ∀ q r, perrin (7 * q + r) % 2 = perrin r % 2 := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show 7 * (q + 1) + r = (7 * q + r) + 7 by omega, perrin_mod_two_period_seven]
      exact ih
  have hdecomp : n = 7 * (n / 7) + n % 7 := (Nat.div_add_mod n 7).symm
  rw [hdecomp, hshift]
  have hlt : n % 7 < 7 := Nat.mod_lt n (by norm_num)
  interval_cases n % 7 <;> norm_num [perrin]

/-- A Perrin number is even exactly when its index is congruent to 1, 2 or 4 modulo seven. -/
theorem even_perrin_iff (n : ℕ) :
    Even (perrin n) ↔ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 4 := by
  rw [Nat.even_iff, perrin_mod_two]
  by_cases h : n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 4 <;> simp [h]

/-- A Perrin number is odd exactly when its index is congruent to 0, 3, 5 or 6 modulo seven. -/
theorem odd_perrin_iff (n : ℕ) :
    Odd (perrin n) ↔ n % 7 = 0 ∨ n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6 := by
  rw [← Nat.not_even_iff_odd, even_perrin_iff]
  have hlt : n % 7 < 7 := Nat.mod_lt n (by norm_num)
  omega

end GoldbachCircleToolkit.Perrin
