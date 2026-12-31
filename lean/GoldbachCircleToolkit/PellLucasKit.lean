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

import GoldbachCircleToolkit.PellNumbersKit
import Mathlib

/-!
# Pell-Lucas numbers

`pellLucas` is the companion Pell sequence `2, 2, 6, 14, 34, 82, ...` defined by
`pellLucas (n + 2) = 2 * pellLucas (n + 1) + pellLucas n`. The module proves that every
Pell-Lucas number is even and that `pellLucas n = 2 * (pell (n + 1) - pell n)`. Using the
Pell Cassini identity this yields the norm identity
`pellLucas n ^ 2 - 8 * pell n ^ 2 = 4 * (-1) ^ n`.

*References:*
- [OEIS A002203: Companion Pell numbers](https://oeis.org/A002203)
- [Wikipedia: Pell number](https://en.wikipedia.org/wiki/Pell_number)
-/
namespace GoldbachCircleToolkit.PellLucas

open GoldbachCircleToolkit.PellNumbers

/-- The Pell-Lucas numbers: `pellLucas 0 = 2`, `pellLucas 1 = 2`, and
`pellLucas (n + 2) = 2 * pellLucas (n + 1) + pellLucas n`. -/
def pellLucas : ℕ → ℕ
  | 0 => 2
  | 1 => 2
  | n + 2 => 2 * pellLucas (n + 1) + pellLucas n

@[simp] theorem pellLucas_zero : pellLucas 0 = 2 := rfl

@[simp] theorem pellLucas_one : pellLucas 1 = 2 := rfl

@[simp] theorem pellLucas_two : pellLucas 2 = 6 := by
  norm_num [pellLucas]

@[simp] theorem pellLucas_three : pellLucas 3 = 14 := by
  norm_num [pellLucas]

/-- The Pell-Lucas recurrence. -/
theorem pellLucas_add_two (n : ℕ) :
    pellLucas (n + 2) = 2 * pellLucas (n + 1) + pellLucas n := rfl

/-- The Pell-Lucas numbers are twice the difference of consecutive Pell numbers. -/
theorem pellLucas_eq (n : ℕ) :
    (pellLucas n : ℤ) = 2 * ((pell (n + 1) : ℤ) - (pell n : ℤ)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => norm_num [pellLucas]
    | 1 => norm_num [pellLucas]
    | n + 2 =>
      have h1 := ih n (by omega)
      have h2 := ih (n + 1) (by omega)
      have hp : (pell (n + 3) : ℤ) = 2 * (pell (n + 2) : ℤ) + (pell (n + 1) : ℤ) := by
        exact_mod_cast pell_add_two (n + 1)
      have hp2 : (pell (n + 2) : ℤ) = 2 * (pell (n + 1) : ℤ) + (pell n : ℤ) := by
        exact_mod_cast pell_add_two n
      rw [pellLucas_add_two]
      push_cast
      rw [h1, h2, hp, hp2]
      ring

/-- Every Pell-Lucas number is even. -/
theorem pellLucas_even (n : ℕ) : Even (pellLucas n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => norm_num [pellLucas]
    | 1 => norm_num [pellLucas]
    | n + 2 =>
      rw [pellLucas_add_two]
      exact Even.add (even_two_mul _) (ih n (by omega))

/-- The Pell-Lucas norm identity. -/
theorem pellLucas_sq_sub_eight_mul_pell_sq (n : ℕ) :
    (pellLucas n : ℤ) ^ 2 - 8 * (pell n : ℤ) ^ 2 = 4 * (-1) ^ n := by
  have hp : (pell (n + 2) : ℤ) = 2 * (pell (n + 1) : ℤ) + (pell n : ℤ) := by
    exact_mod_cast pell_add_two n
  have hc := pell_cassini n
  rw [hp] at hc
  rw [pellLucas_eq n]
  nlinarith [hc]

end GoldbachCircleToolkit.PellLucas
