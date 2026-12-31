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
# Triangular and tetrahedral numbers

`triangular n` is the `n`-th triangular number and `tetrahedral n` the `n`-th
tetrahedral number, defined as binomial coefficients. The module proves their
recurrence identities, the closed forms `2 * triangular n = n * (n + 1)` and
`6 * tetrahedral n = n * (n + 1) * (n + 2)`, strict monotonicity of the
tetrahedral numbers, and their parity patterns: a triangular number is odd
exactly at indices congruent to 1 or 2 modulo 4, while a tetrahedral number is
odd exactly at indices congruent to 1 modulo 4.

*References:*
- [OEIS A000217: Triangular numbers](https://oeis.org/A000217)
- [OEIS A000292: Tetrahedral numbers](https://oeis.org/A000292)
- [Wikipedia: Triangular number](https://en.wikipedia.org/wiki/Triangular_number)
- [Wikipedia: Tetrahedral number](https://en.wikipedia.org/wiki/Tetrahedral_number)
-/

open Finset

namespace GoldbachCircleToolkit.Tetrahedral

/-- The `n`-th triangular number, `triangular n = choose (n + 1) 2`. -/
def triangular (n : ℕ) : ℕ := Nat.choose (n + 1) 2

/-- The `n`-th tetrahedral number, `tetrahedral n = choose (n + 2) 3`. -/
def tetrahedral (n : ℕ) : ℕ := Nat.choose (n + 2) 3

@[simp] theorem triangular_zero : triangular 0 = 0 := by
  norm_num [triangular, Nat.choose]

@[simp] theorem triangular_one : triangular 1 = 1 := by
  norm_num [triangular, Nat.choose]

@[simp] theorem triangular_two : triangular 2 = 3 := by
  norm_num [triangular, Nat.choose]

@[simp] theorem tetrahedral_zero : tetrahedral 0 = 0 := by
  norm_num [tetrahedral, Nat.choose]

@[simp] theorem tetrahedral_one : tetrahedral 1 = 1 := by
  norm_num [tetrahedral, Nat.choose]

@[simp] theorem tetrahedral_two : tetrahedral 2 = 4 := by
  norm_num [tetrahedral, Nat.choose]

@[simp] theorem tetrahedral_three : tetrahedral 3 = 10 := by
  norm_num [tetrahedral, Nat.choose]

/-- Each triangular number is the previous one plus the next positive integer. -/
theorem triangular_succ (n : ℕ) : triangular (n + 1) = triangular n + (n + 1) := by
  unfold triangular
  rw [show n + 1 + 1 = (n + 1) + 1 by omega, Nat.choose_succ_succ, Nat.choose_one_right]
  ring

/-- Two triangular numbers satisfy `2 * triangular n = n * (n + 1)`. -/
theorem triangular_mul_two (n : ℕ) : 2 * triangular n = n * (n + 1) := by
  unfold triangular
  have h := Nat.choose_mul (n := n + 1) (k := 2) (s := 1) (by norm_num)
  simpa [Nat.choose_one_right, mul_comm] using h

/-- The triangular numbers are odd exactly when their index is 1 or 2 modulo 4. -/
private theorem triangular_mod_two_period_four (n : ℕ) :
    triangular (n + 4) % 2 = triangular n % 2 := by
  have h4 : triangular (n + 4) = triangular n + (4 * n + 10) := by
    rw [show n + 4 = (n + 3) + 1 by omega, triangular_succ,
      show n + 3 = (n + 2) + 1 by omega, triangular_succ,
      show n + 2 = (n + 1) + 1 by omega, triangular_succ, triangular_succ]
    ring_nf
  rw [h4]
  omega

/-- The triangular numbers are odd exactly when their index is 1 or 2 modulo 4. -/
theorem triangular_mod_two (n : ℕ) :
    triangular n % 2 = if n % 4 = 1 ∨ n % 4 = 2 then 1 else 0 := by
  have hshift : ∀ q r, triangular (4 * q + r) % 2 = triangular r % 2 := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show 4 * (q + 1) + r = (4 * q + r) + 4 by omega, triangular_mod_two_period_four]
      exact ih
  have hdecomp : n = 4 * (n / 4) + n % 4 := (Nat.div_add_mod n 4).symm
  rw [hdecomp, hshift]
  have hlt : n % 4 < 4 := Nat.mod_lt n (by norm_num)
  interval_cases n % 4 <;> norm_num [triangular, Nat.choose]

/-- The tetrahedral numbers satisfy the triangular recurrence. -/
theorem tetrahedral_succ (n : ℕ) :
    tetrahedral (n + 1) = tetrahedral n + triangular (n + 1) := by
  unfold tetrahedral triangular
  rw [show n + 1 + 2 = (n + 2) + 1 by omega, Nat.choose_succ_succ]
  ring

/-- The `n`-th tetrahedral number is the sum of the first `n` triangular numbers. -/
theorem tetrahedral_eq_sum_range (n : ℕ) :
    tetrahedral n = ∑ k ∈ Finset.range n, triangular (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [tetrahedral_succ, ih, Finset.sum_range_succ]

/-- The closed form `6 * tetrahedral n = n * (n + 1) * (n + 2)`. -/
theorem tetrahedral_mul_six (n : ℕ) :
    6 * tetrahedral n = n * (n + 1) * (n + 2) := by
  induction n with
  | zero => norm_num [tetrahedral, Nat.choose]
  | succ n ih =>
    have htri : 6 * triangular (n + 1) = 3 * (n + 1) * (n + 2) := by
      have h := triangular_mul_two (n + 1)
      calc
        6 * triangular (n + 1) = 3 * (2 * triangular (n + 1)) := by ring
        _ = 3 * ((n + 1) * (n + 2)) := by rw [h]
        _ = 3 * (n + 1) * (n + 2) := by ring
    rw [tetrahedral_succ, mul_add, ih, htri]
    ring

/-- The tetrahedral numbers are strictly increasing. -/
theorem tetrahedral_strictMono : StrictMono tetrahedral := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [tetrahedral_succ]
  have hpos : 0 < triangular (n + 1) := by
    unfold triangular
    exact Nat.choose_pos (by omega)
  omega

/-- The tetrahedral numbers are odd exactly at indices congruent to 1 modulo 4. -/
theorem tetrahedral_mod_two (n : ℕ) :
    tetrahedral n % 2 = if n % 4 = 1 then 1 else 0 := by
  induction n with
  | zero => norm_num [tetrahedral, Nat.choose]
  | succ n ih =>
    rw [tetrahedral_succ, Nat.add_mod, ih, triangular_mod_two (n + 1)]
    have hlt : n % 4 < 4 := Nat.mod_lt n (by norm_num)
    interval_cases h : n % 4
    · have h1 : (n + 1) % 4 = 1 := by omega
      norm_num [h, h1]
    · have h1 : (n + 1) % 4 = 2 := by omega
      norm_num [h, h1]
    · have h1 : (n + 1) % 4 = 3 := by omega
      norm_num [h, h1]
    · have h1 : (n + 1) % 4 = 0 := by omega
      norm_num [h, h1]

/-- A tetrahedral number is even exactly when its index is not 1 modulo 4. -/
theorem even_tetrahedral_iff (n : ℕ) : Even (tetrahedral n) ↔ n % 4 ≠ 1 := by
  rw [Nat.even_iff, tetrahedral_mod_two]
  by_cases h : n % 4 = 1 <;> simp [h]

/-- A tetrahedral number is odd exactly when its index is 1 modulo 4. -/
theorem odd_tetrahedral_iff (n : ℕ) : Odd (tetrahedral n) ↔ n % 4 = 1 := by
  rw [← Nat.not_even_iff_odd, even_tetrahedral_iff]
  omega

end GoldbachCircleToolkit.Tetrahedral
