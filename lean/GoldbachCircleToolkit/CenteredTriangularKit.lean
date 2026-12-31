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
# Centered triangular numbers

`centeredTriangular n` is the `n`-th centered triangular number (indexed from
zero), the center point plus the layers `3, 6, ..., 3n`. The module proves the
recurrence, the identity `centeredTriangular n = 1 + 3 * choose (n + 1) 2`, the
description `2 * centeredTriangular n = 3 * n ^ 2 + 3 * n + 2`, strict
monotonicity, and the parity pattern (odd exactly at indices congruent to 0 or
3 modulo 4).

*References:*
- [OEIS A005448: Centered triangular numbers](https://oeis.org/A005448)
- [Wikipedia: Centered triangular number](https://en.wikipedia.org/wiki/Centered_triangular_number)
-/

namespace GoldbachCircleToolkit.CenteredTriangular

/-- The `n`-th centered triangular number (indexed from zero), the center point plus `n` layers of `3, 6, ..., 3n` points. -/
def centeredTriangular (n : ℕ) : ℕ := 1 + ∑ k ∈ Finset.range n, (3 * (k + 1))

@[simp] theorem centeredTriangular_zero : centeredTriangular 0 = 1 := by
  simp [centeredTriangular]

@[simp] theorem centeredTriangular_one : centeredTriangular 1 = 4 := by
  norm_num [centeredTriangular]

@[simp] theorem centeredTriangular_two : centeredTriangular 2 = 10 := by
  norm_num [centeredTriangular]

@[simp] theorem centeredTriangular_three : centeredTriangular 3 = 19 := by
  norm_num [centeredTriangular]

@[simp] theorem centeredTriangular_four : centeredTriangular 4 = 31 := by
  norm_num [centeredTriangular]

/-- Extending the centered triangle by a new outer layer adds `3 * (n + 1)` points. -/
theorem centeredTriangular_succ (n : ℕ) :
    centeredTriangular (n + 1) = centeredTriangular n + 3 * (n + 1) := by
  unfold centeredTriangular
  rw [Finset.sum_range_succ]
  ring

/-- A centered triangular number is `1 + 3 * choose (n + 1) 2`. -/
theorem centeredTriangular_eq_add_choose (n : ℕ) :
    centeredTriangular n = 1 + 3 * Nat.choose (n + 1) 2 := by
  induction n with
  | zero => norm_num [centeredTriangular, Nat.choose]
  | succ n ih =>
    rw [centeredTriangular_succ, ih]
    have hchoose : Nat.choose (n + 1 + 1) 2 = Nat.choose (n + 1) 2 + (n + 1) := by
      rw [show 2 = 1 + 1 by norm_num, Nat.choose_succ_succ, Nat.choose_one_right]
      ring
    rw [hchoose]
    ring

/-- A centered triangular number satisfies `2 * c(n) = 3 * n^2 + 3 * n + 2`. -/
theorem two_mul_centeredTriangular (n : ℕ) :
    2 * centeredTriangular n = 3 * n ^ 2 + 3 * n + 2 := by
  induction n with
  | zero => simp [centeredTriangular]
  | succ n ih =>
    rw [centeredTriangular_succ]
    calc
      2 * (centeredTriangular n + 3 * (n + 1))
          = (2 * centeredTriangular n) + (6 * n + 6) := by ring
      _ = (3 * n ^ 2 + 3 * n + 2) + (6 * n + 6) := by rw [ih]
      _ = 3 * (n + 1) ^ 2 + 3 * (n + 1) + 2 := by ring

/-- The centered triangular numbers are strictly increasing. -/
theorem centeredTriangular_strictMono : StrictMono centeredTriangular := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [centeredTriangular_succ]
  omega

private theorem centeredTriangular_mod_two_period_four (n : ℕ) :
    centeredTriangular (n + 4) % 2 = centeredTriangular n % 2 := by
  have h4 : centeredTriangular (n + 4) = centeredTriangular n + (12 * n + 30) := by
    rw [show n + 4 = (n + 3) + 1 by omega, centeredTriangular_succ,
      show n + 3 = (n + 2) + 1 by omega, centeredTriangular_succ,
      show n + 2 = (n + 1) + 1 by omega, centeredTriangular_succ, centeredTriangular_succ]
    ring
  rw [h4]
  omega

/-- Centered triangular numbers are odd exactly at indices congruent to 0 or 3 modulo 4. -/
theorem centeredTriangular_mod_two (n : ℕ) :
    centeredTriangular n % 2 = if n % 4 = 0 ∨ n % 4 = 3 then 1 else 0 := by
  have hshift : ∀ q r, centeredTriangular (4 * q + r) % 2 = centeredTriangular r % 2 := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show 4 * (q + 1) + r = (4 * q + r) + 4 by omega, centeredTriangular_mod_two_period_four]
      exact ih
  have hdecomp : n = 4 * (n / 4) + n % 4 := (Nat.div_add_mod n 4).symm
  rw [hdecomp, hshift]
  have hlt : n % 4 < 4 := Nat.mod_lt n (by norm_num)
  interval_cases n % 4 <;> norm_num [centeredTriangular]

/-- Centered triangular numbers are odd exactly at indices 0 or 3 modulo 4. -/
theorem odd_centeredTriangular_iff (n : ℕ) :
    Odd (centeredTriangular n) ↔ n % 4 = 0 ∨ n % 4 = 3 := by
  rw [Nat.odd_iff, centeredTriangular_mod_two]
  by_cases h : n % 4 = 0 ∨ n % 4 = 3 <;> simp [h]

/-- Centered triangular numbers are even exactly at indices 1 or 2 modulo 4. -/
theorem even_centeredTriangular_iff (n : ℕ) :
    Even (centeredTriangular n) ↔ n % 4 = 1 ∨ n % 4 = 2 := by
  rw [Nat.even_iff, centeredTriangular_mod_two]
  have hlt : n % 4 < 4 := Nat.mod_lt n (by norm_num)
  by_cases h : n % 4 = 0 ∨ n % 4 = 3
  · have h' : ¬ (n % 4 = 1 ∨ n % 4 = 2) := by omega
    simp [h, h']
  · have h' : n % 4 = 1 ∨ n % 4 = 2 := by omega
    simp [h, h']

end GoldbachCircleToolkit.CenteredTriangular
