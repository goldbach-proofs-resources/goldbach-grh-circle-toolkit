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
# Centered hexagonal numbers

`centeredHexagonal n = 3 * n * (n + 1) + 1` is the `n`-th centered
hexagonal number (indexed from zero). The module proves the recurrence
`centeredHexagonal (n + 1) = centeredHexagonal n + 6 * (n + 1)`, the identities
`centeredHexagonal n = 3 * n * (n + 1) + 1` and
`centeredHexagonal n = (n + 1) ^ 3 - n ^ 3`, and the telescoping sum identity
`∑ k ∈ Finset.range n, centeredHexagonal k = n ^ 3`. It also proves strict
monotonicity and that every centered hexagonal number is odd.

*References:*
- [OEIS A003215: Centered hexagonal numbers](https://oeis.org/A003215)
- [Wikipedia: Centered hexagonal number](https://en.wikipedia.org/wiki/Centered_hexagonal_number)
-/

namespace GoldbachCircleToolkit.CenteredHexagonal

/-- The `n`-th centered hexagonal number (indexed from zero), written as `3 * n * (n + 1) + 1`. -/
def centeredHexagonal (n : ℕ) : ℕ := 3 * n * (n + 1) + 1

@[simp] theorem centeredHexagonal_zero : centeredHexagonal 0 = 1 := by
  norm_num [centeredHexagonal]

@[simp] theorem centeredHexagonal_one : centeredHexagonal 1 = 7 := by
  norm_num [centeredHexagonal]

@[simp] theorem centeredHexagonal_two : centeredHexagonal 2 = 19 := by
  norm_num [centeredHexagonal]

@[simp] theorem centeredHexagonal_three : centeredHexagonal 3 = 37 := by
  norm_num [centeredHexagonal]

@[simp] theorem centeredHexagonal_four : centeredHexagonal 4 = 61 := by
  norm_num [centeredHexagonal]

@[simp] theorem centeredHexagonal_five : centeredHexagonal 5 = 91 := by
  norm_num [centeredHexagonal]

/-- Extending the centered hexagon by a new outer layer adds `6 * (n + 1)` points. -/
theorem centeredHexagonal_succ (n : ℕ) :
    centeredHexagonal (n + 1) = centeredHexagonal n + 6 * (n + 1) := by
  unfold centeredHexagonal
  ring

/-- A centered hexagonal number is `1 + 6 * choose (n + 1) 2`. -/
theorem centeredHexagonal_eq_add_choose (n : ℕ) :
    centeredHexagonal n = 1 + 6 * Nat.choose (n + 1) 2 := by
  induction n with
  | zero => norm_num [centeredHexagonal, Nat.choose]
  | succ n ih =>
    rw [centeredHexagonal_succ, ih]
    have hchoose : Nat.choose (n + 1 + 1) 2 = Nat.choose (n + 1) 2 + (n + 1) := by
      rw [show 2 = 1 + 1 by norm_num, Nat.choose_succ_succ, Nat.choose_one_right]
      ring
    rw [hchoose]
    ring

/-- A centered hexagonal number is the difference of consecutive cubes. -/
theorem centeredHexagonal_eq_cube_sub_cube (n : ℕ) :
    centeredHexagonal n = (n + 1) ^ 3 - n ^ 3 := by
  have h : (n + 1) ^ 3 = n ^ 3 + centeredHexagonal n := by
    unfold centeredHexagonal
    ring
  rw [h, Nat.add_sub_cancel_left]

/-- The centered hexagonal numbers are strictly increasing. -/
theorem centeredHexagonal_strictMono : StrictMono centeredHexagonal := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [centeredHexagonal_succ]
  omega

/-- Every centered hexagonal number is odd. -/
theorem centeredHexagonal_mod_two (n : ℕ) : centeredHexagonal n % 2 = 1 := by
  induction n with
  | zero => norm_num [centeredHexagonal]
  | succ n ih =>
    rw [centeredHexagonal_succ]
    omega

/-- Every centered hexagonal number is odd. -/
theorem odd_centeredHexagonal (n : ℕ) : Odd (centeredHexagonal n) := by
  rw [Nat.odd_iff, centeredHexagonal_mod_two]

/-- The sum of the first `n` centered hexagonal numbers is `n ^ 3`. -/
theorem sum_centeredHexagonal (n : ℕ) :
    ∑ k ∈ Finset.range n, centeredHexagonal k = n ^ 3 := by
  have hterm : ∀ k ∈ Finset.range n,
      centeredHexagonal k = (k + 1) ^ 3 - k ^ 3 := by
    intro k _
    exact centeredHexagonal_eq_cube_sub_cube k
  rw [Finset.sum_congr rfl hterm]
  have hmono : Monotone (fun k : ℕ => k ^ 3) := by
    intro a b hab
    exact Nat.pow_le_pow_left hab 3
  rw [Finset.sum_range_tsub hmono n]
  simp

end GoldbachCircleToolkit.CenteredHexagonal
