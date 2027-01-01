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
# Centered octagonal numbers

`centeredOctagonal n = 1 + 8 + 16 + ... + 8n` is the `n`-th centered
octagonal number; it is also the `n`-th odd square `(2 * n + 1) ^ 2`. The module
proves the layer recurrence, the descriptions `1 + 8 * choose (n + 1) 2` and
`(2 * n + 1) ^ 2`, strict monotonicity, and the sum identity
`3 * (∑ k ∈ Finset.range n, centeredOctagonal k) + n = 4 * n ^ 3`.

*References:*
- [OEIS A016754: Centered octagonal numbers (odd squares)](https://oeis.org/A016754)
- [Wikipedia: Centered polygonal number](https://en.wikipedia.org/wiki/Centered_polygonal_number)
-/

namespace GoldbachCircleToolkit.CenteredOctagonal

/-- The `n`-th centered octagonal number (indexed from zero), the center point plus the layers `8, 16, ..., 8n`. -/
def centeredOctagonal (n : ℕ) : ℕ := 1 + ∑ k ∈ Finset.range n, (8 * (k + 1))

@[simp] theorem centeredOctagonal_zero : centeredOctagonal 0 = 1 := by
  simp [centeredOctagonal]

@[simp] theorem centeredOctagonal_one : centeredOctagonal 1 = 9 := by
  norm_num [centeredOctagonal]

@[simp] theorem centeredOctagonal_two : centeredOctagonal 2 = 25 := by
  norm_num [centeredOctagonal]

@[simp] theorem centeredOctagonal_three : centeredOctagonal 3 = 49 := by
  norm_num [centeredOctagonal]

@[simp] theorem centeredOctagonal_four : centeredOctagonal 4 = 81 := by
  norm_num [centeredOctagonal]

@[simp] theorem centeredOctagonal_five : centeredOctagonal 5 = 121 := by
  norm_num [centeredOctagonal]

/-- Extending the centered octagon by a new outer layer adds `8 * (n + 1)` points. -/
theorem centeredOctagonal_succ (n : ℕ) :
    centeredOctagonal (n + 1) = centeredOctagonal n + 8 * (n + 1) := by
  unfold centeredOctagonal
  rw [Finset.sum_range_succ]
  ring

/-- A centered octagonal number is `1 + 8 * choose (n + 1) 2`. -/
theorem centeredOctagonal_eq_add_choose (n : ℕ) :
    centeredOctagonal n = 1 + 8 * Nat.choose (n + 1) 2 := by
  induction n with
  | zero => norm_num [centeredOctagonal, Nat.choose]
  | succ n ih =>
    rw [centeredOctagonal_succ, ih]
    have hchoose : Nat.choose (n + 1 + 1) 2 = Nat.choose (n + 1) 2 + (n + 1) := by
      rw [show 2 = 1 + 1 by norm_num, Nat.choose_succ_succ, Nat.choose_one_right]
      ring
    rw [hchoose]
    ring

/-- A centered octagonal number is the `n`-th odd square `(2 * n + 1) ^ 2`. -/
theorem centeredOctagonal_eq_odd_square (n : ℕ) :
    centeredOctagonal n = (2 * n + 1) ^ 2 := by
  induction n with
  | zero => norm_num [centeredOctagonal]
  | succ n ih =>
    rw [centeredOctagonal_succ, ih]
    ring

/-- The centered octagonal numbers are strictly increasing. -/
theorem centeredOctagonal_strictMono : StrictMono centeredOctagonal := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [centeredOctagonal_succ]
  omega

/-- Three times the sum of the first `n` centered octagonal numbers plus `n`
is `4 * n ^ 3`. -/
theorem sum_centeredOctagonal (n : ℕ) :
    3 * (∑ k ∈ Finset.range n, centeredOctagonal k) + n = 4 * n ^ 3 := by
  induction n with
  | zero => simp [centeredOctagonal]
  | succ n ih =>
    rw [Finset.sum_range_succ, centeredOctagonal_eq_odd_square n]
    calc
      3 * ((∑ k ∈ Finset.range n, centeredOctagonal k) + (2 * n + 1) ^ 2) + (n + 1)
          = (3 * (∑ k ∈ Finset.range n, centeredOctagonal k) + n) +
              (3 * (2 * n + 1) ^ 2 + 1) := by ring
      _ = 4 * n ^ 3 + (3 * (2 * n + 1) ^ 2 + 1) := by rw [ih]
      _ = 4 * (n + 1) ^ 3 := by ring

end GoldbachCircleToolkit.CenteredOctagonal
