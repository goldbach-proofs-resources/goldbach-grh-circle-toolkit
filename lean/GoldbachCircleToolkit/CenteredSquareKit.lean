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
# Centered square numbers

`centeredSquare n = 2 * n ^ 2 + 2 * n + 1` is the `n`-th centered square number.
The module proves that it is the sum of two consecutive squares and one more than
four times a triangular number, gives the recurrence and strict monotonicity,
proves that every centered square number is congruent to one modulo four and
hence odd, and evaluates three times the sum of the first `n` centered square
numbers.

*References:*
- [OEIS A001844: Centered square numbers](https://oeis.org/A001844)
- [Wikipedia: Centered square number](https://en.wikipedia.org/wiki/Centered_square_number)
-/

namespace GoldbachCircleToolkit.CenteredSquare

/-- The `n`-th centered square number, `centeredSquare n = 2*n^2 + 2*n + 1`. -/
def centeredSquare (n : ℕ) : ℕ := 2 * n ^ 2 + 2 * n + 1

@[simp] theorem centeredSquare_zero : centeredSquare 0 = 1 := by
  norm_num [centeredSquare]

@[simp] theorem centeredSquare_one : centeredSquare 1 = 5 := by
  norm_num [centeredSquare]

@[simp] theorem centeredSquare_two : centeredSquare 2 = 13 := by
  norm_num [centeredSquare]

@[simp] theorem centeredSquare_three : centeredSquare 3 = 25 := by
  norm_num [centeredSquare]

/-- A centered square number is the sum of two consecutive squares. -/
theorem centeredSquare_eq_sum_squares (n : ℕ) :
    centeredSquare n = n ^ 2 + (n + 1) ^ 2 := by
  unfold centeredSquare
  ring

/-- A centered square number is one more than four times a triangular number. -/
theorem centeredSquare_eq_one_add_four_mul_choose (n : ℕ) :
    centeredSquare n = 1 + 4 * Nat.choose (n + 1) 2 := by
  have h := Nat.choose_mul (n := n + 1) (k := 2) (s := 1) (by norm_num)
  have h2 : 2 * Nat.choose (n + 1) 2 = n * (n + 1) := by
    simpa [Nat.choose_one_right, mul_comm, mul_left_comm, mul_assoc] using h
  calc
    centeredSquare n = 1 + 2 * (n * (n + 1)) := by
      unfold centeredSquare
      ring
    _ = 1 + 4 * Nat.choose (n + 1) 2 := by
      rw [← h2]
      ring

/-- Consecutive centered square numbers differ by four times the next positive integer. -/
theorem centeredSquare_succ (n : ℕ) :
    centeredSquare (n + 1) = centeredSquare n + 4 * (n + 1) := by
  unfold centeredSquare
  ring

/-- The centered square numbers are strictly increasing. -/
theorem centeredSquare_strictMono : StrictMono centeredSquare := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [centeredSquare_succ]
  omega

/-- Every centered square number is congruent to one modulo four. -/
theorem centeredSquare_mod_four (n : ℕ) : centeredSquare n % 4 = 1 := by
  rw [centeredSquare_eq_one_add_four_mul_choose]
  omega

/-- Every centered square number is odd. -/
theorem centeredSquare_odd (n : ℕ) : Odd (centeredSquare n) := by
  rw [centeredSquare_eq_one_add_four_mul_choose]
  exact ⟨2 * Nat.choose (n + 1) 2, by omega⟩

/-- Every centered square number is congruent to one modulo two. -/
theorem centeredSquare_mod_two (n : ℕ) : centeredSquare n % 2 = 1 := by
  have h := centeredSquare_odd n
  simpa [Nat.odd_iff] using h

/-- Three times the sum of the first `n` centered square numbers is `n * (2*n^2 + 1)`. -/
theorem three_mul_sum_range_centeredSquare (n : ℕ) :
    3 * ∑ k ∈ Finset.range n, centeredSquare k = n * (2 * n ^ 2 + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    unfold centeredSquare
    ring

end GoldbachCircleToolkit.CenteredSquare
