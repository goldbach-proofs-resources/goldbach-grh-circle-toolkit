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
# Octagonal numbers

`octagonal n = 1 + 7 + 13 + ... + (6n - 5)` is the `n`-th octagonal number. The
module proves the recurrence and the identity `octagonal n + 2 * n = 3 * n ^ 2`,
identifies the sequence with `n + 6 * choose n 2`, and proves strict
monotonicity and the parity pattern (an octagonal number has the same parity as
its index).

*References:*
- [OEIS A000567: Octagonal numbers](https://oeis.org/A000567)
- [Wikipedia: Octagonal number](https://en.wikipedia.org/wiki/Octagonal_number)
-/

namespace GoldbachCircleToolkit.Octagonal

/-- The `n`-th octagonal number, the sum of the first `n` terms of `1, 7, 13, ...`. -/
def octagonal (n : ℕ) : ℕ := ∑ k ∈ Finset.range n, (6 * k + 1)

@[simp] theorem octagonal_zero : octagonal 0 = 0 := by
  simp [octagonal]

@[simp] theorem octagonal_one : octagonal 1 = 1 := by
  norm_num [octagonal]

@[simp] theorem octagonal_two : octagonal 2 = 8 := by
  norm_num [octagonal]

@[simp] theorem octagonal_three : octagonal 3 = 21 := by
  norm_num [octagonal]

@[simp] theorem octagonal_four : octagonal 4 = 40 := by
  norm_num [octagonal]

/-- Extending the sum by the next term of `1, 7, 13, ...`. -/
theorem octagonal_succ (n : ℕ) : octagonal (n + 1) = octagonal n + (6 * n + 1) := by
  unfold octagonal
  rw [Finset.sum_range_succ]

/-- An octagonal number satisfies `octagonal n + 2 * n = 3 * n^2`. -/
theorem octagonal_add_two_mul_self (n : ℕ) : octagonal n + 2 * n = 3 * n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [octagonal_succ]
    calc
      octagonal n + (6 * n + 1) + 2 * (n + 1) = (octagonal n + 2 * n) + (6 * n + 3) := by ring
      _ = 3 * n ^ 2 + (6 * n + 3) := by rw [ih]
      _ = 3 * (n + 1) ^ 2 := by ring

private theorem choose_two_step (n : ℕ) :
    Nat.choose (n + 1) 2 = Nat.choose n 2 + n := by
  rw [show 2 = 1 + 1 by norm_num, Nat.choose_succ_succ, Nat.choose_one_right]
  ring

/-- An octagonal number is `n + 6 * choose n 2`. -/
theorem octagonal_eq_add_choose (n : ℕ) : octagonal n = n + 6 * Nat.choose n 2 := by
  induction n with
  | zero => simp [octagonal, Nat.choose]
  | succ n ih =>
    rw [octagonal_succ, ih, choose_two_step]
    ring

/-- The octagonal numbers are strictly increasing. -/
theorem octagonal_strictMono : StrictMono octagonal := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [octagonal_succ]
  omega

/-- An octagonal number has the same parity as its index. -/
theorem octagonal_mod_two (n : ℕ) : octagonal n % 2 = n % 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [octagonal_succ]
    omega

/-- Octagonal numbers are odd exactly at odd indices. -/
theorem odd_octagonal_iff (n : ℕ) : Odd (octagonal n) ↔ Odd n := by
  rw [Nat.odd_iff, Nat.odd_iff, octagonal_mod_two]

/-- Octagonal numbers are even exactly at even indices. -/
theorem even_octagonal_iff (n : ℕ) : Even (octagonal n) ↔ Even n := by
  rw [Nat.even_iff, Nat.even_iff, octagonal_mod_two]

end GoldbachCircleToolkit.Octagonal
