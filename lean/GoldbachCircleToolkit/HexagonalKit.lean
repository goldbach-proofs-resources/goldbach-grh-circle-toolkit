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
# Hexagonal numbers

`hexagonal n = 1 + 5 + 9 + ... + (4n - 3)` is the `n`-th hexagonal number. The
module proves the recurrence and the identity `hexagonal n + n = 2 * n ^ 2`,
identifies the sequence with the binomial coefficient `Nat.choose (2n) 2`
(triangular numbers at odd indices), and proves strict monotonicity and the
parity pattern (a hexagonal number is odd exactly at odd indices).

*References:*
- [OEIS A000384: Hexagonal numbers](https://oeis.org/A000384)
- [Wikipedia: Hexagonal number](https://en.wikipedia.org/wiki/Hexagonal_number)
-/

namespace GoldbachCircleToolkit.Hexagonal

/-- The `n`-th hexagonal number, the sum of the first `n` terms of `1, 5, 9, ...`. -/
def hexagonal (n : ℕ) : ℕ := ∑ k ∈ Finset.range n, (4 * k + 1)

@[simp] theorem hexagonal_zero : hexagonal 0 = 0 := by
  simp [hexagonal]

@[simp] theorem hexagonal_one : hexagonal 1 = 1 := by
  norm_num [hexagonal]

@[simp] theorem hexagonal_two : hexagonal 2 = 6 := by
  norm_num [hexagonal]

@[simp] theorem hexagonal_three : hexagonal 3 = 15 := by
  norm_num [hexagonal]

@[simp] theorem hexagonal_four : hexagonal 4 = 28 := by
  norm_num [hexagonal]

/-- Extending the sum by the next term of `1, 5, 9, ...`. -/
theorem hexagonal_succ (n : ℕ) : hexagonal (n + 1) = hexagonal n + (4 * n + 1) := by
  unfold hexagonal
  rw [Finset.sum_range_succ]

/-- A hexagonal number satisfies `hexagonal n + n = 2 * n^2`. -/
theorem hexagonal_add_self (n : ℕ) : hexagonal n + n = 2 * n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hexagonal_succ]
    calc
      hexagonal n + (4 * n + 1) + (n + 1) = (hexagonal n + n) + (4 * n + 2) := by ring
      _ = 2 * n ^ 2 + (4 * n + 2) := by rw [ih]
      _ = 2 * (n + 1) ^ 2 := by ring

private theorem choose_two_step (n : ℕ) :
    Nat.choose (2 * (n + 1)) 2 = Nat.choose (2 * n) 2 + (4 * n + 1) := by
  have h1 : Nat.choose (2 * n + 1) 2 = Nat.choose (2 * n) 2 + 2 * n := by
    rw [show 2 * n + 1 = (2 * n) + 1 by omega, show 2 = 1 + 1 by norm_num,
      Nat.choose_succ_succ, Nat.choose_one_right]
    ring
  have h2 : Nat.choose (2 * n + 1 + 1) 2 = Nat.choose (2 * n + 1) 2 + (2 * n + 1) := by
    rw [show 2 * n + 1 + 1 = (2 * n + 1) + 1 by omega, show 2 = 1 + 1 by norm_num,
      Nat.choose_succ_succ, Nat.choose_one_right]
    ring
  rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, h2, h1]
  ring

/-- Hexagonal numbers are triangular numbers at odd indices. -/
theorem hexagonal_eq_choose (n : ℕ) : hexagonal n = Nat.choose (2 * n) 2 := by
  induction n with
  | zero => norm_num [hexagonal, Nat.choose]
  | succ n ih =>
    rw [hexagonal_succ, ih, choose_two_step]

/-- The hexagonal numbers are strictly increasing. -/
theorem hexagonal_strictMono : StrictMono hexagonal := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [hexagonal_succ]
  omega

/-- A hexagonal number has the same parity as its index. -/
theorem hexagonal_mod_two (n : ℕ) : hexagonal n % 2 = n % 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hexagonal_succ]
    omega

/-- Hexagonal numbers are odd exactly at odd indices. -/
theorem odd_hexagonal_iff (n : ℕ) : Odd (hexagonal n) ↔ Odd n := by
  rw [Nat.odd_iff, Nat.odd_iff, hexagonal_mod_two]

/-- Hexagonal numbers are even exactly at even indices. -/
theorem even_hexagonal_iff (n : ℕ) : Even (hexagonal n) ↔ Even n := by
  rw [Nat.even_iff, Nat.even_iff, hexagonal_mod_two]

end GoldbachCircleToolkit.Hexagonal
