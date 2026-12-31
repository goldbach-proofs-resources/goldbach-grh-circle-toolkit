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
# Pell numbers

`pell` is the Pell sequence `0, 1, 2, 5, 12, ...`, defined by
`pell (n + 2) = 2 * pell (n + 1) + pell n`. The module proves that `pell n` has the same
parity as `n`, the Cassini-type identity
`(pell (n + 1)) ^ 2 - pell n * pell (n + 2) = (-1) ^ n` in `ℤ`, and that consecutive Pell
numbers are coprime.

*References:*
- [OEIS A000129: Pell numbers](https://oeis.org/A000129)
- [Wikipedia: Pell number](https://en.wikipedia.org/wiki/Pell_number)
-/
namespace GoldbachCircleToolkit.PellNumbers

/-- The Pell numbers: `pell 0 = 0`, `pell 1 = 1`, and `pell (n + 2) = 2 * pell (n + 1) + pell n`. -/
def pell : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * pell (n + 1) + pell n

@[simp] theorem pell_zero : pell 0 = 0 := rfl

@[simp] theorem pell_one : pell 1 = 1 := rfl

/-- The Pell recurrence. -/
theorem pell_add_two (n : ℕ) : pell (n + 2) = 2 * pell (n + 1) + pell n := rfl

@[simp] theorem pell_two : pell 2 = 2 := by
  rw [pell_add_two]
  norm_num

/-- The Pell numbers have the same parity as their indices. -/
theorem pell_mod_two (n : ℕ) : pell n % 2 = n % 2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | n + 2 =>
      rw [pell_add_two]
      have h := ih n (by omega)
      omega

/-- A Pell number is even exactly when its index is even. -/
theorem even_pell_iff (n : ℕ) : Even (pell n) ↔ Even n := by
  rw [Nat.even_iff, Nat.even_iff, pell_mod_two]

/-- A Pell number is odd exactly when its index is odd. -/
theorem odd_pell_iff (n : ℕ) : Odd (pell n) ↔ Odd n := by
  rw [Nat.odd_iff, Nat.odd_iff, pell_mod_two]

/-- The Cassini-type identity for Pell numbers. -/
theorem pell_cassini (n : ℕ) :
    (pell (n + 1) : ℤ) ^ 2 - (pell n : ℤ) * (pell (n + 2) : ℤ) = (-1) ^ n := by
  induction n with
  | zero => norm_num [pell]
  | succ n ih =>
      have h3 : pell (n + 3) = 2 * pell (n + 2) + pell (n + 1) := rfl
      have h2 : pell (n + 2) = 2 * pell (n + 1) + pell n := rfl
      have hpow : (-1 : ℤ) ^ (n + 1) = -((-1) ^ n) := by
        rw [pow_succ]
        ring
      rw [h3, hpow, ← ih, h2]
      push_cast
      ring

/-- Consecutive Pell numbers are coprime. -/
theorem coprime_pell_succ (n : ℕ) : Nat.Coprime (pell n) (pell (n + 1)) := by
  induction n with
  | zero => decide
  | succ n ih =>
      rw [show pell (n + 2) = 2 * pell (n + 1) + pell n from rfl]
      rw [Nat.coprime_comm]
      rw [show 2 * pell (n + 1) + pell n = pell n + pell (n + 1) * 2 by
        rw [Nat.mul_comm 2 (pell (n + 1)), Nat.add_comm]]
      rw [Nat.coprime_add_mul_left_left]
      exact ih

end GoldbachCircleToolkit.PellNumbers
