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
# The Jacobsthal numbers

`jacobsthal` is the Jacobsthal sequence `0, 1, 1, 3, 5, 11, ...` defined by
`jacobsthal (n + 2) = jacobsthal (n + 1) + 2 * jacobsthal n`. The module proves the identity
`jacobsthal n + jacobsthal (n + 1) = 2 ^ n`, the parity pattern (odd for positive indices),
and the corresponding even and odd characterizations.

*References:*
- [OEIS A001045: Jacobsthal numbers](https://oeis.org/A001045)
- [Wikipedia: Jacobsthal number](https://en.wikipedia.org/wiki/Jacobsthal_number)
-/
namespace GoldbachCircleToolkit.Jacobsthal

/-- The Jacobsthal numbers: `jacobsthal 0 = 0`, `jacobsthal 1 = 1`, and
`jacobsthal (n + 2) = jacobsthal (n + 1) + 2 * jacobsthal n`. -/
def jacobsthal : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => jacobsthal (n + 1) + 2 * jacobsthal n

@[simp] theorem jacobsthal_zero : jacobsthal 0 = 0 := rfl

@[simp] theorem jacobsthal_one : jacobsthal 1 = 1 := rfl

@[simp] theorem jacobsthal_two : jacobsthal 2 = 1 := by
  norm_num [jacobsthal]

@[simp] theorem jacobsthal_three : jacobsthal 3 = 3 := by
  norm_num [jacobsthal]

/-- The Jacobsthal recurrence. -/
theorem jacobsthal_add_two (n : ℕ) :
    jacobsthal (n + 2) = jacobsthal (n + 1) + 2 * jacobsthal n := rfl

/-- Consecutive Jacobsthal numbers sum to a power of two. -/
theorem jacobsthal_add_succ (n : ℕ) : jacobsthal n + jacobsthal (n + 1) = 2 ^ n := by
  induction n with
  | zero => norm_num [jacobsthal]
  | succ n ih =>
      rw [show n + 1 + 1 = n + 2 by omega, jacobsthal_add_two n, pow_succ]
      rw [← ih]
      ring

/-- Every Jacobsthal number at a positive index is odd. -/
theorem jacobsthal_mod_two_succ (n : ℕ) : jacobsthal (n + 1) % 2 = 1 := by
  induction n with
  | zero => norm_num [jacobsthal]
  | succ n ih =>
      rw [show n + 1 + 1 = n + 2 by omega, jacobsthal_add_two n]
      omega

/-- A Jacobsthal number is odd exactly at positive indices. -/
theorem jacobsthal_mod_two (n : ℕ) :
    jacobsthal n % 2 = if n = 0 then 0 else 1 := by
  rcases n with _ | n
  · norm_num [jacobsthal]
  · rw [ite_eq_right (by omega : ¬ n + 1 = 0)]
    exact jacobsthal_mod_two_succ n

/-- A Jacobsthal number is even exactly at index zero. -/
theorem even_jacobsthal_iff (n : ℕ) : Even (jacobsthal n) ↔ n = 0 := by
  rw [Nat.even_iff, jacobsthal_mod_two]
  by_cases h : n = 0 <;> simp [h]

/-- A Jacobsthal number is odd exactly at positive indices. -/
theorem odd_jacobsthal_iff (n : ℕ) : Odd (jacobsthal n) ↔ n ≠ 0 := by
  rw [← Nat.not_even_iff_odd, even_jacobsthal_iff]

end GoldbachCircleToolkit.Jacobsthal
