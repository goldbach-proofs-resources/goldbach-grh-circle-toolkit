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
# Sums of cubes

`cubeSum n = 1^3 + 2^3 + ... + n^3` is the sum of the first `n` cubes. The module
proves Nicomachus' identity in the division-free form
`4 * cubeSum n = (n * (n + 1)) ^ 2`, deduces that `cubeSum n` is the square of the
`n`-th triangular number and hence a perfect square, and records the recurrence and
strict monotonicity.

*References:*
- [OEIS A000537: Sum of cubes of first n positive integers](https://oeis.org/A000537)
- [Wikipedia: Sum of cubes](https://en.wikipedia.org/wiki/Sum_of_cubes)
-/

namespace GoldbachCircleToolkit.CubeSum

/-- The sum of the cubes of the first `n` positive integers:
`cubeSum n = 1^3 + 2^3 + ... + n^3`. -/
def cubeSum (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n + 1), k ^ 3

@[simp] theorem cubeSum_zero : cubeSum 0 = 0 := by
  simp [cubeSum]

@[simp] theorem cubeSum_one : cubeSum 1 = 1 := by
  norm_num [cubeSum]

@[simp] theorem cubeSum_two : cubeSum 2 = 9 := by
  norm_num [cubeSum]

@[simp] theorem cubeSum_three : cubeSum 3 = 36 := by
  norm_num [cubeSum]

/-- Extending the sum by the next cube. -/
theorem cubeSum_succ (n : ℕ) : cubeSum (n + 1) = cubeSum n + (n + 1) ^ 3 := by
  unfold cubeSum
  rw [Finset.sum_range_succ]

/-- Four times the sum of the first `n` cubes is the square of `n * (n + 1)`. -/
theorem four_mul_cubeSum (n : ℕ) : 4 * cubeSum n = (n * (n + 1)) ^ 2 := by
  induction n with
  | zero => simp [cubeSum]
  | succ n ih =>
    rw [cubeSum_succ, mul_add, ih]
    ring

private theorem two_mul_choose (n : ℕ) : 2 * Nat.choose (n + 1) 2 = n * (n + 1) := by
  have h := Nat.choose_mul (n := n + 1) (k := 2) (s := 1) (by norm_num)
  simpa [Nat.choose_one_right, mul_comm, mul_left_comm, mul_assoc] using h

/-- The sum of the first `n` cubes is the square of the `n`-th triangular number. -/
theorem cubeSum_eq_choose_sq (n : ℕ) :
    cubeSum n = (Nat.choose (n + 1) 2) ^ 2 := by
  have h := four_mul_cubeSum n
  have hc := two_mul_choose n
  have hsquare : (n * (n + 1)) ^ 2 = 4 * (Nat.choose (n + 1) 2) ^ 2 := by
    rw [← hc]
    ring
  have heq : 4 * cubeSum n = 4 * (Nat.choose (n + 1) 2) ^ 2 := by
    rw [h, hsquare]
  exact Nat.mul_left_cancel (by norm_num : 0 < 4) heq

/-- The sum of the first `n` cubes is always a perfect square. -/
theorem isSquare_cubeSum (n : ℕ) : IsSquare (cubeSum n) :=
  ⟨Nat.choose (n + 1) 2, by rw [cubeSum_eq_choose_sq, sq]⟩

/-- The sums of the first `n` cubes are strictly increasing. -/
theorem cubeSum_strictMono : StrictMono cubeSum := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [cubeSum_succ]
  exact Nat.lt_add_of_pos_right (by positivity)

end GoldbachCircleToolkit.CubeSum
