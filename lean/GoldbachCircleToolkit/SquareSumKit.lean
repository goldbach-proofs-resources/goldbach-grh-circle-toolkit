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
# Sums of squares

`squareSum n = 1^2 + 2^2 + ... + n^2` is the sum of the first `n` squares, also
called the `n`-th square pyramidal number. The module proves the recurrence, the
closed form `6 * squareSum n = n * (n + 1) * (2 * n + 1)`, strict monotonicity,
and records the first values.

*References:*
- [OEIS A000330: Square pyramidal numbers](https://oeis.org/A000330)
- [Wikipedia: Square pyramidal number](https://en.wikipedia.org/wiki/Square_pyramidal_number)
-/

namespace GoldbachCircleToolkit.SquareSum

/-- The sum of the squares of the first `n` positive integers:
`squareSum n = 1^2 + 2^2 + ... + n^2`. -/
def squareSum (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n + 1), k ^ 2

@[simp] theorem squareSum_zero : squareSum 0 = 0 := by
  simp [squareSum]

@[simp] theorem squareSum_one : squareSum 1 = 1 := by
  norm_num [squareSum]

@[simp] theorem squareSum_two : squareSum 2 = 5 := by
  norm_num [squareSum]

@[simp] theorem squareSum_three : squareSum 3 = 14 := by
  norm_num [squareSum]

/-- Extending the sum by the next square. -/
theorem squareSum_succ (n : ℕ) : squareSum (n + 1) = squareSum n + (n + 1) ^ 2 := by
  unfold squareSum
  rw [Finset.sum_range_succ]

/-- Six times the sum of the first `n` squares is `n * (n + 1) * (2 * n + 1)`. -/
theorem six_mul_squareSum (n : ℕ) :
    6 * squareSum n = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp [squareSum]
  | succ n ih =>
    rw [squareSum_succ, mul_add, ih]
    ring

/-- The sums of the first `n` squares are strictly increasing. -/
theorem squareSum_strictMono : StrictMono squareSum := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [squareSum_succ]
  exact Nat.lt_add_of_pos_right (by positivity)

/-- The sum of the first four squares is `30`. -/
theorem squareSum_four : squareSum 4 = 30 := by
  norm_num [squareSum]

end GoldbachCircleToolkit.SquareSum
