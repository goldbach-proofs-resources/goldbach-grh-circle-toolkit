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

import GoldbachCircleToolkit.CenteredOctagonalKit

namespace GoldbachCircleToolkitExamples.CenteredOctagonal

open GoldbachCircleToolkit.CenteredOctagonal

/-- The sixth centered octagonal number is `169`. -/
theorem centeredOctagonal_six_value : centeredOctagonal 6 = 169 := by
  norm_num [centeredOctagonal]

/-- A centered octagonal number is `1 + 8 * choose (n + 1) 2`. -/
theorem centeredOctagonal_choose_demo (n : ℕ) :
    centeredOctagonal n = 1 + 8 * Nat.choose (n + 1) 2 :=
  centeredOctagonal_eq_add_choose n

/-- A centered octagonal number is the `n`-th odd square. -/
theorem centeredOctagonal_odd_square_demo (n : ℕ) :
    centeredOctagonal n = (2 * n + 1) ^ 2 :=
  centeredOctagonal_eq_odd_square n

/-- The sum identity for the centered octagonal numbers. -/
theorem centeredOctagonal_sum_demo (n : ℕ) :
    3 * (∑ k ∈ Finset.range n, centeredOctagonal k) + n = 4 * n ^ 3 :=
  sum_centeredOctagonal n

/-- The centered octagonal recurrence. -/
theorem centeredOctagonal_succ_demo (n : ℕ) :
    centeredOctagonal (n + 1) = centeredOctagonal n + 8 * (n + 1) :=
  centeredOctagonal_succ n

end GoldbachCircleToolkitExamples.CenteredOctagonal
