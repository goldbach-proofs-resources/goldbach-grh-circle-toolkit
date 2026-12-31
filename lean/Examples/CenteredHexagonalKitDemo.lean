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

import GoldbachCircleToolkit.CenteredHexagonalKit

namespace GoldbachCircleToolkitExamples.CenteredHexagonal

open GoldbachCircleToolkit.CenteredHexagonal

/-- The sixth centered hexagonal number is `127`. -/
theorem centeredHexagonal_six_value : centeredHexagonal 6 = 127 := by
  norm_num [centeredHexagonal]

/-- A centered hexagonal number is `1 + 6 * choose (n + 1) 2`. -/
theorem centeredHexagonal_choose_demo (n : ℕ) :
    centeredHexagonal n = 1 + 6 * Nat.choose (n + 1) 2 :=
  centeredHexagonal_eq_add_choose n

/-- A centered hexagonal number is the difference of consecutive cubes. -/
theorem centeredHexagonal_cube_demo (n : ℕ) :
    centeredHexagonal n = (n + 1) ^ 3 - n ^ 3 :=
  centeredHexagonal_eq_cube_sub_cube n

/-- Every centered hexagonal number is odd. -/
theorem centeredHexagonal_odd_demo (n : ℕ) : Odd (centeredHexagonal n) :=
  odd_centeredHexagonal n

/-- The first `n` centered hexagonal numbers sum to `n ^ 3`. -/
theorem centeredHexagonal_sum_demo (n : ℕ) :
    ∑ k ∈ Finset.range n, centeredHexagonal k = n ^ 3 :=
  sum_centeredHexagonal n

end GoldbachCircleToolkitExamples.CenteredHexagonal
