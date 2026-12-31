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

import GoldbachCircleToolkit.CenteredSquareKit

namespace GoldbachCircleToolkitExamples.CenteredSquare

open GoldbachCircleToolkit.CenteredSquare

/-- The third centered square number is `25`. -/
theorem centeredSquare_three_value : centeredSquare 3 = 25 := by
  norm_num [centeredSquare]

/-- The fifth centered square number is odd. -/
theorem centeredSquare_five_odd : Odd (centeredSquare 5) :=
  centeredSquare_odd 5

/-- The fourth centered square number is congruent to one modulo four. -/
theorem centeredSquare_four_mod_four : centeredSquare 4 % 4 = 1 :=
  centeredSquare_mod_four 4

/-- The sum identity for the centered square numbers. -/
theorem centeredSquare_sum_demo (n : ℕ) :
    3 * ∑ k ∈ Finset.range n, centeredSquare k = n * (2 * n ^ 2 + 1) :=
  three_mul_sum_range_centeredSquare n

end GoldbachCircleToolkitExamples.CenteredSquare
