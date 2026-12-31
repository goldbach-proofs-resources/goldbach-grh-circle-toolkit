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

import GoldbachCircleToolkit.SquareSumKit

namespace GoldbachCircleToolkitExamples.SquareSum

open GoldbachCircleToolkit.SquareSum

/-- The fifth square pyramidal number is `55`. -/
theorem squareSum_five_value : squareSum 5 = 55 := by
  norm_num [squareSum]

/-- The recurrence for the sums of squares. -/
theorem squareSum_succ_demo (n : ℕ) :
    squareSum (n + 1) = squareSum n + (n + 1) ^ 2 :=
  squareSum_succ n

/-- The closed form for the sum of the first `n` squares. -/
theorem squareSum_formula_demo (n : ℕ) :
    6 * squareSum n = n * (n + 1) * (2 * n + 1) :=
  six_mul_squareSum n

/-- The sums of squares are strictly increasing. -/
theorem squareSum_strictMono_demo : StrictMono squareSum :=
  squareSum_strictMono

end GoldbachCircleToolkitExamples.SquareSum
