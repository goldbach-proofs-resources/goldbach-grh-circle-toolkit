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

import GoldbachCircleToolkit.CubeSumKit

namespace GoldbachCircleToolkitExamples.CubeSum

open GoldbachCircleToolkit.CubeSum

/-- The sum of the first four cubes is `100`. -/
theorem cubeSum_four_value : cubeSum 4 = 100 := by
  norm_num [cubeSum]

/-- The sum of the first six cubes is a square. -/
theorem cubeSum_six_square : IsSquare (cubeSum 6) :=
  isSquare_cubeSum 6

/-- Nicomachus' identity in its division-free form. -/
theorem cubeSum_formula_demo (n : ℕ) :
    4 * cubeSum n = (n * (n + 1)) ^ 2 :=
  four_mul_cubeSum n

/-- The sum of the first `n` cubes is the square of the `n`-th triangular number. -/
theorem cubeSum_triangular_demo (n : ℕ) :
    cubeSum n = (Nat.choose (n + 1) 2) ^ 2 :=
  cubeSum_eq_choose_sq n

end GoldbachCircleToolkitExamples.CubeSum
