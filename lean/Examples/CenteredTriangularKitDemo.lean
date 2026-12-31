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

import GoldbachCircleToolkit.CenteredTriangularKit

namespace GoldbachCircleToolkitExamples.CenteredTriangular

open GoldbachCircleToolkit.CenteredTriangular

/-- The fifth centered triangular number is `46`. -/
theorem centeredTriangular_five_value : centeredTriangular 5 = 46 := by
  norm_num [centeredTriangular]

/-- A centered triangular number is `1 + 3 * choose (n + 1) 2`. -/
theorem centeredTriangular_choose_demo (n : ℕ) :
    centeredTriangular n = 1 + 3 * Nat.choose (n + 1) 2 :=
  centeredTriangular_eq_add_choose n

/-- A centered triangular number satisfies `2 * c(n) = 3n^2 + 3n + 2`. -/
theorem centeredTriangular_two_mul_demo (n : ℕ) :
    2 * centeredTriangular n = 3 * n ^ 2 + 3 * n + 2 :=
  two_mul_centeredTriangular n

/-- A centered triangular number is odd exactly at indices 0 or 3 modulo 4. -/
theorem centeredTriangular_odd_demo (n : ℕ) :
    Odd (centeredTriangular n) ↔ n % 4 = 0 ∨ n % 4 = 3 :=
  odd_centeredTriangular_iff n

/-- The centered triangular recurrence. -/
theorem centeredTriangular_succ_demo (n : ℕ) :
    centeredTriangular (n + 1) = centeredTriangular n + 3 * (n + 1) :=
  centeredTriangular_succ n

end GoldbachCircleToolkitExamples.CenteredTriangular
