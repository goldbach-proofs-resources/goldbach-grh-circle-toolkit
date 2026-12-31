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

import GoldbachCircleToolkit.TetrahedralKit

namespace GoldbachCircleToolkitExamples.Tetrahedral

open GoldbachCircleToolkit.Tetrahedral

/-- The fourth tetrahedral number is `20`. -/
theorem tetrahedral_four_value : tetrahedral 4 = 20 := by
  norm_num [tetrahedral, Nat.choose]

/-- The fifth tetrahedral number is odd. -/
theorem tetrahedral_five_odd : Odd (tetrahedral 5) :=
  (odd_tetrahedral_iff 5).2 (by norm_num)

/-- Closed form for the tetrahedral numbers. -/
theorem tetrahedral_closed_form_demo (n : ℕ) :
    6 * tetrahedral n = n * (n + 1) * (n + 2) :=
  tetrahedral_mul_six n

/-- The tetrahedral numbers are sums of triangular numbers. -/
theorem tetrahedral_sum_demo (n : ℕ) :
    tetrahedral n = ∑ k ∈ Finset.range n, triangular (k + 1) :=
  tetrahedral_eq_sum_range n

end GoldbachCircleToolkitExamples.Tetrahedral
