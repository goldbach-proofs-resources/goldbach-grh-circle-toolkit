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

import GoldbachCircleToolkit.OctagonalKit

namespace GoldbachCircleToolkitExamples.Octagonal

open GoldbachCircleToolkit.Octagonal

/-- The fifth octagonal number is `65`. -/
theorem octagonal_five_value : octagonal 5 = 65 := by
  norm_num [octagonal]

/-- An octagonal number is `n + 6 * choose n 2`. -/
theorem octagonal_choose_demo (n : ℕ) : octagonal n = n + 6 * Nat.choose n 2 :=
  octagonal_eq_add_choose n

/-- An octagonal number has the same parity as its index. -/
theorem octagonal_odd_demo (n : ℕ) : Odd (octagonal n) ↔ Odd n :=
  odd_octagonal_iff n

/-- The octagonal recurrence. -/
theorem octagonal_succ_demo (n : ℕ) : octagonal (n + 1) = octagonal n + (6 * n + 1) :=
  octagonal_succ n

end GoldbachCircleToolkitExamples.Octagonal
