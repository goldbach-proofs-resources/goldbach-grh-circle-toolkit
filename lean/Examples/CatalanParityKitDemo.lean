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

import GoldbachCircleToolkit.CatalanParityKit

namespace GoldbachCircleToolkitExamples.CatalanParity

open GoldbachCircleToolkit.CatalanParity

/-- The fourth Catalan number is even. -/
theorem catalan_four_even : Even (catalan 4) := by
  simpa using even_catalan_two_mul (m := 2) (by norm_num)

/-- The third Catalan number is odd, as `3 + 1 = 2 ^ 2`. -/
theorem catalan_three_odd : Odd (catalan 3) := by
  rw [odd_catalan_iff]
  exact ⟨2, by norm_num⟩

/-- The seventh Catalan number is odd, as `7 + 1 = 2 ^ 3`. -/
theorem catalan_seven_odd : Odd (catalan 7) := by
  rw [odd_catalan_iff]
  exact ⟨3, by norm_num⟩

/-- End-to-end demo of the odd and even characterizations. -/
theorem catalanParityDemo (n : ℕ) :
    (Odd (catalan n) ↔ ∃ k, n + 1 = 2 ^ k) ∧
      (Even (catalan n) ↔ ¬ ∃ k, n + 1 = 2 ^ k) :=
  ⟨odd_catalan_iff n, even_catalan_iff n⟩

end GoldbachCircleToolkitExamples.CatalanParity
