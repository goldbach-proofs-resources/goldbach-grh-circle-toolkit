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

import GoldbachCircleToolkit.PoliteNumbersKit

namespace GoldbachCircleToolkitExamples.PoliteNumbers

open GoldbachCircleToolkit.PoliteNumbers

/-- `3 = 1 + 2` is polite. -/
theorem three_polite : IsPolite 3 := by
  refine ⟨2, 1, by norm_num, by norm_num, ?_⟩
  norm_num

/-- `5 = 2 + 3` is polite. -/
theorem five_polite : IsPolite 5 := by
  refine ⟨2, 2, by norm_num, by norm_num, ?_⟩
  norm_num

/-- `6 = 1 + 2 + 3` is polite. -/
theorem six_polite : IsPolite 6 := by
  refine ⟨3, 1, by norm_num, by norm_num, ?_⟩
  norm_num

/-- `4` is a power of two, hence not polite. -/
theorem four_not_polite : ¬ IsPolite 4 := by
  rw [isPolite_iff]
  rintro ⟨-, h⟩
  exact h ⟨2, by norm_num⟩

/-- End-to-end demo of the polite-number characterization. -/
theorem politeDemo (n : ℕ) :
    IsPolite n ↔ 0 < n ∧ ¬ ∃ r : ℕ, n = 2 ^ r :=
  isPolite_iff n

end GoldbachCircleToolkitExamples.PoliteNumbers
