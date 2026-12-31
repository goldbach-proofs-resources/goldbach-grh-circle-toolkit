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

import GoldbachCircleToolkit.DerangementParityKit

namespace GoldbachCircleToolkitExamples.DerangementParity

open GoldbachCircleToolkit.DerangementParity

/-- The third derangement number is even. -/
theorem derangement_three_even : Even (numDerangements 3) := by
  rw [even_numDerangements_iff]
  norm_num

/-- The fourth derangement number is odd. -/
theorem derangement_four_odd : Odd (numDerangements 4) := by
  rw [odd_numDerangements_iff]
  norm_num

/-- The fifth derangement number is divisible by four. -/
theorem derangement_five_mod_four : numDerangements 5 % 4 = 0 := by
  rw [numDerangements_mod_four_of_odd_mod_four_one (by norm_num)]

/-- End-to-end demo of the parity and mod-four characterizations. -/
theorem derangementParityDemo (n : ℕ) :
    (Odd (numDerangements n) ↔ Even n) ∧
      (Even (numDerangements n) ↔ Odd n) ∧
      (numDerangements n % 4 =
        (if Even n then 1 else if n % 4 = 1 then 0 else 2)) :=
  ⟨odd_numDerangements_iff n, even_numDerangements_iff n, numDerangements_mod_four n⟩

end GoldbachCircleToolkitExamples.DerangementParity
