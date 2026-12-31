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

import GoldbachCircleToolkit.PellNumbersKit

namespace GoldbachCircleToolkitExamples.PellNumbers

open GoldbachCircleToolkit.PellNumbers

/-- The third Pell number is `5`. -/
theorem pell_three_value : pell 3 = 5 := by
  rw [show pell 3 = 2 * pell 2 + pell 1 from rfl]
  norm_num

/-- The fourth Pell number is even. -/
theorem pell_four_even : Even (pell 4) := by
  rw [even_pell_iff]
  norm_num

/-- The fifth Pell number is odd. -/
theorem pell_five_odd : Odd (pell 5) := by
  rw [odd_pell_iff]
  norm_num

/-- End-to-end demo of the Cassini-type identity. -/
theorem pellCassiniDemo (n : ℕ) :
    (pell (n + 1) : ℤ) ^ 2 - (pell n : ℤ) * (pell (n + 2) : ℤ) = (-1) ^ n :=
  pell_cassini n

end GoldbachCircleToolkitExamples.PellNumbers
