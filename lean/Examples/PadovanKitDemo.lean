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

import GoldbachCircleToolkit.PadovanKit

namespace GoldbachCircleToolkitExamples.Padovan

open GoldbachCircleToolkit.Padovan

/-- The Padovan number at index three is `2`. -/
theorem padovan_three_value : padovan 3 = 2 := by
  norm_num [padovan]

/-- The Padovan number at index four is even. -/
theorem padovan_four_even : Even (padovan 4) := by
  rw [even_padovan_iff]
  norm_num

/-- The Padovan number at index five is odd. -/
theorem padovan_five_odd : Odd (padovan 5) := by
  rw [odd_padovan_iff]
  norm_num

/-- End-to-end demo of the Padovan parity pattern. -/
theorem padovanDemo (n : ℕ) :
    padovan n % 2 =
      if n % 7 = 3 ∨ n % 7 = 4 ∨ n % 7 = 6 then 0 else 1 :=
  padovan_mod_two n

end GoldbachCircleToolkitExamples.Padovan
