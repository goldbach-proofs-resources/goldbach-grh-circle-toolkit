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

import GoldbachCircleToolkit.PerrinKit

namespace GoldbachCircleToolkitExamples.Perrin

open GoldbachCircleToolkit.Perrin

/-- The Perrin number at index seven is `7`. -/
theorem perrin_seven_value : perrin 7 = 7 := by
  norm_num [perrin]

/-- The Perrin number at index eight is even. -/
theorem perrin_eight_even : Even (perrin 8) := by
  rw [even_perrin_iff]
  norm_num

/-- The Perrin number at index ten is odd. -/
theorem perrin_ten_odd : Odd (perrin 10) := by
  rw [odd_perrin_iff]
  norm_num

/-- The parity of the Perrin numbers has period seven. -/
theorem perrin_period_demo (n : ℕ) : perrin (n + 7) % 2 = perrin n % 2 :=
  perrin_mod_two_period_seven n

end GoldbachCircleToolkitExamples.Perrin
