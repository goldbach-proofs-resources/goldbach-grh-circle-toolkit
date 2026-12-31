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

import GoldbachCircleToolkit.PythagoreanDivisibilityKit

namespace GoldbachCircleToolkitExamples.PythagoreanDivisibility

open GoldbachCircleToolkit.PythagoreanDivisibility

/-- The primitive Pythagorean triple `(3, 4, 5)`. -/
theorem triple_three_four_five : PythagoreanTriple 3 4 5 := by
  norm_num [PythagoreanTriple]

/-- Its scaled triple `(6, 8, 10)`. -/
theorem triple_six_eight_ten : PythagoreanTriple 6 8 10 := by
  norm_num [PythagoreanTriple]

/-- For `(3, 4, 5)`, the leg product is divisible by 12. -/
theorem three_four_twelve : (12 : ℤ) ∣ 3 * 4 :=
  twelve_dvd_mul triple_three_four_five

/-- For `(3, 4, 5)`, the leg product is divisible by 3 and by 4. -/
theorem three_four_three_and_four : (3 : ℤ) ∣ 3 * 4 ∧ (4 : ℤ) ∣ 3 * 4 :=
  ⟨three_dvd_mul triple_three_four_five, four_dvd_mul triple_three_four_five⟩

/-- For `(3, 4, 5)`, the area `6` is divisible by 6. -/
theorem three_four_area_six : (6 : ℤ) ∣ (3 : ℤ) * 4 / 2 :=
  six_dvd_area triple_three_four_five

/-- For `(3, 4, 5)`, the product of all sides is divisible by 5. -/
theorem three_four_five_five : (5 : ℤ) ∣ 3 * 4 * 5 :=
  five_dvd_prod triple_three_four_five

/-- For the scaled triple `(6, 8, 10)`, the leg product is divisible by 12. -/
theorem six_eight_ten_twelve : (12 : ℤ) ∣ 6 * 8 :=
  twelve_dvd_mul triple_six_eight_ten

end GoldbachCircleToolkitExamples.PythagoreanDivisibility
