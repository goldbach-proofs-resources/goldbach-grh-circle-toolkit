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

import GoldbachCircleToolkit.TribonacciKit

namespace GoldbachCircleToolkitExamples.Tribonacci

open GoldbachCircleToolkit.Tribonacci

/-- The fifth Tribonacci number is `4`. -/
theorem tribonacci_five_value : tribonacci 5 = 4 := by
  norm_num [tribonacci]

/-- The fourth Tribonacci number is even. -/
theorem tribonacci_four_even : Even (tribonacci 4) := by
  rw [even_tribonacci_iff]
  norm_num

/-- The sixth Tribonacci number is odd. -/
theorem tribonacci_six_odd : Odd (tribonacci 6) := by
  rw [odd_tribonacci_iff]
  norm_num

/-- End-to-end demo of the Tribonacci parity period. -/
theorem tribonacciDemo (n : ℕ) :
    tribonacci n % 2 = if n % 4 < 2 then 0 else 1 :=
  tribonacci_mod_two n

end GoldbachCircleToolkitExamples.Tribonacci
