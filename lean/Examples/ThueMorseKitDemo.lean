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

import GoldbachCircleToolkit.ThueMorseKit

namespace GoldbachCircleToolkitExamples.ThueMorse

open GoldbachCircleToolkit.ThueMorse

/-- The first eight Thue–Morse values are `0, 1, 1, 0, 1, 0, 0, 1`. -/
theorem thueMorse_first_values :
    thueMorse 0 = 0 ∧ thueMorse 1 = 1 ∧ thueMorse 2 = 1 ∧ thueMorse 3 = 0 ∧
      thueMorse 4 = 1 ∧ thueMorse 5 = 0 ∧ thueMorse 6 = 0 ∧ thueMorse 7 = 1 := by
  decide

/-- The first eight Thue–Morse values sum to four. -/
theorem sum_first_eight :
    (∑ n ∈ Finset.range 8, thueMorse n) = 4 := by
  simpa using sum_range_two_mul_thueMorse 4

/-- End-to-end demo of the recurrences, the digit-sum description and the pair sum. -/
theorem thueMorseDemo (n : ℕ) :
    thueMorse (2 * n) = thueMorse n ∧
      thueMorse (2 * n + 1) = 1 - thueMorse n ∧
      thueMorse (2 * n) + thueMorse (2 * n + 1) = 1 ∧
      thueMorse n = (Nat.digits 2 n).sum % 2 :=
  ⟨thueMorse_two_mul n, thueMorse_two_mul_add_one n, thueMorse_two_mul_add_pair n,
    thueMorse_eq_digits_sum n⟩

end GoldbachCircleToolkitExamples.ThueMorse
