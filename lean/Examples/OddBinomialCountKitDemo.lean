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

import GoldbachCircleToolkit.OddBinomialCountKit

namespace GoldbachCircleToolkitExamples.OddBinomialCount

open GoldbachCircleToolkit.OddBinomialCount

/-- Row `5` (`1, 5, 10, 10, 5, 1`) has four odd entries. -/
theorem five_row_odd : oddBinomialCount 5 = 4 := by
  rw [oddBinomialCount_eq_two_pow_binaryWeight]
  decide

/-- Row `7` (`1, 7, 21, 35, 35, 21, 7, 1`) has eight odd entries. -/
theorem seven_row_odd : oddBinomialCount 7 = 8 := by
  rw [oddBinomialCount_eq_two_pow_binaryWeight]
  decide

/-- Row `8` has two odd entries (`1` and `1`). -/
theorem eight_row_odd : oddBinomialCount 8 = 2 := by
  rw [oddBinomialCount_eq_two_pow_binaryWeight]
  decide

/-- The closed form via the sum of base-two digits, for all rows. -/
theorem digits_formula (n : ℕ) :
    oddBinomialCount n = 2 ^ (Nat.digits 2 n).sum :=
  oddBinomialCount_eq_two_pow_digits_sum n

/-- End-to-end demo of the two closed forms. -/
theorem oddBinomialCountDemo (n : ℕ) :
    oddBinomialCount n = 2 ^ binaryWeight n ∧
      oddBinomialCount n = 2 ^ (Nat.digits 2 n).sum :=
  ⟨oddBinomialCount_eq_two_pow_binaryWeight n, oddBinomialCount_eq_two_pow_digits_sum n⟩

end GoldbachCircleToolkitExamples.OddBinomialCount
