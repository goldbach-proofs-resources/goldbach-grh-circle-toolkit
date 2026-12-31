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

import GoldbachCircleToolkit.BinomialDivisibilityKit

namespace GoldbachCircleToolkitExamples.BinomialDivisibility

open GoldbachCircleToolkit.BinomialDivisibility

/-- For `n = 6`, `k = 4`: `gcd 6 4 = 2`, so `6 / 2 = 3` divides `C(6,4) = 15`. -/
theorem six_choose_four : 3 ∣ Nat.choose 6 4 := by
  have h := div_gcd_dvd_choose (n := 6) (k := 4) (by norm_num)
  have hg : Nat.gcd 6 4 = 2 := by decide
  rw [hg] at h
  norm_num at h
  exact h

/-- For `n = 8`, `k = 6`: `gcd 8 6 = 2`, so `6 / 2 = 3` divides `C(7,5) = 21`. -/
theorem eight_choose_pred : 3 ∣ Nat.choose 7 5 := by
  have h := div_gcd_dvd_choose_pred (n := 8) (k := 6) (by norm_num) (by norm_num)
  have hg : Nat.gcd 8 6 = 2 := by decide
  rw [hg] at h
  norm_num at h
  exact h

/-- Since `5` and `2` are coprime, `5` divides `C(5,2) = 10`. -/
theorem five_choose_two : 5 ∣ Nat.choose 5 2 :=
  dvd_choose_of_coprime (n := 5) (k := 2) (by norm_num) (by decide)

/-- End-to-end demo of the two gcd-divisibility theorems. -/
theorem binomialDivisibilityDemo {n k : ℕ} (hn : n ≠ 0) :
    n / n.gcd k ∣ n.choose k :=
  div_gcd_dvd_choose hn

end GoldbachCircleToolkitExamples.BinomialDivisibility
