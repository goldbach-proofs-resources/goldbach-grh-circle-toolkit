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

import GoldbachCircleToolkit.CentralBinomialTwoAdicKit

namespace GoldbachCircleToolkitExamples.CentralBinomialTwoAdic

open GoldbachCircleToolkit.CentralBinomialTwoAdic

/-- `C(6,3) = 20` has 2-adic valuation two. -/
theorem centralBinom_three_valuation : (Nat.centralBinom 3).factorization 2 = 2 := by
  rw [factorization_centralBinom_two]
  decide

/-- `C(8,4) = 70` has 2-adic valuation one. -/
theorem centralBinom_four_valuation : (Nat.centralBinom 4).factorization 2 = 1 := by
  rw [factorization_centralBinom_two]
  decide

/-- `C(10,5) = 252` has 2-adic valuation two. -/
theorem centralBinom_five_valuation : (Nat.centralBinom 5).factorization 2 = 2 := by
  rw [factorization_centralBinom_two]
  decide

/-- `C(12,6) = 924` has 2-adic valuation two. -/
theorem centralBinom_six_valuation : (Nat.centralBinom 6).factorization 2 = 2 := by
  rw [factorization_centralBinom_two]
  decide

end GoldbachCircleToolkitExamples.CentralBinomialTwoAdic
