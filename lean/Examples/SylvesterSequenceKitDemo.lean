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

import GoldbachCircleToolkit.SylvesterSequenceKit

open Finset

namespace GoldbachCircleToolkitExamples.SylvesterSequence

open GoldbachCircleToolkit.SylvesterSequence

/-- The first five Sylvester numbers: `2, 3, 7, 43, 1807`. -/
theorem sylvester_first_values :
    sylvester 0 = 2 ∧ sylvester 1 = 3 ∧ sylvester 2 = 7 ∧
      sylvester 3 = 43 ∧ sylvester 4 = 1807 := by
  norm_num [sylvester_succ]

/-- The product of the first four terms is `s₄ - 1 = 1806`. -/
theorem product_first_four :
    (∏ k ∈ Finset.range 4, sylvester k) = 1806 := by
  rw [prod_sylvester_range]
  norm_num [sylvester_succ]

/-- The terms `s₂ = 7` and `s₅ = 3263443` are coprime. -/
theorem coprime_two_five : Nat.Coprime (sylvester 2) (sylvester 5) :=
  coprime_sylvester (by norm_num)

/-- The reciprocal identity for the first five terms. -/
theorem sum_inv_first_five :
    (∑ k ∈ Finset.range 5, (1 : ℚ) / (sylvester k : ℚ)) =
      1 - 1 / ((sylvester 5 : ℚ) - 1) :=
  sum_inv_sylvester_range 5

/-- End-to-end check using the growth, coprimality and Egyptian-fraction results. -/
theorem sylvesterSequenceDemo :
    (2 ≤ sylvester 3) ∧ sylvester 2 < sylvester 3 ∧
      Nat.Coprime (sylvester 1) (sylvester 3) ∧
      (∑ k ∈ Finset.range 3, (1 : ℚ) / (sylvester k : ℚ)) =
        1 - 1 / ((sylvester 3 : ℚ) - 1) :=
  ⟨sylvester_ge_two 3, sylvester_strictMono (by norm_num), coprime_sylvester (by norm_num),
    sum_inv_sylvester_range 3⟩

end GoldbachCircleToolkitExamples.SylvesterSequence
