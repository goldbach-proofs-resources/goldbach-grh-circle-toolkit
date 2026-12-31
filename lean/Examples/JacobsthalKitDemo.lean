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

import GoldbachCircleToolkit.JacobsthalKit

namespace GoldbachCircleToolkitExamples.Jacobsthal

open GoldbachCircleToolkit.Jacobsthal

/-- The fourth Jacobsthal number is `5`. -/
theorem jacobsthal_four_value : jacobsthal 4 = 5 := by
  norm_num [jacobsthal]

/-- The fifth Jacobsthal number is `11`. -/
theorem jacobsthal_five_value : jacobsthal 5 = 11 := by
  norm_num [jacobsthal]

/-- The fourth Jacobsthal number is odd. -/
theorem jacobsthal_four_odd : Odd (jacobsthal 4) := by
  rw [odd_jacobsthal_iff]
  norm_num

/-- End-to-end demo of the consecutive-sum identity. -/
theorem jacobsthalDemo (n : ℕ) : jacobsthal n + jacobsthal (n + 1) = 2 ^ n :=
  jacobsthal_add_succ n

end GoldbachCircleToolkitExamples.Jacobsthal
