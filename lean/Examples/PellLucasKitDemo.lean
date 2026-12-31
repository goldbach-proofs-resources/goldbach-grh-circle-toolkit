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

import GoldbachCircleToolkit.PellLucasKit

namespace GoldbachCircleToolkitExamples.PellLucas

open GoldbachCircleToolkit.PellLucas
open GoldbachCircleToolkit.PellNumbers

/-- The fourth Pell-Lucas number is `34`. -/
theorem pellLucas_four_value : pellLucas 4 = 34 := by
  norm_num [pellLucas]

/-- The third Pell-Lucas number is even. -/
theorem pellLucas_three_even : Even (pellLucas 3) :=
  pellLucas_even 3

/-- The Pell-Lucas numbers in terms of consecutive Pell numbers. -/
theorem pellLucas_formula_demo (n : ℕ) :
    (pellLucas n : ℤ) = 2 * ((pell (n + 1) : ℤ) - (pell n : ℤ)) :=
  pellLucas_eq n

/-- End-to-end demo of the Pell-Lucas norm identity. -/
theorem pellLucas_norm_demo (n : ℕ) :
    (pellLucas n : ℤ) ^ 2 - 8 * (pell n : ℤ) ^ 2 = 4 * (-1) ^ n :=
  pellLucas_sq_sub_eight_mul_pell_sq n

end GoldbachCircleToolkitExamples.PellLucas
