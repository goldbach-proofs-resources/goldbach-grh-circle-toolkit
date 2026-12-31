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

import GoldbachCircleToolkit.HexagonalKit

namespace GoldbachCircleToolkitExamples.Hexagonal

open GoldbachCircleToolkit.Hexagonal

/-- The fifth hexagonal number is `45`. -/
theorem hexagonal_five_value : hexagonal 5 = 45 := by
  norm_num [hexagonal]

/-- Hexagonal numbers are triangular numbers at odd indices. -/
theorem hexagonal_choose_demo (n : ℕ) : hexagonal n = Nat.choose (2 * n) 2 :=
  hexagonal_eq_choose n

/-- A hexagonal number is odd exactly at an odd index. -/
theorem hexagonal_odd_demo (n : ℕ) : Odd (hexagonal n) ↔ Odd n :=
  odd_hexagonal_iff n

/-- The hexagonal recurrence. -/
theorem hexagonal_succ_demo (n : ℕ) : hexagonal (n + 1) = hexagonal n + (4 * n + 1) :=
  hexagonal_succ n

end GoldbachCircleToolkitExamples.Hexagonal
