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

import GoldbachCircleToolkit.RepunitKit

namespace GoldbachCircleToolkitExamples.Repunit

open GoldbachCircleToolkit.Repunit

/-- The three-digit repunit is `111`. -/
theorem repunit_three_value : repunit 3 = 111 := by
  norm_num [repunit]

/-- Every nonempty repunit is odd. -/
theorem repunit_four_odd : Odd (repunit 4) := by
  rw [Nat.odd_iff, repunit_mod_two]
  norm_num

/-- The two-digit repunit divides the six-digit repunit. -/
theorem repunit_two_dvd_repunit_six : repunit 2 ∣ repunit 6 := by
  rw [repunit_dvd_iff]
  norm_num

/-- End-to-end demo of the repunit divisibility criterion. -/
theorem repunitDvdDemo (m n : ℕ) : repunit m ∣ repunit n ↔ m ∣ n :=
  repunit_dvd_iff m n

end GoldbachCircleToolkitExamples.Repunit
