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

import GoldbachCircleToolkit.RamseyThreeThreeKit

namespace GoldbachCircleToolkitExamples.RamseyThreeThree

open GoldbachCircleToolkit.RamseyThreeThree

/-- Every symmetric coloring of `K₆` has a monochromatic triangle. -/
theorem six_vertices_have_mono :
    ∀ c : Coloring 6, SymmetricColoring c → HasMonoTriangle c :=
  fun c hc => exists_mono_triangle_six c hc

/-- The 5-cycle coloring is symmetric. -/
theorem five_cycle_symmetric : SymmetricColoring fiveCycleColoring :=
  fiveCycleColoring_symmetric

/-- The 5-cycle coloring has no monochromatic triangle. -/
theorem five_cycle_no_mono : ¬ HasMonoTriangle fiveCycleColoring :=
  fiveCycleColoring_no_mono

/-- In the 5-cycle coloring the edge `0-1` is red and the diagonal `0-2` is blue. -/
theorem five_cycle_colors : fiveCycleColoring 0 1 = true ∧ fiveCycleColoring 0 2 = false := by
  decide

/-- End-to-end statement `R(3,3) = 6`. -/
theorem ramseyThreeThreeDemo :
    (∀ c : Coloring 6, SymmetricColoring c → HasMonoTriangle c) ∧
      ∃ c : Coloring 5, SymmetricColoring c ∧ ¬ HasMonoTriangle c :=
  ramsey_three_three

end GoldbachCircleToolkitExamples.RamseyThreeThree
