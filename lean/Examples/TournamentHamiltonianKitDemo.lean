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

import GoldbachCircleToolkit.TournamentHamiltonianKit

namespace GoldbachCircleToolkitExamples.TournamentHamiltonian

open GoldbachCircleToolkit.TournamentHamiltonian

/-- The cyclic tournament on three vertices, with `0 → 1 → 2 → 0`. -/
def cyclicThree : Tournament (Fin 3) where
  rel a b := b.val = (a.val + 1) % 3
  irrefl := by decide
  complete := by decide
  asymm := by decide

/-- Rédei's theorem applied to the three-vertex cyclic tournament. -/
theorem cyclicThree_has_hamiltonianPath :
    ∃ l : List (Fin 3), cyclicThree.IsHamiltonianPath l :=
  cyclicThree.exists_hamiltonianPath

/-- Every Hamiltonian path of the three-vertex cyclic tournament has length three. -/
theorem cyclicThree_path_length {l : List (Fin 3)} (h : cyclicThree.IsHamiltonianPath l) :
    l.length = 3 := by
  simpa using cyclicThree.length_eq_card h

end GoldbachCircleToolkitExamples.TournamentHamiltonian
