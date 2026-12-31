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

import GoldbachCircleToolkit.ErdosSzekeresKit

namespace GoldbachCircleToolkitExamples.ErdosSzekeres

open GoldbachCircleToolkit.ErdosSzekeres

/-- The square case `r = s = 2`: every sequence of five distinct naturals has an
increasing or decreasing subsequence of length three. -/
theorem five_terms_monotone (f : Fin 5 → ℕ) (hf : Function.Injective f) :
    (∃ l : List (Fin 5), l.length = 3 ∧ IsIncreasingSubsequence f l) ∨
      (∃ l : List (Fin 5), l.length = 3 ∧ IsDecreasingSubsequence f l) :=
  erdos_szekeres 2 2 f hf

/-- The concrete sequence `3, 1, 4, 2, 5`. -/
def fiveTermSequence : Fin 5 → ℕ
  | 0 => 3
  | 1 => 1
  | 2 => 4
  | 3 => 2
  | 4 => 5

theorem fiveTermSequence_injective : Function.Injective fiveTermSequence := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [fiveTermSequence]

/-- The concrete sequence has an increasing subsequence at indices `1, 3, 4` (values
`1, 2, 5`). -/
theorem fiveTermSequence_increasing :
    IsIncreasingSubsequence fiveTermSequence [1, 3, 4] := by
  decide

/-- End-to-end demo of the Erdős–Szekeres theorem. -/
theorem erdosSzekeresDemo (r s : ℕ) (f : Fin (r * s + 1) → ℕ)
    (hf : Function.Injective f) :
    (∃ l : List (Fin (r * s + 1)), l.length = r + 1 ∧ IsIncreasingSubsequence f l) ∨
      (∃ l : List (Fin (r * s + 1)), l.length = s + 1 ∧ IsDecreasingSubsequence f l) :=
  erdos_szekeres r s f hf

end GoldbachCircleToolkitExamples.ErdosSzekeres
