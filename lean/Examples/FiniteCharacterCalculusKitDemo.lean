/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 dhw1225.

Original Lean development by dhw1225 with OpenAI GPT-6 in Codex.
-/
import GoldbachCircleToolkit.FiniteCharacterCalculusKit

namespace GoldbachCircleToolkit.FiniteCharacterCalculusDemo

open FiniteCharacterCalculus
open Finset Matrix
open scoped Classical MatrixOrder Matrix.Norms.L2Operator BigOperators Matrix

/-- A sharp spectral cutoff keeps at most the total energy.
There is no continuity assumption on the cutoff. -/
theorem thresholdEnergy {H : Type*} [Fintype H] [DecidableEq H] [AddCommGroup H]
    {A : Matrix H H ℂ} (hA : A.IsHermitian)
    (r : AddChar H ℂ → ℝ) (h : ∀ ψ, A *ᵥ charVec ψ = (r ψ:ℂ) • charVec ψ)
    (t : ℝ) (u : H → ℂ) :
    (star u ⬝ᵥ (cfc (fun x : ℝ => if t ≤ x then (1:ℝ) else 0) A *ᵥ u)).re ≤
      vecSq u := by
  rw [char_cfc hA _ r h, char_mass]
  refine expect_le_expect fun ψ _ => ?_
  split
  · rw [one_mul]
  · rw [zero_mul]
    exact sq_nonneg _

end GoldbachCircleToolkit.FiniteCharacterCalculusDemo
