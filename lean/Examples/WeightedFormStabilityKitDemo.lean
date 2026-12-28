/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 dhw1225.

Original Lean development by dhw1225 with OpenAI GPT-6 in Codex.
-/
import GoldbachCircleToolkit.WeightedFormStabilityKit

namespace GoldbachCircleToolkit.WeightedFormStabilityDemo

open WeightedFormStability
open Finset
open scoped BigOperators ComplexConjugate

/-- Vary the function in a quadratic expression with a fixed complex weight.
The approximant needs no separate bound on its norm. -/
theorem weightedEnergyError {ι : Type*} [Fintype ι] {W f F : ι → ℂ}
    {δ : ℝ} (hδ : 0 ≤ δ) (hw : ∀ i, ‖W i‖ ≤ 1)
    (hf : ∑ i, ‖f i‖^2 ≤ 1) (herr : ∑ i, ‖f i - F i‖^2 ≤ δ^2) :
    ‖(∑ i, W i * f i * conj (f i)) - (∑ i, W i * F i * conj (F i))‖ ≤
      2*δ + δ^2 := by
  have h₁ : ∑ i, ‖f i‖^2 ≤ 1 * (1:ℝ)^2 := by simpa using hf
  have h₂ : ∑ i, ‖f i - F i‖^2 ≤ 1 * δ^2 := by simpa using herr
  exact (l2_difference zero_le_one zero_le_one zero_le_one zero_le_one hδ hδ
    hw h₁ h₁ h₂ h₂).trans_eq (by ring)

end GoldbachCircleToolkit.WeightedFormStabilityDemo
