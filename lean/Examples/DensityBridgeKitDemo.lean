/-
Copyright (c) 2026 Moskaunia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moskaunia
-/
import GoldbachCircleToolkit.DensityBridgeKit

open GoldbachCircleToolkit.DensityBridge

namespace GoldbachCircleToolkitExamples

/-- The density-to-mass bridge with every hypothesis explicit, together with the arithmetic bound
saying that a target coefficient of `10 ^ (-5)` needs a density below `1 / 1000`. -/
theorem densityBridgeDemo :
    (∀ (X : ℕ) (W S : Finset ℕ) (σ : ℝ) (large : ℕ → ℝ),
      1 ≤ X → S ⊆ W → 0 ≤ σ → σ * (W.card : ℝ) ≤ (S.card : ℝ) →
        (∀ n ∈ S, (132301/100000 : ℝ) * Real.log (X : ℝ) ≤ large n) →
        (∀ n ∈ W, 0 ≤ large n) →
        (σ * (132301/100000) : ℝ) * (W.card : ℝ) * Real.log (X : ℝ) ≤ ∑ n ∈ W, large n) ∧
      (1/100000 : ℝ) / (132301/100000) < 1/1000 := by
  refine ⟨?_, density_needed.2.2⟩
  intro X W S σ large hX hSW hσ hdens hlarge hnonneg
  exact hbig_of_density X hX W S hSW σ hσ hdens large hlarge hnonneg

end GoldbachCircleToolkitExamples
