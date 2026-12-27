/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.ProductBandEnergyKit

namespace GoldbachCircleToolkit.ProductBandEnergy
open CollisionEntropyUncertainty (mulSupport mulRepCount)
open Finset

/-- When the second set consists of zero, every positive label
contributes at the very same frequency. The multiplicity is sharp. -/
theorem zeroFrequencyDemo (V : Finset ℕ) (F : ℕ → ℂ) :
    (∑ m ∈ mulSupport V {0}, (mulRepCount V {0} m : ℝ) * ‖F m‖ ^ 2) =
      (V.card : ℝ) * ‖F 0‖ ^ 2 := by
  rw [← energy_eq]
  simp

end GoldbachCircleToolkit.ProductBandEnergy
