import GoldbachCircleToolkit.HeckePoleBandsEvenKit

/-!
End-to-end demo for `HeckePoleBandsEvenKit`: exercises the exact arithmetic mean identity
`EvenKernel.power_eq` and the Deligne-conditional spectral energy bound `EvenKernel.power_bound`.
-/

set_option linter.concreteInstances false

namespace GoldbachCircleToolkitExamples.HeckePoleBandsEven

open Finset
open GoldbachCircleToolkit.HeckePoleLong

/-- Unconditional identity linking `EvenKernel.powerMean` to `normalizedTau`. -/
theorem heckePoleEvenPowerEqDemo (n k : ℕ) :
    HeckeShadow.EvenKernel.powerMean n k =
      (∑ p ∈ HeckeShadow.central n, HeckeShadow.normalizedTau (p ^ (2 * k))) /
        (HeckeShadow.central n).card :=
  HeckeShadow.EvenKernel.power_eq n k

/-- Conditional spectral-mode L2 bound under `HeckeDeligneData`. -/
theorem heckePoleEvenPowerBoundDemo [HeckeShadow.HeckeDeligneData] (n M : ℕ) :
    ∑ k ∈ Icc 2 M, (HeckeShadow.EvenKernel.mode n k / (HeckeShadow.central n).card) ^ 2 ≤
      ∑ k ∈ Icc 1 M, (HeckeShadow.EvenKernel.powerMean n k) ^ 2 :=
  HeckeShadow.EvenKernel.power_bound n M

end GoldbachCircleToolkitExamples.HeckePoleBandsEven
