import Mathlib
import GoldbachCircleToolkit.DIProposition3Estimate127Kit

open GoldbachCircleToolkit.DICuspKloosterman
open GoldbachCircleToolkit.DIProposition3
open GoldbachCircleToolkit.DIProposition3Estimate127

/-- End-to-end worked example of `DIProposition3Estimate127Kit`: instantiating Deshouillers--Iwaniec
    (1982) Proposition 3 estimate `(1.27)` at `ε = 1 / 4`. -/
theorem diProposition3Estimate127KitDemo :
    ∃ C : ℝ, 0 < C ∧
      ∀ (P : CuspParameters) (N θ : ℝ) (b : ℕ → ℂ),
        0 < N → 1 ≤ P.modulusC → (P.modulusC : ℝ) < N →
        0 < θ → θ < 2 →
        ‖proposition3B N θ (P.modulusC : ℝ) b (cuspKloostermanSum P P.paperSelector)‖ ≤
          C * θ ^ (-(1 / 2 : ℝ)) * Real.sqrt (P.modulusC : ℝ) *
            N ^ ((1 / 2 : ℝ) + (1 / 4 : ℝ)) * proposition3CoefficientEnergy N b :=
  proposition3Estimate127_holds (1 / 4) (by norm_num)
