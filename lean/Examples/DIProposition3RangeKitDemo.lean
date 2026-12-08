import GoldbachCircleToolkit.DIProposition3RangeKit

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit
open GoldbachCircleToolkit.DICuspKloosterman
open GoldbachCircleToolkit.DIProposition3
open GoldbachCircleToolkit.DIHybridLargeSieve

/-- Printed DI Proposition 3, inequality (1.27), in the complementary range
`N^{1−ε} ≤ c < N`, which printed page 256 covers by (1.26). -/
theorem diProposition3RangeEstimate127Demo :
    GoldbachCircleToolkit.proposition3Estimate127UpperRange :=
  GoldbachCircleToolkit.proposition3Estimate127UpperRange_holds

/-- The same range transfer with the explicit absolute constant, written in the
unfolded printed form `proposition3B`. -/
theorem diProposition3RangeExplicitConstantDemo (P : CuspParameters)
    {N θ ε : ℝ} (b : ℕ → ℂ) (hε : 0 < ε) (hθ0 : 0 < θ) (hθ2 : θ < 2)
    (hlo : N ^ ((1 : ℝ) - ε) ≤ (P.modulusC : ℝ))
    (hhi : (P.modulusC : ℝ) < N) :
    ‖proposition3B N θ (P.modulusC : ℝ) b
        (cuspKloostermanSum P P.paperSelector)‖ ≤
      GoldbachCircleToolkit.estimate127RangeConstant * θ ^ (-(1 / 2 : ℝ)) *
        Real.sqrt (P.modulusC : ℝ) * N ^ ((1 / 2 : ℝ) + ε) *
        proposition3CoefficientEnergy N b :=
  GoldbachCircleToolkit.proposition3B_le_estimate127_upperRange P b hε hθ0 hθ2 hlo hhi

/-- The printed estimate (1.26) with the extracted absolute constant, which the
range transfer consumes. -/
theorem diProposition3RangeEstimate126Demo (P : CuspParameters)
    {N θ : ℝ} (hN : 0 < N) (hθ : 0 < θ) (b : ℕ → ℂ) :
    ‖cuspProposition3BPaper P N θ b‖ ≤
      GoldbachCircleToolkit.estimate126Constant *
        ((P.modulusC : ℝ) + N + Real.sqrt (θ * (P.modulusC : ℝ) * N)) *
        dyadicCoefficientEnergy N b :=
  GoldbachCircleToolkit.norm_cuspProposition3BPaper_le_estimate126 P hN hθ b

end GoldbachCircleToolkitExamples
