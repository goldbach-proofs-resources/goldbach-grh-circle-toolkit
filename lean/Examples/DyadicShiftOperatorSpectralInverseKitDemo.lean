/-
Copyright (c) 2026 zhaojianqing93. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GoldbachCircleToolkit.DyadicShiftOperatorSpectralInverseKit

open GoldbachCircleToolkit.DyadicShiftOperatorSpectralInverse

namespace GoldbachCircleToolkitExamples

/-- Binary run-boundary count is controlled by isolated transitions. -/
theorem dyadicShiftSpectralDemo_isolatedCard (M ξ : ℕ) :
    bitRunBoundaries M ξ ≤ 2 * (isolatedJumpIndices M ξ).card :=
  isolatedJumpIndices_card_ge M ξ

/-- At any binary transition `j < M - 1`, shifting by `M - 2 - j` forces `distInt ≥ 1/6`. -/
theorem dyadicShiftSpectralDemo_shiftSixth {M ξ j : ℕ} (hM : 2 ≤ M) (hj : j < M - 1)
    (hjump : Nat.testBit ξ (j + 1) ≠ Nat.testBit ξ j) :
    (1 / 6 : ℝ) ≤
      GoldbachCircleToolkit.distInt (((ξ * 2 ^ (M - 2 - j) : ℕ) : ℝ) / ((2 ^ M : ℕ) : ℝ)) :=
  distInt_dyadicShift_ge_sixth hM hj hjump

/-- Spectral inverse lower bound for the dyadic shift operator on `Z / 2^M Z`. -/
theorem dyadicShiftSpectralDemo_eigenLower (M ξ : ℕ) :
    (1 / 9 : ℝ) * (bitRunBoundaries M ξ : ℝ) / (M : ℝ) ≤
      (1 / (M : ℝ)) *
        ∑ a ∈ Finset.range M,
          (1 - Real.cos (2 * Real.pi * ((ξ * 2 ^ a : ℕ) : ℝ) / ((2 ^ M : ℕ) : ℝ))) :=
  dyadicShiftOp_eigen_realPart_lower M ξ

end GoldbachCircleToolkitExamples
