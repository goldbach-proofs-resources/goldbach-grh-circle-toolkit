/-
Copyright (c) 2026 zhaojianqing93. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GoldbachCircleToolkit.DyadicMultiplicativeFourierL1Kit

open GoldbachCircleToolkit.DyadicMultiplicativeFourierL1

namespace GoldbachCircleToolkitExamples

/-- Exact DFT modulus product formula for any `2`-multiplicative phase function. -/
theorem dyadicMultFourierL1Demo_exactProd (θ : ℕ → ℝ) (m ξ : ℕ) :
    ‖dyadicDFT θ m ξ‖ =
      ∏ j ∈ Finset.range m, |Real.cos (Real.pi * (θ j - (ξ : ℝ) / ((2 ^ (m - j) : ℕ) : ℝ)))| :=
  norm_dyadicDFT_eq_prod θ m ξ

/-- Sub-square-root exponential `L¹` bound for arbitrary bit-phases `θ`. -/
theorem dyadicMultFourierL1Demo_l1Bound (θ : ℕ → ℝ) (m : ℕ) :
    ∑ ξ ∈ Finset.range (2 ^ m), ‖dyadicDFT θ m ξ‖ ≤
      Real.sqrt 2 * (2 + Real.sqrt 2) ^ ((m : ℝ) / 4) :=
  dyadicMult_dft_l1_le θ m

end GoldbachCircleToolkitExamples
