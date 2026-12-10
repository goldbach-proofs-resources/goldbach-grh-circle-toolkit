/-
Copyright (c) 2026 zhaojianqing93. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GoldbachCircleToolkit.DyadicExpSumOrbitCountingKit

open GoldbachCircleToolkit.DyadicExpSumOrbitCounting

namespace GoldbachCircleToolkitExamples

/-- Dyadic exponential sum oscillation on a cell of width `≤ 2^(-ℓ)` is at most `4π`. -/
theorem dyadicExpSumOrbitCountingDemo_cellOscillation (ℓ : ℕ) (θ₁ θ₂ : ℝ)
    (h : |θ₁ - θ₂| ≤ (2 : ℝ) ^ (-(ℓ : ℤ))) :
    ‖dyadicExpSum ℓ θ₁ - dyadicExpSum ℓ θ₂‖ ≤ 4 * Real.pi :=
  dyadicExpSum_sub_norm_le_four_pi ℓ h

/-- Odd-modulus sparse large-value counting at `q = 9, L = 3, ℓ = 1, t = 2`. -/
theorem dyadicExpSumOrbitCountingDemo_oddModCount (β : ℝ) :
    (((Finset.univ : Finset (ZMod 9)ˣ).filter (fun a : (ZMod 9)ˣ =>
        (2 : ℝ) * Real.sqrt (3 : ℝ) ≤
          ‖dyadicExpSum 3 ((((a : ZMod 9).val : ℕ) : ℝ) / (9 : ℝ) + β)‖)).card : ℝ) ≤
      (900 : ℝ) * (9 : ℝ) * Real.exp (-(2 : ℝ) ^ 2 / 1024) := by
  refine card_large_dyadicExpSum_odd_mod_sqrt_le (q := 9) (L := 3) (ℓ := 1)
    (by decide) (by omega) (by norm_num) (by omega) (by omega) (by norm_num) ?_ β
  have h1 : (1 : ℝ) < Real.sqrt ((3 : ℕ) : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

/-- Orbit retention along multiplication by `2^k` in `(ZMod q)ˣ`. -/
theorem dyadicExpSumOrbitCountingDemo_orbitRetention {q : ℕ} [NeZero q] (hq : Odd q)
    (L k : ℕ) (a : (ZMod q)ˣ) (β : ℝ) :
    ‖dyadicExpSum L
        ((((((oddTwoPowUnit hq k * a : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℝ) / (q : ℝ)) + β) -
        dyadicExpSum L ((((a : ZMod q).val : ℕ) : ℝ) / (q : ℝ) + β)‖ ≤
      2 * (k : ℝ) + 4 * Real.pi * (2 : ℝ) ^ L * |β| :=
  dyadicExpSum_orbit_retention hq L k a β

end GoldbachCircleToolkitExamples
