/-
Copyright (c) 2026 zhaojianqing93. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GoldbachCircleToolkit.DyadicAlmostInvariantSpectralKit

open scoped BigOperators
open GoldbachCircleToolkit.DyadicAlmostInvariantSpectral

namespace GoldbachCircleToolkitExamples

/-- Exact combinatorial entropy bound on 4-bit numbers with at most 1 bit flip. -/
theorem dyadicAlmostInvariantDemo_bitFlipCount :
    ((Finset.range (2 ^ 4)).filter (fun r => bitFlipCount 4 r ≤ 1)).card ≤
      2 * ∑ k ∈ Finset.range 2, Nat.choose 3 k :=
  card_bitFlipCount_le 4 1

/-- Doubling fixed-point reduction on the dyadic exponential average. -/
theorem dyadicAlmostInvariantDemo_doublingReduction (θ η : ℝ) :
    (2 * dyadicSinSqAvg 8 θ ≤ η → 1 - η ≤ ‖dyadicExpAvg 8 θ‖) ∧
    (1 - η ≤ ‖dyadicExpAvg 8 θ‖ → 2 * dyadicSinSqAvg 8 θ ≤ 4 * η + 2 / (8 : ℝ)) :=
  doubling_fixed_point_reduction (by decide : 0 < 8) θ η

/-- Odd-denominator 2-adic orbit hits `[q/4, 3q/4]` for `q = 7, a = 1`. -/
theorem dyadicAlmostInvariantDemo_oddOrbit :
    ∃ t ≤ Nat.log 2 7,
      7 ≤ 4 * HMod.hMod (2 ^ t * 1) 7 ∧ 4 * HMod.hMod (2 ^ t * 1) 7 ≤ 3 * 7 :=
  odd_mod_doubling_hit_middle (by decide : 3 ≤ 7) (by decide : 1 ≤ 1) (by decide : 1 < 7)

end GoldbachCircleToolkitExamples
