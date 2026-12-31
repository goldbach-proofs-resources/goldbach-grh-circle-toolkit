/-
Copyright (c) 2026 JHFYZ. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Example for the geometric sampling comparison adapted from public WK02,
goldbach-proofs PR #16118, commit d45ad830d6f08a31438bc97e73652f840896368d.
-/
import GoldbachCircleToolkit.GeometricLogSamplingKit

open GoldbachCircleToolkit.GeometricLogSampling
open scoped Classical

namespace GoldbachCircleToolkitExamples

/-- A decreasing function is allowed. It is enough that x * f x is nondecreasing
on the observation window. A value above 2τ then stays above τ for one octave. -/
theorem dyadicSuperlevelDemo {f : ℝ → ℝ} {l u τ : ℝ} {n : ℕ}
    (hf : Measurable f) (hmono : MonotoneOn (fun x => x * f x) (Set.Ico l u))
    (hl : 1 ≤ l) (hlu : l ≤ u) (hu : u ≤ 2 ^ n) (hτ : 0 ≤ τ) :
    logMass l u {x | 2 * τ < f x} ≤
        ((hits (grid 1 2 n) l u {x | τ < f x}).card + 1 : ℝ) * Real.log 2 ∧
    ((hits (grid 1 2 n) l u {x | 2 * τ < f x}).card - 1 : ℝ) * Real.log 2 ≤
        logMass l u {x | τ < f x} := by
  refine geometric_compare zero_lt_one (by norm_num) hl hlu (by simpa using hu)
    (measurableSet_lt measurable_const hf) (measurableSet_lt measurable_const hf) ?_
  intro x hx y hy hxy hyx
  have hx0 := (zero_lt_one.trans_le hl).trans_le hx.1.1
  apply (mul_lt_mul_iff_right₀ (hx0.trans_le hxy)).mp
  calc
    y * τ ≤ 2 * x * τ := mul_le_mul_of_nonneg_right hyx hτ
    _ = x * (2 * τ) := by ring
    _ < x * f x := mul_lt_mul_of_pos_left hx.2 hx0
    _ ≤ y * f y := hmono hx.1 hy hxy

/-- At an exact power, the upper endpoint belongs to neither the grid nor the window. -/
theorem geometricSingleCellDemo :
    (hits (grid 1 2 1) 1 2 Set.univ).card = 1 ∧
      logMass 1 2 Set.univ = Real.log 2 := by
  constructor
  · norm_num [hits, grid, Finset.range_one, Finset.filter_singleton]
  · rw [logMass, Set.inter_univ, MeasureTheory.integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2),
      integral_one_div_of_pos zero_lt_one (by norm_num), div_one]

end GoldbachCircleToolkitExamples
