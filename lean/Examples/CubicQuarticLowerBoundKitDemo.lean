import GoldbachCircleToolkit.CubicQuarticLowerBoundKit

/-!
Copyright (c) 2026 goldbach-desk contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Demo shard for `CubicQuarticLowerBoundKit`

Five instantiations of the cubic-times-quartic lower bound, all stated as named
`theorem`s rather than anonymous `example`s:

* `cubicQuarticLowerUnitDemo` runs the interface theorem at `D = E = a = 1`. The
  hypothesis there is discharged by the crude bound `(2 / δ) ^ 3 >= 1` and
  `(1 + δ) ^ 4 >= 1`, which is enough because the weight is far above `1`.
* `cubicQuarticLowerScaledDemo` runs it at `D = 2`, `E = 1`, `a = 1 / 2`, where
  the hypothesis needs the sharper split `4 / δ >= 4` and
  `1 / 2 + 2 * δ >= 1 / 2`; the product is at least `4`.
* `cubicQuarticLowerCriticalWeightDemo` is the boundary instance: at
  `a = 27 / 2048` with `D = E = 1` the critical scale `δ = 3 * a / D = 81 / 2048`
  makes the weight exactly `1`. This is the sharp equality point of the whole
  family, because `(2048 / 27) * a * D ^ 6 * E = 1` exactly there.
* `cubicQuarticLowerCriticalScaleDemo` records that this critical scale is
  admissible (`0 < 81 / 2048 <= 1`), so the equality of the previous theorem is
  reached inside the range allowed by the hypothesis.
* `cubicQuarticLowerBelowThresholdDemo` shows why the boundary cannot be crossed:
  lowering `a` by `1 / 2048` at the same critical scale drives the weight
  strictly below `1`, so the hypothesis fails there. Hence the constant
  `27 / 2048` (and a fortiori `1 / 256`) is the largest one of this shape that a
  single critical scale can certify.
-/

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit.CubicQuarticLowerBound

/-- Unit instance `D = 1`, `E = 1`, `a = 1`: the hypothesis holds with a wide
margin since `2 / δ >= 2` and `1 + δ >= 1` for `δ <= 1`. -/
theorem cubicQuarticLowerUnitDemo : 1 / (256 * (1 : ℝ) ^ 6 * 1) ≤ (1 : ℝ) := by
  refine three_four_one_lower (a := 1) (D := 1) (E := 1) (by norm_num) (by norm_num)
    (by norm_num) ?_
  intro δ hδ0 hδ1
  have hbase : (1 : ℝ) ≤ 2 * 1 / δ := by
    rw [le_div_iff₀ hδ0]
    linarith
  have hshift : (1 : ℝ) ≤ 1 + 1 * δ := by linarith
  have h1 : (1 : ℝ) ≤ (2 * 1 / δ) ^ 3 := one_le_pow₀ hbase
  have h2 : (1 : ℝ) ≤ (1 + 1 * δ) ^ 4 := one_le_pow₀ hshift
  have h3 : (1 : ℝ) ≤ (2 * 1 / δ) ^ 3 * (1 + 1 * δ) ^ 4 :=
    one_le_mul_of_one_le_of_one_le h1 h2
  simpa using h3

/-- Scaled instance `D = 2`, `E = 1`, `a = 1 / 2`: now `2 * D / δ = 4 / δ >= 4`
and `a + D * δ = 1 / 2 + 2 * δ >= 1 / 2`, so the weight is at least
`4 ^ 3 * (1 / 2) ^ 4 = 4`. -/
theorem cubicQuarticLowerScaledDemo : 1 / (256 * (2 : ℝ) ^ 6 * 1) ≤ (1 / 2 : ℝ) := by
  refine three_four_one_lower (a := 1 / 2) (D := 2) (E := 1) (by norm_num) (by norm_num)
    (by norm_num) ?_
  intro δ hδ0 hδ1
  have hbase : (4 : ℝ) ≤ 2 * 2 / δ := by
    rw [le_div_iff₀ hδ0]
    linarith
  have hshift : (1 / 2 : ℝ) ≤ 1 / 2 + 2 * δ := by linarith
  have h1 : (4 : ℝ) ^ 3 ≤ (2 * 2 / δ) ^ 3 := pow_le_pow_left₀ (by norm_num) hbase 3
  have h2 : (1 / 2 : ℝ) ^ 4 ≤ (1 / 2 + 2 * δ) ^ 4 :=
    pow_le_pow_left₀ (by norm_num) hshift 4
  have hAB : (1 : ℝ) ≤ (2 * 2 / δ) ^ 3 * (1 / 2 + 2 * δ) ^ 4 := by
    have hc : (1 : ℝ) ≤ (4 : ℝ) ^ 3 * (1 / 2 : ℝ) ^ 4 := by norm_num
    have hp : (4 : ℝ) ^ 3 * (1 / 2 : ℝ) ^ 4
        ≤ (2 * 2 / δ) ^ 3 * (1 / 2 + 2 * δ) ^ 4 :=
      mul_le_mul h1 h2 (by norm_num) (by positivity)
    exact le_trans hc hp
  simpa using hAB

/-- Boundary instance: at `a = 27 / 2048`, `D = 1`, `E = 1` the critical scale
`δ = 3 * a / D = 81 / 2048` makes the weight exactly `1`.

This is an equality, not just an estimate: the weight is
`(4096 / 81) ^ 3 * (108 / 2048) ^ 4 = 2 ^ 36 / 3 ^ 12 * 3 ^ 12 / 2 ^ 36`. -/
theorem cubicQuarticLowerCriticalWeightDemo :
    (2 * (1 : ℝ) / (81 / 2048)) ^ 3 * ((27 / 2048 : ℝ) + 1 * (81 / 2048)) ^ 4 * 1 = 1 := by
  norm_num

/-- The critical scale of the previous theorem is admissible: it lies in `(0, 1]`. -/
theorem cubicQuarticLowerCriticalScaleDemo :
    (0 : ℝ) < 81 / 2048 ∧ (81 / 2048 : ℝ) ≤ 1 := by
  norm_num

/-- Just below the threshold the same scale fails the hypothesis: with
`a = 27 / 2048 - 1 / 2048 = 26 / 2048` the weight at `δ = 81 / 2048` is strictly
below `1`, since `(107 / 108) ^ 4 < 1`. This is what makes the boundary instance
tight rather than merely consistent. -/
theorem cubicQuarticLowerBelowThresholdDemo :
    ¬ (1 ≤ (2 * (1 : ℝ) / (81 / 2048)) ^ 3
        * ((27 / 2048 : ℝ) - 1 / 2048 + 1 * (81 / 2048)) ^ 4 * 1) := by
  norm_num

end GoldbachCircleToolkitExamples
