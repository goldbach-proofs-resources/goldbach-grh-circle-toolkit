import Mathlib

/-
Copyright (c) 2026 Dr-HeartBeat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dr-HeartBeat

Quartic one-sided bound for the cosine on the nonnegative half-line (pure Mathlib).

For every real `x` with `0 ≤ x` the cosine is at most its quartic Taylor polynomial truncated
after the fourth power:

`Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24`.

Mathlib already has the opposite quadratic inequality `Real.one_sub_sq_div_two_le_cos`
(`Mathlib/Analysis/SpecialFunctions/Trigonometric/Bounds.lean:125`), and the two-sided quartic
remainder `Real.cos_bound` (`Mathlib/Analysis/Complex/Trigonometric.lean:875`), but the latter
holds only for `|x| ≤ 1` and carries the constant `5 / 96`, which is larger than `1 / 24`. The
present kit covers every `x ≥ 0` with the sharp constant `1 / 24`, so it is strictly stronger than
`Real.cos_bound` on `|x| ≤ 1` and it extends past that interval; it cannot be derived from
`Real.cos_bound`. The proof squares the cubic Taylor lower bound for `Real.sin (x / 2)` and reads
the result through the double-angle identity `Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2`; beyond
`x = 4` the polynomial alone already exceeds `1`, so `Real.cos_le_one` closes that range.

Main results (namespace `GoldbachCircleToolkit.CosQuarticBound`):

* `cos_le_one_sub_sq_div_two_add_pow_four_div` : the quartic upper bound for `0 ≤ x`;
* `abs_cos_sub_one_sub_sq_div_two_le` : the two-sided form
  `|Real.cos x - (1 - x ^ 2 / 2)| ≤ x ^ 4 / 24` for `0 ≤ x`, pairing the new upper bound with
  `Real.one_sub_sq_div_two_le_cos`;
* `cos_le_one_sub_eleven_div_twenty_four_mul_sq` : for `0 ≤ x ≤ 1` the quadratic majorant
  `Real.cos x ≤ 1 - 11 * x ^ 2 / 24`, obtained by bounding `x ^ 4` by `x ^ 2`.

Dependencies: `Mathlib` only. Expected kernel footprint
`[propext, Classical.choice, Quot.sound]`; no printing command is kept in the module body.
-/

namespace GoldbachCircleToolkit.CosQuarticBound

/-- For `4 ≤ x` the quartic polynomial is at least `1`: the difference is `x ^ 2 * (x ^ 2 - 12) / 24`,
and `x ^ 2 ≥ 16` makes both factors nonnegative. This is the auxiliary inequality behind the
large-`x` case of the main bound. -/
theorem one_le_quartic_poly_of_four_le {x : ℝ} (hx : 4 ≤ x) :
    (1 : ℝ) ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have hx2 : (16 : ℝ) ≤ x ^ 2 := by nlinarith
  have hprod : 0 ≤ x ^ 2 * (x ^ 2 - 12) :=
    mul_nonneg (sq_nonneg x) (by linarith)
  nlinarith [hprod]

/-- Case `x ≤ 4`: the cubic Taylor bound `Real.sin_ge_sub_cube` at `x / 2` is nonnegative there,
and squaring it turns `Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2` into the quartic upper bound. -/
theorem cos_le_quartic_of_le_four {x : ℝ} (hx : 0 ≤ x) (hx4 : x ≤ 4) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have hx2 : x ^ 2 ≤ 16 := by nlinarith [mul_self_le_mul_self hx hx4]
  have hx3 : x ^ 3 ≤ 16 * x := by nlinarith [hx2, hx]
  have hnonneg : 0 ≤ x / 2 - x ^ 3 / 48 := by linarith [hx3, hx]
  have hsin : x / 2 - (x / 2) ^ 3 / 6 ≤ Real.sin (x / 2) :=
    Real.sin_ge_sub_cube (x := x / 2) (by linarith)
  have hsin' : x / 2 - x ^ 3 / 48 ≤ Real.sin (x / 2) := by
    convert hsin using 2
    ring
  have hsq : (x / 2 - x ^ 3 / 48) ^ 2 ≤ (Real.sin (x / 2)) ^ 2 := by
    simpa only [pow_two] using mul_self_le_mul_self hnonneg hsin'
  have hcos : Real.cos x = 1 - 2 * (Real.sin (x / 2)) ^ 2 := by
    have h := Real.cos_two_mul_eq_one_sub (x := x / 2)
    rw [show 2 * (x / 2) = x by ring] at h
    exact h
  have hexp : 1 - 2 * (x / 2 - x ^ 3 / 48) ^ 2
      = 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 1152 := by ring
  have hx6 : 0 ≤ x ^ 6 := pow_nonneg hx 6
  linarith [hcos, hsq, hexp, hx6]

/-- Case `4 ≤ x`: the quartic polynomial is at least `1`, and the cosine never exceeds `1`. -/
theorem cos_le_quartic_of_four_le {x : ℝ} (hx : 4 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have hpoly := one_le_quartic_poly_of_four_le hx
  have hcos : Real.cos x ≤ 1 := Real.cos_le_one x
  linarith [hpoly, hcos]

/-- For every real `x` with `0 ≤ x`, the cosine is at most `1 - x ^ 2 / 2 + x ^ 4 / 24`. -/
theorem cos_le_one_sub_sq_div_two_add_pow_four_div {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  rcases le_total x 4 with h | h
  · exact cos_le_quartic_of_le_four hx h
  · exact cos_le_quartic_of_four_le h

/-- Two-sided quartic remainder for `0 ≤ x`: the cosine differs from `1 - x ^ 2 / 2` by at most
`x ^ 4 / 24`. The lower side is Mathlib's `Real.one_sub_sq_div_two_le_cos`, the upper side is
`cos_le_one_sub_sq_div_two_add_pow_four_div`. -/
theorem abs_cos_sub_one_sub_sq_div_two_le {x : ℝ} (hx : 0 ≤ x) :
    |Real.cos x - (1 - x ^ 2 / 2)| ≤ x ^ 4 / 24 := by
  have hupper := cos_le_one_sub_sq_div_two_add_pow_four_div hx
  have hlower : 1 - x ^ 2 / 2 ≤ Real.cos x := Real.one_sub_sq_div_two_le_cos (x := x)
  have h4 : 0 ≤ x ^ 4 / 24 := by positivity
  rw [abs_le]
  constructor <;> linarith [hupper, hlower, h4]

/-- On `0 ≤ x ≤ 1` the quartic term can be absorbed into the quadratic one, giving the pure
quadratic majorant `Real.cos x ≤ 1 - 11 * x ^ 2 / 24`. The constant `11 / 24` is the best one the
quartic bound yields on this interval, since `x ^ 4 ≤ x ^ 2` is an equality only at `x = 1`. -/
theorem cos_le_one_sub_eleven_div_twenty_four_mul_sq {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.cos x ≤ 1 - 11 * x ^ 2 / 24 := by
  have hupper := cos_le_one_sub_sq_div_two_add_pow_four_div hx
  have hx2 : x ^ 2 ≤ 1 := by nlinarith
  have h4 : x ^ 4 ≤ x ^ 2 := by
    calc x ^ 4 = x ^ 2 * x ^ 2 := by ring
      _ ≤ 1 * x ^ 2 := mul_le_mul_of_nonneg_right hx2 (sq_nonneg x)
      _ = x ^ 2 := one_mul _
  linarith [hupper, h4]

end GoldbachCircleToolkit.CosQuarticBound
