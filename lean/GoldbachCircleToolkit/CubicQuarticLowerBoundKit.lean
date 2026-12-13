import Mathlib

/-!
Copyright (c) 2026 goldbach-desk contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Cubic-times-quartic lower bound for the additive parameter

The hypothesis says that for every scale `δ` in `(0, 1]` the weight
`(2 * D / δ) ^ 3 * (a + D * δ) ^ 4 * E` is at least `1`. Because `δ` occurs both
with a negative power (through `2 * D / δ`) and with a positive power (inside
`(a + D * δ) ^ 4`), the weight has an interior minimum in the dimensionless
variable `t = D * δ / a`: it equals `(2048 / 27) * a * D ^ 6 * E` at `t = 3`.
Hence `a >= 27 / (2048 * D ^ 6 * E)`, and in particular the requested
`a >= 1 / (256 * D ^ 6 * E)`.

The two constants are separated on purpose. `three_four_one_lower_sharp` states
the sharp `27 / 2048` form, and `three_four_one_lower` states the `1 / 256` form
used by the task interface. The sharp form is attained exactly: at
`a = 27 / (2048 * D ^ 6 * E)` the critical scale `δ = 3 * a / D` is admissible
and the weight equals `1`, so no larger constant can be extracted from a
single-scale hypothesis of this shape.

Proof outline. First `a = 0` is excluded by the single admissible scale
`δ = 1 / (8 * D ^ 7 * E + 1)`, where the weight collapses to
`8 * D ^ 7 * E * δ < 1`. Then split on `3 * a <= D`. In the small branch the
critical scale `δ = 3 * a / D` lies in `(0, 1]` and the weight equals
`(2048 / 27) * a * D ^ 6 * E >= 1`. In the large branch `a > D / 3 >= 1 / 3`,
while `27 / (2048 * D ^ 6 * E) <= 1 / 3` because `D ^ 6 * E >= 1`.

Depends ONLY on Mathlib.
-/

namespace GoldbachCircleToolkit

namespace CubicQuarticLowerBound

/-- At the critical scale `δ = 3 * a / D` the weight collapses to
`(2048 / 27) * a * D ^ 6 * E`.

There `2 * D / δ = 2 * D ^ 2 / (3 * a)` and `a + D * δ = 4 * a`, so the product
is `(8 / 27) * (D ^ 6 / a ^ 3) * 256 * a ^ 4 * E`. The two hypotheses are exactly
the denominators that this computation clears. -/
private lemma collapse_at_threshold {a D E : ℝ} (ha : a ≠ 0) (hD : D ≠ 0) :
    (2 * D / (3 * a / D)) ^ 3 * (a + D * (3 * a / D)) ^ 4 * E
      = (2048 / 27) * a * D ^ 6 * E := by
  field_simp
  ring

/-- At `a = 0` the weight is linear in the scale: it collapses to
`8 * D ^ 7 * E * δ`. Both occurrences of `δ` cancel, `δ ^ 4 / δ ^ 3 = δ`.

This is the general form behind `collapse_at_zero`, stated for an arbitrary
non-zero scale so that only `δ ≠ 0` has to be supplied. -/
private lemma collapse_general {D E δ : ℝ} (hδ : δ ≠ 0) :
    (2 * D / δ) ^ 3 * (D * δ) ^ 4 * E = 8 * D ^ 7 * E * δ := by
  field_simp
  ring

/-- At the scale `δ = 1 / (8 * D ^ 7 * E + 1)` and at `a = 0` the weight collapses
to `8 * D ^ 7 * E / (8 * D ^ 7 * E + 1)`, which is strictly below `1`.

This is the single test scale that rules out the degenerate branch `a = 0`. -/
private lemma collapse_at_zero (D E : ℝ) (hT : 8 * D ^ 7 * E + 1 ≠ 0) :
    (2 * D / (1 / (8 * D ^ 7 * E + 1))) ^ 3
        * (D * (1 / (8 * D ^ 7 * E + 1))) ^ 4 * E
      = 8 * D ^ 7 * E / (8 * D ^ 7 * E + 1) := by
  have hδne : (1 : ℝ) / (8 * D ^ 7 * E + 1) ≠ 0 := div_ne_zero one_ne_zero hT
  rw [collapse_general hδne, mul_one_div]

/-- **Sharp lower bound.** A uniform bound `1 <= (2 * D / δ) ^ 3 * (a + D * δ) ^ 4 * E`
over all admissible scales `0 < δ <= 1` forces `a >= 27 / (2048 * D ^ 6 * E)`, which
is exactly the minimum of that weight over `δ > 0` divided by `D ^ 6 * E`. -/
theorem three_four_one_lower_sharp {a D E : ℝ} (ha : 0 ≤ a) (hD : 1 ≤ D) (hE : 1 ≤ E)
    (h : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → 1 ≤ (2 * D / δ) ^ 3 * (a + D * δ) ^ 4 * E) :
    27 / (2048 * D ^ 6 * E) ≤ a := by
  have hD0 : 0 < D := lt_of_lt_of_le zero_lt_one hD
  have hE0 : 0 < E := lt_of_lt_of_le zero_lt_one hE
  have hTpos : (0 : ℝ) < 8 * D ^ 7 * E + 1 := by positivity
  have ha0 : 0 < a := by
    rcases eq_or_lt_of_le ha with heq | hlt
    · exfalso
      have hδpos : 0 < 1 / (8 * D ^ 7 * E + 1) := by positivity
      have hTge : (1 : ℝ) ≤ 8 * D ^ 7 * E + 1 := by
        have hnonneg : (0 : ℝ) ≤ 8 * D ^ 7 * E := by positivity
        linarith
      have hδle : 1 / (8 * D ^ 7 * E + 1) ≤ 1 := by
        rw [div_le_one hTpos]
        exact hTge
      have hδ := h (1 / (8 * D ^ 7 * E + 1)) hδpos hδle
      rw [← heq, zero_add, collapse_at_zero D E (ne_of_gt hTpos)] at hδ
      have hlt1 : 8 * D ^ 7 * E / (8 * D ^ 7 * E + 1) < 1 := by
        rw [div_lt_one hTpos]
        linarith
      linarith
    · exact hlt
  by_cases hcase : 3 * a ≤ D
  · have hδ0pos : 0 < 3 * a / D := by positivity
    have hδ0le : 3 * a / D ≤ 1 := by
      rw [div_le_one hD0]
      exact hcase
    have hδ := h (3 * a / D) hδ0pos hδ0le
    rw [collapse_at_threshold (ne_of_gt ha0) (ne_of_gt hD0)] at hδ
    have hden : (0 : ℝ) < 2048 * D ^ 6 * E := by positivity
    have hkey : 27 ≤ a * (2048 * D ^ 6 * E) := by nlinarith [hδ]
    exact (div_le_iff₀ hden).mpr hkey
  · have hlt : D < 3 * a := not_le.mp hcase
    have ha3 : 1 / 3 < a := by nlinarith
    have hDE : (1 : ℝ) ≤ D ^ 6 * E := by
      have hD6 : (1 : ℝ) ≤ D ^ 6 := one_le_pow₀ hD
      nlinarith [hD6, hE]
    have hden : (0 : ℝ) < 2048 * D ^ 6 * E := by positivity
    have hsmall : 27 / (2048 * D ^ 6 * E) ≤ 1 / 3 := by
      rw [div_le_iff₀ hden]
      nlinarith [hDE]
    linarith

/-- **Requested lower bound.** The same hypothesis yields the weaker but
interface-level statement `1 / (256 * D ^ 6 * E) <= a`, obtained from
`three_four_one_lower_sharp` and `1 / 256 <= 27 / 2048`. -/
theorem three_four_one_lower {a D E : ℝ} (ha : 0 ≤ a) (hD : 1 ≤ D) (hE : 1 ≤ E)
    (h : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → 1 ≤ (2 * D / δ) ^ 3 * (a + D * δ) ^ 4 * E) :
    1 / (256 * D ^ 6 * E) ≤ a := by
  have hsharp := three_four_one_lower_sharp ha hD hE h
  have hD0 : 0 < D := lt_of_lt_of_le zero_lt_one hD
  have hE0 : 0 < E := lt_of_lt_of_le zero_lt_one hE
  have hden256 : (0 : ℝ) < 256 * D ^ 6 * E := by positivity
  have hden2048 : (0 : ℝ) < 2048 * D ^ 6 * E := by positivity
  have hcmp : 1 / (256 * D ^ 6 * E) ≤ 27 / (2048 * D ^ 6 * E) := by
    rw [div_le_div_iff₀ hden256 hden2048]
    nlinarith
  linarith

end CubicQuarticLowerBound

end GoldbachCircleToolkit
