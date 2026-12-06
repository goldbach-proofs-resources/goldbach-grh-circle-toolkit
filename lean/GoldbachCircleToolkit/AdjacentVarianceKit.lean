/-
Copyright (c) 2026 YuanZ1949. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Population variance of a two-point sample

For a nonempty finite set `s`, a function `f : α → ℝ`, and a real `a` such that
`f x = a` or `f x = a + 1` for every `x ∈ s`, the population variance

  `finVariance s f = (∑ x ∈ s, (f x - mean) ^ 2) / s.card`,
  `mean = (∑ x ∈ s, f x) / s.card`

is at most `1 / 4`.

The key step is the general bound `finVariance_le_sum_sq_sub_const`: the variance
is at most the mean squared deviation from *any* constant `c`, because

  `∑ x ∈ s, (f x - mean) ^ 2 = ∑ x ∈ s, (f x - c) ^ 2 - s.card * (mean - c) ^ 2`.

Taking the midpoint `c = a + 1 / 2` makes every squared deviation equal to
`1 / 4`.

Mathlib has the measure-theoretic Popoviciu inequality
`ProbabilityTheory.variance_le_sq_of_bounded`; this module gives the elementary
Finset-level form together with the explicit two-point hypothesis, without
measure theory.

Independently authored; Apache-2.0; Mathlib only.
-/
import Mathlib

namespace GoldbachCircleToolkit.AdjacentVariance

open Finset

/-- Population variance of `f` over the finite set `s`. -/
noncomputable def finVariance {α : Type*} (s : Finset α) (f : α → ℝ) : ℝ :=
  (∑ x ∈ s, (f x - (∑ x ∈ s, f x) / s.card) ^ 2) / s.card

/-- **Deviation from an arbitrary constant.** For a nonempty finite set, the
population variance is at most the mean squared deviation from any constant `c`;
equality holds exactly when `c` is the mean. -/
theorem finVariance_le_sum_sq_sub_const {α : Type*} (s : Finset α) (f : α → ℝ) (c : ℝ)
    (hs : s.Nonempty) :
    finVariance s f ≤ (∑ x ∈ s, (f x - c) ^ 2) / s.card := by
  let m : ℝ := (s.card : ℝ)
  let mean : ℝ := (∑ x ∈ s, f x) / m
  change (∑ x ∈ s, (f x - mean) ^ 2) / m ≤ (∑ x ∈ s, (f x - c) ^ 2) / m
  have hm : 0 < m := by
    dsimp only [m]
    exact_mod_cast Finset.card_pos.mpr hs
  have hsum : (∑ x ∈ s, f x) = m * mean := by
    dsimp only [mean]
    rw [mul_div_cancel₀ _ hm.ne']
  have hident : (∑ x ∈ s, (f x - mean) ^ 2)
      = (∑ x ∈ s, (f x - c) ^ 2) - m * (mean - c) ^ 2 := by
    have hpt : ∀ x, (f x - mean) ^ 2
        = (f x - c) ^ 2 - 2 * (mean - c) * (f x - c) + (mean - c) ^ 2 := by
      intro x
      ring
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : (∑ x ∈ s, (f x - c)) = m * mean - m * c := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hsum]
    have h2 : (∑ x ∈ s, (mean - c) ^ 2) = m * (mean - c) ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have h3 : (∑ x ∈ s, 2 * (mean - c) * (f x - c))
        = 2 * (mean - c) * (∑ x ∈ s, (f x - c)) := by
      rw [Finset.mul_sum]
    rw [h3, h1, h2]
    ring
  have hle : (∑ x ∈ s, (f x - mean) ^ 2) ≤ ∑ x ∈ s, (f x - c) ^ 2 := by
    rw [hident]
    have hnonneg : 0 ≤ m * (mean - c) ^ 2 := mul_nonneg hm.le (sq_nonneg _)
    linarith
  exact div_le_div_of_nonneg_right hle hm.le

/-- **Two-point variance bound.** If every value of `f` on the nonempty finite
set `s` is either `a` or `a + 1`, then the population variance is at most
`1 / 4`. The bound is attained by any nonconstant two-point sample. -/
theorem finVariance_le_quarter_of_adjacent {α : Type*} (s : Finset α) (f : α → ℝ) (a : ℝ)
    (hs : s.Nonempty) (h : ∀ x ∈ s, f x = a ∨ f x = a + 1) :
    finVariance s f ≤ 1 / 4 := by
  let m : ℝ := (s.card : ℝ)
  let mean : ℝ := (∑ x ∈ s, f x) / m
  let c : ℝ := a + 1 / 2
  change (∑ x ∈ s, (f x - mean) ^ 2) / m ≤ 1 / 4
  have hm : 0 < m := by
    dsimp only [m]
    exact_mod_cast Finset.card_pos.mpr hs
  have hpoint : ∀ x ∈ s, (f x - c) ^ 2 = 1 / 4 := by
    intro x hx
    rcases h x hx with h' | h' <;> rw [h'] <;> dsimp only [c] <;> ring
  have hsum_point : (∑ x ∈ s, (f x - c) ^ 2) = m * (1 / 4) := by
    calc (∑ x ∈ s, (f x - c) ^ 2) = ∑ x ∈ s, (1 / 4 : ℝ) :=
          Finset.sum_congr rfl hpoint
      _ = m * (1 / 4) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hbound := finVariance_le_sum_sq_sub_const s f c hs
  change (∑ x ∈ s, (f x - mean) ^ 2) / m ≤ _ at hbound
  calc (∑ x ∈ s, (f x - mean) ^ 2) / m
      ≤ (∑ x ∈ s, (f x - c) ^ 2) / m := hbound
    _ = (m * (1 / 4)) / m := by rw [hsum_point]
    _ = 1 / 4 := by field_simp [hm.ne']

/-- **Integer-valued two-point variance bound.** If `g` takes only the values
`a` and `a + 1` on the nonempty finite set `s`, then the population variance of
the real-valued function `x ↦ (g x : ℝ)` is at most `1 / 4`. -/
theorem finVariance_intCast_le_quarter_of_adjacent {α : Type*} (s : Finset α) (g : α → ℤ)
    (a : ℤ) (hs : s.Nonempty) (h : ∀ x ∈ s, g x = a ∨ g x = a + 1) :
    finVariance s (fun x => (g x : ℝ)) ≤ 1 / 4 := by
  refine finVariance_le_quarter_of_adjacent s (fun x => (g x : ℝ)) (a : ℝ) hs ?_
  intro x hx
  rcases h x hx with h' | h'
  · left
    rw [h']
  · right
    rw [h']
    push_cast
    ring

end GoldbachCircleToolkit.AdjacentVariance
