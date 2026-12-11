/-
# Second-order Euler product bounds

A second-order refinement of the complement product estimate in
`GoldbachCircleToolkit.FiniteProductBounds`.  There,
`∏ (1 - a i) ≤ exp (-∑ a i)` is paired with the first-order union bound
`1 - ∑ a i ≤ ∏ (1 - a i)`; here the product is instead compared with the
exponential of the *quadratic* correction `-∑ (a i + (a i)^2)`, and the result is
turned into a two-sided bound and a logarithmic accuracy statement.

The pointwise input is the scalar inequality

* `exp (-(t + t^2)) ≤ 1 - t` for `0 ≤ t ≤ 1/2`,

obtained from `Real.quadratic_le_exp_of_nonneg` together with the cubic bound
`t^3 ≤ 1/8` on `[0, 1/2]`.  Because `log (1 - t) = -t + O(t^2)`, the packaged
`Finset` forms say that the logarithmic error of the Mertens product is
controlled by `∑ (a i)^2`:

* `exp (-∑ (a i + (a i)^2)) ≤ ∏ (1 - a i) ≤ exp (-∑ a i)`;
* `|log (∏ (1 - a i)) + ∑ a i| ≤ ∑ (a i)^2`.

These are the standard second-order steps when a Mertens-type product has to be
compared with the exponential of its prime reciprocal sum while keeping the
quadratic error.

Independently authored for the Goldbach research desk tooling; Apache-2.0;
Mathlib only.
-/
import Mathlib
import GoldbachCircleToolkit.FiniteProductBoundsKit

namespace GoldbachCircleToolkit.EulerProductSecondOrder

open Finset

variable {α : Type*}

/-- **Scalar second-order bound.** For `0 ≤ t ≤ 1/2` one has
`exp (-(t + t^2)) ≤ 1 - t`. -/
theorem exp_neg_sub_sq_le_one_sub {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    Real.exp (-(t + t ^ 2)) ≤ 1 - t := by
  have hs : (0 : ℝ) ≤ t + t ^ 2 := by nlinarith
  have hq : 1 + (t + t ^ 2) + (t + t ^ 2) ^ 2 / 2 ≤ Real.exp (t + t ^ 2) :=
    Real.quadratic_le_exp_of_nonneg hs
  have ht2 : t ^ 2 ≤ 1 / 4 := by nlinarith
  have ht3 : t ^ 3 ≤ 1 / 8 := by nlinarith
  have hrest : (0 : ℝ) ≤ 1 - t - t ^ 2 - t ^ 3 := by linarith
  have hfac : (1 - t) * (1 + (t + t ^ 2) + (t + t ^ 2) ^ 2 / 2) - 1
      = t ^ 2 * (1 - t - t ^ 2 - t ^ 3) / 2 := by ring
  have hpoly : (1 : ℝ) ≤ (1 - t) * (1 + (t + t ^ 2) + (t + t ^ 2) ^ 2 / 2) := by
    have hnn : (0 : ℝ) ≤ t ^ 2 * (1 - t - t ^ 2 - t ^ 3) / 2 :=
      div_nonneg (mul_nonneg (sq_nonneg t) hrest) (by norm_num)
    linarith
  have hmul : (1 - t) * (1 + (t + t ^ 2) + (t + t ^ 2) ^ 2 / 2)
      ≤ (1 - t) * Real.exp (t + t ^ 2) :=
    mul_le_mul_of_nonneg_left hq (by linarith)
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos (t + t ^ 2))]
  linarith

/-- **Second-order product lower bound.** For `0 ≤ a i ≤ 1/2` the product
`∏ (1 - a i)` dominates `exp (-∑ (a i + (a i)^2))`. -/
theorem exp_neg_sum_add_sq_le_prod_one_sub (s : Finset α) (a : α → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ a i) (h1 : ∀ i ∈ s, a i ≤ 1 / 2) :
    Real.exp (-∑ i ∈ s, (a i + (a i) ^ 2)) ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
      rw [Finset.prod_insert hx, Finset.sum_insert hx]
      have hx0 : 0 ≤ a x := h0 x (Finset.mem_insert_self x s)
      have hx1 : a x ≤ 1 / 2 := h1 x (Finset.mem_insert_self x s)
      have hs0 : ∀ i ∈ s, 0 ≤ a i := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
      have hs1 : ∀ i ∈ s, a i ≤ 1 / 2 := fun i hi => h1 i (Finset.mem_insert_of_mem hi)
      have ih' := ih hs0 hs1
      have hfac : Real.exp (-(a x + (a x) ^ 2)) ≤ 1 - a x :=
        exp_neg_sub_sq_le_one_sub hx0 hx1
      have hP : (0 : ℝ) ≤ ∏ i ∈ s, (1 - a i) :=
        Finset.prod_nonneg fun i hi => by linarith [hs1 i hi]
      have hE : (0 : ℝ) ≤ Real.exp (-∑ i ∈ s, (a i + (a i) ^ 2)) := (Real.exp_pos _).le
      have hsum : -((a x + (a x) ^ 2) + ∑ i ∈ s, (a i + (a i) ^ 2))
          = -(a x + (a x) ^ 2) + -∑ i ∈ s, (a i + (a i) ^ 2) := by ring
      rw [hsum, Real.exp_add]
      have s1 : Real.exp (-(a x + (a x) ^ 2)) * Real.exp (-∑ i ∈ s, (a i + (a i) ^ 2))
          ≤ (1 - a x) * Real.exp (-∑ i ∈ s, (a i + (a i) ^ 2)) :=
        mul_le_mul_of_nonneg_right hfac hE
      have s2 : (1 - a x) * Real.exp (-∑ i ∈ s, (a i + (a i) ^ 2))
          ≤ (1 - a x) * ∏ i ∈ s, (1 - a i) :=
        mul_le_mul_of_nonneg_left ih' (by linarith)
      linarith

/-- **Two-sided exponential sandwich.** For `0 ≤ a i ≤ 1/2`,
`exp (-∑ (a i + (a i)^2)) ≤ ∏ (1 - a i) ≤ exp (-∑ a i)`. -/
theorem exp_sandwich (s : Finset α) (a : α → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ a i) (h1 : ∀ i ∈ s, a i ≤ 1 / 2) :
    Real.exp (-∑ i ∈ s, (a i + (a i) ^ 2)) ≤ ∏ i ∈ s, (1 - a i)
      ∧ ∏ i ∈ s, (1 - a i) ≤ Real.exp (-∑ i ∈ s, a i) := by
  refine ⟨exp_neg_sum_add_sq_le_prod_one_sub s a h0 h1, ?_⟩
  exact FiniteProductBounds.prod_one_sub_le_exp_neg_sum s a fun i hi => by linarith [h1 i hi]

/-- **Logarithmic second-order accuracy.** For `0 ≤ a i ≤ 1/2` the logarithmic
error of the product against `-∑ a i` is bounded by `∑ (a i)^2`:
`|log (∏ (1 - a i)) + ∑ a i| ≤ ∑ (a i)^2`. -/
theorem abs_log_prod_one_sub_add_sum_le_sum_sq (s : Finset α) (a : α → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ a i) (h1 : ∀ i ∈ s, a i ≤ 1 / 2) :
    |Real.log (∏ i ∈ s, (1 - a i)) + ∑ i ∈ s, a i| ≤ ∑ i ∈ s, (a i) ^ 2 := by
  classical
  have hP : 0 < ∏ i ∈ s, (1 - a i) :=
    Finset.prod_pos fun i hi => by linarith [h1 i hi]
  have hlow := exp_neg_sum_add_sq_le_prod_one_sub s a h0 h1
  have hup := FiniteProductBounds.prod_one_sub_le_exp_neg_sum s a
    (fun i hi => by linarith [h1 i hi])
  have hlo : -∑ i ∈ s, (a i + (a i) ^ 2) ≤ Real.log (∏ i ∈ s, (1 - a i)) := by
    rw [Real.le_log_iff_exp_le hP]
    exact hlow
  have hhi : Real.log (∏ i ∈ s, (1 - a i)) ≤ -∑ i ∈ s, a i := by
    rw [Real.log_le_iff_le_exp hP]
    exact hup
  rw [Finset.sum_add_distrib] at hlo
  rw [abs_le]
  constructor <;> linarith

end GoldbachCircleToolkit.EulerProductSecondOrder
