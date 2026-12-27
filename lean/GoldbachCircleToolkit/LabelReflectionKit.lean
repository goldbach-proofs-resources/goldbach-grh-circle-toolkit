/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith

namespace GoldbachCircleToolkit.LabelReflection
open Finset
section
variable {ι κ : Type*} [DecidableEq κ] (S : Finset ι) (T : Finset κ)
    (ℓ : ι → κ) (h : ∀ i ∈ S, ℓ i ∈ T)

include h

/-- Group signed products by common labels in a covering set. -/
theorem group_pair (c f : ι → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S, if ℓ i = ℓ j then c i * f j else 0) =
      ∑ a ∈ T, (∑ i ∈ S, if ℓ i = a then c i else 0) *
        (∑ j ∈ S, if ℓ j = a then f j else 0) := by
  simp only [sum_mul]
  simp only [mul_sum]
  rw [sum_comm (s := T)]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm (s := T)]
  refine sum_congr rfl fun j _ => ?_
  simp only [ite_mul, zero_mul, sum_ite_eq, ite_eq_left (h i hi)]
  by_cases he : ℓ i = ℓ j
  · simp [he]
  · simp [he, Ne.symm he]

/-- A signed collision sum is a sum of squares over labels. -/
theorem group_sq (f : ι → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S, if ℓ i = ℓ j then f i * f j else 0) =
      ∑ a ∈ T, (∑ i ∈ S, if ℓ i = a then f i else 0) ^ 2 := by
  simpa only [sq] using group_pair S T ℓ h f f

/-- Cauchy–Schwarz with the size of any finite label cover. -/
theorem label_bound (f : ι → ℝ) :
    (∑ i ∈ S, f i) ^ 2 ≤ (T.card : ℝ) *
      (∑ i ∈ S, ∑ j ∈ S, if ℓ i = ℓ j then f i * f j else 0) := by
  let g := fun a => ∑ i ∈ S, if ℓ i = a then f i else 0
  have he : (∑ a ∈ T, g a) = ∑ i ∈ S, f i := by
    unfold g
    rw [sum_comm]
    exact sum_congr rfl fun i hi => by simp [h i hi]
  rw [group_sq S T ℓ h f, ← he]
  simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] using
    sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℝ)) g

/-- Sum the collision bound coordinatewise for real vectors, allowing empty supports. -/
theorem vector_bound {δ : Type*} (D : Finset δ) (v : ι → δ → ℝ) :
    (∑ d ∈ D, (∑ i ∈ S, v i d) ^ 2) ≤ (T.card : ℝ) *
      (∑ i ∈ S, ∑ j ∈ S, if ℓ i = ℓ j then ∑ d ∈ D, v i d * v j d else 0) := by
  refine (sum_le_sum (s := D) fun d _ => label_bound S T ℓ h (fun i => v i d)).trans_eq ?_
  rw [← mul_sum, sum_comm (s := D)]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  by_cases he : ℓ i = ℓ j <;> simp [he]

end

/-- A symmetric weight gives identical totals to the two oriented far masks. -/
theorem split_sum {ι : Type*} (s : Finset ι) (w A D B : ι → ι → ℝ)
    (hw : ∀ i ∈ s, ∀ j ∈ s, w i j = w j i)
    (hb : ∀ i ∈ s, ∀ j ∈ s, A i j + A j i + D i j = B i j) :
    (∑ i ∈ s, ∑ j ∈ s, w i j * B i j) =
      (∑ i ∈ s, ∑ j ∈ s, w i j * D i j) + 2 * ∑ i ∈ s, ∑ j ∈ s, w i j * A i j := by
  have ht : (∑ i ∈ s, ∑ j ∈ s, w i j * A j i) =
      ∑ i ∈ s, ∑ j ∈ s, w i j * A i j := by
    conv_lhs => rw [sum_comm]
    refine sum_congr rfl fun j hj => sum_congr rfl fun i hi => ?_
    rw [hw i hi j hj]
  rw [two_mul, add_comm]
  conv_rhs => lhs; lhs; rw [← ht]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  rw [← hb i hi j hj, mul_add, mul_add, add_comm (w i j * A i j)]


/-- Lower bound for one orientation of a label-restricted Gram sum.
The remainder mask only needs an upper bound after pairing. Neither the vectors
nor the masks require any sign condition. The label cover must be nonempty. -/
theorem oriented_lower {ι κ δ : Type*} [DecidableEq κ]
    (S : Finset ι) (L : Finset κ) (tag : ι → κ) (D : Finset δ) (v : ι → δ → ℝ)
    (A R : ι → ι → ℝ) (hL : ∀ i ∈ S, tag i ∈ L) (hne : 0 < (L.card : ℝ))
    (hs : ∀ i ∈ S, ∀ j ∈ S, A i j + A j i + R i j =
      if tag i = tag j then (1 : ℝ) else 0)
    {B : ℝ} (hR : (∑ i ∈ S, ∑ j ∈ S, (∑ d ∈ D, v i d * v j d) * R i j) ≤ B) :
    (∑ d ∈ D, (∑ i ∈ S, v i d) ^ 2) / (2 * (L.card : ℝ)) - B / 2 ≤
      ∑ i ∈ S, ∑ j ∈ S, (∑ d ∈ D, v i d * v j d) * A i j := by
  let w := fun i j => ∑ d ∈ D, v i d * v j d
  have hw : ∀ i ∈ S, ∀ j ∈ S, w i j = w j i :=
    fun _ _ _ _ => sum_congr rfl fun _ _ => mul_comm _ _
  have h := split_sum S w A R (fun i j => if tag i = tag j then 1 else 0) hw hs
  simp only [w, mul_ite, mul_one, mul_zero] at h
  have hv := vector_bound S L tag hL D v
  rw [h, mul_comm (L.card : ℝ)] at hv
  rw [mul_comm 2 (L.card : ℝ), ← div_div]
  linarith only [(div_le_iff₀ hne).mpr hv, hR]

section
variable {ι : Type*} (S : Finset ι) (K : ι → ι → ℝ) (a : ι → ℝ)
  (hk : ∀ i ∈ S, ∀ j ∈ S, K i j = -K j i)

include hk

private theorem cancel : ∑ i ∈ S, ∑ j ∈ S, K i j * a i * a j = 0 := by
  have h : (∑ i ∈ S, ∑ j ∈ S, K i j * a i * a j) =
      -(∑ i ∈ S, ∑ j ∈ S, K i j * a i * a j) := by
    conv_lhs => rw [sum_comm]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [hk i hi j hj]
    simp only [neg_mul, mul_right_comm (K j i) (a i) (a j)]
  linarith only [h]

/-- Unit-bounded antisymmetric kernels charge only the weight mismatch. -/
theorem skew_bound (d : ι → ℝ) (h1 : ∀ i ∈ S, ∀ j ∈ S, |K i j| ≤ 1) :
    |∑ i ∈ S, ∑ j ∈ S, K i j * a i * d j| ≤
      (∑ i ∈ S, |a i|) * ∑ j ∈ S, |d j - a j| := by
  have he : (∑ i ∈ S, ∑ j ∈ S, K i j * a i * (d j - a j)) =
      ∑ i ∈ S, ∑ j ∈ S, K i j * a i * d j := by
    simp only [mul_sub, sum_sub_distrib, cancel S K a hk, sub_zero]
  rw [← he, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  rw [abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) (h1 i hi j hj))
    (abs_nonneg _)

end

end GoldbachCircleToolkit.LabelReflection
