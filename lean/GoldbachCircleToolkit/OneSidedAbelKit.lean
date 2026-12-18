/-
Copyright (c) 2026 Asaiuta. Released under Apache-2.0.

One-sided finite Abel summation on a translated interval. Original
formalization of `prefix_iff_weighted` and its harmonic specialization.
The sequence and prefix bound may have either sign.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace GoldbachCircleToolkit.OneSidedAbel

open Finset

variable {a w : ℕ → ℝ} {m n : ℕ} {B : ℝ}

/-- Keep the endpoint correction instead of replacing the final sum by `B`.
Only the successive differences of `w` enter, so `w` may even be negative. -/
theorem weighted_le_with_remainder (hmn : m < n)
    (hw : ∀ i ∈ Ioo m n, w (i + 1) ≤ w i)
    (ha : ∀ t ∈ Ioo m n, ∑ i ∈ Ioc m t, a i ≤ B) :
    ∑ i ∈ Ioc m n, w i * a i ≤
      w (m + 1) * B + w n * ((∑ i ∈ Ioc m n, a i) - B) := by
  induction n, hmn using Nat.le_induction with
  | base =>
    have h : Ioc m (m + 1) = {m + 1} := by ext; simp
    rw [h, sum_singleton, sum_singleton]
    exact le_of_eq (by ring)
  | succ t ht ih =>
    have sub : Ioo m t ⊆ Ioo m (t + 1) := fun i hi =>
      mem_Ioo.mpr ⟨(mem_Ioo.mp hi).1, Nat.lt_succ_of_lt (mem_Ioo.mp hi).2⟩
    have prev := ih (fun i hi => hw i (sub hi)) (fun i hi => ha i (sub hi))
    have hmem : t ∈ Ioo m (t + 1) := mem_Ioo.mpr ⟨ht, Nat.lt_succ_self t⟩
    have step := mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr (hw t hmem)) (sub_nonpos.mpr (ha t hmem))
    have top : Ioc m (t + 1) = insert (t + 1) (Ioc m t) := by ext; simp; omega
    have fresh : t + 1 ∉ Ioc m t := by simp
    rw [top, sum_insert fresh, sum_insert fresh]
    linarith only [prev, step]

/-- Prefix domination is equivalent to testing every nonnegative decreasing
weight on the interval. The right-to-left direction uses the step weights. -/
theorem prefix_iff_weighted (hmn : m < n) :
    (∀ t ∈ Ioc m n, ∑ i ∈ Ioc m t, a i ≤ B) ↔
    ∀ w : ℕ → ℝ, 0 ≤ w n → (∀ i ∈ Ioo m n, w (i + 1) ≤ w i) →
      ∑ i ∈ Ioc m n, w i * a i ≤ w (m + 1) * B := by
  constructor
  · intro ha w hn hw
    have h := weighted_le_with_remainder hmn hw (fun t ht =>
      ha t (mem_Ioc.mpr ⟨(mem_Ioo.mp ht).1, (mem_Ioo.mp ht).2.le⟩))
    exact h.trans (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hn
      (sub_nonpos.mpr (ha n (mem_Ioc.mpr ⟨hmn, le_rfl⟩)))))
  · intro h t ht
    obtain ⟨hlt, hle⟩ := mem_Ioc.mp ht
    let step (i : ℕ) : ℝ := if i ≤ t then 1 else 0
    have dec (i : ℕ) (_ : i ∈ Ioo m n) : step (i + 1) ≤ step i := by
      unfold step
      split_ifs <;> first | exact le_rfl | exact zero_le_one | omega
    have htest := h step (by unfold step; split <;> simp) dec
    have hf : (Ioc m n).filter (fun i => i ≤ t) = Ioc m t := by ext; simp; omega
    have heq (i : ℕ) : step i * a i = if i ≤ t then a i else 0 := by
      by_cases hi : i ≤ t <;> simp [step, hi]
    have hone : step (m + 1) = 1 := by simp [step, show m + 1 ≤ t from hlt]
    simp only [heq, hone, one_mul, ← sum_filter, hf] at htest
    exact htest

/-- The sharp harmonic multiplier at the first retained index. For a nonempty
interval there is no sign condition on the upper bound. -/
theorem harmonic_tail_le (hmn : m < n) (ha : ∀ t ∈ Ioc m n, ∑ i ∈ Ioc m t, a i ≤ B) :
    ∑ i ∈ Ioc m n, (i : ℝ)⁻¹ * a i ≤ ((m + 1 : ℕ) : ℝ)⁻¹ * B := by
  apply (prefix_iff_weighted hmn).mp ha (fun i => (i : ℝ)⁻¹) (by positivity)
  intro i hi
  have hi' : 0 < i := lt_of_le_of_lt (Nat.zero_le m) (mem_Ioo.mp hi).1
  apply inv_anti₀ <;> exact_mod_cast (by omega : _)

end GoldbachCircleToolkit.OneSidedAbel
