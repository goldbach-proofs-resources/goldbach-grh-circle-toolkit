import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max

/-!
# Weighted moments from bounds on running sums

Let `w` be nonnegative on a finite linearly ordered set. Suppose `u a`
bounds the total weight through `a` from above and `u a ≤ T`. Subtract
each weight from `T` in increasing order. The drop in the `(k + 1)`-st
power of the remaining amount at `a` is at least
`(k + 1) * w a * (T - u a)^k`. These drops telescope.
The bounds `u a` need not increase with `a`.

Original formalization by githubofhuo with OpenAI GPT-6 via Codex CLI 0.177.3.
Released under the Apache License 2.0. See LICENSE.
-/

namespace GoldbachCircleToolkit.WeightedPrefixMoment

open Finset

/-- A lower bound for the increase of the power function over `[y, y + x]`. -/
lemma power_increment (k : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ((k : ℝ) + 1) * x * y ^ k ≤ (x + y) ^ (k + 1) - y ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h₁ := mul_le_mul_of_nonneg_right ih hy
    rw [mul_assoc, ← pow_succ, sub_mul, ← pow_succ] at h₁
    have h₂ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hy (le_add_of_nonneg_left hx) (k + 1)) hx
    rw [Nat.cast_succ, add_mul _ 1 x, one_mul, add_mul]
    refine (add_le_add h₁ h₂).trans_eq ?_
    rw [sub_add_eq_add_sub, mul_comm x, ← mul_add, add_comm y, ← pow_succ]

variable {α : Type*} [LinearOrder α]

/-- An upper bound on each running sum gives a bound on the total weight
and on its weighted moment. The last power retains the unused part of `T`. -/
theorem weighted_moment_with_remainder (k : ℕ) (s : Finset α) (w u : α → ℝ) (T : ℝ)
    (hT : 0 ≤ T) (hw : ∀ a ∈ s, 0 ≤ w a)
    (hprefix : ∀ a ∈ s, (∑ b ∈ s.filter (fun b => b ≤ a), w b) ≤ u a)
    (hu : ∀ a ∈ s, u a ≤ T) :
    (∑ a ∈ s, w a) ≤ T ∧
      ((k : ℝ) + 1) * (∑ a ∈ s, w a * (T - u a) ^ k) ≤
        T ^ (k + 1) - (T - ∑ a ∈ s, w a) ^ (k + 1) := by
  induction s using induction_on_max with
  | empty => simp [hT]
  | insert a s hmax ih =>
    have ha : a ∉ s := fun ha => (hmax a ha).false
    have hprev : ∀ b ∈ s, (∑ c ∈ s.filter (fun c => c ≤ b), w c) ≤ u b := by
      intro b hb
      have h := hprefix b (mem_insert_of_mem hb)
      rwa [filter_insert, ite_eq_right (not_le_of_gt (hmax b hb))] at h
    have hsum := (ih (fun b hb => hw b (mem_insert_of_mem hb)) hprev
      (fun b hb => hu b (mem_insert_of_mem hb))).2
    have hlast := hprefix a (mem_insert_self _ _)
    have hfull : (insert a s).filter (fun b => b ≤ a) = insert a s := by
      refine filter_eq_self.mpr ?_
      intro b hb
      rcases mem_insert.mp hb with rfl | hb
      · exact le_rfl
      · exact (hmax b hb).le
    rw [hfull, sum_insert ha] at hlast
    have hwa := hw a (mem_insert_self _ _)
    have hua := hu a (mem_insert_self _ _)
    have htotal := hlast.trans hua
    have hpow := pow_le_pow_left₀ (sub_nonneg.mpr hua) (sub_le_sub_left hlast T) k
    have hc : 0 ≤ ((k : ℝ) + 1) * w a :=
      mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) hwa
    have hstep := (mul_le_mul_of_nonneg_left hpow hc).trans
      (power_increment k hwa (sub_nonneg.mpr htotal))
    have hrest : w a + (T - (w a + ∑ b ∈ s, w b)) = T - ∑ b ∈ s, w b := by
      rw [add_comm (w a) (∑ b ∈ s, w b), ← sub_sub, add_comm, sub_add_cancel]
    rw [hrest] at hstep
    rw [sum_insert ha, sum_insert ha, mul_add, ← mul_assoc]
    refine ⟨htotal, (add_le_add hstep hsum).trans_eq ?_⟩
    rw [add_comm, sub_add_sub_cancel]

/-- Dropping the nonnegative remainder gives a bound in terms of `T` alone. -/
theorem weighted_moment_le (k : ℕ) (s : Finset α) (w u : α → ℝ) (T : ℝ)
    (hT : 0 ≤ T) (hw : ∀ a ∈ s, 0 ≤ w a)
    (hprefix : ∀ a ∈ s, (∑ b ∈ s.filter (fun b => b ≤ a), w b) ≤ u a)
    (hu : ∀ a ∈ s, u a ≤ T) :
    ((k : ℝ) + 1) * (∑ a ∈ s, w a * (T - u a) ^ k) ≤ T ^ (k + 1) := by
  obtain ⟨h, h'⟩ := weighted_moment_with_remainder k s w u T hT hw hprefix hu
  exact h'.trans (sub_le_self _ (pow_nonneg (sub_nonneg.mpr h) _))

end GoldbachCircleToolkit.WeightedPrefixMoment
