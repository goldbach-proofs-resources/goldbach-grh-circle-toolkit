/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rounding a fractional allocation to whole blocks

A strict fill threshold gives simultaneous control of retained dimension and
discarded value. With integral dimensions the strict inequality saves a full
unit of capacity, even when the original allocation is real. A single oversized
block witnesses sharpness.
-/

namespace GoldbachCircleToolkit.WholeBlockRetention

open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {d : I → ℕ} {x v : I → ℝ}

/-- Select blocks filled strictly beyond the fraction a / b. -/
theorem threshold (hx : ∀ i, 0 ≤ x i) (hd : ∀ i, x i ≤ d i)
    (hv : ∀ i, 0 ≤ v i) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ s : Finset I,
      (s.Nonempty → a * (↑(∑ i ∈ s, d i) : ℝ) < b * ∑ i, x i) ∧
      ∑ i ∈ univ \ s, (d i : ℝ) * v i ≤
        b / (b - a) * ∑ i, ((d i : ℝ) - x i) * v i := by
  let s := univ.filter (fun i => a * d i < b * x i)
  have hb := ha.trans hab.le
  refine ⟨s, ?_, ?_⟩
  · intro hs
    push_cast
    calc
      _ < b * ∑ i ∈ s, x i := by
        rw [mul_sum, mul_sum]
        exact sum_lt_sum_of_nonempty hs fun i hi => (mem_filter.mp hi).2
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hx i) hb
  · rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hab), sum_mul, mul_sum]
    refine le_trans (sum_le_sum (g := fun i => b * ((↑(d i) - x i) * v i)) ?_) ?_
    · intro i hi
      have h : b * x i ≤ a * d i := le_of_not_gt fun h =>
        (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _, h⟩)
      linarith only [mul_le_mul_of_nonneg_right h (hv i)]
    · exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
        mul_nonneg hb (mul_nonneg (sub_nonneg.mpr (hd i)) (hv i))

/-- A relative increase in capacity controls loss by the reciprocal slack. -/
theorem relative_budget (hx : ∀ i, 0 ≤ x i) (hd : ∀ i, x i ≤ d i)
    (hv : ∀ i, 0 ≤ v i) {H α : ℝ} (hH : ∑ i, x i ≤ H) (hα : 0 < α) :
    ∃ s : Finset I, (↑(∑ i ∈ s, d i) : ℝ) ≤ (1 + α) * H ∧
      ∑ i ∈ univ \ s, (d i : ℝ) * v i ≤
        (1 + 1 / α) * ∑ i, ((d i : ℝ) - x i) * v i := by
  obtain ⟨s, hs, ht⟩ := threshold hx hd hv (a := 1) (b := 1 + α)
    zero_le_one (by linarith)
  have hb : 0 ≤ 1 + α := by linarith
  refine ⟨s, ?_, ?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hH hb)
    rcases s.eq_empty_or_nonempty with he | he
    · simpa [he] using mul_nonneg hb (sum_nonneg (s := univ) fun i _ => hx i)
    · simpa using (hs he).le
  · rwa [add_sub_cancel_left, add_div, div_self hα.ne', add_comm (1 / α)] at ht

/-- The sharp guarantee with r additional dimensions, including r = 0. -/
theorem integer_budget (hx : ∀ i, 0 ≤ x i) (hd : ∀ i, x i ≤ d i)
    (hv : ∀ i, 0 ≤ v i) {H : ℕ} (hH : ∑ i, x i ≤ H) (r : ℕ) :
    ∃ s : Finset I, ∑ i ∈ s, d i ≤ H + r ∧
      ∑ i ∈ univ \ s, (d i : ℝ) * v i ≤
        ((H : ℝ) + r + 1) / (r + 1) * ∑ i, ((d i : ℝ) - x i) * v i := by
  have hr := Nat.cast_nonneg (α := ℝ) r
  have hh := Nat.cast_nonneg (α := ℝ) H
  obtain ⟨s, hs, ht⟩ := threshold hx hd hv hh (b := H + (r : ℝ) + 1) (by linarith)
  refine ⟨s, ?_, ?_⟩
  · rcases s.eq_empty_or_nonempty with he | he
    · simp [he]
    · have h := (hs he).trans_le (mul_le_mul_of_nonneg_left hH (by linarith))
      rw [mul_comm _ (H : ℝ)] at h
      have hlt := lt_of_mul_lt_mul_left h hh
      apply Nat.le_of_lt_succ
      exact_mod_cast hlt
  · rwa [show (H : ℝ) + r + 1 - H = r + 1 by ring] at ht

/-- At unit price, a single block of size H + r + 1 forces equality for
every feasible choice. Allocate H units fractionally to this block. -/
theorem single_block_sharp (H r : ℕ) (s : Finset Unit)
    (hs : ∑ _i ∈ s, (H + r + 1) ≤ H + r) :
    (∑ _i ∈ univ \ s, (↑(H + r + 1) : ℝ) * 1) =
      ((H : ℝ) + r + 1) / (r + 1) *
        ∑ _i : Unit, ((↑(H + r + 1) : ℝ) - H) * 1 := by
  have he : s = ∅ := by
    ext i
    simp only [notMem_empty, iff_false]
    intro hi
    have hl := single_le_sum (f := fun _ : Unit => H + r + 1)
      (fun _ _ => Nat.zero_le _) hi
    exact (Nat.lt_irrefl _) (Nat.lt_of_succ_le (hl.trans hs))
  have hr : (r : ℝ) + 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) r]
  simp [he, show (H : ℝ) + r + 1 - H = r + 1 by ring, div_mul_cancel₀ _ hr]

end GoldbachCircleToolkit.WholeBlockRetention
