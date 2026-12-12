import GoldbachCircleToolkit.WeightedPrefixMomentKit
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace GoldbachCircleToolkitExamples

open Finset GoldbachCircleToolkit.WeightedPrefixMoment

/-- Weight each point by the k-th power of the total weight strictly after it.
Using the exact running sum as the bound yields an estimate using only total weight. -/
theorem weightedTailMomentDemo {α : Type*} [LinearOrder α] (k : ℕ) (s : Finset α)
    (w : α → ℝ) (hw : ∀ a ∈ s, 0 ≤ w a) :
    ((k : ℝ) + 1) * (∑ a ∈ s, w a * (∑ b ∈ s.filter (fun b => a < b), w b) ^ k) ≤
      (∑ a ∈ s, w a) ^ (k + 1) := by
  let u := fun a => ∑ b ∈ s.filter (fun b => b ≤ a), w b
  have hu (a : α) : u a ≤ ∑ b ∈ s, w b :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun b hb _ => hw b hb)
  have htail (a : α) : (∑ b ∈ s, w b) - u a = ∑ b ∈ s.filter (fun b => a < b), w b := by
    have h := sum_filter_add_sum_filter_not s (fun b => b ≤ a) w
    simp only [not_le] at h
    rw [sub_eq_iff_eq_add, add_comm]
    exact h.symm
  simpa only [htail] using weighted_moment_le k s w u (∑ a ∈ s, w a) (sum_nonneg hw)
    hw (fun _ _ => le_rfl) (fun a _ => hu a)

end GoldbachCircleToolkitExamples
