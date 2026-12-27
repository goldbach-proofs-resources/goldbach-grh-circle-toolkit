/-
Copyright (c) 2026 ftxj. Released under Apache-2.0.
-/
import GoldbachCircleToolkit.SignedLevelSetKit
import Mathlib.Tactic.NormNum

noncomputable section
open Finset GoldbachCircleToolkit.SignedLevelSetKit
namespace Examples.SignedLevelSetKitDemo

def sample : Finset ℕ := {0, 1, 2}
def height (i : ℕ) : ℝ := if i = 0 then 3 else 1
def score (i : ℕ) : ℝ := if i = 2 then 1 else -1

/-- The two entries at height one cancel at every tested score threshold.
    The negative score at height three contributes at most one extra count. -/
theorem sample_test : Test sample height score 1 3 0 0 1 := by
  intro r _ hr _ s hs hs1 _
  rw [levelExcess, ←sum_tailSign _ _ hs, upper, sum_filter, upper,
    sum_filter, zero_mul, zero_add]
  by_cases h : r ≤ 1 <;>
    norm_num [sample, sum_insert, height, score, tailSign, hr, h, hs1]

/-- Bounding the counts alone proves the weighted estimate. -/
theorem sample_bound : (∑ i ∈ sample, -(height i * score i)) ≤ 3 := by
  have hu : ∀ i ∈ sample, 1 ≤ height i ∧ height i ≤ 3 := by
    intro i _
    unfold height
    split <;> norm_num
  have hz : ∀ i ∈ sample, |score i| ≤ 1 := by
    intro i _
    unfold score
    split <;> norm_num
  simpa using weighted_bound (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hu hz sample_test

/-- This sample attains the bound. -/
theorem sample_exact : (∑ i ∈ sample, -(height i * score i)) = 3 := by
  norm_num [sample, height, score]

end Examples.SignedLevelSetKitDemo
end
