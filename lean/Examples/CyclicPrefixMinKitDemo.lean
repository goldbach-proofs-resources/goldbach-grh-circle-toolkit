/-
Copyright (c) 2026 ftxj. Released under Apache-2.0.
-/
import GoldbachCircleToolkit.CyclicPrefixMinKit
import Mathlib.Tactic.NormNum

noncomputable section
open Finset GoldbachCircleToolkit.CyclicPrefixMinKit
namespace Examples.CyclicPrefixMinKitDemo

/-- Repeat the block −2, 3, 3. -/
def sample (i : ℕ) : ℝ := if i % 3 = 0 then -2 else 3

theorem period (i : ℕ) : sample (i + 3) = sample i := by
  have eq : (i + 3) % 3 = i % 3 := by omega
  unfold sample
  rw [eq]

/-- Over all three starting positions the positive minima add up to four. -/
theorem total_four :
    (∑ i ∈ range 3, positiveMin (by decide : 0 < 3) (partialSum sample) i) = 4 := by
  have block : (∑ i ∈ range 3, sample i) = 4 := by
    norm_num [sample, sum_range_succ]
  rw [(cyclic (by decide : 0 < 3) sample period).1, block, max_eq_left (by norm_num : (0 : ℝ) ≤ 4)]

/-- The prefix of length two starting at the last 3 wraps around to −2.
    Its value is one, which bounds the contribution at this start. -/
theorem wrap_bound :
    positiveMin (by decide : 0 < 3) (partialSum sample) 2 ≤ 1 := by
  rw [spec]
  refine max_le ?_ (by norm_num)
  refine (Finset.inf'_le (fun n : ℕ => ∑ j ∈ range (n + 1), sample (2 + j))
    (mem_range.mpr (by decide : 1 < 3))).trans ?_
  norm_num [sample, sum_range_succ]

end Examples.CyclicPrefixMinKitDemo
