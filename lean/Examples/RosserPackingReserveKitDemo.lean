/- Copyright (c) 2026 ftxj. Released under Apache-2.0. -/
import GoldbachCircleToolkit.RosserPackingReserveKit
import Mathlib.Tactic.NormNum

namespace GoldbachCircleToolkitExamples.RosserPackingReserve

open GoldbachCircleToolkit.RosserPacking

/-- The fourth position needs budget 30 and the largest item weighs 7.
Total capacity 35 suffices, including a two-item tail. -/
theorem smaller_reserve_demo (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ht : 35 ≤ a + b + c) : Partition id [7, 7, 7, 3, 1, 1] a b c := by
  apply partition_even_reserve_tail (w := id) (xs := [7, 7, 7, 3]) (ys := [1, 1])
    (r := 30) (B := 7) (L := 35) _ _ _ _ _ _ _ ha hb hc ht
  all_goals norm_num [Alternating, Cubic]

/-- On this list the third position prevents reducing the cubic budget below 35. -/
theorem cubic_budget_demo {L : ℝ} (h : Cubic id L [7, 7, 7, 3]) : 35 ≤ L := by
  simp only [Cubic, id] at h
  linarith only [h.2.2.1]

/-- Reserving the largest item in addition to the alternating budget costs at least 37
for this split, even if both parameters may be chosen freely. -/
theorem full_reserve_demo {r s : ℝ} (h : Alternating id false r [7, 7, 7, 3])
    (hw : ∀ x ∈ ([7, 7, 7, 3] : List ℝ), x ≤ s) : 37 ≤ r + s := by
  have hs : 7 ≤ s := hw 7 (by simp)
  simp only [Alternating, id, Bool.not_false, Bool.not_true] at h
  have last := h.2.2.2.2.2.2.1 trivial
  linarith only [last, hs]

end GoldbachCircleToolkitExamples.RosserPackingReserve
