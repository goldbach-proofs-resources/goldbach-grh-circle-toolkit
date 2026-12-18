/- Copyright (c) 2026 Asaiuta. Released under Apache-2.0. -/
import GoldbachCircleToolkit.RosserPackingKit
import Mathlib.Tactic.NormNum

namespace GoldbachCircleToolkitExamples.RosserPacking

open GoldbachCircleToolkit.RosserPacking

/-- Two equal items, an initially unchecked position and a two-item tail.
The three capacities are arbitrary, including a possible empty bin. -/
theorem reservedTailDemo (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ht : 30 ≤ a + b + c) : Partition id [6, 6, 4, 2, 1] a b c := by
  apply partition_rosser_tail (w := id) (xs := [6, 6, 4]) (ys := [2, 1])
    (first := false) (r := 24) (s := 6) _ _ _ _ _ ha hb hc
  all_goals norm_num [Alternating, Cubic]
  grind

end GoldbachCircleToolkitExamples.RosserPacking
