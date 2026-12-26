import GoldbachCircleToolkit.BitmapSumKit

namespace GoldbachCircleToolkitExamples
open GoldbachCircleToolkit.BitmapSumKit

/-- The common low positions are 2, 4 and 7. Both words also set bit 8,
which lies outside the requested window. -/
theorem bitmapIntersectionDemo :
    (selected 0x1D5 8 ∩ selected 0x1B6 8).card = 3 := by
  exact (count_and_eq_card 3 0x1D5 0x1B6).symm.trans (by decide +kernel)

/-- Give positions 1, 2, 4 and 7 the weights 11, 12, 14 and 17. -/
theorem bitmapSumDemo : (∑ i ∈ selected 0x96 8, (10 + i)) = 54 := by
  exact (weighted_eq_sum id 3 0x96 10).symm.trans (by decide +kernel)

end GoldbachCircleToolkitExamples
