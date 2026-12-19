import GoldbachCircleToolkit.DivisorsOddCountKit

/-!
End-to-end demo for `DivisorsOddCountKit`: `9` is a square and has an odd number of
divisors, while `10` has four divisors.
-/

namespace GoldbachCircleToolkitExamples.DivisorsOddCount

open GoldbachCircleToolkit.DivisorsOddCountKit

/-- `9` is a square, so it has an odd number of divisors. -/
theorem nine_odd : Odd (9 : ℕ).divisors.card :=
  (card_divisors_odd_iff (by decide)).mpr ⟨3, by norm_num⟩

/-- `10` has the divisors `1, 2, 5, 10`. -/
theorem ten_card : (10 : ℕ).divisors.card = 4 := by decide

end GoldbachCircleToolkitExamples.DivisorsOddCount
