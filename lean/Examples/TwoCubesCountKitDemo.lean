import GoldbachCircleToolkit.TwoCubesCountKit

namespace TwoCubesCountKitDemo
open GoldbachCircleToolkit.TwoCubesCountKit

/-- Generic end-to-end instance of the main two-cubes divisor bound. -/
theorem rep2_cubes_bound_Demo (v : ℕ) (hv : 0 < v) :
    (solPairs v).card ≤ 2 * (Nat.divisors v).card :=
  rep2_cubes_le_twoTau v hv

/-- `v = 9 = 1³ + 2³` has exactly two ordered positive solutions `(1,2)` and `(2,1)`;
this also respects the bound `2·τ(9) = 6` non-trivially in count. -/
theorem solPairs_nine_card_Demo : (solPairs 9).card = 2 := by decide

/-- `v = 2 = 1³ + 1³` has the unique ordered positive solution `(1,1)`. -/
theorem solPairs_two_card_Demo : (solPairs 2).card = 1 := by decide

end TwoCubesCountKitDemo
