import GoldbachCircleToolkit.ReflectionLargeValueKit

open scoped BigOperators

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit.ReflectionLargeValue

/-- The upper-half second-moment bound for the finite von Mangoldt exponential sum. -/
theorem mangoldtUpperHalfEnergyDemo (N p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    2 * ((upperLargeResidues p
      (fun a => ‖weightedExpSum (Finset.range N) ArithmeticFunction.vonMangoldt
        ((a : ℝ) / p)‖) ((N : ℝ) ^ (3 / 4 : ℝ))).card : ℝ) *
        ((N : ℝ) ^ (3 / 4 : ℝ)) ^ 2 ≤
      ∑ a ∈ Finset.Ioo 0 p,
        ‖weightedExpSum (Finset.range N) ArithmeticFunction.vonMangoldt ((a : ℝ) / p)‖ ^ 2 := by
  exact weightedExpSum_upper_card_energy (Finset.range N) ArithmeticFunction.vonMangoldt
    p (hp.odd_of_ne_two hp2) _ (Real.rpow_nonneg (Nat.cast_nonneg N) _)

end GoldbachCircleToolkitExamples
