import GoldbachCircleToolkit.TripleCharacterMeanKit

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit.TripleCharacterMeanKit in
theorem tripleCharacterMeanDemo {q : ℕ} [NeZero q] (f a b c : UnitsAt q → ℂ) (hf : ∀ u, ‖f u‖ ≤ 1)
    {K : ℝ} (hK : 0 ≤ K) (ha : ∀ χ, χ ≠ 1 → ‖moment a χ‖ ≤ K)
    (hb : ∀ χ, χ ≠ 1 → ‖moment b χ‖ ≤ K) (hc : ∀ χ, χ ≠ 1 → ‖moment c χ‖ ≤ K) :
    (∑ r : UnitsAt q, ‖triplePhase f a b c r -
      coefficient f 1 * (moment a 1 * (moment b 1 * moment c 1)) / (q.totient : ℂ)‖ ^ 2) ≤
      (q.totient : ℝ) * K ^ 6 := by
  refine (triple_mean_square f a b c hf K K K hK hK ha hb hc).trans ?_
  exact le_of_eq (by ring)

end GoldbachCircleToolkitExamples
