import GoldbachCircleToolkit.ShortDivisorEnergyKit

namespace GoldbachCircleToolkitExamples

open Finset GoldbachCircleToolkit.ShortDivisorEnergyKit in
theorem shortDivisorEnergyDemo {q D : ℕ} (hD : D < q) :
    (∑ a ∈ (range q).filter (fun a => q.Coprime a),
      (∑ d ∈ Icc 1 D, residueWeight q (a * d)) ^ 2) ≤
      4 * (D : ℝ) * (q : ℝ) ^ 2 * reciprocalMass q ^ 2 := by
  refine (short_divisor_energy hD).trans ?_
  exact le_of_eq (by ring)

end GoldbachCircleToolkitExamples
