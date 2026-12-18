import GoldbachCircleToolkit.SynchronizedGramKit

/-! Repeating a signed Gram factor gives an entrywise square. -/

open Finset GoldbachCircleToolkit.SynchronizedGram

namespace GoldbachCircleToolkit.Examples

theorem synchronizedGramSquareDemo {I J : Type*} [Fintype I] [Fintype J]
    (v : I → J → ℝ) :
    (Fintype.card I : ℝ) ^ 2 ≤ ∑ i, ∑ j, (1 + gram v i j) ^ 2 := by
  have h := (tilt_list [v, v] (ones (I := I))).2
  simpa [mass, sq, nsmul_eq_mul] using h

end GoldbachCircleToolkit.Examples
