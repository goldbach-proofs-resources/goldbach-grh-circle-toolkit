import GoldbachCircleToolkit.SquarefreeMobiusSieveKit

open Finset GoldbachCircleToolkit.SquarefreeMobiusSieve

namespace GoldbachCircleToolkit.Examples.SquarefreeMobiusSieve

/-- For the shift by twice a square plus eight, squarefreeness is equivalent
to squarefreeness of the half-shift. -/
theorem squarefreeEvenShiftDemo (m : ℤ) :
    Squarefree (2 * (m ^ 2 + 4)) ↔ Squarefree (m ^ 2 + 4) :=
  squarefree_two_mul_square_add_iff m 4 (Or.inl rfl)

/-- Apply the finite error transfer to the complements of primes below the target.
The two estimates are inputs and may have different error bounds. -/
theorem primeReflectionDemo (N : ℕ) :
    let s := (range N).filter Nat.Prime
    let f := fun p : ℕ => N - p
    ∀ M eQ eU : ℝ,
      |(squarefreeCount s f : ℝ) - M| ≤ eQ → |mobiusSum s f| ≤ eU →
      |(mobiusCount s f 1 : ℝ) - M / 2| ≤ (eQ + eU) / 2 ∧
      |(mobiusCount s f (-1) : ℝ) - M / 2| ≤ (eQ + eU) / 2 ∧
      |(mobiusCount s f 0 : ℝ) - ((s.card : ℝ) - M)| ≤ eQ := by
  dsimp only
  intro M eQ eU hQ hU
  exact mobius_counts_error _ _ M eQ eU hQ hU

end GoldbachCircleToolkit.Examples.SquarefreeMobiusSieve
