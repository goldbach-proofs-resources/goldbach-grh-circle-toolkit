import GoldbachCircleToolkit.GallagherMeanSquareKit

/-!
# End-to-End Demo for `GallagherMeanSquareKit`

Contributed by `@xiyveyveyve` under Apache-2.0.
-/

namespace GoldbachCircleToolkit.Examples

open MeasureTheory Set GoldbachCircleToolkit.GallagherMeanSquare

/-- Apply `gallagher_mean_square_nat` on `I = {1, 4}` with window width `H = 2`. -/
theorem gallagherMeanSquareDemo (c : ℕ → ℂ) :
    ∫ β in Set.Icc (-(1 / 4 : ℝ)) (1 / 4 : ℝ),
      ‖∑ m ∈ ({1, 4} : Finset ℕ), c m * eC ((m : ℝ) * β)‖ ^ 2 ≤
      (Real.pi / 2) ^ 2 / 4 *
        ∫ y : ℝ,
          ‖∑ m ∈ ({1, 4} : Finset ℕ).filter (fun m : ℕ => y < (m : ℝ) ∧ (m : ℝ) ≤ y + 2),
              c m‖ ^ 2 := by
  have h := gallagher_mean_square_nat ({1, 4} : Finset ℕ) c (H := 2) (by decide)
  rw [show (-(1 / (2 * ((2 : ℕ) : ℝ)))) = -(1 / 4 : ℝ) by norm_num,
    show (1 / (2 * ((2 : ℕ) : ℝ))) = (1 / 4 : ℝ) by norm_num,
    show ((2 : ℕ) : ℝ) ^ 2 = (4 : ℝ) by norm_num,
    show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num] at h
  exact h

end GoldbachCircleToolkit.Examples
