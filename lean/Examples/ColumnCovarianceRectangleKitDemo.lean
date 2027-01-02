import GoldbachCircleToolkit.ColumnCovarianceRectangleKit
import Mathlib.Tactic.NormNum

/-! A sharp example for the covariance bound and an integer center computation. -/

noncomputable section
namespace GoldbachCircleToolkit.ColumnCovarianceRectangleKitDemo

open ColumnCovarianceRectangleKit

def axis : Finset ℕ := {0, 1}

def stripe (_ j : ℕ) : ℝ := if j = 0 then 1 else 0

def test (j : ℕ) : ℝ := if j = 0 then 1 else -1

/-- A full column and an empty column give equality in the lower bound. -/
theorem sharp :
    density axis axis stripe = 1 / 2 ∧ cov axis axis stripe test = 1 / 2 ∧
    C4 axis axis stripe = ((density axis axis stripe)^2 + (1 / 2 : ℝ)^2)^2 := by
  norm_num [density, cov, col, C4, avg, axis, stripe, test]

theorem example_bound : 1 / 4 ≤ C4 axis axis stripe := by
  have ne : axis.Nonempty := ⟨0, by simp [axis]⟩
  have cap : ∀ j ∈ axis, |test j| ≤ 1 := by
    intro j _
    unfold test
    split <;> norm_num
  have result := gain ne ne stripe cap (δ := 1 / 2) (by norm_num)
    (by rw [sharp.2.1]; norm_num)
  rw [sharp.1] at result
  norm_num at result
  exact result

/-- The same four labels determine the center even among signed integers. -/
theorem recover (x : ℤ) : (x-34)*(x-5) = (x-26)*(x-25) ↔ x=40 := by
  have u := center (N := 40) (q := 2) (r := 5) (b := 3) (c := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) x
  norm_num [cell] at u
  exact u

end GoldbachCircleToolkit.ColumnCovarianceRectangleKitDemo
