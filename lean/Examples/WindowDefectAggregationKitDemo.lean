import GoldbachCircleToolkit.WindowDefectAggregationKit

/-!
# Demo for `WindowDefectAggregationKit`

Instantiates the aggregation theorem on a concrete small pair set: the identity
functionals on `Icc (-5) 5`, where every pair on the diagonal is a collision.
-/

namespace GoldbachCircleToolkit.WindowDefectAggregationDemo

open GoldbachCircleToolkit.WindowDefectAggregation

/-- The aggregation bound on `Icc (-5) 5` with both functionals the identity. -/
theorem window_defect_aggregation_demo
    (B : ℝ) (H : ℕ)
    (hB : ∀ h : ℤ,
      ((↑(((Finset.Icc (-5 : ℤ) 5) ×ˢ (Finset.Icc (-5 : ℤ) 5)).filter
        (fun z : ℤ × ℤ => z.1 = z.2 ∧ z.1 - z.2 = h)).card : ℝ)) ≤ B) :
    ((↑(windowPairs ((Finset.Icc (-5 : ℤ) 5) ×ˢ (Finset.Icc (-5 : ℤ) 5))
        (fun x : ℤ => x) (fun x : ℤ => x) H).card : ℝ))
      ≤ (2 * (H : ℝ) + 1) * B :=
  window_defect_bound _ _ _ _ _ hB

end GoldbachCircleToolkit.WindowDefectAggregationDemo