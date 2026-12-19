import GoldbachCircleToolkit.SharedTargetRoundingKit

/-! One witness for the identity and every scalar test. -/

namespace GoldbachCircleToolkit.SharedTargetRoundingKit.Examples

open scoped InnerProductSpace

/-- A single vector works both for the identity and every scalar measurement. -/
theorem twoVectorsDemo {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (d x y : E) (hx : 0 < ‖⟪d, x⟫_ℂ‖ ^ 2) :
    ∃ w : E, ‖⟪d, w⟫_ℂ‖ ^ 2 = ‖⟪d, x⟫_ℂ‖ ^ 2 + ‖⟪d, y⟫_ℂ‖ ^ 2 ∧
      ‖w‖ ^ 2 ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 ∧
      ∀ L : E →ₗ[ℂ] ℂ, ‖L w‖ ^ 2 ≤ ‖L x‖ ^ 2 + ‖L y‖ ^ 2 := by
  let v (i : Bool) := if i then x else y
  obtain ⟨w, hw, ht⟩ := roundTarget d v (by simp [v])
    (add_pos_of_pos_of_nonneg hx (sq_nonneg ‖⟪d, y⟫_ℂ‖))
  refine ⟨w, hw, ?_, fun L => ?_⟩
  · simpa [Fintype.sum_bool, v] using ht E LinearMap.id
  · simpa [Fintype.sum_bool, v] using ht ℂ L

end GoldbachCircleToolkit.SharedTargetRoundingKit.Examples
