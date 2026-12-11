/-
End-to-end demo for `GoldbachCircleToolkit.ElementaryWindowBoundsKit`.
-/
import GoldbachCircleToolkit.ElementaryWindowBoundsKit

namespace GoldbachCircleToolkit
namespace ElementaryWindowBounds

/-- At `r = 1/2` the weighted geometric partial-sum bound is exactly `4`, and the
shell-transfer lemma instantiates on the monotone function `f t = 2 * t`. -/
theorem elementaryWindowBoundsKitDemo :
    (Finset.sum (Finset.range 7) (fun j => ((j : ℝ) + 1) * (1 / 2 : ℝ) ^ j) ≤ 4) ∧
      (∀ (δ x₀ x : ℝ) (k : ℕ), 0 < δ → 0 < x₀ → 1 ≤ k → (1 + δ) ^ k ≤ 2 → 2 * x₀ ≤ x →
        Monotone (fun t : ℝ => 2 * t) →
        (∀ y, x₀ ≤ y → 1 ≤ 2 * ((1 + δ) * y) - 2 * y) →
        (k : ℝ) ≤ 2 * x - 2 * (x / 2)) := by
  constructor
  · have h := sum_range_geom_mul_le (1 / 2 : ℝ) (by norm_num) (by norm_num) 7
    have hval : (1 / 2 : ℝ) / (1 - 1 / 2) ^ 2 + (1 - (1 / 2 : ℝ))⁻¹ = 4 := by norm_num
    linarith [h, hval.le, hval.ge]
  · intro δ x₀ x k hδ hx₀ hk hpow hx hmono hstep
    exact shell_transfer hδ hx₀ hk hpow hx hmono hstep

end ElementaryWindowBounds
end GoldbachCircleToolkit
