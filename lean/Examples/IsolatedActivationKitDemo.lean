import GoldbachCircleToolkit.IsolatedActivationKit

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit.IsolatedActivationKit

/-- Each index has one prescribed neighbour. The neighbour map need not be an involution. -/
theorem isolatedActivationDemo {ι : Type*} (next : ι → ι) (x : ι → ℝ)
    (h₀ : ∀ i, 0 ≤ x i) (h₁ : ∀ i, x i ≤ 1 / 4) :
    ∃ t : ι → ℝ, (∀ i, x i ≤ t i ∧ t i ≤ 2 * x i) ∧
      ∀ i, t i * (1 - t (next i)) = x i := by
  simpa only [Finset.prod_singleton] using
    calibrate (fun i => {next i}) x h₀ (fun i => by linarith [h₁ i])
      (fun i => by simpa only [Finset.sum_singleton] using h₁ (next i))

end GoldbachCircleToolkitExamples
