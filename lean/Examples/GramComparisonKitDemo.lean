/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.GramComparisonKit

namespace GoldbachCircleToolkit.GramComparison
open Finset

open scoped InnerProductSpace

/-- Unit vectors reduce the fourth moment factor to the square root of the sample size. -/
theorem unitTestsDemo {I X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {s : Finset I} {t : Finset X} {f : X → I → E} {u : X → E} {err : X → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (he : ∀ x ∈ t, 0 ≤ err x)
    (hrow : ∀ x ∈ t, ∀ i ∈ s, (∑ j ∈ s, ‖⟪f x i, f x j⟫_ℂ‖) ≤ B + err x)
    (hu : ∀ x, ‖u x‖ = 1) :
    (∑ x ∈ t, ∑ i ∈ s, ‖⟪f x i, u x⟫_ℂ‖ ^ 2) ≤ B * t.card +
      Real.sqrt (∑ x ∈ t, err x ^ 2) * Real.sqrt t.card := by
  simpa only [hu, one_pow, sum_const, nsmul_eq_mul, mul_one] using bessel hB he hrow u

end GoldbachCircleToolkit.GramComparison
