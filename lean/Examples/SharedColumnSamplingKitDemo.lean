/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.SharedColumnSamplingKit

namespace GoldbachCircleToolkit.SharedColumnSampling
open Finset

/-- Sum the expected error over a family of complex coordinates. Every
coordinate may reuse the very same colour assignment. -/
theorem coordinateVarianceDemo {I Ω X : Type*} [DecidableEq I]
    (s : Finset I) (t : Finset Ω) (r : Finset X) (w : Ω → ℝ) (m : Ω → I → ℝ)
    (D : ℝ) (z : X → I → ℂ)
    (hc : ∀ i ∈ s, ∀ j ∈ s,
      (∑ ω ∈ t, w ω * (m ω i - 1) * (m ω j - 1)) = if i = j then D else 0) :
    (∑ ω ∈ t, w ω * ∑ x ∈ r, ‖∑ i ∈ s, (↑(m ω i - 1) : ℂ) * z x i‖ ^ 2) =
      D * ∑ x ∈ r, ∑ i ∈ s, ‖z x i‖ ^ 2 := by
  rw [mul_sum]
  simp_rw [mul_sum (s := r)]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => colour_variance s t w m D (z x) hc

end GoldbachCircleToolkit.SharedColumnSampling
