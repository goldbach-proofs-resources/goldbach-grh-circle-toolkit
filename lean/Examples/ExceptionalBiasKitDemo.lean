/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.ExceptionalBiasKit

/-! A large finite product forces many factors with negative real part. -/
namespace GoldbachCircleToolkit.ExceptionalBias.Examples
open Finset

/-- A large product forces a definite mass of factors with negative real part. -/
theorem negativeProductDemo {I : Type*} (s : Finset I)
    (p a : I → ℝ) (z : I → ℂ) {η A : ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∀ i ∈ s, p i ≤ 1)
    (hz : ∀ i ∈ s, ‖z i‖ ≤ a i) (ha : ∀ i ∈ s, a i ≤ 1)
    (hη : 0 < η) (hA : 0 < A) (hs : ∑ i ∈ s, p i = A)
    (hlarge : Real.exp ((∑ i ∈ s, p i * a i ^ 2) + 2 * η) ≤
      ∏ i ∈ s, (1 + p i * (‖1 - z i‖ ^ 2 - 1))) :
    η / 2 ≤ ∑ i ∈ s with (z i).re ≤ -η / (2 * A), p i := by
  have h := SuffixBias.bias s p a z hp hp1 hz hlarge
  refine BiasTail.negative_mass (t := fun i => (z i).re) hp ?_ hη hA hs ?_
  · intro i hi
    exact (abs_le.mp ((Complex.abs_re_le_norm (z i)).trans
      ((hz i hi).trans (ha i hi)))).1
  · linarith only [h]

end GoldbachCircleToolkit.ExceptionalBias.Examples
