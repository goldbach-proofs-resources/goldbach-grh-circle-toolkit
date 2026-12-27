/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.WeylScalarTransferKit

namespace GoldbachCircleToolkit.WeylScalarTransfer.Examples
open Finset WeylScalar
open scoped ComplexConjugate

/-- Only the relative displacement remains after taking a modulus. -/
theorem relative_normDemo {G : Type*} [AddCommGroup G] [Fintype G] (e : G → G → ℂ)
    (h₁ : ∀ a b x, e (a + b) x = e a x * e b x)
    (h₂ : ∀ a x y, e a (x + y) = e a x * e a y)
    (hu : ∀ a x, ‖e a x‖ = 1)
    (s t u v : G) (f g : G → ℂ) :
    ‖∑ x, W e s t f x * conj (W e u v g x)‖ =
      ‖∑ y, W e (s - u) (t - v) f y * conj (g y)‖ := by
  rw [pairing e h₁ h₂ hu, norm_mul, RCLike.norm_conj, hu, one_mul]

/-- A left annihilator of the input also annihilates the cross matrix.
The conclusion charges only the off-diagonal scalar observations. -/
theorem recoverDemo {X I : Type*} [Fintype X] [Fintype I] [DecidableEq I]
    (w b : I → X → ℂ) (P : I → I → ℂ) (R t : ℂ)
    (diag : ∀ i, ∑ x, w i x * b i x = R) (cap : ∀ i j, ‖P i j‖ ≤ 1)
    (tr : ∑ i, P i i = t) (hz : ∀ i x, ∑ j, P i j * w j x = 0) :
    ‖t‖ * ‖R‖ ≤ ∑ i, ∑ j with j ≠ i, ‖∑ x, w j x * b i x‖ := by
  refine ScalarRank.trace_le_of_diag_zero (fun i j => ∑ x, w i x * b j x)
    P R t diag cap tr (fun i => ?_)
  simp only [mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul, hz, zero_mul, sum_const_zero]

end GoldbachCircleToolkit.WeylScalarTransfer.Examples
