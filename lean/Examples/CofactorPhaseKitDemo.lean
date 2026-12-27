/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.CofactorPhaseKit

namespace GoldbachCircleToolkit.CofactorPhase.Examples
open Finset DegreePhase

/-- Uniform cancellation of the product twists gives an estimate independent of the modulus. -/
theorem degree_boundDemo {α : Type*} [Mul α] {N : ℕ} [NeZero N]
    (s : Finset α) (a : α) (W ψ : α → ℂ) (ω : α → ℕ)
    (hr : ∀ m ∈ s, ω m < N) (ha : ∀ m ∈ s, ω (a * m) = ω a + ω m)
    (B : ℝ)
    (h : ∀ k : ZMod N, ‖∑ m ∈ s, (W (a * m) * phase k (ω (a * m))) * ψ m‖ ≤ B) :
    ‖∑ m ∈ s, W (a * m) * (1 / ((ω m : ℂ) + 1)) * ψ m‖ ^ 2 ≤ 2 * B ^ 2 := by
  rw [degree_transfer s a W ψ ω hr ha]
  have step : ‖∑ k : ZMod N, coeff k / phase k (ω a) *
      ∑ m ∈ s, (W (a * m) * phase k (ω (a * m))) * ψ m‖ ≤
      (∑ k : ZMod N, ‖coeff k‖) * B := by
    rw [sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
    rw [norm_mul, norm_div, phase_unit, div_one]
    exact mul_le_mul_of_nonneg_left (h k) (norm_nonneg _)
  refine (pow_le_pow_left₀ (norm_nonneg _) step 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right coeff_l1_sq (sq_nonneg _)

/-- Recover the endpoint at cutoff five with a gap of length six. -/
theorem rough_exampleDemo (g B : ℕ → ℂ) (h1 : B 1 = 1) (gap : ∀ h, 1 < h → h ≤ 6 → B h = 0) :
    RoughTail.conv g B 30 - RoughTail.fit g B 5 30 = g 30 :=
  RoughTail.residual g B h1 gap (by decide) (by decide)

end GoldbachCircleToolkit.CofactorPhase.Examples
