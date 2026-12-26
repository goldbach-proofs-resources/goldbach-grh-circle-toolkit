/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.TiltedPhaseKit

namespace GoldbachCircleToolkit.TiltedPhase.Examples
open Finset

/-- Insert the explicit positive solution for the center. -/
theorem complex_pairDemo (z : ℂ) (hz : ‖z‖ ≤ 1) :
    z.re + ‖z - ((Real.sqrt 2 / 2 : ℝ) : ℂ)‖ ≤ Real.sqrt 2 := by
  have h : 2 * (Real.sqrt 2 / 2)^2 = 1 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  simpa only [mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0)] using
    Tilt.disk (Real.sqrt 2 / 2) (by positivity) h z hz

/-- A zero weighted distance gives the full first and second moment test. -/
theorem forced_three_phasesDemo {P : Type*} [Fintype P] (w : P → ℝ) (x y : P → ℂ)
    (hw : ∀ p, 0 ≤ w p) (hx : ∀ p, ‖x p‖ ≤ 1)
    (hy : ∀ p, y p = 1 ∨ y p = Complex.I ∨ y p = -Complex.I)
    (hE : ∑ p, w p * ‖x p - y p‖ ^ 2 = 0) :
    (∑ p, w p) ≤ 2 * (∑ p, w p * (x p).re) - ∑ p, w p * (x p ^ 2).re := by
  simpa using PhaseTest.weighted_inverse hw hx hy hE.le

end GoldbachCircleToolkit.TiltedPhase.Examples
