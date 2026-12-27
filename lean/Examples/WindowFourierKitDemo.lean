/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.WindowFourierKit

namespace GoldbachCircleToolkit.WindowFourier
open BlaschkeBound (wave)

open MeasureTheory
open scoped ComplexConjugate

/-- Two doublings remove the shifts ±2 even though a single doubling keeps them. -/
theorem doubleTwiceDemo (μ : Measure ℝ) [IsFiniteMeasure μ] {G : Set ℝ}
    (hG : MeasurableSet G) (P : Finset ℤ) (a : ℤ → ℂ) (y : ℝ) :
    avg 2 (avg 2 (poly {-2, 0, 2} (coeff μ (fun x => ↑(‖G.indicator (poly P a) x‖ ^ 2))))) y =
      ∑ p ∈ P, conj (a p) * coeff μ (G.indicator (poly P a)) p := by
  rw [nested_energy μ G hG (by decide) (by decide)]
  norm_num [Finset.filter_insert, Finset.filter_singleton, wave]

end GoldbachCircleToolkit.WindowFourier
