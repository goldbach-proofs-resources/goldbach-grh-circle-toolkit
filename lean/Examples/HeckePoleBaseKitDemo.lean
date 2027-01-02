import GoldbachCircleToolkit.HeckePoleBaseKit

/-!
End-to-end demo for `HeckePoleBaseKit`: verifies the Vaaler second-kind Chebyshev identity
`Vaaler.U_sin`, the concrete base value `HeckeShadow.coeffTau_one`, and the trace recurrence
`HeckeShadow.trace_rec`.
-/

namespace GoldbachCircleToolkitExamples.HeckePoleBase

open GoldbachCircleToolkit.HeckePoleLong

/-- Concrete verification that the Ramanujan `Δ` leading coefficient equals `1`. -/
theorem heckePoleCoeffTauOneDemo : HeckeShadow.coeffTau 1 = 1 :=
  HeckeShadow.coeffTau_one

/-- Concrete trigonometric evaluation of `Vaaler.U_sin` at degree `3`. -/
theorem heckePoleVaalerUSinDemo (t : ℝ) :
    Real.sin t * Vaaler.U 3 t = Real.sin (((3 + 1 : ℕ) : ℝ) * t) :=
  Vaaler.U_sin 3 t

/-- Three-term recurrence for `Vaaler.U` via `HeckeShadow.trace_rec`. -/
theorem heckePoleTraceRecDemo (m : ℕ) (t : ℝ) :
    Vaaler.U (m + 2) t = 2 * Real.cos t * Vaaler.U (m + 1) t - Vaaler.U m t :=
  HeckeShadow.trace_rec m t

end GoldbachCircleToolkitExamples.HeckePoleBase
