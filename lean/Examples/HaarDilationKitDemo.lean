/- Worked example for HaarDilationKit by ZanyDReam with OpenAI Codex. Apache-2.0. -/
import GoldbachCircleToolkit.HaarDilationKit
import Mathlib.MeasureTheory.Group.Integral

/-! # Repeated dilation followed by translation -/

namespace GoldbachCircleToolkit.HaarDilationExamples
open HaarDilation
open MeasureTheory
open scoped NNReal

/-- Iterating the same dilation raises its inverse modulus to the iteration count.
The subsequent translation contributes no further factor. -/
theorem affinePowerDemo {K E : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K]
    [LocallyCompactSpace K] [MeasurableSpace K] [BorelSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure K) [μ.IsAddHaarMeasure] [μ.Regular]
    {b : K} (hb : b ≠ 0) (n : ℕ) (t : K) (F : K → E) :
    (∫ x, F (b ^ n * x + t) ∂μ) = ((modulus K b)⁻¹ ^ n) • ∫ x, F x ∂μ := by
  rw [integral_mul_left μ (pow_ne_zero n hb) (fun x => F (x + t)),
    integral_add_right_eq_self, map_pow, inv_pow]

end GoldbachCircleToolkit.HaarDilationExamples
