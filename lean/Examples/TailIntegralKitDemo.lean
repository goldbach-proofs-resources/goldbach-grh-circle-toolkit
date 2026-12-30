/- Worked example for TailIntegralKit by ZanyDReam with OpenAI Codex. Apache-2.0. -/
import GoldbachCircleToolkit.TailIntegralKit

/-! # Removing a constant background from a test function -/

namespace GoldbachCircleToolkit.TailIntegralExamples
open TailIntegral
open MeasureTheory HaarDilation

/-- A constant background contributes zero at every admissible scale.
The compact perturbation contributes its usual integral even after translation. -/
theorem constantBackgroundDemo {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [μ.IsAddHaarMeasure] [μ.Regular]
    {a : K} (ha : a ≠ 0) (hn : (1 : ℂ) ≠ ((modulus K a : ℝ) : ℂ)⁻¹)
    (t : K) (c : ℂ) {F : K → ℂ} (hl : IsLocallyConstant F) (hc : HasCompactSupport F) :
    regularized μ (fun _ => 1) a (fun x => c + F (x+t)) = ∫ x, F x ∂μ := by
  have hγ : TailCharacter (fun _ : K => (1 : ℂ)) :=
    ⟨fun _ _ _ _ => (one_mul _).symm, Filter.Eventually.of_forall fun _ => rfl⟩
  have hconst : HasTail (fun _ : K => (1 : ℂ)) (fun _ => c) :=
    ⟨IsLocallyConstant.const c, c, Filter.Eventually.of_forall fun _ => (mul_one _).symm⟩
  have hz : regularized μ (fun _ => 1) a (fun _ => c) = 0 := by simp [regularized]
  rw [regularized_add μ hγ ha hconst ((tail_compact hl hc).shift hγ t),
    hz, zero_add, regularized_shift μ hγ ha hn (tail_compact hl hc),
    regularized_compact μ ha hn hl hc]

end GoldbachCircleToolkit.TailIntegralExamples
