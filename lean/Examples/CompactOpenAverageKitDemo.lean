/- Worked example for CompactOpenAverageKit by ZanyDReam with OpenAI Codex. Apache-2.0. -/
import GoldbachCircleToolkit.CompactOpenAverageKit

/-! # Comparing test functions using translation differences -/

namespace GoldbachCircleToolkit.CompactOpenAverageExamples
open CompactOpenAverage
open MeasureTheory

/-- If two test functions have equal integrals, any linear map invariant on
their two translation orbits takes equal values on them. No topology or
continuity is required on the target. -/
theorem equalImageDemo {K E : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]
    [AddCommGroup E] [Module ℂ E] (μ : Measure K) [μ.IsAddHaarMeasure]
    (T : (K → ℂ) →ₗ[ℂ] E) {F G : K → ℂ}
    (hf : IsLocallyConstant F) (hf' : HasCompactSupport F)
    (hg : IsLocallyConstant G) (hg' : HasCompactSupport G)
    (hi : (∫ x, F x ∂μ) = ∫ x, G x ∂μ)
    (ht : ∀ t, T (fun x => F (x+t)) = T F)
    (hu : ∀ t, T (fun x => G (x+t)) = T G) : T F = T G := by
  rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker]
  refine mem_of_integral_eq_zero μ _ (hf.sub hg) (hf'.sub hg') ?_ ?_
  · change (∫ x, F x - G x ∂μ) = 0
    rw [integral_sub (hf.continuous.integrable_of_hasCompactSupport hf')
      (hg.continuous.integrable_of_hasCompactSupport hg'), hi, sub_self]
  · intro t
    change (fun x => F (x+t)) - (fun x => G (x+t)) - (F-G) ∈ LinearMap.ker T
    rw [LinearMap.mem_ker, map_sub, map_sub, map_sub, ht, hu, sub_self]

end GoldbachCircleToolkit.CompactOpenAverageExamples
