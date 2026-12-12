import GoldbachCircleToolkit.BesselJOrder

open Complex Set Filter
open scoped Topology
open GoldbachCircleToolkit.BesselJ
open GoldbachCircleToolkit.KuznetsovBesselTransforms

namespace GoldbachCircleToolkitExamples

/-- At any nonzero argument the Bessel function is complex differentiable in its
order at zero. -/
theorem besselJOrderDifferentiableDemo {z : ℂ} (hz : z ≠ 0) :
    DifferentiableAt ℂ (fun ν : ℂ ↦ besselJ ν z) 0 :=
  differentiableAt_besselJ_order_zero hz

/-- The normalized Maass `J` kernel has a removable singularity at spectral
parameter zero, whose value is twice the Bessel order derivative. -/
theorem maassJNormalizedLimitDemo {x : ℝ} (hx : 0 < x) :
    Tendsto (fun r : ℝ ↦
      ((Real.pi / Real.sinh (Real.pi * r) : ℝ) : ℂ) *
        ((besselJ (2 * I * (r : ℂ)) (x : ℂ) -
          besselJ (-2 * I * (r : ℂ)) (x : ℂ)) * (2 * I)⁻¹))
      (𝓝[≠] (0 : ℝ)) (𝓝 (2 * deriv (fun ν : ℂ ↦ besselJ ν (x : ℂ)) 0)) :=
  tendsto_maassJ_normalized_difference_zero hx

end GoldbachCircleToolkitExamples
