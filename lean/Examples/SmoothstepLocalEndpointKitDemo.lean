import GoldbachCircleToolkit.SmoothstepLocalEndpointKit

namespace GoldbachCircleToolkit.Examples

open MeasureTheory Set Filter SmoothstepLocalEndpoint
open scoped Topology

/-- The Hermite cutoff reaches `1` at `101/100`, its derivative integrates to `1`
on `[99/100, 101/100]`, and `|chi| ≤ 1`. The last component instantiates
`boundary_ideal_const` on the zero weight (the interface is used, not just restated). -/
theorem smoothstepLocalEndpointDemo :
    chi (101 / 100 : ℝ) = 1 ∧
      (∫ t in (99 / 100 : ℝ)..(101 / 100), chiDeriv t) = 1 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, |hderiv t| ≤ 3 / 2) ∧
      (∀ u : ℝ, |chi u| ≤ 1) ∧
      (IntegrableOn (fun u : ℝ => u ^ 3 * (-(0 : ℝ))) (Ioi 0) ∧
        (∫ u in Ioi 0, u ^ 3 * (-(0 : ℝ))) =
          3 * (∫ u in Ioi 0, u ^ 2 * (0 : ℝ))) := by
  refine ⟨chi_at_101, left_integral, ?_, abs_chi_le_one, ?_⟩
  · intro t ht
    exact hderiv_abs_le ht.1 ht.2
  · have h := boundary_ideal_const (fun _ : ℝ => (0 : ℝ)) (fun _ : ℝ => (0 : ℝ)) (0 : ℝ)
      (fun u => hasDerivAt_const u (0 : ℝ))
      continuous_const
      (by intro u hu; have h : 0 ≤ 4 * u ^ 2 * Real.exp (20 * (1 - u)) := by positivity
          simpa using h)
      (by intro u hu; simp)
    exact h

end GoldbachCircleToolkit.Examples
