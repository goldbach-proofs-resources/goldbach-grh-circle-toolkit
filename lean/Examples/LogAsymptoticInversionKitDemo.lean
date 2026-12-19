import GoldbachCircleToolkit.LogAsymptoticInversionKit

open Filter
open scoped Topology

namespace GoldbachCircleToolkitExamples.LogAsymptoticInversionKit

open GoldbachCircleToolkit.LogAsymptoticInversionKit

/-- A small solution of a(x) log(1/a(x)) = 2x has an explicit leading term
as x approaches zero from the right. The equation need only hold locally. -/
theorem smallSolutionDemo {a : ℝ → ℝ} (ha : Tendsto a (𝓝[>] 0) (𝓝 0))
    (heq : ∀ᶠ x in 𝓝[>] (0 : ℝ), a x * Real.log (1 / a x) = 2 * x) :
    Tendsto (fun x => a x / (2 * x / |Real.log x|)) (𝓝[>] 0) (𝓝 1) := by
  apply tendsto_log_inversion (d := id) two_ne_zero ha
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [heq, self_mem_nhdsWithin] with x hx hxpos
  rw [hx, id_eq, mul_div_cancel_right₀ _ (ne_of_gt hxpos)]

end GoldbachCircleToolkitExamples.LogAsymptoticInversionKit
