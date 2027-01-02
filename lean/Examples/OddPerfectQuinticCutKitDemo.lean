import GoldbachCircleToolkit.OddPerfectQuinticCutKit

/-!
End-to-end demo for `OddPerfectQuinticCutKit`: exercises `signed_sweep` on a concrete
2-layer rational recurrence and verifies the end-to-end `Chain.weighted_total` interface.
-/

namespace GoldbachCircleToolkitExamples.OddPerfectQuinticCut

open Finset
open GoldbachCircleToolkit.OddPerfectUpwardOrder.UpwardOrder.Quintic

/-- Concrete 2-layer application of `signed_sweep` with `W i = 1`, `I i = 1`, `Z i = 0`. -/
theorem oddPerfectQuinticSignedSweepDemo :
    3 * (∑ _ ∈ range 2, (1 : ℚ)) ≤
      20 * factorSum 2 * (1 : ℚ) + ∑ i ∈ range 2, factorSum (2 - i) * (0 : ℚ) := by
  exact signed_sweep 2 (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ _ => by norm_num)

/-- End-to-end interface check for `Chain.weighted_total`. -/
theorem oddPerfectQuinticWeightedTotalDemo {M C T : ℕ} (P : Chain M C T) :
    3 * (T : ℚ) ≤ 3 * (C : ℚ) + 20 * factorSum M * C +
      ∑ i ∈ range M, factorSum (M - i) * P.residual i :=
  P.weighted_total

end GoldbachCircleToolkitExamples.OddPerfectQuinticCut
