/- Worked example for GradedCountingKit by ZanyDReam with OpenAI Codex. Apache-2.0. -/
import GoldbachCircleToolkit.GradedCountingKit
import Mathlib.Tactic.Ring

namespace GoldbachCircleToolkit.GradedCountingExamples

/-- The coefficient of q in the one-edge example is negative. -/
theorem oneEdgeDemo (a : ℕ → ℚ)
    (h : ∀ q : ℕ, (∑ i ∈ Finset.range 3, a i * (q:ℚ)^i) = (q:ℚ)^2 - q) :
    a 1 = -1 := by
  have e := GradedCounting.interp (n := 2) a (fun _ => 1) (by
    intro q
    rw [h q, Fin.sum_univ_two]
    norm_num
    ring) 1
  norm_num at e
  exact neg_eq_iff_eq_neg.mp e
end GoldbachCircleToolkit.GradedCountingExamples
