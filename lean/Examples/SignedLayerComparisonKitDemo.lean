/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.SignedLayerComparisonKit

namespace GoldbachCircleToolkit.SignedLayerComparison

open Profile

/-- A completely reversed phase. The same finite profiles handle this case. -/
theorem reversedEdgeDemo {a : ℕ → ℝ} {m i j : ℕ}
    (ha : a 0 = 0) (hs : StrictMonoOn a (Set.Iic m)) (hi : i ≤ m) (hj : j ≤ m) :
    ∑ k ∈ Finset.range m, w a k * (2 * ((h a i k)^2 + (h a j k)^2)) ≤
      4 * (a i + a j)^2 := by
  have H := SingleEdge.edge_le (c := -1) ha hs hi hj le_rfl (by norm_num)
  norm_num at H
  convert H using 1
  ring

/-- Sharp local cost at a directed edge. Equality holds at x = 2 y. -/
theorem oneSidedCostDemo (x y : ℝ) (hx : 0 ≤ x) :
    x^2 - 2*y^2 ≤ 2 * (max (x-y) 0)^2 := by
  simpa using Flow.edge (y := y) (g := 1) (W := 2) (R := 1) (Q := 2)
    hx (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end GoldbachCircleToolkit.SignedLayerComparison
