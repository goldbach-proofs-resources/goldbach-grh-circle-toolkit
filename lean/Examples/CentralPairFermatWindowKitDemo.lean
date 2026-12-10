/-!
Copyright (c) 2026 Xsingh-Luo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GoldbachCircleToolkit.CentralPairFermatWindowKit

open GoldbachCircleToolkit.CentralPairFermatWindow

namespace GoldbachCircleToolkitExamples

/-- A pointwise central prime-pair count above the critical threshold forces the
`N^3`-type Fermat-window inequality for the same integer. -/
theorem fermatWindowKernelDemo (N : ℕ) (hN : 217 ≤ N)
    (h : 9 * (N : ℝ) * Real.sqrt (N : ℝ) <
      (windowBase N : ℝ) * (centralPairCount N : ℝ)) :
    81 * (N : ℝ) ^ 3 < ((weightedFermatWindow N : ℝ)) ^ 2 :=
  kernel_of_central_pair_bound N hN h

/-- The residue window lies strictly below `N/3`, so it never meets the modulus range. -/
theorem fermatWindowBaseDemo (N : ℕ) (hN : 216 ≤ N) : 2 * windowBase N ≤ N / 3 :=
  two_mul_windowBase_le N hN

end GoldbachCircleToolkitExamples
