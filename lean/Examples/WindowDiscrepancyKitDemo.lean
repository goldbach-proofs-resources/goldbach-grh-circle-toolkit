/-
Copyright (c) 2026 Kasifa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GoldbachCircleToolkit.WindowDiscrepancyKit

open Finset
open GoldbachCircleToolkit.WindowDiscrepancy

namespace GoldbachCircleToolkitExamples

/-- A positive signed sum survives rounding, uniformly in the number of scales. -/
theorem roundedSignalDemo {F G : ℕ → ℝ} {N : ℕ} {D K r B : ℝ}
    (s : Finset ℕ) (hr : 0 < r) (hK : 0 ≤ K)
    (hs : ∀ i ∈ s, r ≤ Real.sqrt ((2 : ℝ) ^ i))
    (hD : ∀ t ≤ N, |G t - F t| ≤ D)
    (hF : ∀ i ∈ s, ∀ t ≤ N, |inc F (2 ^ i) t| ≤ K * Real.sqrt ((2 : ℝ) ^ i))
    (hB : B ≤ ∑ i ∈ s, reflected F N (2 ^ i)) :
    B - 8 * (↑(N - 1) : ℝ) * D * (K + D / r) / r ≤
      ∑ i ∈ s, reflected G N (2 ^ i) := by
  have herr := dyadic_reflected_sub_le s hr hK hs hD hF
  have hdiff := (abs_sum_le_sum_abs _ _).trans herr
  rw [sum_sub_distrib] at hdiff
  linarith only [hB, (abs_le.mp hdiff).1]

end GoldbachCircleToolkitExamples
