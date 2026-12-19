/-
Copyright (c) 2026 282428728. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GoldbachCircleToolkit.RepeatedFrequencyParsevalKit

open scoped BigOperators Interval
open GoldbachCircleToolkit.ContinuousParseval
open GoldbachCircleToolkit.RepeatedFrequencyParseval

namespace GoldbachCircleToolkitExamples

/-- Two equal frequencies contribute the squared norm of the sum of their
weights, including when the weights cancel. -/
theorem repeatedFrequencyPairDemo (a : ℝ) (k : ℤ) (u v : ℂ) :
    (∫ t : ℝ in a..(a + 1),
      ‖u * eChar ((k : ℝ) * t) + v * eChar ((k : ℝ) * t)‖ ^ 2) = ‖u + v‖ ^ 2 := by
  have himage : (Finset.univ : Finset (Fin 2)).image (fun _ => k) = {k} := by
    ext j
    simp [eq_comm]
  simpa [himage, Fin.sum_univ_two] using
    integral_sq_eq_sum_fibers a (Finset.univ : Finset (Fin 2)) (fun _ => k) ![u, v]

end GoldbachCircleToolkitExamples
