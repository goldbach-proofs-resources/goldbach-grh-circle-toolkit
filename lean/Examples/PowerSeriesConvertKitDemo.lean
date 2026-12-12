/-
Copyright (c) 2026 SZULIN02. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GoldbachCircleToolkit.PowerSeriesConvertKit

open scoped Classical Topology
open Complex

namespace GoldbachCircleToolkitExamples

/-- The identically zero coefficient sequence converges at every real radius,
so its complex version converges at every complex point. -/
theorem zeroSeriesConvertDemo :
    Summable (fun n : ℕ => ((0 : ℝ) : ℂ) * (1 + Complex.I) ^ n) := by
  have hsum : ∀ R : ℝ, Summable (fun n : ℕ => (0 : ℝ) * R ^ n) := by
    intro R
    simp
  exact GoldbachCircleToolkit.PowerSeriesConvert.summable_everywhere
    (fun _ : ℕ => (0 : ℝ)) hsum (1 + Complex.I)

/-- The constant polynomial `1` has a power series expansion with radius `⊤`,
and its sum function is `fun z => 1`. -/
theorem constantPolyDemo :
    HasFPowerSeriesOnBall (fun z : ℂ => (1 : Polynomial ℂ).eval z)
      (FormalMultilinearSeries.ofScalars ℂ
        (fun n : ℕ => (1 : Polynomial ℂ).coeff n)) 0 ⊤ :=
  GoldbachCircleToolkit.PowerSeriesConvert.poly_hasFPowerSeries (1 : Polynomial ℂ)

end GoldbachCircleToolkitExamples
