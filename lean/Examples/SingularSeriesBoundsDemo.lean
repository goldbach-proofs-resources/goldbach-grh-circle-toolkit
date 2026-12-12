import GoldbachCircleToolkit.SingularSeriesBoundsKit

/-!
End-to-end demo for `SingularSeriesBoundsKit`: the empty product at `m = 1`, positivity on a
concrete composite value, and monotonicity under divisibility for `1 ∣ n`.
-/

namespace GoldbachCircleToolkitExamples.SingularSeriesBounds

open GoldbachCircleToolkit.SingularSeriesBoundsKit

/-- `m = 1` has no prime factors, so the product is empty. -/
theorem singularSeriesAtOne : singularSeries 1 = 1 := by
  simp

/-- The factor is positive at the composite value `12`. -/
theorem singularSeriesPosAtTwelve : 0 < singularSeries 12 :=
  singularSeries_pos 12

/-- Every value is at least one, so in particular the one at `12` is. -/
theorem singularSeriesOneLeAtTwelve : 1 ≤ singularSeries 12 :=
  one_le_singularSeries 12

/-- `1` divides everything, so its factor is a lower bound. -/
theorem singularSeriesOneLeOfDvd (n : ℕ) (hn : n ≠ 0) :
    singularSeries 1 ≤ singularSeries n :=
  singularSeries_mono (one_dvd n) hn

end GoldbachCircleToolkitExamples.SingularSeriesBounds
