import GoldbachCircleToolkit.LSeriesTermKit

/-!
# End-to-end demo for `LSeriesTermKit`

The vertical-line facts are exercised on the constant sequence `1`, whose Dirichlet series is the
Riemann zeta function, at a concrete index and a concrete height.  The last example shows how the
Mathlib lemma that stands in for upstream's fifth fact plugs into the vertical-line continuity
for the arithmetic function `ζ` itself.
-/

namespace GoldbachCircleToolkit.LSeriesTermDemo

open Complex LSeriesTerm

/-- The norm of the fifth term at `2 + 3 i` equals the norm at `2`, and both are `1 / 25`. -/
theorem lseriesTermKitDemo_term_norm :
    ‖LSeries.term (fun _ : ℕ => (1 : ℂ)) (((2 : ℝ) : ℂ) + ((3 : ℝ) : ℂ) * I) 5‖ = (1 / 25 : ℝ) := by
  rw [term_norm_vertical _ 2 3 5]
  norm_num [LSeries.term_def]

/-- The fifth term of the zeta series is continuous in the height along the line `2 + i t`. -/
theorem lseriesTermKitDemo_term_continuous :
    Continuous (fun t : ℝ => LSeries.term (fun _ : ℕ => (1 : ℂ)) (((2 : ℝ) : ℂ) + (t : ℂ) * I) 5) :=
  term_continuous_vertical _ 2 5

/-- The zeta series is continuous along the line `2 + i t`, being absolutely convergent at `2`. -/
theorem lseriesTermKitDemo_LSeries_continuous :
    Continuous (fun t : ℝ => LSeries (fun _ : ℕ => (1 : ℂ)) (((2 : ℝ) : ℂ) + (t : ℂ) * I)) :=
  continuous_LSeries_vertical (LSeriesSummable_one_iff.mpr (by norm_num))

open scoped ComplexOrder in
/-- The real part of the zeta series at `2` is at least `1`. -/
theorem lseriesTermKitDemo_two_re : (1 : ℝ) ≤ (LSeries (1 : ℕ → ℂ) 2).re := by
  refine LSeries_two_re_ge_one (a := 1)
    (fun n => Complex.le_def.mpr ⟨zero_le_one, rfl⟩) le_rfl ?_
  rw [LSeries.abscissaOfAbsConv_one]
  exact_mod_cast (by norm_num : (1 : ℝ) < 2)

/-- Upstream's fifth fact, the absolute convergence of the `LSeries` of `ζ` to the right of `1`,
is Mathlib's `ArithmeticFunction.LSeriesSummable_zeta_iff`; fed into `continuous_LSeries_vertical`
it gives the continuity along a vertical line for the arithmetic function `ζ` itself. -/
theorem lseriesTermKitDemo_zeta_continuous :
    Continuous (fun t : ℝ =>
      LSeries (fun n => (ArithmeticFunction.zeta : ArithmeticFunction ℂ) n)
        (((2 : ℝ) : ℂ) + (t : ℂ) * I)) :=
  continuous_LSeries_vertical (ArithmeticFunction.LSeriesSummable_zeta_iff.mpr (by norm_num))

end GoldbachCircleToolkit.LSeriesTermDemo
