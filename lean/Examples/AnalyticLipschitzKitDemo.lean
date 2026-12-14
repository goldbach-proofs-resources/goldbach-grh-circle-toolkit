import GoldbachCircleToolkit.AnalyticLipschitzKit

/-!
# Examples for `AnalyticLipschitzKit`

One application per upstream statement, with small numerical checks.

* `analyticLipschitzDemo` applies `line_growth_lipschitz` to `z ↦ z ^ 2`: the derivative `2 * s`
  has norm at most `8 * (|t| + 2)` on the disk `‖s‖ + 2 ≤ 4 * (|t| + 2)`.
  `analyticLipschitzDemoConcrete` reads the bound at `t = 0`, `z = 1`, `w = 2`, and
  `analyticLipschitzDemoConcreteValue` computes the two sides, `3` and `16`.
  `halfPlaneLipschitzDemo` does the same with the parametrised
  `half_plane_lipschitz_of_differentiableAt` on the disk of radius `3`.
* `horizontalGrowthLipschitzDemo` applies `horizontal_growth_lipschitz` to
  `z ↦ z + ((z.im - t) : ℂ) ^ 2`.  Only the differentiability on the line `im = t` is used:
  there the square term is little-o of `z - s` (`hasDerivAt_lineSquare`), so the derivative
  along the line is `1` (`deriv_lineTerm`).
* `eqOnRightHalfPlaneDemo` applies `eq_on_right_halfPlane` to `Complex.exp (Complex.log z)` and
  the identity; `eqOnHalfPlaneDemo` applies the parametrised `eq_on_halfPlane_re_gt` at
  `a = 1/2`, `c = 3/2`.  For these two functions the conclusion also follows from
  `Complex.exp_log` directly; the example is here to show how the statement is applied.
-/

namespace GoldbachCircleToolkit.AnalyticLipschitzDemo

open Complex Topology
open GoldbachCircleToolkit.AnalyticLipschitz

/-- The derivative of `z ↦ z ^ 2` at `s` is `2 * s`. -/
theorem square_deriv (s : ℂ) : deriv (fun z : ℂ => z ^ 2) s = 2 * s := by
  have hp : (fun z : ℂ => z ^ 2) = fun z : ℂ => z * z := funext (fun z => pow_two z)
  rw [hp]
  have hid : DifferentiableAt ℂ (fun z : ℂ => z) s := differentiableAt_id
  have h1 : deriv (fun z : ℂ => z) s = 1 := deriv_id s
  rw [deriv_fun_mul hid hid, h1]
  ring

/-- The norm of the derivative of `z ↦ z ^ 2` at `s` is `2 * ‖s‖`. -/
theorem square_deriv_norm (s : ℂ) : ‖deriv (fun z : ℂ => z ^ 2) s‖ = 2 * ‖s‖ := by
  rw [square_deriv s]
  simp

/-- `line_growth_lipschitz` for `z ↦ z ^ 2`: since `‖s‖ ≤ 4 * (|t| + 2) - 2` on the disk, the
norm `2 * ‖s‖` of the derivative is at most `8 * (|t| + 2)`. -/
theorem analyticLipschitzDemo {t : ℝ} {z w : ℂ} (hz : 1 ≤ z.re) (hw : 1 ≤ w.re)
    (hzn : ‖z‖ + 2 ≤ 4 * (|t| + 2)) (hwn : ‖w‖ + 2 ≤ 4 * (|t| + 2)) :
    ‖z ^ 2 - w ^ 2‖ ≤ (8 * (|t| + 2)) * ‖z - w‖ := by
  refine line_growth_lipschitz (f := fun z : ℂ => z ^ 2) (D := 8 * (|t| + 2))
    (fun _ => ?_) ?_ hz hw hzn hwn
  · simp only [pow_two]
    exact differentiableAt_id.mul differentiableAt_id
  · intro s _ hs
    rw [square_deriv_norm s]
    linarith

/-- `analyticLipschitzDemo` at `t = 0`, `z = 1`, `w = 2`: the hypotheses hold by computation. -/
theorem analyticLipschitzDemoConcrete :
    ‖(1 : ℂ) ^ 2 - (2 : ℂ) ^ 2‖ ≤ (8 * (|(0 : ℝ)| + 2)) * ‖(1 : ℂ) - (2 : ℂ)‖ := by
  refine analyticLipschitzDemo (t := 0) (z := 1) (w := 2) ?_ ?_ ?_ ?_ <;> norm_num

/-- The two sides of `analyticLipschitzDemoConcrete` are `3` and `16`. -/
theorem analyticLipschitzDemoConcreteValue :
    ‖(1 : ℂ) ^ 2 - (2 : ℂ) ^ 2‖ = 3 ∧ (8 * (|(0 : ℝ)| + 2)) * ‖(1 : ℂ) - (2 : ℂ)‖ = 16 := by
  norm_num

/-- `half_plane_lipschitz_of_differentiableAt` for `z ↦ z ^ 2` on the disk of radius `3`: the
derivative has norm at most `6` there. -/
theorem halfPlaneLipschitzDemo {z w : ℂ} (hz : 0 ≤ z.re) (hw : 0 ≤ w.re)
    (hzn : ‖z‖ ≤ 3) (hwn : ‖w‖ ≤ 3) : ‖z ^ 2 - w ^ 2‖ ≤ 6 * ‖z - w‖ := by
  refine half_plane_lipschitz_of_differentiableAt (f := fun z : ℂ => z ^ 2) (a := 0) (R := 3)
    (D := 6) (fun s _ _ => ?_) ?_ hz hw hzn hwn
  · simp only [pow_two]
    exact differentiableAt_id.mul differentiableAt_id
  · intro s _ hs
    rw [square_deriv_norm s]
    linarith

/-- The square of the distance from the horizontal line `im = t` vanishes to second order at
every point of the line: the function `z ↦ ((z.im - t) : ℂ) ^ 2` is differentiable at every `s`
with `s.im = t`, with derivative `0`. -/
theorem hasDerivAt_lineSquare (t : ℝ) {s : ℂ} (hst : s.im = t) :
    HasDerivAt (fun z : ℂ => ((z.im - t : ℝ) : ℂ) * ((z.im - t : ℝ) : ℂ)) 0 s := by
  rw [hasDerivAt_iff_isLittleO]
  have h1 : (fun z : ℂ => ((z.im - t : ℝ) : ℂ)) =o[𝓝 s] (fun _ : ℂ => (1 : ℂ)) := by
    rw [Asymptotics.isLittleO_one_iff]
    have hc : Continuous (fun z : ℂ => ((z.im - t : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (Complex.continuous_im.sub continuous_const)
    convert hc.tendsto s using 1
    simp [hst]
  have h2 : (fun z : ℂ => ((z.im - t : ℝ) : ℂ)) =O[𝓝 s] (fun z : ℂ => z - s) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, Filter.Eventually.of_forall (fun z => ?_)⟩
    rw [Complex.norm_real, one_mul, Real.norm_eq_abs]
    have him : z.im - t = (z - s).im := by rw [Complex.sub_im, hst]
    rw [him]
    exact Complex.abs_im_le_norm (z - s)
  have h := Asymptotics.IsLittleO.smul_isBigO h1 h2
  simp only [smul_eq_mul] at h
  simpa [hst] using h

/-- At every point `s` of the line `im = t`, the derivative of
`z ↦ z + ((z.im - t) : ℂ) ^ 2` is `1`. -/
theorem deriv_lineTerm (t : ℝ) {s : ℂ} (hst : s.im = t) :
    deriv (fun z : ℂ => z + ((z.im - t : ℝ) : ℂ) * ((z.im - t : ℝ) : ℂ)) s = 1 := by
  have hd : DifferentiableAt ℂ (fun z : ℂ => ((z.im - t : ℝ) : ℂ) * ((z.im - t : ℝ) : ℂ)) s :=
    (hasDerivAt_lineSquare t hst).differentiableAt
  have hid : DifferentiableAt ℂ (fun z : ℂ => z) s := differentiableAt_id
  have h1 : deriv (fun z : ℂ => z) s = 1 := deriv_id s
  rw [deriv_fun_add hid hd, h1, (hasDerivAt_lineSquare t hst).deriv, add_zero]

/-- `horizontal_growth_lipschitz` for `z ↦ z + ((z.im - t) : ℂ) ^ 2`: the derivative is `1` on
the line, so the constant `8 * (|t| + 2)` is more than enough. -/
theorem horizontalGrowthLipschitzDemo {t : ℝ} {z w : ℂ} (hz : 1 ≤ z.re) (hw : 1 ≤ w.re)
    (hzt : z.im = t) (hwt : w.im = t)
    (hzn : ‖z‖ + 2 ≤ 4 * (|t| + 2)) (hwn : ‖w‖ + 2 ≤ 4 * (|t| + 2)) :
    ‖(z + ((z.im - t : ℝ) : ℂ) * ((z.im - t : ℝ) : ℂ)) -
      (w + ((w.im - t : ℝ) : ℂ) * ((w.im - t : ℝ) : ℂ))‖ ≤ (8 * (|t| + 2)) * ‖z - w‖ := by
  have hdiff : ∀ s : ℂ, s.im = t → DifferentiableAt ℂ
      (fun z : ℂ => z + ((z.im - t : ℝ) : ℂ) * ((z.im - t : ℝ) : ℂ)) s :=
    fun s hst => differentiableAt_id.add (hasDerivAt_lineSquare t hst).differentiableAt
  refine horizontal_growth_lipschitz
    (f := fun z : ℂ => z + ((z.im - t : ℝ) : ℂ) * ((z.im - t : ℝ) : ℂ))
    (D := 8 * (|t| + 2)) (fun s _ hst => hdiff s hst) ?_ hz hw hzt hwt hzn hwn
  intro s _ hst _
  rw [deriv_lineTerm t hst, norm_one]
  have := abs_nonneg t
  linarith

/-- `eq_on_right_halfPlane` for `Complex.exp (Complex.log z)` and the identity: both are
differentiable on `0 < z.re` and agree on `1 < z.re`. -/
theorem eqOnRightHalfPlaneDemo {s : ℂ} (hs : 0 < s.re) :
    Complex.exp (Complex.log s) = s := by
  refine eq_on_right_halfPlane (f := fun z => Complex.exp (Complex.log z)) (g := fun z => z)
    ?_ ?_ ?_ hs
  · intro z hz
    exact (Complex.hasDerivAt_exp (Complex.log z)).differentiableAt.comp z
      (Complex.differentiableAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl hz)))
  · intro z _
    exact differentiableAt_id
  · intro z hz
    refine Complex.exp_log ?_
    intro h
    rw [h] at hz
    norm_num at hz

/-- `eqOnRightHalfPlaneDemo` at the point `1/2 + I/4`, whose real part is positive. -/
theorem eqOnRightHalfPlaneConcrete :
    Complex.exp (Complex.log ((1 : ℝ) / 2 + (1 : ℂ) / 4 * I)) = (1 : ℝ) / 2 + (1 : ℂ) / 4 * I := by
  refine eqOnRightHalfPlaneDemo ?_
  norm_num

/-- `eq_on_halfPlane_re_gt` at `a = 1/2`, `c = 3/2`, for the same two functions. -/
theorem eqOnHalfPlaneDemo {s : ℂ} (hs : 1 / 2 < s.re) :
    Complex.exp (Complex.log s) = s := by
  refine eq_on_halfPlane_re_gt (a := 1 / 2) (c := 3 / 2)
    (f := fun z => Complex.exp (Complex.log z)) (g := fun z => z) (by norm_num) ?_ ?_ ?_ hs
  · intro z hz
    exact (Complex.hasDerivAt_exp (Complex.log z)).differentiableAt.comp z
      (Complex.differentiableAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith))))
  · intro z _
    exact differentiableAt_id
  · intro z hz
    refine Complex.exp_log ?_
    intro h
    rw [h] at hz
    norm_num at hz

end GoldbachCircleToolkit.AnalyticLipschitzDemo
