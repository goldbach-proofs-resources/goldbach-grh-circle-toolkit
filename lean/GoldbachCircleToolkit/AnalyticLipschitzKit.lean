/- Copyright (c) 2026 The Goldbach Circle Toolkit contributors. Apache-2.0 license. -/
import Mathlib

/-!
# Lipschitz bounds on a disk in a half-plane, and uniqueness on a half-plane

Three complex-analytic facts that the analytic number theory proofs of `goldbach-proofs`
re-prove in dozens of files each.

## Lipschitz bounds from a bound on the derivative

`line_growth_lipschitz`: if `f` is differentiable and `‖deriv f s‖ ≤ D` whenever `1 ≤ s.re` and
`‖s‖ + 2 ≤ 4 * (|t| + 2)`, then `‖f z - f w‖ ≤ D * ‖z - w‖` for all such `z` and `w`.
`horizontal_growth_lipschitz`: the same conclusion when `f` is only assumed differentiable, with
a bounded derivative, on the horizontal line `s.im = t`.

The set `{s | 1 ≤ s.re ∧ ‖s‖ + 2 ≤ 4 * (|t| + 2)}` is the intersection of a closed half-plane
with the closed ball of radius `4 * (|t| + 2) - 2` about the origin.  That radius is at least
`6`, so the ball is a genuine closed ball and the intersection is convex.  Both theorems are
`Convex.norm_image_sub_le_of_norm_deriv_le` on that convex set; that lemma only needs
differentiability at the points of the set, and the global hypothesis of `line_growth_lipschitz`
is what the upstream statements carry, kept as is.

Two parametrised forms are added for reuse.  `half_plane_lipschitz` (upstream, one file) replaces
the radius by a parameter `R`.  `half_plane_lipschitz_of_differentiableAt` and
`horizontal_line_lipschitz` only require differentiability at the points of the set, and
`horizontal_line_lipschitz` also parametrises the abscissa `a` and the ordinate `t`.

## Uniqueness on a half-plane

`eq_on_right_halfPlane`: two functions differentiable on the open right half-plane `0 < z.re`
that agree on `1 < z.re` agree on `0 < z.re`.  The half-plane is open and convex, hence
preconnected, so this is the identity theorem
`AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq` with anchor `2 : ℂ`.
`eqOn_right_halfPlane` is the same statement with a set-level conclusion, and
`eq_on_halfPlane_re_gt` parametrises both abscissae.

## Main declarations

* `line_growth_lipschitz`, `horizontal_growth_lipschitz`: upstream statements.
* `half_plane_lipschitz`: upstream statement with a radius parameter.
* `half_plane_lipschitz_of_differentiableAt`, `horizontal_line_lipschitz`: new, with weaker
  differentiability hypotheses.
* `eq_on_right_halfPlane`: upstream statement.
* `eqOn_right_halfPlane`, `eq_on_halfPlane_re_gt`: new corollaries.

## Attribution

`line_growth_lipschitz`, `horizontal_growth_lipschitz`, `half_plane_lipschitz` and
`eq_on_right_halfPlane` are taken from `CGAndGameEngineLearner/goldbach-proofs` at commit
`1e0dc60e` (Apache-2.0); the source files and their licence notices are listed in
`docs/attribution.d/AnalyticLipschitzKit.md`.  Everything else is new.
-/

namespace GoldbachCircleToolkit.AnalyticLipschitz

open Complex Metric Topology

/-! ## Lipschitz bounds from a bound on the derivative -/

/--
If `f` is differentiable and `‖deriv f s‖ ≤ D` on every `s` with `1 ≤ s.re` and
`‖s‖ + 2 ≤ 4 * (|t| + 2)`, then `‖f z - f w‖ ≤ D * ‖z - w‖` for all such `z` and `w`.
The set of those `s` is a closed half-plane cut by a closed ball, hence convex, and the
claim is `Convex.norm_image_sub_le_of_norm_deriv_le` on it.

Statement and proof from upstream (`line_growth_lipschitz`). -/
theorem line_growth_lipschitz {f : ℂ → ℂ} {t D : ℝ} (hf : Differentiable ℂ f)
    (hb : ∀ s : ℂ, 1 ≤ s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) → ‖deriv f s‖ ≤ D)
    {z w : ℂ} (hz : 1 ≤ z.re) (hw : 1 ≤ w.re)
    (hzn : ‖z‖ + 2 ≤ 4 * (|t| + 2)) (hwn : ‖w‖ + 2 ≤ 4 * (|t| + 2)) :
    ‖f z - f w‖ ≤ D * ‖z - w‖ := by
  let S := {s : ℂ | 1 ≤ s.re} ∩ Metric.closedBall 0 (4 * (|t| + 2) - 2)
  have hS : Convex ℝ S := (convex_halfSpace_re_ge 1).inter (convex_closedBall 0 _)
  apply Convex.norm_image_sub_le_of_norm_deriv_le (s := S) (fun z _ => hf z) ?_ hS
      ⟨hw, by simp [Metric.mem_closedBall, dist_zero_right]; linarith⟩
      ⟨hz, by simp [Metric.mem_closedBall, dist_zero_right]; linarith⟩
  intro s hs
  exact hb s hs.1
    (by have := hs.2; simp only [Metric.mem_closedBall, dist_zero_right] at this; linarith)

/--
`line_growth_lipschitz` with the abscissa `1` and the disk replaced by parameters `a` and
`R`: if `f` is differentiable and `‖deriv f s‖ ≤ D` on every `s` with `a ≤ s.re` and
`‖s‖ ≤ R`, then `‖f z - f w‖ ≤ D * ‖z - w‖` for all such `z` and `w`.

Statement and proof from upstream (`half_plane_lipschitz`). -/
theorem half_plane_lipschitz {f : ℂ → ℂ} {a R D : ℝ} (hf : Differentiable ℂ f)
    (hb : ∀ s : ℂ, a ≤ s.re → ‖s‖ ≤ R → ‖deriv f s‖ ≤ D)
    {z w : ℂ} (hz : a ≤ z.re) (hw : a ≤ w.re) (hzn : ‖z‖ ≤ R) (hwn : ‖w‖ ≤ R) :
    ‖f z - f w‖ ≤ D * ‖z - w‖ := by
  let S := {s : ℂ | a ≤ s.re} ∩ Metric.closedBall 0 R
  have hS : Convex ℝ S := (convex_halfSpace_re_ge a).inter (convex_closedBall 0 R)
  apply Convex.norm_image_sub_le_of_norm_deriv_le (s := S) (fun z _ => hf z) ?_ hS
    ⟨hw, by simpa only [Metric.mem_closedBall, dist_zero_right] using hwn⟩
    ⟨hz, by simpa only [Metric.mem_closedBall, dist_zero_right] using hzn⟩
  intro s hs
  exact hb s hs.1 (by simpa only [Metric.mem_closedBall, dist_zero_right] using hs.2)

/--
`half_plane_lipschitz` without the global hypothesis: `f` only has to be differentiable at the
points `s` with `a ≤ s.re` and `‖s‖ ≤ R`.  This is possible because
`Convex.norm_image_sub_le_of_norm_deriv_le` works over `ℂ` with differentiability at the points
of the convex set alone.  `line_growth_lipschitz` follows from this statement with `a = 1`
and `R = 4 * (|t| + 2) - 2`, since `‖s‖ ≤ 4 * (|t| + 2) - 2` is `‖s‖ + 2 ≤ 4 * (|t| + 2)`.

New statement; the proof is the one upstream uses for `half_plane_lipschitz`, with the weaker
differentiability hypothesis passed straight to the convex-set lemma. -/
theorem half_plane_lipschitz_of_differentiableAt {f : ℂ → ℂ} {a R D : ℝ}
    (hf : ∀ s : ℂ, a ≤ s.re → ‖s‖ ≤ R → DifferentiableAt ℂ f s)
    (hb : ∀ s : ℂ, a ≤ s.re → ‖s‖ ≤ R → ‖deriv f s‖ ≤ D)
    {z w : ℂ} (hz : a ≤ z.re) (hw : a ≤ w.re) (hzn : ‖z‖ ≤ R) (hwn : ‖w‖ ≤ R) :
    ‖f z - f w‖ ≤ D * ‖z - w‖ := by
  have hS : Convex ℝ ({s : ℂ | a ≤ s.re} ∩ Metric.closedBall 0 R) :=
    (convex_halfSpace_re_ge a).inter (convex_closedBall 0 R)
  exact Convex.norm_image_sub_le_of_norm_deriv_le
    (s := {s : ℂ | a ≤ s.re} ∩ Metric.closedBall 0 R) (x := w) (y := z)
    (fun s hs => hf s hs.1 (by simpa only [Metric.mem_closedBall, dist_zero_right] using hs.2))
    (fun s hs => hb s hs.1 (by simpa only [Metric.mem_closedBall, dist_zero_right] using hs.2))
    hS ⟨hw, by simpa only [Metric.mem_closedBall, dist_zero_right] using hwn⟩
    ⟨hz, by simpa only [Metric.mem_closedBall, dist_zero_right] using hzn⟩

/--
If `f` is differentiable at every `s` with `1 ≤ s.re` and `s.im = t`, and `‖deriv f s‖ ≤ D`
at every such `s` with `‖s‖ + 2 ≤ 4 * (|t| + 2)`, then `‖f z - f w‖ ≤ D * ‖z - w‖` for all such
`z` and `w` on the line.  Differentiability is needed on the line only: a horizontal line is a
convex set, and so is its intersection with a closed half-plane and a closed ball.

Statement and proof from upstream (`horizontal_growth_lipschitz`). -/
theorem horizontal_growth_lipschitz {f : ℂ → ℂ} {t D : ℝ}
    (hf : ∀ s : ℂ, 1 ≤ s.re → s.im = t → DifferentiableAt ℂ f s)
    (hb : ∀ s : ℂ, 1 ≤ s.re → s.im = t → ‖s‖ + 2 ≤ 4 * (|t| + 2) → ‖deriv f s‖ ≤ D)
    {z w : ℂ} (hz : 1 ≤ z.re) (hw : 1 ≤ w.re) (hzt : z.im = t) (hwt : w.im = t)
    (hzn : ‖z‖ + 2 ≤ 4 * (|t| + 2)) (hwn : ‖w‖ + 2 ≤ 4 * (|t| + 2)) :
    ‖f z - f w‖ ≤ D * ‖z - w‖ := by
  let S := ({s : ℂ | 1 ≤ s.re} ∩ {s : ℂ | s.im = t}) ∩ Metric.closedBall 0 (4 * (|t| + 2) - 2)
  have hi : Convex ℝ {s : ℂ | s.im = t} := convex_hyperplane (.mk Complex.add_im Complex.smul_im) t
  have hS : Convex ℝ S := ((convex_halfSpace_re_ge 1).inter hi).inter (convex_closedBall 0 _)
  apply Convex.norm_image_sub_le_of_norm_deriv_le (s := S) (fun z hz => hf z hz.1.1 hz.1.2) ?_ hS
    ⟨⟨hw, hwt⟩, by simp [Metric.mem_closedBall, dist_zero_right]; linarith⟩
    ⟨⟨hz, hzt⟩, by simp [Metric.mem_closedBall, dist_zero_right]; linarith⟩
  intro s hs
  exact hb s hs.1.1 hs.1.2
    (by have := hs.2; simp only [Metric.mem_closedBall, dist_zero_right] at this; linarith)

/--
`horizontal_growth_lipschitz` with the abscissa, the ordinate and the radius as parameters: if
`f` is differentiable, with `‖deriv f s‖ ≤ D`, at every `s` with `a ≤ s.re`, `s.im = t` and
`‖s‖ ≤ R`, then `‖f z - f w‖ ≤ D * ‖z - w‖` for all such `z` and `w` on the line.
`horizontal_growth_lipschitz` follows from this statement with `a = 1` and
`R = 4 * (|t| + 2) - 2`, since `‖s‖ ≤ 4 * (|t| + 2) - 2` is `‖s‖ + 2 ≤ 4 * (|t| + 2)`.

New statement; the proof follows the upstream proof of `horizontal_growth_lipschitz`. -/
theorem horizontal_line_lipschitz {f : ℂ → ℂ} {a t R D : ℝ}
    (hf : ∀ s : ℂ, a ≤ s.re → s.im = t → ‖s‖ ≤ R → DifferentiableAt ℂ f s)
    (hb : ∀ s : ℂ, a ≤ s.re → s.im = t → ‖s‖ ≤ R → ‖deriv f s‖ ≤ D)
    {z w : ℂ} (hz : a ≤ z.re) (hw : a ≤ w.re) (hzt : z.im = t) (hwt : w.im = t)
    (hzn : ‖z‖ ≤ R) (hwn : ‖w‖ ≤ R) :
    ‖f z - f w‖ ≤ D * ‖z - w‖ := by
  have hi : Convex ℝ {s : ℂ | s.im = t} := convex_hyperplane (.mk Complex.add_im Complex.smul_im) t
  have hS : Convex ℝ ({s : ℂ | a ≤ s.re} ∩ {s : ℂ | s.im = t} ∩ Metric.closedBall 0 R) :=
    ((convex_halfSpace_re_ge a).inter hi).inter (convex_closedBall 0 R)
  exact Convex.norm_image_sub_le_of_norm_deriv_le
    (s := {s : ℂ | a ≤ s.re} ∩ {s : ℂ | s.im = t} ∩ Metric.closedBall 0 R) (x := w) (y := z)
    (fun s hs => hf s hs.1.1 hs.1.2
      (by simpa only [Metric.mem_closedBall, dist_zero_right] using hs.2))
    (fun s hs => hb s hs.1.1 hs.1.2
      (by simpa only [Metric.mem_closedBall, dist_zero_right] using hs.2)) hS
    ⟨⟨hw, hwt⟩, by simpa only [Metric.mem_closedBall, dist_zero_right] using hwn⟩
    ⟨⟨hz, hzt⟩, by simpa only [Metric.mem_closedBall, dist_zero_right] using hzn⟩

/-! ## Uniqueness on a half-plane -/

/--
Two functions that are differentiable at every `z` with `0 < z.re` and agree at every `z` with
`1 < z.re` agree at every `s` with `0 < s.re`.  The right half-plane is open and convex, hence
preconnected, and `1 < z.re` is a neighbourhood of `2 : ℂ`; this is the identity theorem
`AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq` with that anchor.

Statement and proof from upstream (`eq_on_right_halfPlane`). -/
theorem eq_on_right_halfPlane {f g : ℂ → ℂ}
    (hf : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ f z)
    (hg : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ g z)
    (hfg : ∀ z : ℂ, 1 < z.re → f z = g z) {s : ℂ} (hs : 0 < s.re) : f s = g s := by
  let U : Set ℂ := {z | 0 < z.re}
  have hUOpen : IsOpen U := isOpen_lt continuous_const continuous_re
  have hUConnected : IsPreconnected U :=
    ((convex_Ioi (0 : ℝ)).linear_preimage reCLM.toLinearMap).isPreconnected
  have hFA : AnalyticOnNhd ℂ f U :=
    DifferentiableOn.analyticOnNhd (fun z hz => (hf z hz).differentiableWithinAt) hUOpen
  have hGA : AnalyticOnNhd ℂ g U :=
    DifferentiableOn.analyticOnNhd (fun z hz => (hg z hz).differentiableWithinAt) hUOpen
  have h2 : (2 : ℂ) ∈ U := by norm_num [U]
  have hAbsConv : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)
  have hEq : f =ᶠ[𝓝 (2 : ℂ)] g := by
    filter_upwards [hAbsConv] with z hz
    exact hfg z hz
  exact hFA.eqOn_of_preconnected_of_eventuallyEq hGA hUConnected h2 hEq hs

/-- `eq_on_right_halfPlane` with a set-level conclusion: the two functions agree on the whole
open right half-plane.  New; a direct corollary of the upstream statement. -/
theorem eqOn_right_halfPlane {f g : ℂ → ℂ}
    (hf : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ f z)
    (hg : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ g z)
    (hfg : ∀ z : ℂ, 1 < z.re → f z = g z) :
    Set.EqOn f g {z : ℂ | 0 < z.re} :=
  fun z hz => eq_on_right_halfPlane (s := z) hf hg hfg hz

/--
`eq_on_right_halfPlane` with both abscissae as parameters: if `a ≤ c`, two functions that are
differentiable at every `z` with `a < z.re` and agree at every `z` with `c < z.re` agree at every
`s` with `a < s.re`.  The anchor is `c + 1 : ℂ`, which lies in the half-plane because `a ≤ c`.

New statement; the proof is the upstream proof of `eq_on_right_halfPlane` with `0` and `1`
replaced by `a` and `c`. -/
theorem eq_on_halfPlane_re_gt {f g : ℂ → ℂ} {a c : ℝ} (hac : a ≤ c)
    (hf : ∀ z : ℂ, a < z.re → DifferentiableAt ℂ f z)
    (hg : ∀ z : ℂ, a < z.re → DifferentiableAt ℂ g z)
    (hfg : ∀ z : ℂ, c < z.re → f z = g z) {s : ℂ} (hs : a < s.re) : f s = g s := by
  let U : Set ℂ := {z | a < z.re}
  have hUOpen : IsOpen U := isOpen_lt continuous_const continuous_re
  have hUConnected : IsPreconnected U :=
    ((convex_Ioi (a : ℝ)).linear_preimage reCLM.toLinearMap).isPreconnected
  have hFA : AnalyticOnNhd ℂ f U :=
    DifferentiableOn.analyticOnNhd (fun z hz => (hf z hz).differentiableWithinAt) hUOpen
  have hGA : AnalyticOnNhd ℂ g U :=
    DifferentiableOn.analyticOnNhd (fun z hz => (hg z hz).differentiableWithinAt) hUOpen
  have h2 : (c + 1 : ℂ) ∈ U := by
    show a < (c + 1 : ℂ).re
    simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re]
    linarith
  have hAbsConv : {z : ℂ | c < z.re} ∈ 𝓝 (c + 1 : ℂ) :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (by
      show c < (c + 1 : ℂ).re
      simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re]
      linarith)
  have hEq : f =ᶠ[𝓝 (c + 1 : ℂ)] g := by
    filter_upwards [hAbsConv] with z hz
    exact hfg z hz
  exact hFA.eqOn_of_preconnected_of_eventuallyEq hGA hUConnected h2 hEq hs

end GoldbachCircleToolkit.AnalyticLipschitz
