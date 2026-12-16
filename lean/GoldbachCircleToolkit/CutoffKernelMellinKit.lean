import GoldbachCircleToolkit.LSeriesTermKit

/-!
# The Mellin transform of the triangle and of the averaged cutoff

Upstream smooths a Dirichlet series with the average, over `[x, x + h]`, of the sharp cutoff
at `x`: the function `cutoff x h`, built from the piecewise linear `triangle`.  Proofs that shift
the resulting integral along a vertical line re-prove the same computation in 25 to 26 files
outside `Cuts/`: the Mellin transform of `triangle x` and of `cutoff x h`, the two norm bounds of
the transform `kernel x h`, its vertical integrability, the inverse Mellin formula that recovers
`cutoff x h`, and the inversion formula for the smoothed sum `∑' n, a n * cutoff x h n`.  This
module collects that computation, with the statements of upstream so that other proofs can rewrite
with them unchanged.

* `triangle_hasMellin`, `cutoff_hasMellin`: the Mellin transform of `triangle x` is
  `x ^ (s + 1) / (s (s + 1))` and that of `cutoff x h` is `kernel x h`, for `0 < re s`;
* `kernel_eq_interval`, `kernel_at_one`: the kernel as the mean of `y ^ s / s` over `[x, x + h]`,
  and its value at `s = 1`;
* `norm_kernel_le`, `norm_kernel_le_tail`: `‖kernel x h s‖ ≤ (x + h) ^ re s / ‖s‖`, and the bound
  that decays like `1 / (‖s‖ ‖s + 1‖)`;
* `kernel_verticalIntegrable`, `kernel_analytic`: integrability on every vertical line
  `re s = σ` with `0 < σ`, and analyticity on `re s > 0`;
* `mellinInv_kernel_eq`: the inverse Mellin transform of `kernel x h` on such a line recovers
  `cutoff x h` at every positive point;
* `cutoff_eq_one`, `cutoff_eq_zero`, `cutoff_continuous`, `norm_cutoff_le_one`,
  `norm_cutoff_sub_sharp`: the cutoff equals `1` up to `x`, vanishes from `x + h`, is
  continuous, has norm at most `1`, and the smoothed sum differs from the sharp sum
  `∑_{n ≤ X} a n` by at most `h M` when `‖a n‖ ≤ M` up to `X + h`;
* `integrable_LSeries_mul_kernel`, `cutoff_tsum_eq_vertical`: the smoothed sum is the inverse
  Mellin integral of `LSeries a s * kernel x h s` along any vertical line `re s = σ > 0` on
  which the Dirichlet series converges absolutely.

The bounds of the same kernel along horizontal lines, the smoothed contour error and the height
sequences built from them are not part of this module.

## Attribution

**Adapted.**  The statements and the proofs are taken from the repository
`CGandGameEngineLearner/goldbach-proofs` (Apache-2.0) at commit `1e0dc60e`, file
`lean/Conjectures/Goldbach/BlueLinnikSubpowerTripleVariance/ArcMellinBase.lean`, lines 21 to 394,
in `GoldbachSmoothing`.  The notice at the head of that file is, verbatim:

Portions of GrhProgressionError by subfish-zhou, commit
bda6b09d27a8fb11511be83d7b648d1b9a91e6c5. The common contour results
and the GRH definition come from DeepThreeQuartersExceptionalZeroCriterion,
avoiding duplicate declarations when this is combined with LinnikTripleCenteredEnergy.

The same block appears, with the same names, in `lean/Conjectures/Goldbach/GrhProgressionError.lean`
and 24 other files.  What was changed is listed in `docs/attribution.d/CutoffKernelMellinKit.md`.
-/

namespace GoldbachCircleToolkit.CutoffKernelMellin

open Complex MeasureTheory Set
open scoped Topology BigOperators

noncomputable section

/-- The piecewise linear function supported to the left of `x`. -/
def triangle (x t : ℝ) : ℂ := (max (x - t) 0 : ℝ)

/-- The average of the cutoffs at the points of `[x, x+h]`. -/
def cutoff (x h t : ℝ) : ℂ := (triangle (x + h) t - triangle x t) / (h : ℂ)

/-- The Mellin transform of the averaged cutoff. -/
def kernel (x h : ℝ) (s : ℂ) : ℂ :=
  (((x + h : ℝ) : ℂ) ^ (s + 1) - (x : ℂ) ^ (s + 1)) / ((h : ℂ) * s * (s + 1))

/-! ### The Mellin transform of the triangle and of the cutoff -/

private theorem shift_nonzero {s : ℂ} (hs : 0 < s.re) : s + 1 ≠ 0 := by
  intro he
  have hz := congrArg Complex.re he
  simp only [add_re, one_re, zero_re] at hz
  linarith

private theorem triangle_one_hasMellin {s : ℂ} (hs : 0 < s.re) :
    HasMellin (triangle 1) s (1 / (s * (s + 1))) := by
  have h1 := hasMellin_one_Ioc hs
  have h2 := hasMellin_cpow_Ioc (1 : ℂ) (s := s) (by simp only [one_re]; linarith)
  have hdiff := hasMellin_sub h1.1 h2.1
  have heq : EqOn (triangle 1)
      (fun t => (Ioc 0 1).indicator (fun _ : ℝ => 1 : ℝ → ℂ) t -
         (Ioc 0 1).indicator (fun t : ℝ => (t : ℂ) ^ (1 : ℂ)) t) (Ioi 0) := by
    intro t ht
    have ht0 : 0 < t := ht
    by_cases ht1 : t ≤ 1
    · have hm : t ∈ Ioc (0 : ℝ) 1 := ⟨ht0, ht1⟩
      simp [triangle, hm, max_eq_left (sub_nonneg.mpr ht1)]
    · have hm : t ∉ Ioc (0 : ℝ) 1 := fun h => ht1 h.2
      simp [triangle, hm, max_eq_right (sub_nonpos.mpr (le_of_not_ge ht1))]
  have heqMul : EqOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • triangle 1 t) _ (Ioi 0) :=
    fun t ht => congrArg (fun w : ℂ => (t : ℂ) ^ (s - 1) • w) (heq ht)
  refine ⟨(integrableOn_congr_fun heqMul measurableSet_Ioi).2 hdiff.1, ?_⟩
  have h0 : s ≠ 0 := fun hz => by simp [hz] at hs
  calc
    mellin (triangle 1) s = _ := setIntegral_congr_fun measurableSet_Ioi heqMul
    _ = _ := hdiff.2
    _ = _ := by
      rw [h1.2, h2.2]
      field_simp [h0, shift_nonzero hs]
      ring

/-- **The Mellin transform of the triangle on a positive interval.**  For `0 < x` and `0 < re s`
the Mellin integral of `t ↦ max (x - t) 0` converges and equals `x ^ (s + 1) / (s (s + 1))`.
Upstream statement and proof (26 files).  On `Ioi 0` the function `triangle 1` is the
`rieszMeanKernel` of `RegularizedLSeriesMellinKit`, so the case `x = 1` is
`GoldbachCircleToolkit.RegularizedLSeriesMellin.hasMellin_rieszMeanKernel`; the general case is
its consequence through `mellin_comp_mul_left`, which is what the proof of upstream is.  That
toolkit module is not a dependency here. -/
theorem triangle_hasMellin {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 0 < s.re) :
    HasMellin (triangle x) s ((x : ℂ) ^ (s + 1) / (s * (s + 1))) := by
  have h1 := triangle_one_hasMellin hs
  have hxInv : 0 < x⁻¹ := inv_pos.mpr hx
  have hxC : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hscale : triangle x = fun t => (x : ℂ) • triangle 1 (x⁻¹ * t) := by
    funext t
    have hxmul : x * (1 - x⁻¹ * t) = x - t := by field_simp [hx.ne']
    simp only [triangle, smul_eq_mul, ← ofReal_mul, mul_max_of_nonneg _ _ hx.le,
      mul_zero, hxmul]
  have hscaled := (MellinConvergent.comp_mul_left hxInv).mpr h1.1
  have hsmul := hasMellin_const_smul hscaled (x : ℂ)
  refine ⟨hscale ▸ hsmul.1, ?_⟩
  rw [hscale, hsmul.2, mellin_comp_mul_left _ _ hxInv, h1.2, ofReal_inv,
    inv_cpow_ofReal_nonneg hx.le, cpow_neg, inv_inv, cpow_add _ _ hxC, cpow_one]
  simp only [smul_eq_mul]
  ring

/-- **Exact Mellin transform of the continuous cutoff, including convergence.**  For `0 < x`,
`0 < h` and `0 < re s`, `cutoff x h` has a convergent Mellin integral equal to `kernel x h s`.
Upstream statement and proof (26 files).  It is the difference of two instances of
`triangle_hasMellin`, divided by `h`. -/
theorem cutoff_hasMellin {x h : ℝ} (hx : 0 < x) (hh : 0 < h) {s : ℂ} (hs : 0 < s.re) :
    HasMellin (cutoff x h) s (kernel x h s) := by
  have hLeft := triangle_hasMellin hx hs
  have hRight := triangle_hasMellin (add_pos hx hh) hs
  have hsub := hasMellin_sub hRight.1 hLeft.1
  refine ⟨hsub.1.div_const _, ?_⟩
  change mellin (fun t => (triangle (x + h) t - triangle x t) / (h : ℂ)) s = _
  rw [mellin_div_const, hsub.2, hRight.2, hLeft.2, ← sub_div, div_div, kernel]
  congr 1
  ring

/-- The kernel can also be written as an interval average of `y^s/s`.  Upstream statement and
proof (26 files).  The identity is a reading of Mathlib's `integral_cpow`, as are
`GoldbachCircleToolkit.RegularizedLSeriesMellin.cpow_one_sub_sub_one_eq_mul_integral`, which
evaluates `∫ t in 1..N, t ^ (-s)` for `1 ≤ N`, and, in another direction,
`GoldbachCircleToolkit.SmoothCompactMellin.mellin_eq_intervalIntegral`, which writes the Mellin
transform of a smooth function supported in `[a, b]` as an integral over `[a, b]`.  Here the
transform is the mean of `y ^ s / s` over `[x, x + h]`, with no condition on `x` or `h`; none
of the three statements implies another. -/
theorem kernel_eq_interval {x h : ℝ} {s : ℂ} (hs : 0 < s.re) :
    kernel x h s = (∫ y in x..x+h, (y : ℂ) ^ s) / ((h : ℂ) * s) := by
  rw [integral_cpow (Or.inl (show -1 < s.re by linarith)), div_div, kernel]
  congr 1
  ring

/-- The interval form bounds the kernel by one power of the vertical denominator: for `0 < x`,
`0 < h` and `0 < re s`, `‖kernel x h s‖ ≤ (x + h) ^ re s / ‖s‖`.  Upstream statement and proof
(38 files under this name).  `GoldbachCircleToolkit.RegularizedLSeriesMellin.norm_cpowTailIntegral_le`
bounds a tail integral `∫_u^∞ A(t) t^(-s-1)` by `D u^(-re s) / re s`; this is the bound of the
interval mean, and neither implies the other. -/
theorem norm_kernel_le {x h : ℝ} (hx : 0 < x) (hh : 0 < h) {s : ℂ} (hs : 0 < s.re) :
    ‖kernel x h s‖ ≤ (x + h) ^ s.re / ‖s‖ := by
  have h0 : s ≠ 0 := fun hz => by simp [hz] at hs
  have hb : ∀ y ∈ uIoc x (x + h), ‖(y : ℂ) ^ s‖ ≤ (x + h) ^ s.re := by
    intro y hy
    rw [uIoc_of_le (le_add_of_nonneg_right hh.le)] at hy
    have hy0 := hx.trans hy.1
    rw [norm_cpow_eq_rpow_re_of_pos hy0]
    exact Real.rpow_le_rpow hy0.le hy.2 hs.le
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [show x + h - x = h by ring, abs_of_pos hh] at hi
  rw [kernel_eq_interval hs, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
  calc
    _ ≤ (x + h) ^ s.re * h / (h * ‖s‖) :=
      div_le_div_of_nonneg_right hi (mul_nonneg hh.le (norm_nonneg s))
    _ = _ := by field_simp [hh.ne', norm_ne_zero_iff.mpr h0]

/-- The difference form gives quadratic vertical decay: for `0 < x` and `0 < h`,
`‖kernel x h s‖ ≤ ((x + h) ^ (re s + 1) + x ^ (re s + 1)) / (h ‖s‖ ‖s + 1‖)`, with no condition
on `s`.  Upstream statement and proof (26 files). -/
theorem norm_kernel_le_tail {x h : ℝ} (hx : 0 < x) (hh : 0 < h) {s : ℂ} :
    ‖kernel x h s‖ ≤
      ((x + h) ^ (s.re + 1) + x ^ (s.re + 1)) / (h * ‖s‖ * ‖s + 1‖) := by
  rw [kernel, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (norm_sub_le _ _).trans_eq ?_
  rw [norm_cpow_eq_rpow_re_of_pos (add_pos hx hh), norm_cpow_eq_rpow_re_of_pos hx,
    Complex.add_re, Complex.one_re]

/-- The cutoff is continuous.  Upstream statement and proof (26 files). -/
theorem cutoff_continuous (x h : ℝ) : Continuous (cutoff x h) := by
  unfold cutoff triangle
  fun_prop

/-- The kernel is integrable on every vertical line `re s = σ` with `0 < σ`, for `0 < x` and
`0 < h`.  Upstream statement and proof (26 files).
`GoldbachCircleToolkit.RegularizedLSeriesMellin.verticalIntegrable_one_div_mul_add_one` is the
same fact for the Riesz kernel `1 / (s (s + 1))`, on the lines with `1 ≤ σ`; the two kernels are
different functions and neither statement implies the other. -/
theorem kernel_verticalIntegrable {x h σ : ℝ} (hx : 0 < x) (hh : 0 < h) (hσ : 0 < σ) :
    VerticalIntegrable (kernel x h) σ := by
  let A := (x + h) ^ (σ + 1) + x ^ (σ + 1)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have h₀ (t : ℝ) : ((σ : ℂ) + (t : ℂ) * I) ≠ 0 := by
    intro he
    have := congrArg Complex.re he
    simp at this
    exact hσ.ne' this
  have h₁ (t : ℝ) : ((σ : ℂ) + (t : ℂ) * I) + 1 ≠ 0 := by
    apply shift_nonzero
    simpa using hσ
  have hcontinuous : Continuous (fun t : ℝ => kernel x h ((σ : ℂ) + (t : ℂ) * I)) := by
    let line (t : ℝ) : ℂ := (σ : ℂ) + (t : ℂ) * I
    have hline : Continuous line := continuous_const.add (continuous_ofReal.mul continuous_const)
    have hshift : Continuous (fun t => line t + 1) := hline.add continuous_const
    have hp (b : ℝ) (hb : 0 < b) : Continuous (fun t => (b : ℂ) ^ (line t + 1)) := by
      simp_rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hb.ne')]
      exact continuous_exp.comp (continuous_const.mul hshift)
    change Continuous fun t => kernel x h (line t)
    unfold kernel
    refine ((hp (x + h) (add_pos hx hh)).sub (hp x hx)).div
      ((continuous_const.mul hline).mul hshift) fun t => ?_
    exact mul_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr hh.ne') (h₀ t)) (h₁ t)
  have hb := (integrable_inv_one_add_mul_sq (inv_ne_zero hσ.ne')).const_mul (A / (h * σ ^ 2))
  apply hb.mono' hcontinuous.aestronglyMeasurable
  filter_upwards with t
  let z : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hzRe : z.re = σ := by simp [z]
  have hzIm : z.im = t := by simp [z]
  have hzSquare : ‖z‖ ^ 2 = σ ^ 2 + t ^ 2 := by
    rw [Complex.sq_norm, normSq_apply, hzRe, hzIm]
    ring
  have hzNextSquare : ‖z + 1‖ ^ 2 = (σ + 1) ^ 2 + t ^ 2 := by
    rw [Complex.sq_norm, normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero, hzRe, hzIm]
    ring
  have hn : ‖z‖ ≤ ‖z + 1‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [hzSquare, hzNextSquare]
    nlinarith
  have hden : h * σ ^ 2 * (1 + (σ⁻¹ * t) ^ 2) ≤ h * ‖z‖ * ‖z + 1‖ := by
    calc
      _ = h * (σ ^ 2 + t ^ 2) := by field_simp [hσ.ne']
      _ = h * (‖z‖ * ‖z‖) := by rw [← hzSquare, pow_two]
      _ ≤ h * (‖z‖ * ‖z + 1‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn (norm_nonneg _)) hh.le
      _ = _ := by ring
  calc
    _ ≤ A / (h * ‖z‖ * ‖z + 1‖) := by simpa [hzRe, A] using norm_kernel_le_tail hx hh (s := z)
    _ ≤ A / (h * σ ^ 2 * (1 + (σ⁻¹ * t) ^ 2)) :=
      div_le_div_of_nonneg_left hA (by positivity) hden
    _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring

/-- The inverse Mellin integral recovers the continuous cutoff at every positive point: for
`0 < x`, `0 < h`, `0 < σ` and `0 < y`, `mellinInv σ (kernel x h) y = cutoff x h y`.  Upstream
statement and proof (26 files). -/
theorem mellinInv_kernel_eq {x h σ y : ℝ} (hx : 0 < x) (hh : 0 < h) (hσ : 0 < σ)
    (hy : 0 < y) : mellinInv σ (kernel x h) y = cutoff x h y := by
  have hline (t : ℝ) : mellin (cutoff x h) ((σ : ℂ) + (t : ℂ) * I) =
      kernel x h ((σ : ℂ) + (t : ℂ) * I) :=
    (cutoff_hasMellin hx hh (by simpa using hσ)).2
  have hvert : VerticalIntegrable (mellin (cutoff x h)) σ := by
    unfold VerticalIntegrable
    simp only [hline]
    exact kernel_verticalIntegrable hx hh hσ
  have hm := (cutoff_hasMellin hx hh (s := (σ : ℂ)) (by simpa using hσ)).1
  have hi := mellinInv_mellin_eq σ (cutoff x h) hy hm hvert (cutoff_continuous x h).continuousAt
  simpa only [mellinInv, hline] using hi

/-! ### The cutoff as a function -/

/-- The weight changes a sharp sum only on the next `h` units: for `0 < h` and `t ≤ x`,
`cutoff x h t = 1`.  Upstream statement and proof (29 files under this name, 26 of them for this
cutoff). -/
theorem cutoff_eq_one {x h t : ℝ} (hh : 0 < h) (ht : t ≤ x) : cutoff x h t = 1 := by
  unfold cutoff triangle
  rw [max_eq_left (by linarith : 0 ≤ x + h - t), max_eq_left (sub_nonneg.mpr ht),
    ← ofReal_sub, show x + h - t - (x - t) = h by ring,
    div_self (ofReal_ne_zero.mpr hh.ne')]

/-- For `0 ≤ h` and `x + h ≤ t`, `cutoff x h t = 0`.  Upstream statement and proof (28 files
under this name, 26 of them for this cutoff). -/
theorem cutoff_eq_zero {x h t : ℝ} (hh : 0 ≤ h) (ht : x + h ≤ t) : cutoff x h t = 0 := by
  unfold cutoff triangle
  rw [max_eq_right (sub_nonpos.mpr ht), max_eq_right (by linarith : x - t ≤ 0)]
  simp

/-- For `0 < h` the cutoff has norm at most `1` everywhere.  Upstream statement and proof
(25 files).  Statements of the shape `‖ _ ‖ ≤ 1` abound on main, for instance
`TwistedGRH.abs_hth_le` for the smooth kernel `hth` of `TwistedPrimeSumGRH` and
`GoldbachCircleToolkit.DirichletLRightHalfPlane.dirichletChar_norm_le_one` for Dirichlet
characters; they bound other functions, and only the shape is shared. -/
theorem norm_cutoff_le_one (x : ℝ) {h : ℝ} (hh : 0 < h) (t : ℝ) : ‖cutoff x h t‖ ≤ 1 := by
  by_cases ht : t ≤ x
  · simp [cutoff_eq_one hh ht]
  by_cases hu : x + h ≤ t
  · simp [cutoff_eq_zero hh.le hu]
  unfold cutoff triangle
  have hp : 0 ≤ x + h - t := by linarith [le_of_not_ge hu]
  rw [max_eq_left hp, max_eq_right (sub_nonpos.mpr (le_of_not_ge ht)), ofReal_zero,
    sub_zero, ← ofReal_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact (div_le_one hh).mpr (by linarith [le_of_not_ge ht])

/-- The kernel at `s = 1` is the midpoint of `[x, x + h]`: for `0 < h`,
`kernel x h 1 = (x + h / 2 : ℝ)`.  Upstream statement and proof (25 files).  The `kernel` of
`GoldbachCircleToolkit.FejerSpectralEnvelope` is the Fejér kernel, a different function that
shares the short name only. -/
theorem kernel_at_one {x h : ℝ} (hh : 0 < h) : kernel x h 1 = (x + h / 2 : ℝ) := by
  have hhC : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh.ne'
  rw [kernel, show (1 : ℂ) + 1 = ((2 : ℕ) : ℂ) by norm_num, cpow_natCast, cpow_natCast]
  push_cast
  field_simp [hhC]
  ring

/-- The kernel is analytic on the right half-plane `re s > 0`, for `0 < x` and `0 < h`.  Upstream
statement and proof (26 files). -/
theorem kernel_analytic {x h : ℝ} (hx : 0 < x) (hh : 0 < h) :
    AnalyticOnNhd ℂ (kernel x h) {s | 0 < s.re} := by
  intro s hs
  have hsR : 0 < s.re := hs
  have hs0 : s ≠ 0 := fun hz => by simp [hz] at hsR
  have hshift : AnalyticAt ℂ (fun z : ℂ => z + 1) s := analyticAt_id.add analyticAt_const
  have hp (a : ℝ) (ha : 0 < a) : AnalyticAt ℂ (fun z : ℂ => (a : ℂ) ^ (z + 1)) s := by
    simp_rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr ha.ne')]
    exact (analyticAt_const.mul hshift).cexp'
  exact ((hp (x + h) (add_pos hx hh)).sub (hp x hx)).div
    ((analyticAt_const.mul analyticAt_id).mul hshift)
    (mul_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr hh.ne') hs0) (shift_nonzero hsR))

/-- The smoothed sum differs from the sharp sum by at most `h M`: if `0 < h`, `0 ≤ M` and
`‖a n‖ ≤ M` for `n ≤ X + h`, then `‖(∑' n, a n * cutoff X h n) - ∑_{n ≤ X} a n‖ ≤ h M`.
Upstream statement and proof (25 files). -/
theorem norm_cutoff_sub_sharp (a : ℕ → ℂ) (X : ℕ) {h M : ℝ} (hh : 0 < h) (hM : 0 ≤ M)
    (ha : ∀ n : ℕ, (n : ℝ) ≤ (X : ℝ) + h → ‖a n‖ ≤ M) :
    ‖(∑' n, a n * cutoff (X : ℝ) h n) - ∑ n ∈ Finset.range (X + 1), a n‖ ≤ h * M := by
  let B := ⌊(X : ℝ) + h⌋₊
  have hXB : X ≤ B := Nat.le_floor (le_add_of_nonneg_right hh.le)
  have hB : (B : ℝ) ≤ (X : ℝ) + h := Nat.floor_le (by positivity)
  have hfinite : (∑' n, a n * cutoff (X : ℝ) h n) =
      ∑ n ∈ Finset.range (B + 1), a n * cutoff (X : ℝ) h n := by
    apply tsum_eq_sum
    intro n hn
    have hnB : B + 1 ≤ n := by
      rw [Finset.mem_range] at hn
      omega
    have hnBR : (B : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hnB
    have htop : (X : ℝ) + h < (B : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [cutoff_eq_zero hh.le (htop.le.trans hnBR), mul_zero]
  have hbelow : (∑ n ∈ Finset.range (X + 1), a n * cutoff (X : ℝ) h n) =
      ∑ n ∈ Finset.range (X + 1), a n := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnX : n ≤ X := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    rw [cutoff_eq_one hh (by exact_mod_cast hnX), mul_one]
  have hcount : ((Finset.Ico (X + 1) (B + 1)).card : ℝ) ≤ h := by
    rw [Nat.card_Ico, Nat.add_sub_add_right, Nat.cast_sub hXB]
    linarith
  rw [hfinite, ← Finset.sum_range_add_sum_Ico _ (Nat.add_le_add_right hXB 1),
    hbelow, add_sub_cancel_left]
  calc
    _ ≤ ∑ n ∈ Finset.Ico (X + 1) (B + 1), ‖a n * cutoff (X : ℝ) h n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Ico (X + 1) (B + 1), M := by
      refine Finset.sum_le_sum fun n hn => ?_
      have hnB : n ≤ B := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hn).2
      have hnBR : (n : ℝ) ≤ (B : ℝ) := by exact_mod_cast hnB
      rw [norm_mul]
      calc
        _ ≤ ‖a n‖ * 1 := mul_le_mul_of_nonneg_left (norm_cutoff_le_one X hh n) (norm_nonneg _)
        _ ≤ M := by simpa only [mul_one] using ha n (hnBR.trans hB)
    _ = ((Finset.Ico (X + 1) (B + 1)).card : ℝ) * M := by simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcount hM

/-! ### Inverting the smoothed sum along a vertical line -/

/-- The product of an absolutely convergent Dirichlet series with the kernel is integrable along
the vertical line `re s = σ`: for `0 < x`, `0 < h`, `0 < σ` and `∑ n, ‖LSeries.term a σ n‖`
summable, `LSeries a (σ + ti) * kernel x h (σ + ti)` is integrable in `t`.  Upstream statement
(25 files).  The continuity of the series along the line is the fact that
`GoldbachCircleToolkit.LSeriesTerm.continuous_LSeries_vertical` isolates from the proof of
upstream, which inlines it. -/
theorem integrable_LSeries_mul_kernel (a : ℕ → ℂ) {x h σ : ℝ} (hx : 0 < x) (hh : 0 < h)
    (hσ : 0 < σ) (hAbs : Summable fun n => ‖LSeries.term a (σ : ℂ) n‖) :
    Integrable (fun t : ℝ => LSeries a ((σ : ℂ) + (t : ℂ) * I) *
      kernel x h ((σ : ℂ) + (t : ℂ) * I)) := by
  let z (t : ℝ) : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hK : Integrable (fun t : ℝ => kernel x h (z t)) := kernel_verticalIntegrable hx hh hσ
  have hc : Continuous (fun t : ℝ => LSeries a (z t)) :=
    LSeriesTerm.continuous_LSeries_vertical hAbs.of_norm
  refine (hK.norm.const_mul (∑' n, ‖LSeries.term a (σ : ℂ) n‖)).mono'
    (hc.aestronglyMeasurable.mul hK.aestronglyMeasurable) ?_
  filter_upwards with t
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hS : Summable (fun n => ‖LSeries.term a (z t) n‖) :=
    hAbs.congr (fun n => (LSeriesTerm.term_norm_vertical a σ t n).symm)
  exact (norm_tsum_le_tsum_norm hS).trans_eq (tsum_congr (LSeriesTerm.term_norm_vertical a σ t))

/-- **Mellin inversion with an absolutely convergent Dirichlet series.**  If `a 0 = 0`, `0 < x`,
`0 < h`, `0 < σ` and `∑ n, ‖LSeries.term a σ n‖` is summable, then the smoothed sum is the
inverse Mellin integral of `LSeries a s * kernel x h s` along the line `re s = σ`:
`∑' n, a n * cutoff x h n = (1 / (2π)) ∫ t, LSeries a (σ + ti) kernel x h (σ + ti)`.
Upstream statement and proof (25 files). -/
theorem cutoff_tsum_eq_vertical (a : ℕ → ℂ) (ha0 : a 0 = 0)
    {x h σ : ℝ} (hx : 0 < x) (hh : 0 < h) (hσ : 0 < σ)
    (hAbs : Summable fun n => ‖LSeries.term a (σ : ℂ) n‖) :
    (∑' n, a n * cutoff x h n) =
      (1 / (2 * Real.pi)) • (∫ t : ℝ,
        LSeries a ((σ : ℂ) + (t : ℂ) * I) * kernel x h ((σ : ℂ) + (t : ℂ) * I)) := by
  let z (t : ℝ) : ℂ := (σ : ℂ) + (t : ℂ) * I
  let F (n : ℕ) (t : ℝ) : ℂ := LSeries.term a (z t) n * kernel x h (z t)
  have hK : Integrable (fun t : ℝ => kernel x h (z t)) := kernel_verticalIntegrable hx hh hσ
  have hN (n : ℕ) (t : ℝ) : ‖F n t‖ =
      ‖LSeries.term a (σ : ℂ) n‖ * ‖kernel x h (z t)‖ := by
    dsimp only [F]
    rw [norm_mul, LSeriesTerm.term_norm_vertical]
  have hF (n : ℕ) : Integrable (F n) := by
    refine (hK.norm.const_mul ‖LSeries.term a (σ : ℂ) n‖).mono' ?_ ?_
    · exact (LSeriesTerm.term_continuous_vertical a σ n).aestronglyMeasurable.mul
        hK.aestronglyMeasurable
    · filter_upwards with t
      exact le_of_eq (hN n t)
  have hFsum : Summable fun n => ∫ t : ℝ, ‖F n t‖ := by
    simp_rw [hN, integral_const_mul]
    exact hAbs.mul_right _
  have hInv (n : ℕ) : a n * cutoff x h n =
      (1 / (2 * Real.pi)) • (∫ t : ℝ, F n t) := by
    by_cases hn : n = 0
    · subst n
      simp [F, ha0]
    have hnR : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    rw [← mellinInv_kernel_eq hx hh hσ hnR]
    unfold mellinInv
    simp only [F, z, LSeries.term_def₀ ha0, ofReal_natCast, smul_eq_mul, mul_assoc]
    rw [integral_const_mul]
    simp only [Algebra.smul_def]
    ring
  calc
    _ = ∑' n, (1 / (2 * Real.pi)) • (∫ t : ℝ, F n t) := tsum_congr hInv
    _ = (1 / (2 * Real.pi)) • (∑' n, ∫ t : ℝ, F n t) := tsum_const_smul'' _
    _ = (1 / (2 * Real.pi)) • (∫ t : ℝ, ∑' n, F n t) :=
      congrArg ((1 / (2 * Real.pi)) • ·) (integral_tsum_of_summable_integral_norm hF hFsum)
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards with t
      simp only [F, z, LSeries, tsum_mul_right]

end

end GoldbachCircleToolkit.CutoffKernelMellin
