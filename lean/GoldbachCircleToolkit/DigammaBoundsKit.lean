/-
Digamma bounds from the elementary Weierstrass product for the Gamma function.

This kit collects a self-contained, pure-Mathlib route to unconditional bounds on the
digamma function `Complex.digamma = ψ = Γ'/Γ`:

* `ZetaZeroDensityFoundation.weierstrassE1` : the elementary factor
  `E₁(z) = (1 - z) * exp z` with its zero set and its `E₁(z) - 1` bound near `0`;
  the finite Weierstrass identity for `Complex.GammaSeq`.
* `GoldbachPsi.inv_GammaSeq_eq` : `1 / GammaSeq s n` in terms of `∏_{j<n} E₁(s/(-(j+1)))`.
* `GoldbachPsi.digamma_eq_tsum` : the partial-fraction series
  `ψ(s) = -γ + ∑'_j (1/(j+1) - 1/(s+j))` for `Re s > 0`.
* `GoldbachPsi.norm_digamma_le` : `‖ψ(s)‖ ≤ γ + 4 + (π²/6) ‖s‖` for `Re s ≥ 1/4`.
* `GoldbachPsi.norm_digamma_le_gen` : a version at a general threshold `Re s ≥ c > 0`
  with slack (used to bound `ψ'` by a Cauchy estimate).
* `GoldbachPsi.norm_deriv_digamma_le` : the corresponding bound on `ψ'`.

Only Mathlib is imported.  Zero `sorry`, axioms `[propext, Classical.choice, Quot.sound]`.

Attribution and provenance: `docs/attribution.d/DigammaBoundsKit.md`.
-/

import Mathlib
import GoldbachCircleToolkit.ZetaCriticalLineHadamardKit

set_option maxHeartbeats 4000000

open Complex Filter
open scoped Topology
open ZetaZeroDensityFoundation


namespace GoldbachMain


/-!
# Elementary estimates for the complex logarithm

All of these are consequences of the small-quantity expansion
`‖log (1 + w) - w‖ ≤ 2‖w‖²` on `‖w‖ ≤ ½`, proved by the derivative + mean-value route
(no power series of `log` is required).
-/

/-- Membership of the segment `[0,z]` in the disc of radius `‖z‖`. -/
theorem segment_norm_le {z w : ℂ} (hw : w ∈ segment ℝ (0 : ℂ) z) : ‖w‖ ≤ ‖z‖ := by
  rw [segment_eq_image] at hw
  obtain ⟨t, ht, rfl⟩ := hw
  simp only [smul_zero, zero_add]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
  calc t * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg z)
    _ = ‖z‖ := one_mul _

/-- `1 + w` lies in the slit plane for `‖w‖ ≤ ½`. -/
theorem one_add_mem_slitPlane {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    (1 : ℂ) + w ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  simp only [Complex.add_re, Complex.one_re]
  have h := Complex.abs_re_le_norm w
  rw [abs_le] at h
  linarith [hw, h.1]

/-- `1 + w ≠ 0` for `‖w‖ ≤ ½`. -/
theorem one_add_ne_zero {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) : (1 : ℂ) + w ≠ 0 := by
  intro h
  have := one_add_mem_slitPlane hw
  rw [h] at this
  exact Complex.zero_notMem_slitPlane this

/-- Derivative of `ζ ↦ log (1 + ζ)` on the small disc. -/
theorem hasDerivAt_log_one_add {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    HasDerivAt (fun ζ : ℂ => Complex.log (1 + ζ)) (1 + w)⁻¹ w := by
  have h : HasDerivAt (fun ζ : ℂ => 1 + ζ) 1 w := by
    simpa using (hasDerivAt_id w).const_add 1
  have hcl := h.clog (one_add_mem_slitPlane hw)
  convert hcl using 1
  ring

/-- **Small-quantity expansion**: `‖log (1 + w) - w‖ ≤ 2 ‖w‖²` on `‖w‖ ≤ ½`. -/
theorem norm_log_one_add_sub_self_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖Complex.log (1 + w) - w‖ ≤ 2 * ‖w‖ ^ 2 := by
  set g : ℂ → ℂ := fun ζ => Complex.log (1 + ζ) - ζ with hg
  have hg0 : g 0 = 0 := by simp [hg]
  have hderiv : ∀ ζ ∈ segment ℝ (0 : ℂ) w, deriv g ζ = -(ζ / (1 + ζ)) := by
    intro ζ hζ
    have hζn : ‖ζ‖ ≤ ‖w‖ := segment_norm_le hζ
    have hζhalf : ‖ζ‖ ≤ 1 / 2 := le_trans hζn hw
    have h1 := hasDerivAt_log_one_add hζhalf
    have h2 : HasDerivAt (fun ζ : ℂ => ζ) 1 ζ := hasDerivAt_id ζ
    have h3 := h1.sub h2
    have heq : (1 + ζ)⁻¹ - 1 = -(ζ / (1 + ζ)) := by
      have hne : (1 : ℂ) + ζ ≠ 0 := one_add_ne_zero hζhalf
      field_simp
      ring
    rw [← heq]
    exact h3.deriv
  have hdiff : ∀ ζ ∈ segment ℝ (0 : ℂ) w, DifferentiableAt ℂ g ζ := by
    intro ζ hζ
    have hζn : ‖ζ‖ ≤ ‖w‖ := segment_norm_le hζ
    have hζhalf : ‖ζ‖ ≤ 1 / 2 := le_trans hζn hw
    exact ((hasDerivAt_log_one_add hζhalf).sub (hasDerivAt_id ζ)).differentiableAt
  have hbd : ∀ ζ ∈ segment ℝ (0 : ℂ) w, ‖deriv g ζ‖ ≤ 2 * ‖w‖ := by
    intro ζ hζ
    rw [hderiv ζ hζ, norm_neg, norm_div]
    have hζn : ‖ζ‖ ≤ ‖w‖ := segment_norm_le hζ
    have hhalf : ‖ζ‖ ≤ 1 / 2 := le_trans hζn hw
    have hne : (0 : ℝ) < ‖(1 : ℂ) + ζ‖ := by
      rw [norm_pos_iff]; exact one_add_ne_zero hhalf
    have hden : 1 - ‖w‖ ≤ ‖(1 : ℂ) + ζ‖ := by
      have hone : ‖(1 : ℂ)‖ = 1 := by simp
      have := norm_sub_norm_le (1 : ℂ) (-ζ)
      rw [hone, norm_neg, show (1 : ℂ) - -ζ = 1 + ζ by ring] at this
      linarith
    have hwpos : (0 : ℝ) < 1 - ‖w‖ := by linarith
    calc ‖ζ‖ / ‖(1 : ℂ) + ζ‖ ≤ ‖w‖ / ‖(1 : ℂ) + ζ‖ :=
          div_le_div_of_nonneg_right hζn (le_of_lt hne)
      _ ≤ ‖w‖ / (1 - ‖w‖) := div_le_div_of_nonneg_left (norm_nonneg w) hwpos hden
      _ ≤ 2 * ‖w‖ := by
          rw [div_le_iff₀ hwpos]
          nlinarith [norm_nonneg w]
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le hdiff hbd
    (convex_segment (0 : ℂ) w) (left_mem_segment ℝ (0 : ℂ) w)
    (right_mem_segment ℝ (0 : ℂ) w)
  rw [hg0, sub_zero, sub_zero] at hmvt
  refine hmvt.trans (le_of_eq ?_)
  ring

/-- **Norm bound**: `‖log (1 + w)‖ ≤ 2 ‖w‖` on `‖w‖ ≤ ½`. -/
theorem norm_log_one_add_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖Complex.log (1 + w)‖ ≤ 2 * ‖w‖ := by
  have h := norm_log_one_add_sub_self_le hw
  have heq : Complex.log (1 + w) - w + w = Complex.log (1 + w) := by ring
  calc ‖Complex.log (1 + w)‖ = ‖(Complex.log (1 + w) - w) + w‖ := by rw [heq]
    _ ≤ ‖Complex.log (1 + w) - w‖ + ‖w‖ := norm_add_le _ _
    _ ≤ 2 * ‖w‖ ^ 2 + ‖w‖ := by linarith [norm_nonneg w]
    _ ≤ 2 * ‖w‖ := by
        have h1 : ‖w‖ ^ 2 ≤ ‖w‖ * (1 / 2) := by nlinarith [norm_nonneg w, hw]
        linarith

/-- `log (1 + w) = 0` forces `w = 0` on the small disc. -/
theorem log_one_add_eq_zero_iff {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    Complex.log (1 + w) = 0 ↔ w = 0 := by
  constructor
  · intro h
    have hz := one_add_ne_zero hw
    have he := Complex.exp_log hz
    rw [h] at he
    simp only [Complex.exp_zero] at he
    linear_combination -he
  · intro h
    subst h
    simp

/-- **Summability of the logarithmic series**: if uₙ is summable, eventually small, and
square-summable, then so is log (1 + uₙ). -/
theorem summable_log_one_add {u : ℕ → ℂ} (hsmall : ∀ᶠ n in atTop, ‖u n‖ ≤ 1 / 2)
    (h : Summable u) (h2 : Summable fun n => ‖u n‖ ^ 2) :
    Summable (fun n => Complex.log (1 + u n)) := by
  have hdiff : Summable (fun n => Complex.log (1 + u n) - u n) := by
    refine Summable.of_norm_bounded_eventually_nat (h2.mul_left 2) ?_
    filter_upwards [hsmall] with n hn
    exact norm_log_one_add_sub_self_le hn
  simpa only [sub_add_cancel] using hdiff.add h






/-- Weakened form of `weierstrassE1_norm_sub_one_le` used to keep the constants below:
on `‖z‖ ≤ 1/2`, `‖E₁(z) - 1‖ ≤ 3‖z‖²`. -/
theorem weierstrassE1_norm_sub_one_le_three {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖weierstrassE1 z - 1‖ ≤ 3 * ‖z‖ ^ 2 := by
  have hb := weierstrassE1_norm_sub_one_le z
  have hexp : Real.exp ‖z‖ ≤ 3 := by
    refine le_trans (Real.exp_le_exp.mpr ?_) (le_of_lt Real.exp_one_lt_three)
    linarith
  have hsq : (0 : ℝ) ≤ ‖z‖ ^ 2 := by positivity
  nlinarith [hb, hexp, hsq]

/-- The log of a factor is controlled by the factor's deviation from `1`. -/
theorem norm_log_factor_sub_le {u : ℂ} (hu : ‖u‖ ≤ 1 / 4) :
    ‖Complex.log (weierstrassE1 u) - (weierstrassE1 u - 1)‖
      ≤ 2 * ‖weierstrassE1 u - 1‖ ^ 2 := by
  have hsmall : ‖weierstrassE1 u - 1‖ ≤ 1 / 2 := by
    have hb := weierstrassE1_norm_sub_one_le_three (le_trans hu (by norm_num))
    nlinarith [norm_nonneg u]
  have heq : weierstrassE1 u = 1 + (weierstrassE1 u - 1) := by ring
  rw [heq]
  have hsimp : (1 : ℂ) + (weierstrassE1 u - 1) - 1 = weierstrassE1 u - 1 := by ring
  rw [hsimp]
  exact norm_log_one_add_sub_self_le hsmall



/-- Each factor of the canonical product is nonzero away from the zeros. -/
theorem weierstrassE1_ne_zero_of_ne {a : ℕ → ℂ} (hne : ∀ n, a n ≠ 0) {z : ℂ}
    (hz : ∀ i, z ≠ a i) (n : ℕ) : weierstrassE1 (z / a n) ≠ 0 := by
  intro h
  apply hz n
  have h1 : z / a n = 1 := (weierstrassE1_eq_zero_iff (z / a n)).mp h
  exact div_eq_one_iff_eq (hne n) |>.mp h1

/-- Summability of the deviations E₁(z/aₙ) - 1. -/
theorem summable_sub_one_weierstrassE1 {a : ℕ → ℂ} (hne : ∀ n, a n ≠ 0)
    (h : Summable fun n => ‖(a n)⁻¹‖ ^ 2) {z : ℂ}
    (hbig : ∀ᶠ n in atTop, 2 * ‖z‖ ≤ ‖a n‖) :
    Summable (fun n => weierstrassE1 (z / a n) - 1) := by
  refine Summable.of_norm_bounded_eventually_nat (h.mul_left (3 * ‖z‖ ^ 2)) ?_
  filter_upwards [hbig] with n hn
  have han : (0:ℝ) < ‖a n‖ := by rw [norm_pos_iff]; exact hne n
  have hz2 : ‖z / a n‖ ≤ 1 / 2 := by
    rw [norm_div, div_le_iff₀ han]
    nlinarith [norm_nonneg z]
  refine (weierstrassE1_norm_sub_one_le_three hz2).trans (le_of_eq ?_)
  rw [norm_div, norm_inv, div_eq_mul_inv]
  ring

/-- **Summability of the logarithms of the canonical product's factors.** -/
theorem summable_log_weierstrassE1 {a : ℕ → ℂ} (hne : ∀ n, a n ≠ 0)
    (h : Summable fun n => ‖(a n)⁻¹‖ ^ 2) {z : ℂ}
    (hbig : ∀ᶠ n in atTop, 4 * ‖z‖ ≤ ‖a n‖) :
    Summable (fun n => Complex.log (weierstrassE1 (z / a n))) := by
  have hbig2 : ∀ᶠ n in atTop, 2 * ‖z‖ ≤ ‖a n‖ := by
    filter_upwards [hbig] with n hn using le_trans (by linarith [norm_nonneg z] : 2 * ‖z‖ ≤ 4 * ‖z‖) hn
  have hu : Summable (fun n => weierstrassE1 (z / a n) - 1) :=
    summable_sub_one_weierstrassE1 hne h hbig2
  -- smallness and square-summability of the deviations
  have hsmall : ∀ᶠ n in atTop, ‖weierstrassE1 (z / a n) - 1‖ ≤ 1 / 2 := by
    filter_upwards [hbig] with n hn
    have han : (0:ℝ) < ‖a n‖ := by rw [norm_pos_iff]; exact hne n
    have hz4 : ‖z / a n‖ ≤ 1 / 4 := by
      rw [norm_div, div_le_iff₀ han]
      nlinarith [norm_nonneg z]
    have hb := weierstrassE1_norm_sub_one_le_three (le_trans hz4 (by norm_num))
    nlinarith [norm_nonneg (z / a n)]
  have htwo : Summable (fun n => ‖weierstrassE1 (z / a n) - 1‖ ^ 2) := by
    refine Summable.of_norm_bounded_eventually_nat
      (g := fun n => ‖weierstrassE1 (z / a n) - 1‖) hu.norm ?_
    filter_upwards [hsmall] with n hn
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith [hn, norm_nonneg (weierstrassE1 (z / a n) - 1)]
  have hlog := summable_log_one_add hsmall hu htwo
  refine hlog.congr ?_
  intro n
  rw [show (1 : ℂ) + (weierstrassE1 (z / a n) - 1) = weierstrassE1 (z / a n) by ring]

/-- **The canonical product does not vanish away from the zeros.** -/
theorem tprod_weierstrass_ne_zero {a : ℕ → ℂ} (hne : ∀ n, a n ≠ 0)
    (h : Summable fun n => ‖(a n)⁻¹‖ ^ 2) {z : ℂ} (hz : ∀ i, z ≠ a i)
    (hbig : ∀ᶠ n in atTop, 4 * ‖z‖ ≤ ‖a n‖) :
    ∏' i, weierstrassE1 (z / a i) ≠ 0 := by
  have hfn := weierstrassE1_ne_zero_of_ne hne hz
  have hsum := summable_log_weierstrassE1 hne h hbig
  rw [← Complex.cexp_tsum_eq_tprod hfn hsum]
  exact Complex.exp_ne_zero _







/-- **Finite zero-sum formula**: the logarithmic derivative of a finite canonical product
is the sum of 1/(z - ρᵢ) + 1/ρᵢ. -/
theorem logDeriv_finset_weierstrass {ι : Type*} (s : Finset ι) (ρ : ι → ℂ) {z : ℂ}
    (hρ : ∀ i ∈ s, ρ i ≠ 0) (hz : ∀ i ∈ s, z ≠ ρ i) :
    logDeriv (fun w : ℂ => ∏ i ∈ s, weierstrassE1 (w / ρ i)) z
      = ∑ i ∈ s, (1 / (z - ρ i) + 1 / ρ i) := by
  have hfun : (∏ i ∈ s, (fun w : ℂ => weierstrassE1 (w / ρ i)))
      = (fun w : ℂ => ∏ i ∈ s, weierstrassE1 (w / ρ i)) := by
    funext w
    rw [Finset.prod_apply]
  rw [← hfun, logDeriv_prod]
  · exact Finset.sum_congr rfl (fun i hi => by
      rw [logDeriv]
      exact weierstrassE1_logDeriv (hρ i hi) (hz i hi))
  · intro i hi
    have hu : z / ρ i ≠ 1 := by
      intro h
      exact hz i hi ((div_eq_one_iff_eq (hρ i hi)).mp h)
    rw [ne_eq, weierstrassE1_eq_zero_iff]
    exact hu
  · intro i hi
    simp only [weierstrassE1]
    fun_prop


/-- **The canonical product converges locally uniformly** on `ball 0 (R/2)`, provided the
zeros satisfy `∑ ‖1/aₙ‖² < ∞` and are eventually larger than `R` in modulus. -/
theorem hasProdLocallyUniformly_weierstrassE1 {a : ℕ → ℂ} (hne : ∀ n, a n ≠ 0)
    (h : Summable fun n => ‖(a n)⁻¹‖ ^ 2) {R : ℝ}
    (hbig : ∀ᶠ n in atTop, R ≤ ‖a n‖) :
    HasProdLocallyUniformlyOn (fun n (z : ℂ) => weierstrassE1 (z / a n))
      (fun z => ∏' i, weierstrassE1 (z / a i)) (Metric.ball 0 (R / 2)) := by
  set u : ℕ → ℝ := fun n => 3 * (R / 2) ^ 2 * ‖(a n)⁻¹‖ ^ 2 with hu
  have husumm : Summable u := h.mul_left _
  have hev : ∀ᶠ n in atTop,
      ∀ z ∈ Metric.ball (0 : ℂ) (R / 2), ‖weierstrassE1 (z / a n) - 1‖ ≤ u n := by
    filter_upwards [hbig] with n hn z hz
    have hzR : ‖z‖ < R / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have han : (0:ℝ) < ‖a n‖ := by rw [norm_pos_iff]; exact hne n
    have hz2 : ‖z / a n‖ ≤ 1 / 2 := by
      rw [norm_div, div_le_iff₀ han]
      nlinarith [norm_nonneg z]
    have hb := weierstrassE1_norm_sub_one_le_three hz2
    refine hb.trans ?_
    have hgoal : u n = 3 * (R / 2) ^ 2 * ‖(a n)⁻¹‖ ^ 2 := rfl
    rw [hgoal, norm_div, norm_inv, div_eq_mul_inv]
    have hle : ‖z‖ * (‖a n‖)⁻¹ ≤ (R / 2) * (‖a n‖)⁻¹ := by
      apply mul_le_mul_of_nonneg_right (le_of_lt hzR)
      positivity
    have hnn : (0:ℝ) ≤ ‖z‖ * (‖a n‖)⁻¹ := by positivity
    calc 3 * (‖z‖ * (‖a n‖)⁻¹) ^ 2 ≤ 3 * ((R / 2) * (‖a n‖)⁻¹) ^ 2 := by
          have := pow_le_pow_left₀ hnn hle 2
          nlinarith
      _ = 3 * (R / 2) ^ 2 * ((‖a n‖)⁻¹) ^ 2 := by ring
  have hcts : ∀ n, ContinuousOn (fun z : ℂ => weierstrassE1 (z / a n) - 1)
      (Metric.ball 0 (R / 2)) := by
    intro n
    have hd : Differentiable ℂ (fun z : ℂ => weierstrassE1 (z / a n) - 1) := by
      simp only [weierstrassE1]
      fun_prop
    exact hd.continuous.continuousOn
  have hmain := Summable.hasProdLocallyUniformlyOn_nat_one_add (R := ℂ)
    (K := Metric.ball (0:ℂ) (R/2)) Metric.isOpen_ball husumm hev hcts
  simpa only [add_sub_cancel] using hmain

/-- **The canonical product is holomorphic** on the disc: it is a locally uniform limit
of the (entire) finite products. -/
theorem differentiableOn_tprod {a : ℕ → ℂ} (hne : ∀ n, a n ≠ 0)
    (h : Summable fun n => ‖(a n)⁻¹‖ ^ 2) {R : ℝ} (_hR : 0 ≤ R)
    (hbig : ∀ᶠ n in atTop, R ≤ ‖a n‖) :
    DifferentiableOn ℂ (fun z => ∏' i, weierstrassE1 (z / a i)) (Metric.ball 0 (R / 2)) := by
  have hprod := hasProdLocallyUniformly_weierstrassE1 hne h hbig
  rw [hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn] at hprod
  refine hprod.differentiableOn ?_ Metric.isOpen_ball
  refine Filter.Eventually.of_forall (fun s => ?_)
  have : Differentiable ℂ (fun z : ℂ => ∏ i ∈ s, weierstrassE1 (z / a i)) := by
    simp only [weierstrassE1]
    fun_prop
  exact this.differentiableOn


/-- The zero-sum summand is dominated by 2‖z‖/‖aₙ‖². -/
theorem norm_zerosummand_le {a : ℕ → ℂ} (hne : ∀ n, a n ≠ 0) {z : ℂ} {n : ℕ}
    (han : 4 * ‖z‖ ≤ ‖a n‖) :
    ‖1 / (z - a n) + 1 / a n‖ ≤ (2 * ‖z‖) * ‖(a n)⁻¹‖ ^ 2 := by
  have hpos : (0 : ℝ) < ‖a n‖ := by rw [norm_pos_iff]; exact hne n
  have hzne : z - a n ≠ 0 := by
    intro h
    have hz : z = a n := sub_eq_zero.mp h
    rw [hz] at han
    nlinarith [hpos]
  have hlow : ‖a n‖ / 2 ≤ ‖z - a n‖ := by
    have h := norm_sub_norm_le (a n) z
    have h2 : ‖a n - z‖ = ‖z - a n‖ := by
      rw [show a n - z = -(z - a n) by ring, norm_neg]
    rw [h2] at h
    linarith
  have hane2 : (0 : ℝ) < ‖z - a n‖ := by linarith
  have heq : 1 / (z - a n) + 1 / a n = z / ((z - a n) * a n) := by
    have h1 : z - a n ≠ 0 := hzne
    have h2 : a n ≠ 0 := hne n
    field_simp
    ring
  rw [heq, norm_div, norm_mul]
  have hstep : ‖z‖ / (‖z - a n‖ * ‖a n‖) ≤ ‖z‖ / (‖a n‖ / 2 * ‖a n‖) := by
    apply div_le_div_of_nonneg_left (norm_nonneg z) (by positivity)
    have hp : (0 : ℝ) < ‖a n‖ := hpos
    nlinarith
  have hfin : ‖z‖ / (‖a n‖ / 2 * ‖a n‖) = (2 * ‖z‖) * (‖a n‖ ^ 2)⁻¹ := by
    field_simp
  refine hstep.trans (le_of_eq ?_)
  rw [hfin, norm_inv, inv_pow]

/-- **The zero-sum series converges.** -/
theorem summable_zerosum {a : ℕ → ℂ} (hne : ∀ n, a n ≠ 0)
    (h : Summable fun n => ‖(a n)⁻¹‖ ^ 2) {z : ℂ}
    (hbig : ∀ᶠ n in atTop, 4 * ‖z‖ ≤ ‖a n‖) :
    Summable (fun n => 1 / (z - a n) + 1 / a n) := by
  refine Summable.of_norm_bounded_eventually_nat (h.mul_left (2 * ‖z‖)) ?_
  filter_upwards [hbig] with n hn
  exact norm_zerosummand_le hne hn

/-- **Zero-sum formula for the canonical product.**  The logarithmic derivative of
`∏' i, E₁(·/aᵢ)` is the sum of `1/(z - aᵢ) + 1/aᵢ` over all zeros. -/
theorem logDeriv_tprod_weierstrass {a : ℕ → ℂ} (hne : ∀ n, a n ≠ 0)
    (h : Summable fun n => ‖(a n)⁻¹‖ ^ 2) {z : ℂ} (hz : ∀ i, z ≠ a i)
    (hbig : ∀ᶠ n in atTop, 4 * ‖z‖ + 2 ≤ ‖a n‖) :
    logDeriv (fun w => ∏' i, weierstrassE1 (w / a i)) z
      = ∑' i, (1 / (z - a i) + 1 / a i) := by
  set R : ℝ := 2 * ‖z‖ + 2 with hR
  have hR2 : (0 : ℝ) ≤ R := by positivity
  have hzk : z ∈ Metric.ball (0 : ℂ) (R / 2) := by
    rw [Metric.mem_ball, dist_zero_right]
    simp only [hR]; linarith [norm_nonneg z]
  have hbig4 : ∀ᶠ n in atTop, 4 * ‖z‖ ≤ ‖a n‖ := by
    filter_upwards [hbig] with n hn
    have h2 : (4:ℝ) * ‖z‖ ≤ 4 * ‖z‖ + 2 := by linarith
    linarith
  have hbigR : ∀ᶠ n in atTop, R ≤ ‖a n‖ := by
    filter_upwards [hbig] with n hn
    show 2 * ‖z‖ + 2 ≤ ‖a n‖
    linarith [norm_nonneg z]
  have hprod := hasProdLocallyUniformly_weierstrassE1 hne h hbigR
  rw [hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn] at hprod
  have hdiff : ∀ᶠ s : Finset ℕ in atTop,
      DifferentiableOn ℂ (fun w : ℂ => ∏ i ∈ s, weierstrassE1 (w / a i))
        (Metric.ball 0 (R / 2)) :=
    Filter.Eventually.of_forall (fun s => by
      have hd : Differentiable ℂ (fun w : ℂ => ∏ i ∈ s, weierstrassE1 (w / a i)) := by
        simp only [weierstrassE1]
        fun_prop
      exact hd.differentiableOn)
  have hderiv := hprod.deriv hdiff Metric.isOpen_ball
  have h1 : Tendsto (fun s : Finset ℕ =>
        deriv (fun w : ℂ => ∏ i ∈ s, weierstrassE1 (w / a i)) z)
      atTop (𝓝 (deriv (fun w => ∏' i, weierstrassE1 (w / a i)) z)) :=
    hderiv.tendsto_at hzk
  have h2 : Tendsto (fun s : Finset ℕ => ∏ i ∈ s, weierstrassE1 (z / a i)) atTop
      (𝓝 (∏' i, weierstrassE1 (z / a i))) := hprod.tendsto_at hzk
  have h3 : (∏' i, weierstrassE1 (z / a i)) ≠ 0 :=
    tprod_weierstrass_ne_zero hne h hz hbig4
  have h4 := h1.div h2 h3
  have h4' : Tendsto (fun s : Finset ℕ =>
        deriv (fun w : ℂ => ∏ i ∈ s, weierstrassE1 (w / a i)) z
          / (∏ i ∈ s, weierstrassE1 (z / a i))) atTop
      (𝓝 (deriv (fun w => ∏' i, weierstrassE1 (w / a i)) z
        / (∏' i, weierstrassE1 (z / a i)))) := h4
  have h5 : ∀ s : Finset ℕ,
      deriv (fun w : ℂ => ∏ i ∈ s, weierstrassE1 (w / a i)) z
          / (∏ i ∈ s, weierstrassE1 (z / a i))
        = ∑ i ∈ s, (1 / (z - a i) + 1 / a i) :=
    fun s => logDeriv_finset_weierstrass s a (fun i _ => hne i) (fun i _ => hz i)
  have hcongr : (fun s : Finset ℕ =>
        deriv (fun w : ℂ => ∏ i ∈ s, weierstrassE1 (w / a i)) z
          / (∏ i ∈ s, weierstrassE1 (z / a i)))
      = (fun s : Finset ℕ => ∑ i ∈ s, (1 / (z - a i) + 1 / a i)) := by
    funext s
    exact h5 s
  rw [hcongr] at h4'
  have h6 : Tendsto (fun s : Finset ℕ => ∑ i ∈ s, (1 / (z - a i) + 1 / a i)) atTop
      (𝓝 (∑' i, (1 / (z - a i) + 1 / a i))) := (summable_zerosum hne h hbig4).hasSum
  have hkey := tendsto_nhds_unique h4' h6
  rw [logDeriv]
  exact hkey

end GoldbachMain



open Complex Finset

namespace GoldbachPsi

open GoldbachMain

/-!
# Step ① of the Weierstrass plan: the finite identity

For `n ≥ 1` and `Re s > 0`,

`1 / GammaSeq s n = s · ∏_{j<n} E₁(s/(-(j+1))) · exp(-(s (log n - H_n)))`,

where `H_n = harmonic n`.  This is pure algebra starting from

`GammaSeq s n = n^s · n! / ∏_{j≤n}(s+j)`.
-/

/-- For `Re s > 0` and `j : ℕ`, `s + j ≠ 0`. -/
theorem add_nat_ne_zero {s : ℂ} (hs : 0 < s.re) (j : ℕ) : s + (j : ℂ) ≠ 0 := by
  intro h
  have hre : (s + (j : ℂ)).re = 0 := by simp [h]
  simp only [Complex.add_re, Complex.natCast_re] at hre
  have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  linarith

theorem nat_add_one_ne_zero (j : ℕ) : ((j : ℂ) + 1) ≠ 0 := by
  intro h
  have hre : ((j : ℂ) + 1).re = 0 := by simp [h]
  simp only [Complex.add_re, Complex.natCast_re, Complex.one_re] at hre
  have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  linarith

/-- `harmonic n`, coerced to `ℂ`, is `∑_{j<n} 1/(j+1)`. -/
theorem harmonic_cast_eq_sum (n : ℕ) :
    ((harmonic n : ℝ) : ℂ) = ∑ j ∈ Finset.range n, (((j : ℂ) + 1)⁻¹) := by
  have hstep : ∀ j : ℕ, ((↑(↑(j + 1) : ℚ) : ℂ)) = ((j : ℂ) + 1) := by
    intro j; push_cast; ring
  have hh : ((harmonic n : ℚ) : ℂ) = ∑ j ∈ Finset.range n, (((j : ℂ) + 1)⁻¹) := by
    simp only [harmonic, Rat.cast_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Rat.cast_inv, hstep j]
  have hqc : ((harmonic n : ℝ) : ℂ) = ((harmonic n : ℚ) : ℂ) := by push_cast; ring
  rw [hqc, hh]

/-- **Step ①**: the finite identity. -/
theorem inv_GammaSeq_eq {s : ℂ} (hs : 0 < s.re) {n : ℕ} (hn : 0 < n) :
    1 / Complex.GammaSeq s n
      = s * (∏ j ∈ Finset.range n, weierstrassE1 (s / (-(((j : ℂ) + 1)))))
        * Complex.exp (-(s * (((Real.log (n : ℝ) - (harmonic n : ℝ)) : ℝ) : ℂ))) := by
  have hn0 : (n : ℂ) ≠ 0 := by
    have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    exact_mod_cast (ne_of_gt hn')
  have hs0 : s ≠ 0 := by
    intro h; rw [h] at hs; simp at hs
  -- unpack `GammaSeq`
  have hGs : Complex.GammaSeq s n
      = (n : ℂ) ^ s * ((n.factorial : ℕ) : ℂ)
        / ∏ j ∈ Finset.range (n + 1), (s + (j : ℂ)) := rfl
  -- split off the `j = 0` factor
  have hP1 : (∏ j ∈ Finset.range (n + 1), (s + (j : ℂ)))
      = s * ∏ j ∈ Finset.range n, (s + ((j : ℂ) + 1)) := by
    rw [Finset.prod_range_succ']
    simp only [Nat.cast_zero, add_zero]
    rw [mul_comm]
    congr 1
    refine Finset.prod_congr rfl (fun j _ => ?_)
    push_cast
    ring
  -- factor out `j+1`
  have hP3 : (∏ j ∈ Finset.range n, (s + ((j : ℂ) + 1)))
      = (∏ j ∈ Finset.range n, ((j : ℂ) + 1))
        * ∏ j ∈ Finset.range n, (1 + s / ((j : ℂ) + 1)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    have h : ((j : ℂ) + 1) ≠ 0 := nat_add_one_ne_zero j
    field_simp
    ring
  -- `∏ (j+1) = n!`
  have hQ : (∏ j ∈ Finset.range n, ((j : ℂ) + 1)) = ((n.factorial : ℕ) : ℂ) := by
    have h := Finset.prod_range_add_one_eq_factorial n
    rw [← h, Nat.cast_prod]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    push_cast
    ring
  -- rewrite each `1 + s/(j+1)` in terms of `E₁`
  have hQ2 : (∏ j ∈ Finset.range n, (1 + s / ((j : ℂ) + 1)))
      = (∏ j ∈ Finset.range n, weierstrassE1 (s / (-(((j : ℂ) + 1)))))
        * Complex.exp (∑ j ∈ Finset.range n, s / ((j : ℂ) + 1)) := by
    rw [Complex.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    rw [show s / (-(((j : ℂ) + 1))) = -(s / ((j : ℂ) + 1)) by rw [div_neg]]
    rw [weierstrassE1, sub_neg_eq_add]
    rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  -- the exponent sum is `s · H_n`
  have hHarm : (∑ j ∈ Finset.range n, s / ((j : ℂ) + 1))
      = s * ((harmonic n : ℝ) : ℂ) := by
    rw [harmonic_cast_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [div_eq_mul_inv]
  -- `n^s = exp (s log n)`
  have hlogn : Complex.log (n : ℂ) = ((Real.log (n : ℝ) : ℝ) : ℂ) := by
    simp
  have hcpow : (n : ℂ) ^ s = Complex.exp (s * ((Real.log (n : ℝ) : ℝ) : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero hn0, hlogn]
    ring_nf
  -- nonvanishing of the product
  have hPE : (∏ j ∈ Finset.range n, weierstrassE1 (s / (-(((j : ℂ) + 1))))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr (fun j _ => ?_)
    intro h
    rw [weierstrassE1_eq_zero_iff] at h
    have hb : (-(((j : ℂ) + 1))) ≠ 0 := neg_ne_zero.mpr (nat_add_one_ne_zero j)
    have h2 : s = -(((j : ℂ) + 1)) := by
      rw [div_eq_one_iff_eq hb] at h
      exact h
    have hre : s.re = -((j : ℝ) + 1) := by rw [h2]; simp
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  have hnfact : ((n.factorial : ℕ) : ℂ) ≠ 0 := by
    have h : (n.factorial : ℕ) ≠ 0 := Nat.factorial_ne_zero n
    intro hc
    exact h (Nat.cast_eq_zero.mp hc)
  have hexp1 : Complex.exp (s * ((Real.log (n : ℝ) : ℝ) : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hexp2 : Complex.exp (s * ((harmonic n : ℝ) : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  -- assemble
  rw [hGs, hP1, hP3, hQ, hQ2, hHarm, hcpow]
  rw [show (-(s * (((Real.log (n : ℝ) - (harmonic n : ℝ)) : ℝ) : ℂ)))
      = s * ((harmonic n : ℝ) : ℂ) - s * ((Real.log (n : ℝ) : ℝ) : ℂ) by push_cast; ring]
  rw [Complex.exp_sub]
  field_simp

end GoldbachPsi

open Complex Filter
open scoped Topology

namespace GoldbachPsi

open GoldbachMain

/-!
# Step ② of the Weierstrass plan: convergence of the Euler product

The product for `1/Γ` is

`∏' j, E₁(s / (-(j+1)))`,   `E₁(u) = (1 - u) e^u`,

i.e. the canonical product with zeros at `a j = -(j+1)`.

This file proves the two facts that step ③ needs about it:

* `tendsto_prod_psi` : the partial products `∏_{j<n} E₁(s/(-(j+1)))` converge to the
  infinite product `∏' j, E₁(s/(-(j+1)))`;
* `tprod_psi_ne_zero` : that infinite product is nonzero (needed to take `logDeriv`).

Both are specialisations of `GoldbachMain.hasProdLocallyUniformly_weierstrassE1`
to the sequence `a j = -(j+1)`, whose inverse squares are summable and which grows like `j`.
-/

/-- `‖(-((n+1)))⁻¹‖² = 1/(n+1)²`. -/
theorem norm_inv_neg_nat_add_one_sq (n : ℕ) :
    ‖((-(((n : ℂ) + 1)))⁻¹)‖ ^ 2 = (1 : ℝ) / ((n : ℝ) + 1) ^ 2 := by
  have hcast : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
  have hB : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hnorm : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB]
  rw [show (-(((n : ℂ) + 1)))⁻¹ = -(((n : ℂ) + 1)⁻¹) by rw [inv_neg]]
  rw [norm_neg, norm_inv, hnorm]
  rw [inv_pow, inv_eq_one_div]

/-- The zero sequence `a j = -(j+1)` satisfies `∑ ‖a j‖⁻² < ∞`. -/
theorem summable_psi_zeros :
    Summable (fun n : ℕ => ‖((-(((n : ℂ) + 1)))⁻¹)‖ ^ 2) := by
  have h2 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) := hasSum_zeta_two.summable
  have hbase : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
    have h := (summable_nat_add_iff (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) 1).mpr h2
    simpa [Nat.cast_add, Nat.cast_one] using h
  refine hbase.congr (fun n => ?_)
  exact (norm_inv_neg_nat_add_one_sq n).symm

/-- `‖a n‖ = n + 1` for `a n = -(n+1)`. -/
theorem norm_psi_zero (n : ℕ) : ‖(-(((n : ℂ) + 1)))‖ = (n : ℝ) + 1 := by
  have hcast : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
  rw [norm_neg, hcast, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]

/-- **Step ②**: the partial products of the Euler product for `1/Γ` converge. -/
theorem tendsto_prod_psi (s : ℂ) :
    Tendsto (fun n : ℕ =>
        ∏ j ∈ Finset.range n, weierstrassE1 (s / (-(((j : ℂ) + 1))))) atTop
      (𝓝 (∏' j : ℕ, weierstrassE1 (s / (-(((j : ℂ) + 1)))))) := by
  set R : ℝ := 2 * ‖s‖ + 2 with hR
  have hR2 : (0 : ℝ) ≤ R := by positivity
  have hne : ∀ n : ℕ, (-(((n : ℂ) + 1))) ≠ 0 := by
    intro n h
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hz := norm_psi_zero n
    rw [h] at hz
    simp at hz
    linarith
  have hbig : ∀ᶠ n : ℕ in atTop, R ≤ ‖(-(((n : ℂ) + 1)))‖ := by
    obtain ⟨N, hN⟩ := exists_nat_ge R
    refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
    rw [norm_psi_zero]
    have h2 : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  have hmem : s ∈ Metric.ball (0 : ℂ) (R / 2) := by
    rw [Metric.mem_ball, dist_zero_right]
    simp only [hR]
    linarith [norm_nonneg s]
  have hprod := hasProdLocallyUniformly_weierstrassE1 hne summable_psi_zeros hbig
  exact (hprod.hasProd hmem).tendsto_prod_nat

/-- **The infinite product is nonzero** for `Re s > 0` (so that `logDeriv` can be taken
in step ④). -/
theorem tprod_psi_ne_zero {s : ℂ} (hs : 0 < s.re) :
    ∏' j : ℕ, weierstrassE1 (s / (-(((j : ℂ) + 1)))) ≠ 0 := by
  refine tprod_weierstrass_ne_zero (a := fun j : ℕ => -(((j : ℂ) + 1))) ?_ ?_ ?_ ?_
  · intro n h
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hz := norm_psi_zero n
    rw [h] at hz
    simp at hz
    linarith
  · exact summable_psi_zeros
  · intro i h
    have hre : s.re = -((i : ℝ) + 1) := by rw [h]; simp
    have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    linarith
  · obtain ⟨N, hN⟩ := exists_nat_ge (4 * ‖s‖)
    refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
    rw [norm_psi_zero]
    have h2 : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith

/-- **The scalar factor of the finite identity converges**: `log n - H_n → -γ`, so
`exp(-(s (log n - H_n))) → exp(s γ)`.  This is the other half of step ③. -/
theorem tendsto_scalar_psi (s : ℂ) :
    Tendsto (fun n : ℕ =>
        Complex.exp (-(s * (((Real.log (n : ℝ) - (harmonic n : ℝ) : ℝ)) : ℂ)))) atTop
      (𝓝 (Complex.exp (s * ((Real.eulerMascheroniConstant : ℝ) : ℂ)))) := by
  have h1 : Tendsto (fun n : ℕ => (harmonic n : ℝ) - Real.log (n : ℝ)) atTop
      (𝓝 Real.eulerMascheroniConstant) := Real.tendsto_harmonic_sub_log
  have h2 : Tendsto (fun n : ℕ => Real.log (n : ℝ) - (harmonic n : ℝ)) atTop
      (𝓝 (-Real.eulerMascheroniConstant)) := by
    have hneg := h1.neg
    have heq : (fun n : ℕ => -((harmonic n : ℝ) - Real.log (n : ℝ)))
        = (fun n : ℕ => Real.log (n : ℝ) - (harmonic n : ℝ)) := by
      funext n; ring
    rwa [heq] at hneg
  have h3 : Tendsto (fun n : ℕ => ((((Real.log (n : ℝ) - (harmonic n : ℝ)) : ℝ)) : ℂ)) atTop
      (𝓝 (((-(Real.eulerMascheroniConstant)) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.tendsto _ |>.comp h2
  have h4 : Tendsto (fun n : ℕ =>
      s * (((Real.log (n : ℝ) - (harmonic n : ℝ) : ℝ)) : ℂ)) atTop
      (𝓝 (s * (-((Real.eulerMascheroniConstant : ℝ) : ℂ)))) :=
    tendsto_const_nhds.mul h3
  have h5 := (h4.neg).cexp
  have h6 : (-(s * (-((Real.eulerMascheroniConstant : ℝ) : ℂ))))
      = s * ((Real.eulerMascheroniConstant : ℝ) : ℂ) := by ring
  rwa [h6] at h5

end GoldbachPsi



open Complex Finset Filter
open scoped Topology

namespace GoldbachPsi

open GoldbachMain

/-!
# Step ③ of the Weierstrass plan: the Euler product for `1/Γ`

`1/Γ(s) = s · e^{γs} · ∏' j, E₁(s/(-(j+1)))`   for `Re s > 0`.
-/

theorem gamma_ne_zero_of_re_pos {s : ℂ} (hs : 0 < s.re) : Complex.Gamma s ≠ 0 := by
  refine Complex.Gamma_ne_zero (fun m => ?_)
  intro h
  have hre : s.re = -((m : ℝ)) := by rw [h]; simp
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  linarith

/-- **Step ③**: the Euler product for `1/Γ`. -/
theorem inv_Gamma_eq_tprod {s : ℂ} (hs : 0 < s.re) :
    1 / Complex.Gamma s
      = s * Complex.exp (s * ((Real.eulerMascheroniConstant : ℝ) : ℂ))
        * ∏' j : ℕ, weierstrassE1 (s / (-(((j : ℂ) + 1)))) := by
  have hΓ : Complex.Gamma s ≠ 0 := gamma_ne_zero_of_re_pos hs
  -- (1) `1 / GammaSeq → 1 / Gamma`
  have h1 : Tendsto (fun n : ℕ => 1 / Complex.GammaSeq s n) atTop
      (𝓝 (1 / Complex.Gamma s)) :=
    tendsto_const_nhds.div (Complex.GammaSeq_tendsto_Gamma s) hΓ
  -- (2) the right-hand sequence
  have h2 : Tendsto (fun n : ℕ =>
        s * (∏ j ∈ Finset.range n, weierstrassE1 (s / (-(((j : ℂ) + 1)))))
          * Complex.exp (-(s * (((Real.log (n : ℝ) - (harmonic n : ℝ)) : ℝ) : ℂ)))) atTop
      (𝓝 (s * (∏' j : ℕ, weierstrassE1 (s / (-(((j : ℂ) + 1)))))
          * Complex.exp (s * ((Real.eulerMascheroniConstant : ℝ) : ℂ)))) := by
    have hP := tendsto_prod_psi s
    have hS := tendsto_scalar_psi s
    have hc : Tendsto (fun _ : ℕ => s) atTop (𝓝 s) := tendsto_const_nhds
    have h := (hc.mul hP).mul hS
    simpa [mul_assoc, mul_comm, mul_left_comm] using h
  -- (3) they agree eventually
  have heq : ∀ᶠ n : ℕ in atTop,
      1 / Complex.GammaSeq s n
        = s * (∏ j ∈ Finset.range n, weierstrassE1 (s / (-(((j : ℂ) + 1)))))
          * Complex.exp (-(s * (((Real.log (n : ℝ) - (harmonic n : ℝ)) : ℝ) : ℂ))) :=
    eventually_atTop.2 ⟨1, fun n hn => inv_GammaSeq_eq hs (by omega)⟩
  have h3 : Tendsto (fun n : ℕ =>
        s * (∏ j ∈ Finset.range n, weierstrassE1 (s / (-(((j : ℂ) + 1)))))
          * Complex.exp (-(s * (((Real.log (n : ℝ) - (harmonic n : ℝ)) : ℝ) : ℂ)))) atTop
      (𝓝 (1 / Complex.Gamma s)) := h1.congr' heq
  have huniq := tendsto_nhds_unique h3 h2
  simpa [mul_assoc, mul_comm, mul_left_comm] using huniq

end GoldbachPsi

open Complex Finset Filter
open scoped Topology

namespace GoldbachPsi

open GoldbachMain

/-!
# Step ④ of the Weierstrass plan: the series for `ψ`

Differentiating `1/Γ(s) = s e^{γs} ∏' j, E₁(s/(-(j+1)))` logarithmically gives

`ψ(s) = -γ - 1/s + ∑' j, (1/(j+1) - 1/(s+j+1))`.

(The `j = 0` term is `1 - 1/s`, so this is the same series as
`-γ + ∑' n, (1/(n+1) - 1/(n+s))` written without reindexing.)
-/

/-- The canonical product is differentiable at `s` (`Re s > 0`) and nonzero there. -/
theorem differentiableAt_tprod_psi {s : ℂ} (_hs : 0 < s.re) :
    DifferentiableAt ℂ (fun w : ℂ => ∏' j : ℕ,
      weierstrassE1 (w / (-(((j : ℂ) + 1))))) s := by
  have hne : ∀ n : ℕ, (-(((n : ℂ) + 1))) ≠ 0 := by
    intro n h
    have hz := norm_psi_zero n
    rw [h] at hz
    simp at hz
    have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    linarith
  set R : ℝ := 2 * ‖s‖ + 2 with hR
  have hR2 : (0 : ℝ) ≤ R := by positivity
  have hbig : ∀ᶠ n : ℕ in atTop, R ≤ ‖(-(((n : ℂ) + 1)))‖ := by
    obtain ⟨N, hN⟩ := exists_nat_ge R
    refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
    rw [norm_psi_zero]
    have h2 : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  have hd := differentiableOn_tprod (a := fun j : ℕ => -(((j : ℂ) + 1))) hne
    summable_psi_zeros hR2 hbig
  have hmem : s ∈ Metric.ball (0 : ℂ) (R / 2) := by
    rw [Metric.mem_ball, dist_zero_right]
    simp only [hR]
    linarith [norm_nonneg s]
  exact hd.differentiableAt (Metric.isOpen_ball.mem_nhds hmem)

/-- **Step ④**: the Weierstrass series for `ψ`. -/
theorem digamma_eq_tsum {s : ℂ} (hs : 1 / 4 ≤ s.re) :
    Complex.digamma s = -((Real.eulerMascheroniConstant : ℝ) : ℂ) - 1 / s
      + ∑' j : ℕ, ((1 : ℂ) / ((j : ℂ) + 1) - 1 / ((j : ℂ) + s + 1)) := by
  have hs0 : 0 < s.re := by linarith
  have hne : ∀ m : ℕ, s ≠ -(m : ℂ) := by
    intro m h
    have hre : s.re = -((m : ℝ)) := by rw [h]; simp
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have hΓ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero hne
  have hΓd : DifferentiableAt ℂ Complex.Gamma s := Complex.differentiableAt_Gamma s hne
  set P : ℂ → ℂ := fun w => ∏' j : ℕ, weierstrassE1 (w / (-(((j : ℂ) + 1)))) with hPdef
  have hPd : DifferentiableAt ℂ P s := differentiableAt_tprod_psi hs0
  have hPne : P s ≠ 0 := tprod_psi_ne_zero hs0
  -- value of `1/Γ` at `s`
  have hval : 1 / Complex.Gamma s = s * Complex.exp (s * ((Real.eulerMascheroniConstant : ℝ) : ℂ)) * P s :=
    inv_Gamma_eq_tprod hs0
  -- `logDeriv (1/Γ) = -ψ`
  have hL : logDeriv (fun w : ℂ => 1 / Complex.Gamma w) s = - Complex.digamma s := by
    have hinv : (fun w : ℂ => 1 / Complex.Gamma w) = (fun w : ℂ => (Complex.Gamma w)⁻¹) := by
      funext w; rw [one_div]
    rw [hinv]
    show logDeriv ((fun z : ℂ => z⁻¹) ∘ Complex.Gamma) s = - Complex.digamma s
    have hcomp := logDeriv_comp (f := fun z : ℂ => z⁻¹) (g := Complex.Gamma) (x := s)
      (differentiableAt_inv hΓ) hΓd
    rw [hcomp, logDeriv_inv]
    rw [Complex.digamma_def, logDeriv_apply]
    field_simp
  -- `logDeriv` of the right-hand side
  have hexp_ne : Complex.exp (s * ((Real.eulerMascheroniConstant : ℝ) : ℂ)) ≠ 0 :=
    Complex.exp_ne_zero _
  have hsne : s ≠ 0 := by
    intro h; rw [h] at hs0; simp at hs0
  -- `logDeriv P`
  have hPlog : logDeriv P s
      = ∑' j : ℕ, (1 / (s - (-(((j : ℂ) + 1)))) + 1 / (-(((j : ℂ) + 1)))) := by
    have hbig : ∀ᶠ n : ℕ in atTop, 4 * ‖s‖ + 2 ≤ ‖(-(((n : ℂ) + 1)))‖ := by
      obtain ⟨N, hN⟩ := exists_nat_ge (4 * ‖s‖ + 2)
      refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
      rw [norm_psi_zero]
      have h2 : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    have hz : ∀ i : ℕ, s ≠ (-(((i : ℂ) + 1))) := by
      intro i h
      have hre : s.re = -((i : ℝ) + 1) := by rw [h]; simp
      have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
      linarith
    have hne' : ∀ n : ℕ, (-(((n : ℂ) + 1))) ≠ 0 := by
      intro n h
      have hz2 := norm_psi_zero n
      rw [h] at hz2
      simp at hz2
      have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      linarith
    exact logDeriv_tprod_weierstrass hne' summable_psi_zeros hz hbig
  -- multiplication rule for the RHS
  have hR : logDeriv (fun w : ℂ => w * (Complex.exp (w * ((Real.eulerMascheroniConstant : ℝ) : ℂ)) * P w)) s
      = 1 / s + ((Real.eulerMascheroniConstant : ℝ) : ℂ) + logDeriv P s := by
    have h1 : logDeriv (fun w : ℂ => w * (Complex.exp (w * ((Real.eulerMascheroniConstant : ℝ) : ℂ)) * P w)) s
        = logDeriv (fun w : ℂ => w) s
          + logDeriv (fun w : ℂ => Complex.exp (w * ((Real.eulerMascheroniConstant : ℝ) : ℂ)) * P w) s := by
      have key := logDeriv_mul (f := fun w : ℂ => w)
        (g := fun w : ℂ => Complex.exp (w * ((Real.eulerMascheroniConstant : ℝ) : ℂ)) * P w) s
        hsne (mul_ne_zero hexp_ne hPne) differentiableAt_id (by fun_prop)
      have hbridge : ((fun w : ℂ => w) * (fun w : ℂ =>
            Complex.exp (w * ((Real.eulerMascheroniConstant : ℝ) : ℂ)) * P w))
          = (fun w : ℂ => w * (Complex.exp (w * ((Real.eulerMascheroniConstant : ℝ) : ℂ)) * P w)) := by
        funext w; rfl
      rw [hbridge] at key
      exact key
    have hid : logDeriv (fun w : ℂ => w) s = 1 / s := logDeriv_id s
    have h2 : logDeriv (fun w : ℂ => Complex.exp (w * ((Real.eulerMascheroniConstant : ℝ) : ℂ)) * P w) s
        = logDeriv (fun w : ℂ => Complex.exp (w * ((Real.eulerMascheroniConstant : ℝ) : ℂ))) s
          + logDeriv P s := by
      have key := logDeriv_mul (f := fun w : ℂ => Complex.exp (w * ((Real.eulerMascheroniConstant : ℝ) : ℂ)))
        (g := P) s hexp_ne hPne (by fun_prop) hPd
      have hbridge : ((fun w : ℂ => Complex.exp (w * ((Real.eulerMascheroniConstant : ℝ) : ℂ))) * P)
          = (fun w : ℂ => Complex.exp (w * ((Real.eulerMascheroniConstant : ℝ) : ℂ)) * P w) := by
        funext w; rfl
      rw [hbridge] at key
      exact key
    have h4 : logDeriv (fun w : ℂ => Complex.exp (w * ((Real.eulerMascheroniConstant : ℝ) : ℂ))) s
        = ((Real.eulerMascheroniConstant : ℝ) : ℂ) := by
      have key := logDeriv_comp (f := Complex.exp)
        (g := fun w : ℂ => w * ((Real.eulerMascheroniConstant : ℝ) : ℂ)) (x := s)
        (by fun_prop) (by fun_prop)
      have hbridge : (Complex.exp ∘ (fun w : ℂ => w * ((Real.eulerMascheroniConstant : ℝ) : ℂ)))
          = (fun w : ℂ => Complex.exp (w * ((Real.eulerMascheroniConstant : ℝ) : ℂ))) := by
        funext w; rfl
      rw [hbridge, logDeriv_exp] at key
      simpa using key
    rw [h1, hid, h2, h4]
    ring
  -- the two functions agree near `s`
  have heq : (fun w : ℂ => 1 / Complex.Gamma w)
      =ᶠ[𝓝 s] (fun w : ℂ => w * (Complex.exp (w * ((Real.eulerMascheroniConstant : ℝ) : ℂ)) * P w)) := by
    have hnb : {w : ℂ | 0 < w.re} ∈ 𝓝 s :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs0
    filter_upwards [hnb] with w hw
    rw [inv_Gamma_eq_tprod hw]
    simp only [hPdef]
    ring
  have hderiv : deriv (fun w : ℂ => 1 / Complex.Gamma w) s
      = deriv (fun w : ℂ => w * (Complex.exp (w * ((Real.eulerMascheroniConstant : ℝ) : ℂ)) * P w)) s :=
    heq.deriv_eq
  -- assemble
  have hval' : s * (Complex.exp (s * ((Real.eulerMascheroniConstant : ℝ) : ℂ)) * P s)
      = 1 / Complex.Gamma s := by
    rw [hval]; ring
  have hlog : logDeriv (fun w : ℂ => 1 / Complex.Gamma w) s
      = logDeriv (fun w : ℂ => w * (Complex.exp (w * ((Real.eulerMascheroniConstant : ℝ) : ℂ)) * P w)) s := by
    rw [logDeriv_apply, logDeriv_apply, hderiv, hval']
  rw [hL] at hlog
  rw [hR] at hlog
  -- `hlog : -ψ s = 1/s + γ + logDeriv P s`
  rw [hPlog] at hlog
  -- convert the summand
  have hsummand : (∑' j : ℕ, (1 / (s - (-(((j : ℂ) + 1)))) + 1 / (-(((j : ℂ) + 1)))))
      = ∑' j : ℕ, -((1 : ℂ) / ((j : ℂ) + 1) - 1 / ((j : ℂ) + s + 1)) := by
    refine tsum_congr (fun j => ?_)
    have h1 : (1 : ℂ) / ((j : ℂ) + 1) - 1 / ((j : ℂ) + s + 1) = -1 / ((j : ℂ) + s + 1) + 1 / ((j : ℂ) + 1) := by ring
    rw [show s - (-(((j : ℂ) + 1))) = (j : ℂ) + s + 1 by ring]
    rw [show (1 : ℂ) / (-(((j : ℂ) + 1))) = -(1 / ((j : ℂ) + 1)) by rw [one_div, one_div, inv_neg]]
    ring
  rw [hsummand, tsum_neg] at hlog
  linear_combination -hlog

end GoldbachPsi

open Complex

namespace GoldbachPsi

/-!
# An explicit bound for the digamma function

The bound proved here is

`‖ψ(z)‖ ≤ γ + (2π²/3)·‖z - 1‖`   for  `Re z ≥ 1/4`,

**conditional on the Weierstrass series**

`ψ(z) = -γ + ∑' n, (1/(n+1) - 1/(n+z))`.

The threshold `Re z ≥ 1/4` is convenient for applications in which `ψ` is evaluated at
arguments with real part ≥ 1/4, for example at `(s + e) / 2` for `Re s ≥ 1/2`.

That series identity is the log-derivative of the Euler/Weierstrass product for `1/Γ`.
It is *not* in Mathlib: there is no Weierstrass product for `Gamma`, and
`GammaSeq_tendsto_Gamma` is only pointwise, so `logDeriv` cannot be passed to the limit.
The four-step plan that would discharge it is recorded at the end of this file.

Proved unconditionally here:

* `norm_psi_term_le`    : `‖1/(n+1) - 1/(n+z)‖ ≤ 4‖z-1‖/(n+1)²` for `Re z ≥ 1/4`;
* `norm_psi_series_le` : `‖∑' n, (1/(n+1) - 1/(n+z))‖ ≤ (2π²/3)‖z-1‖`;
* `norm_digamma_le_of_series`: the digamma bound, given the series identity.

The constant comes from `‖n+z‖ ≥ n + 1/4 ≥ (n+1)/4` together with `ζ(2) = π²/6`:
`4 · ζ(2) = 2π²/3 ≈ 6.58`.  At `Re z ≥ 1/2` the same argument gives `π²/3 ≈ 3.29`.
-/

/-- Pointwise algebraic form of the series term. -/
theorem psi_term_eq {z : ℂ} (hz : 1 / 4 ≤ z.re) (n : ℕ) :
    (1 : ℂ) / ((n : ℂ) + 1) - 1 / ((n : ℂ) + z)
      = (z - 1) / (((n : ℂ) + 1) * ((n : ℂ) + z)) := by
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hz0 : ((n : ℂ) + z) ≠ 0 := by
    intro h
    have hre : ((n : ℂ) + z).re = 0 := by simp [h]
    simp only [Complex.add_re, Complex.natCast_re] at hre
    linarith
  have h1 : ((n : ℂ) + 1) ≠ 0 := by
    intro h
    have hre : ((n : ℂ) + 1).re = 0 := by simp [h]
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re] at hre
    linarith
  field_simp
  ring

/-- **Pointwise bound of the series term.**  For `Re z ≥ 1/4`,
`‖1/(n+1) - 1/(n+z)‖ ≤ 4‖z-1‖/(n+1)²`. -/
theorem norm_psi_term_le {z : ℂ} (hz : 1 / 4 ≤ z.re) (n : ℕ) :
    ‖(1 : ℂ) / ((n : ℂ) + 1) - 1 / ((n : ℂ) + z)‖
      ≤ 4 * ‖z - 1‖ / ((n : ℝ) + 1) ^ 2 := by
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [psi_term_eq hz n, norm_div, norm_mul]
  have hB : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hC : (0 : ℝ) < (n : ℝ) + 1 / 4 := by positivity
  have hn1 : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
    have hcast : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB]
  rw [hn1]
  have hlow : (n : ℝ) + 1 / 4 ≤ ‖((n : ℂ) + z)‖ := by
    have hre : ((n : ℂ) + z).re = (n : ℝ) + z.re := by
      simp only [Complex.add_re, Complex.natCast_re]
    calc (n : ℝ) + 1 / 4 ≤ (n : ℝ) + z.re := by linarith
      _ = ((n : ℂ) + z).re := hre.symm
      _ ≤ ‖((n : ℂ) + z)‖ := Complex.re_le_norm _
  have step1 : ‖z - 1‖ / (((n : ℝ) + 1) * ‖((n : ℂ) + z)‖)
      ≤ ‖z - 1‖ / (((n : ℝ) + 1) * ((n : ℝ) + 1 / 4)) := by
    refine div_le_div_of_nonneg_left (norm_nonneg _) (mul_pos hB hC) ?_
    exact mul_le_mul_of_nonneg_left hlow hB.le
  refine step1.trans ?_
  have hBC : (n : ℝ) + 1 ≤ 4 * ((n : ℝ) + 1 / 4) := by linarith
  have hkey : ‖z - 1‖ / (((n : ℝ) + 1) * ((n : ℝ) + 1 / 4))
      ≤ 4 * ‖z - 1‖ / ((n : ℝ) + 1) ^ 2 := by
    have hne1 : ((n : ℝ) + 1) ≠ 0 := ne_of_gt hB
    have hne2 : ((n : ℝ) + 1 / 4) ≠ 0 := ne_of_gt hC
    field_simp
    nlinarith [norm_nonneg (z - 1), hB, hBC]
  exact hkey

/-- The shifted `ζ(2)` series: `∑' n, 1/(n+1)² = π²/6`. -/
theorem hasSum_one_div_add_one_sq :
    HasSum (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
  have h0 : (1 : ℝ) / ((0 : ℝ)) ^ 2 = 0 := by norm_num
  have h := (hasSum_nat_add_iff (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) 1).mpr
    (by simpa using hasSum_zeta_two)
  simpa [h0, Nat.cast_add, Nat.cast_one] using h

/-- **The series is bounded by `(2π²/3)‖z-1‖`.** -/
theorem norm_psi_series_le {z : ℂ} (hz : 1 / 4 ≤ z.re) :
    ‖∑' n : ℕ, ((1 : ℂ) / ((n : ℂ) + 1) - 1 / ((n : ℂ) + z))‖
      ≤ 2 * Real.pi ^ 2 / 3 * ‖z - 1‖ := by
  have hzeta := hasSum_one_div_add_one_sq
  have hg : Summable (fun n : ℕ => 4 * ‖z - 1‖ / ((n : ℝ) + 1) ^ 2) := by
    have hm := hzeta.summable.mul_left (4 * ‖z - 1‖)
    simpa [div_eq_mul_inv] using hm
  have hterm : ∀ n : ℕ,
      ‖(1 : ℂ) / ((n : ℂ) + 1) - 1 / ((n : ℂ) + z)‖
        ≤ 4 * ‖z - 1‖ / ((n : ℝ) + 1) ^ 2 := fun n => norm_psi_term_le hz n
  have hsumm : Summable (fun n : ℕ => (1 : ℂ) / ((n : ℂ) + 1) - 1 / ((n : ℂ) + z)) :=
    Summable.of_norm_bounded hg hterm
  have hle : ∑' n : ℕ, ‖(1 : ℂ) / ((n : ℂ) + 1) - 1 / ((n : ℂ) + z)‖
      ≤ ∑' n : ℕ, 4 * ‖z - 1‖ / ((n : ℝ) + 1) ^ 2 :=
    hasSum_le hterm hsumm.norm.hasSum hg.hasSum
  calc ‖∑' n : ℕ, ((1 : ℂ) / ((n : ℂ) + 1) - 1 / ((n : ℂ) + z))‖
      ≤ ∑' n : ℕ, ‖(1 : ℂ) / ((n : ℂ) + 1) - 1 / ((n : ℂ) + z)‖ :=
        norm_tsum_le_tsum_norm hsumm.norm
    _ ≤ ∑' n : ℕ, 4 * ‖z - 1‖ / ((n : ℝ) + 1) ^ 2 := hle
    _ = 4 * ‖z - 1‖ * (Real.pi ^ 2 / 6) := by
        rw [show (fun n : ℕ => 4 * ‖z - 1‖ / ((n : ℝ) + 1) ^ 2)
              = (fun n : ℕ => (4 * ‖z - 1‖) * ((1 : ℝ) / ((n : ℝ) + 1) ^ 2)) from by
              funext n; ring]
        rw [tsum_mul_left, hzeta.tsum_eq]
    _ = 2 * Real.pi ^ 2 / 3 * ‖z - 1‖ := by ring

/-- **The digamma bound, given the Weierstrass series.** -/
theorem norm_digamma_le_of_series
    (hser : ∀ z : ℂ, 1 / 4 ≤ z.re →
      Complex.digamma z = -((Real.eulerMascheroniConstant : ℝ) : ℂ)
        + ∑' n : ℕ, ((1 : ℂ) / ((n : ℂ) + 1) - 1 / ((n : ℂ) + z)))
    {z : ℂ} (hz : 1 / 4 ≤ z.re) :
    ‖Complex.digamma z‖ ≤ Real.eulerMascheroniConstant + 2 * Real.pi ^ 2 / 3 * ‖z - 1‖ := by
  rw [hser z hz]
  have hγ : (0 : ℝ) ≤ Real.eulerMascheroniConstant :=
    le_of_lt (Real.one_half_lt_eulerMascheroniConstant.trans' (by norm_num))
  calc ‖-((Real.eulerMascheroniConstant : ℝ) : ℂ)
        + ∑' n : ℕ, ((1 : ℂ) / ((n : ℂ) + 1) - 1 / ((n : ℂ) + z))‖
      ≤ ‖-((Real.eulerMascheroniConstant : ℝ) : ℂ)‖
        + ‖∑' n : ℕ, ((1 : ℂ) / ((n : ℂ) + 1) - 1 / ((n : ℂ) + z))‖ := norm_add_le _ _
    _ = Real.eulerMascheroniConstant
        + ‖∑' n : ℕ, ((1 : ℂ) / ((n : ℂ) + 1) - 1 / ((n : ℂ) + z))‖ := by
        rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hγ]
    _ ≤ Real.eulerMascheroniConstant + 2 * Real.pi ^ 2 / 3 * ‖z - 1‖ := by
        linarith [norm_psi_series_le hz]

/-!
## The missing input: the Weierstrass series for `ψ`

`hser` above is the log-derivative of

`1/Γ(s) = s · e^{γs} · ∏' j, E₁(s / (-(j+1)))`,   `E₁(u) = (1-u)e^u`.

Four steps would discharge it in Lean:

1. **finite identity** (pure algebra, from `GammaSeq s n = n^s n! / ∏_{j≤n}(s+j)`):
   `1 / GammaSeq s n = s · ∏_{j<n} E₁(s/(-(j+1))) · exp(-(s · (log n - H_n)))`,
   with `H_n = harmonic n`.
2. **product convergence**: `Σ 1/(j+1)² < ∞` ⟹ `∏_{j<n} E₁(s/(-(j+1))) → ∏' ...`
   (`hasProdLocallyUniformly_weierstrassE1` gives this locally uniformly;
   Mathlib's `HasProdLocallyUniformlyOn.hasProd` evaluates it at `s`).
3. **limit**: `GammaSeq s n → Γ s` ⟹ `1/GammaSeq s n → 1/Γ s`, and
   `log n - H_n → -γ` (from `Real.tendsto_harmonic_sub_log`), so
   `1/Γ(s) = s e^{γs} ∏' j, E₁(s/(-(j+1)))`.
4. **log-derivative**: `logDeriv` of both sides using `logDeriv_tprod_weierstrass`;
   this gives exactly `hser`.

Steps 1, 3 and 4 are the new content; step 2 uses the general Weierstrass-product
machinery developed earlier in this file.
-/

end GoldbachPsi


open Complex Finset

namespace GoldbachPsi

/-!
# The unconditional digamma bound

`‖ψ(s)‖ ≤ γ + 4 + (π²/6)·‖s‖`   for  `Re s ≥ 1/4`.

The constant `4` comes from `‖1/s‖ ≤ 1/Re s ≤ 4`, the `π²/6` from `ζ(2)`.
-/

/-- Pointwise bound of the `j`-th series term. -/
theorem norm_term_le {s : ℂ} (hs : 1 / 4 ≤ s.re) (j : ℕ) :
    ‖(1 : ℂ) / ((j : ℂ) + 1) - 1 / ((j : ℂ) + s + 1)‖
      ≤ ‖s‖ / ((j : ℝ) + 1) ^ 2 := by
  have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hden1 : ((j : ℂ) + 1) ≠ 0 := nat_add_one_ne_zero j
  have hden2 : ((j : ℂ) + s + 1) ≠ 0 := by
    intro h
    have hre : ((j : ℂ) + s + 1).re = 0 := by simp [h]
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re] at hre
    linarith
  have heq : (1 : ℂ) / ((j : ℂ) + 1) - 1 / ((j : ℂ) + s + 1)
      = s / (((j : ℂ) + 1) * ((j : ℂ) + s + 1)) := by
    field_simp
    ring
  rw [heq, norm_div, norm_mul]
  have hB : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hnorm1 : ‖((j : ℂ) + 1)‖ = (j : ℝ) + 1 := by
    have hcast : ((j : ℂ) + 1) = (((j : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB]
  rw [hnorm1]
  have hlow : (j : ℝ) + 1 ≤ ‖((j : ℂ) + s + 1)‖ := by
    have hre : ((j : ℂ) + s + 1).re = (j : ℝ) + s.re + 1 := by
      simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]
    calc (j : ℝ) + 1 ≤ ((j : ℂ) + s + 1).re := by rw [hre]; linarith
      _ ≤ ‖((j : ℂ) + s + 1)‖ := Complex.re_le_norm _
  have hpos2 : (0 : ℝ) < ‖((j : ℂ) + s + 1)‖ := by linarith
  have step : ‖s‖ / (((j : ℝ) + 1) * ‖((j : ℂ) + s + 1)‖)
      ≤ ‖s‖ / (((j : ℝ) + 1) * ((j : ℝ) + 1)) := by
    refine div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) ?_
    exact mul_le_mul_of_nonneg_left hlow hB.le
  refine step.trans (le_of_eq ?_)
  rw [pow_two]

/-- The `j`-form of the series is bounded by `(π²/6)‖s‖`. -/
theorem norm_tsum_le {s : ℂ} (hs : 1 / 4 ≤ s.re) :
    ‖∑' j : ℕ, ((1 : ℂ) / ((j : ℂ) + 1) - 1 / ((j : ℂ) + s + 1))‖
      ≤ Real.pi ^ 2 / 6 * ‖s‖ := by
  have hzeta := hasSum_one_div_add_one_sq
  have hg : Summable (fun j : ℕ => ‖s‖ / ((j : ℝ) + 1) ^ 2) := by
    have hm := hzeta.summable.mul_left ‖s‖
    simpa [div_eq_mul_inv] using hm
  have hterm : ∀ j : ℕ,
      ‖(1 : ℂ) / ((j : ℂ) + 1) - 1 / ((j : ℂ) + s + 1)‖
        ≤ ‖s‖ / ((j : ℝ) + 1) ^ 2 := fun j => norm_term_le hs j
  have hsumm : Summable (fun j : ℕ => (1 : ℂ) / ((j : ℂ) + 1) - 1 / ((j : ℂ) + s + 1)) :=
    Summable.of_norm_bounded hg hterm
  have hle : ∑' j : ℕ, ‖(1 : ℂ) / ((j : ℂ) + 1) - 1 / ((j : ℂ) + s + 1)‖
      ≤ ∑' j : ℕ, ‖s‖ / ((j : ℝ) + 1) ^ 2 :=
    hasSum_le hterm hsumm.norm.hasSum hg.hasSum
  calc ‖∑' j : ℕ, ((1 : ℂ) / ((j : ℂ) + 1) - 1 / ((j : ℂ) + s + 1))‖
      ≤ ∑' j : ℕ, ‖(1 : ℂ) / ((j : ℂ) + 1) - 1 / ((j : ℂ) + s + 1)‖ :=
        norm_tsum_le_tsum_norm hsumm.norm
    _ ≤ ∑' j : ℕ, ‖s‖ / ((j : ℝ) + 1) ^ 2 := hle
    _ = ‖s‖ * (Real.pi ^ 2 / 6) := by
        rw [show (fun j : ℕ => ‖s‖ / ((j : ℝ) + 1) ^ 2)
              = (fun j : ℕ => ‖s‖ * ((1 : ℝ) / ((j : ℝ) + 1) ^ 2)) from by
              funext j; ring]
        rw [tsum_mul_left, hzeta.tsum_eq]
    _ = Real.pi ^ 2 / 6 * ‖s‖ := by ring

/-- **The unconditional digamma bound** for `Re s ≥ 1/4`. -/
theorem norm_digamma_le {s : ℂ} (hs : 1 / 4 ≤ s.re) :
    ‖Complex.digamma s‖ ≤ Real.eulerMascheroniConstant + 4 + Real.pi ^ 2 / 6 * ‖s‖ := by
  have hs0 : 0 < s.re := by linarith
  have hsne : s ≠ 0 := by
    intro h; rw [h] at hs0; simp at hs0
  have hγ : (0 : ℝ) ≤ Real.eulerMascheroniConstant :=
    le_of_lt (Real.one_half_lt_eulerMascheroniConstant.trans' (by norm_num))
  rw [digamma_eq_tsum hs]
  -- `‖1/s‖ ≤ 4`
  have hinv : ‖(1 : ℂ) / s‖ ≤ 4 := by
    rw [norm_div, norm_one]
    have h4 : (1 : ℝ) / 4 ≤ ‖s‖ := by
      have : (1 / 4 : ℝ) ≤ s.re := hs
      calc (1 / 4 : ℝ) ≤ s.re := hs
        _ ≤ ‖s‖ := Complex.re_le_norm _
    have : (1 : ℝ) / ‖s‖ ≤ 4 := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < ‖s‖)]
      linarith
    simpa [one_div] using this
  calc ‖-((Real.eulerMascheroniConstant : ℝ) : ℂ) - 1 / s
        + ∑' j : ℕ, ((1 : ℂ) / ((j : ℂ) + 1) - 1 / ((j : ℂ) + s + 1))‖
      ≤ ‖-((Real.eulerMascheroniConstant : ℝ) : ℂ) - 1 / s‖
        + ‖∑' j : ℕ, ((1 : ℂ) / ((j : ℂ) + 1) - 1 / ((j : ℂ) + s + 1))‖ := norm_add_le _ _
    _ ≤ (‖-((Real.eulerMascheroniConstant : ℝ) : ℂ)‖ + ‖(1 : ℂ) / s‖)
        + Real.pi ^ 2 / 6 * ‖s‖ := by
        have h2 : ‖-((Real.eulerMascheroniConstant : ℝ) : ℂ) - 1 / s‖
            ≤ ‖-((Real.eulerMascheroniConstant : ℝ) : ℂ)‖ + ‖(1 : ℂ) / s‖ := norm_sub_le _ _
        linarith [norm_tsum_le hs, h2]
    _ ≤ (Real.eulerMascheroniConstant + 4) + Real.pi ^ 2 / 6 * ‖s‖ := by
        have h3 : ‖-((Real.eulerMascheroniConstant : ℝ) : ℂ)‖ = Real.eulerMascheroniConstant := by
          rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hγ]
        linarith [hinv, h3]
    _ = Real.eulerMascheroniConstant + 4 + Real.pi ^ 2 / 6 * ‖s‖ := by ring

end GoldbachPsi


open Complex

namespace GoldbachPsi

/-!
# Toward `ψ'`: the derivative series

`ψ'(s) = 1/s² + ∑' j, 1/(s+j+1)²`.

This file proves the *estimates* for the derivative series — the part that does not need
termwise differentiation:

* `norm_term_deriv_le` : `‖1/(s+j+1)²‖ ≤ 1/(c²(j+1)²)` for `Re s ≥ c`;
* `summable_deriv_series` : the derivative series is summable;
* `norm_tsum_deriv_series_le` : `‖∑' j, 1/(s+j+1)²‖ ≤ ζ(2)/c² = (π²/6)/c²`.

The remaining piece is the identity `deriv ψ s = 1/s² + ∑' j, 1/(s+j+1)²`, which needs
partial sums + locally uniform convergence + `TendstoLocallyUniformlyOn.deriv`
(`hasDerivAt_tsum` is unusable: it needs a bound `∀ y ∈ ℂ`, and the terms have poles at
`y = -(j+1)`).
-/

/-- Pointwise bound of a derivative-series term. -/
theorem norm_term_deriv_le {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) {s : ℂ} (hs : c ≤ s.re) (j : ℕ) :
    ‖(1 : ℂ) / ((j : ℂ) + s + 1) ^ 2‖ ≤ 1 / (c ^ 2 * ((j : ℝ) + 1) ^ 2) := by
  have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hre : ((j : ℂ) + s + 1).re = (j : ℝ) + s.re + 1 := by
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]
  have hlow : (j : ℝ) + 1 + c ≤ ‖((j : ℂ) + s + 1)‖ := by
    calc (j : ℝ) + 1 + c ≤ ((j : ℂ) + s + 1).re := by rw [hre]; linarith
      _ ≤ ‖((j : ℂ) + s + 1)‖ := Complex.re_le_norm _
  have hcB : c * ((j : ℝ) + 1) ≤ (j : ℝ) + 1 + c := by nlinarith
  have hpos : (0 : ℝ) < c * ((j : ℝ) + 1) := by positivity
  have hnorm : c * ((j : ℝ) + 1) ≤ ‖((j : ℂ) + s + 1)‖ := le_trans hcB hlow
  have hne : ((j : ℂ) + s + 1) ≠ 0 := by
    intro h
    have : ‖((j : ℂ) + s + 1)‖ = 0 := by simp [h]
    linarith
  rw [norm_div, norm_one, norm_pow]
  have h2 : (c * ((j : ℝ) + 1)) ^ 2 ≤ ‖((j : ℂ) + s + 1)‖ ^ 2 := by
    have := pow_le_pow_left₀ hpos.le hnorm 2
    simpa [mul_pow] using this
  have h2' : c ^ 2 * ((j : ℝ) + 1) ^ 2 ≤ ‖((j : ℂ) + s + 1)‖ ^ 2 := by
    rw [mul_pow] at h2
    exact h2
  exact one_div_le_one_div_of_le (by positivity) h2'

end GoldbachPsi


open Complex

namespace GoldbachPsi

/-!
# Step 1 of the tech-debt plan: the digamma bound at a general threshold

`norm_digamma_le` proves `‖ψ(s)‖ ≤ γ + 4 + (π²/6)‖s‖` for `Re s ≥ 1/4`.  The Cauchy estimate
for `ψ'` needs the bound on a whole disc, so we need some slack: here we get

`‖ψ(s)‖ ≤ γ + 4 + (π²/6)‖s+1‖ + 1/c`   for `Re s ≥ c > 0`,

by shifting with the recurrence `ψ(s+1) = ψ(s) + 1/s` (so `s+1` lands in `Re ≥ 1/4`
whenever `c ≥ -3/4`) and using `‖1/s‖ ≤ 1/c`.
-/

/-- **Digamma bound at a general threshold.** -/
theorem norm_digamma_le_gen {c : ℝ} (hc : 0 < c) {s : ℂ} (hs : c ≤ s.re) :
    ‖Complex.digamma s‖
      ≤ Real.eulerMascheroniConstant + 4 + Real.pi ^ 2 / 6 * ‖s + 1‖ + 1 / c := by
  have hne : ∀ m : ℕ, s ≠ -(m : ℂ) := by
    intro m h
    have hre : s.re = -((m : ℝ)) := by rw [h]; simp
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have hrec := Complex.digamma_apply_add_one s hne
  have hkey : Complex.digamma s = Complex.digamma (s + 1) - s⁻¹ := by
    rw [hrec]; ring
  rw [hkey]
  have h1 : ‖Complex.digamma (s + 1)‖
      ≤ Real.eulerMascheroniConstant + 4 + Real.pi ^ 2 / 6 * ‖s + 1‖ := by
    refine norm_digamma_le ?_
    simp only [Complex.add_re, Complex.one_re]
    linarith
  have h2 : ‖s⁻¹‖ ≤ 1 / c := by
    rw [norm_inv, ← one_div]
    refine one_div_le_one_div_of_le hc ?_
    calc c ≤ s.re := hs
      _ ≤ ‖s‖ := Complex.re_le_norm _
  calc ‖Complex.digamma (s + 1) - s⁻¹‖
      ≤ ‖Complex.digamma (s + 1)‖ + ‖s⁻¹‖ := norm_sub_le _ _
    _ ≤ (Real.eulerMascheroniConstant + 4 + Real.pi ^ 2 / 6 * ‖s + 1‖) + 1 / c := by
        linarith
    _ = Real.eulerMascheroniConstant + 4 + Real.pi ^ 2 / 6 * ‖s + 1‖ + 1 / c := by ring

end GoldbachPsi


open Complex Filter
open scoped Topology

namespace GoldbachPsi

/-!
# The derivative of `ψ`

`ψ'(s) = 1/s² + ∑' j, 1/(s+j+1)²`  for `Re s > 1/4`.
-/

/-- The `j`-th term of the series for `ψ`. -/
noncomputable def psiTerm (j : ℕ) (w : ℂ) : ℂ :=
  (1 : ℂ) / ((j : ℂ) + 1) - 1 / ((j : ℂ) + w + 1)

theorem psiTerm_den_ne_zero {j : ℕ} {w : ℂ} (hw : 0 < w.re) : ((j : ℂ) + w + 1) ≠ 0 := by
  intro h
  have hre : ((j : ℂ) + w + 1).re = 0 := by simp [h]
  simp only [Complex.add_re, Complex.natCast_re, Complex.one_re] at hre
  have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  linarith

theorem psiTerm_eq {j : ℕ} {w : ℂ} (hw : 0 < w.re) :
    psiTerm j w = w / (((j : ℂ) + 1) * ((j : ℂ) + w + 1)) := by
  have h1 : ((j : ℂ) + 1) ≠ 0 := by
    intro h
    have hre : ((j : ℂ) + 1).re = 0 := by simp [h]
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re] at hre
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  have h2 := psiTerm_den_ne_zero (j := j) hw
  unfold psiTerm
  field_simp
  ring

theorem norm_nat_add_one (j : ℕ) : ‖((j : ℂ) + 1)‖ = (j : ℝ) + 1 := by
  have hcast : ((j : ℂ) + 1) = (((j : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
  rw [hcast, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < (j : ℝ) + 1)]

/-- **`ψ'(s) = 1/s² + ∑' j, 1/(s+j+1)²`** for `Re s > 1/4`. -/
theorem deriv_digamma_eq {s : ℂ} (hs : 1 / 4 < s.re) :
    deriv Complex.digamma s
      = 1 / s ^ 2 + ∑' j : ℕ, (1 : ℂ) / ((j : ℂ) + s + 1) ^ 2 := by
  set r : ℝ := (s.re - 1 / 4) / 2 with hr_def
  have hr : 0 < r := by rw [hr_def]; linarith
  have hU : IsOpen (Metric.ball s r) := Metric.isOpen_ball
  have hmem : s ∈ Metric.ball s r := Metric.mem_ball_self hr
  have hsne : s ≠ 0 := by
    intro h; rw [h] at hs; norm_num at hs
  -- `Re > 1/4` on the ball
  have hre : ∀ w ∈ Metric.ball s r, (1 / 4 : ℝ) < w.re := by
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have h1 : (w - s).re = w.re - s.re := by simp
    have h4 : |(w - s).re| ≤ ‖w - s‖ := Complex.abs_re_le_norm _
    have h5 : |(w - s).re| < (s.re - 1 / 4) / 2 := lt_of_le_of_lt h4 hw
    have h6 : -((s.re - 1 / 4) / 2) < (w - s).re := (abs_lt.mp h5).1
    rw [h1] at h6
    linarith
  -- uniform majorant
  have hu : Summable (fun j : ℕ => (‖s‖ + r) / ((j : ℝ) + 1) ^ 2) := by
    have h := hasSum_one_div_add_one_sq.summable.mul_left (‖s‖ + r)
    simpa [div_eq_mul_inv] using h
  -- pointwise bound on the ball
  have hF_le : ∀ (j : ℕ) (w : ℂ), w ∈ Metric.ball s r →
      ‖psiTerm j w‖ ≤ (‖s‖ + r) / ((j : ℝ) + 1) ^ 2 := by
    intro j w hw
    have hwre : (1 / 4 : ℝ) < w.re := hre w hw
    rw [psiTerm_eq (by linarith), norm_div, norm_mul, norm_nat_add_one]
    have hwn : ‖w‖ ≤ ‖s‖ + r := by
      rw [Metric.mem_ball, dist_eq_norm] at hw
      calc ‖w‖ ≤ ‖s‖ + ‖w - s‖ := by
            have h := norm_add_le s (w - s)
            have h' : s + (w - s) = w := by ring
            rwa [h'] at h
        _ ≤ ‖s‖ + r := by linarith
    have hB : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hden : (j : ℝ) + 1 ≤ ‖((j : ℂ) + w + 1)‖ := by
      have hre2 : ((j : ℂ) + w + 1).re = (j : ℝ) + w.re + 1 := by
        simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]
      calc (j : ℝ) + 1 ≤ ((j : ℂ) + w + 1).re := by rw [hre2]; linarith
        _ ≤ ‖((j : ℂ) + w + 1)‖ := Complex.re_le_norm _
    have step1 : ‖w‖ / (((j : ℝ) + 1) * ‖((j : ℂ) + w + 1)‖)
        ≤ ‖w‖ / (((j : ℝ) + 1) * ((j : ℝ) + 1)) := by
      refine div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) ?_
      exact mul_le_mul_of_nonneg_left hden hB.le
    have step2 : ‖w‖ / (((j : ℝ) + 1) * ((j : ℝ) + 1))
        ≤ (‖s‖ + r) / (((j : ℝ) + 1) * ((j : ℝ) + 1)) :=
      div_le_div_of_nonneg_right hwn (by positivity)
    calc ‖w‖ / (((j : ℝ) + 1) * ‖((j : ℂ) + w + 1)‖)
        ≤ ‖w‖ / (((j : ℝ) + 1) * ((j : ℝ) + 1)) := step1
      _ ≤ (‖s‖ + r) / (((j : ℝ) + 1) * ((j : ℝ) + 1)) := step2
      _ = (‖s‖ + r) / ((j : ℝ) + 1) ^ 2 := by ring_nf
  -- differentiability of each term
  have hF : ∀ j : ℕ, DifferentiableOn ℂ (psiTerm j) (Metric.ball s r) := by
    intro j w hw
    have hwre : (0 : ℝ) < w.re := by
      have := hre w hw; linarith
    have h2 := psiTerm_den_ne_zero (j := j) hwre
    have hg : DifferentiableAt ℂ (fun z : ℂ => (j : ℂ) + z + 1) w := by fun_prop
    have h : DifferentiableAt ℂ (fun z : ℂ => (1 : ℂ) / ((j : ℂ) + z + 1)) w := by
      have hi : DifferentiableAt ℂ (fun z : ℂ => ((j : ℂ) + z + 1)⁻¹) w := hg.inv h2
      simpa [one_div] using hi
    exact ((differentiableAt_const _).sub h).differentiableWithinAt
  -- derivative of each term at `s`
  have hderiv_j : ∀ j : ℕ, deriv (psiTerm j) s = 1 / ((j : ℂ) + s + 1) ^ 2 := by
    intro j
    have h2 := psiTerm_den_ne_zero (j := j) (w := s) (by linarith)
    have hg : DifferentiableAt ℂ (fun z : ℂ => (j : ℂ) + z + 1) s := by fun_prop
    have hinv : HasDerivAt (fun z : ℂ => (1 : ℂ) / ((j : ℂ) + z + 1))
        (-1 / ((j : ℂ) + s + 1) ^ 2) s := by
      have h := hg.hasDerivAt.inv h2
      have h1 : (fun z : ℂ => (j : ℂ) + z + 1)⁻¹ = fun z : ℂ => ((j : ℂ) + z + 1)⁻¹ := rfl
      rw [h1] at h
      simpa using h
    have hconst : HasDerivAt (fun _ : ℂ => (1 : ℂ) / ((j : ℂ) + 1)) 0 s :=
      hasDerivAt_const _ _
    have hgoal : HasDerivAt (psiTerm j) (1 / ((j : ℂ) + s + 1) ^ 2) s := by
      have hfun : psiTerm j = ((fun _ : ℂ => (1 : ℂ) / ((j : ℂ) + 1))
          - (fun z : ℂ => (1 : ℂ) / ((j : ℂ) + z + 1))) := by
        funext z; rfl
      rw [hfun]
      have := hconst.sub hinv
      have hval : (0 - (-1 / ((j : ℂ) + s + 1) ^ 2)) = 1 / ((j : ℂ) + s + 1) ^ 2 := by ring
      rw [hval] at this
      exact this
    exact hgoal.deriv
  -- the differentiated series
  have hHas := hasSum_deriv_of_summable_norm (F := psiTerm)
    (u := fun j : ℕ => (‖s‖ + r) / ((j : ℝ) + 1) ^ 2) hu hF hU hF_le hmem
  have htsum_deriv : deriv (fun w : ℂ => ∑' j : ℕ, psiTerm j w) s
      = ∑' j : ℕ, (1 : ℂ) / ((j : ℂ) + s + 1) ^ 2 := by
    rw [← hHas.tsum_eq]
    exact tsum_congr hderiv_j
  have hdiff_tsum : DifferentiableAt ℂ (fun w : ℂ => ∑' j : ℕ, psiTerm j w) s :=
    (differentiableOn_tsum_of_summable_norm (F := psiTerm) hu hF hU hF_le).differentiableAt
      (hU.mem_nhds hmem)
  -- `ψ` agrees with the series near `s`
  have heq : (fun w : ℂ => Complex.digamma w)
      =ᶠ[𝓝 s] (fun w => -((Real.eulerMascheroniConstant : ℝ) : ℂ) - 1 / w
        + ∑' j : ℕ, psiTerm j w) := by
    have hnb : {w : ℂ | (1 / 4 : ℝ) < w.re} ∈ 𝓝 s :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
    filter_upwards [hnb] with w hw
    exact digamma_eq_tsum (le_of_lt hw)
  rw [heq.deriv_eq]
  -- derivative of the right-hand side
  have hd_inv : HasDerivAt (fun w : ℂ => (1 : ℂ) / w) (-(((s) ^ 2)⁻¹)) s := by
    have h := hasDerivAt_inv hsne
    have h1 : (fun x : ℂ => x⁻¹) = fun w : ℂ => (1 : ℂ) / w := by
      funext x; rw [one_div]
    rw [h1] at h
    exact h
  have hd_const : HasDerivAt (fun _ : ℂ => -((Real.eulerMascheroniConstant : ℝ) : ℂ)) 0 s :=
    hasDerivAt_const _ _
  have hd_tsum : HasDerivAt (fun w : ℂ => ∑' j : ℕ, psiTerm j w)
      (∑' j : ℕ, (1 : ℂ) / ((j : ℂ) + s + 1) ^ 2) s := by
    have h := hdiff_tsum.hasDerivAt
    rwa [htsum_deriv] at h
  have hdpre : HasDerivAt (fun w : ℂ => -((Real.eulerMascheroniConstant : ℝ) : ℂ) - 1 / w)
      (((s) ^ 2)⁻¹) s := by
    have h := hd_const.sub hd_inv
    have h' : (0 : ℂ) - -(((s) ^ 2)⁻¹) = ((s) ^ 2)⁻¹ := by ring
    rw [h'] at h
    exact h
  have hd1 : HasDerivAt (fun w : ℂ => -((Real.eulerMascheroniConstant : ℝ) : ℂ) - 1 / w
        + ∑' j : ℕ, psiTerm j w)
      (((s) ^ 2)⁻¹ + ∑' j : ℕ, (1 : ℂ) / ((j : ℂ) + s + 1) ^ 2) s := by
    have hfun : (fun w : ℂ => -((Real.eulerMascheroniConstant : ℝ) : ℂ) - 1 / w
        + ∑' j : ℕ, psiTerm j w)
        = ((fun w : ℂ => -((Real.eulerMascheroniConstant : ℝ) : ℂ) - 1 / w)
          + (fun w : ℂ => ∑' j : ℕ, psiTerm j w)) := by
      funext w; rfl
    rw [hfun]
    exact hdpre.add hd_tsum
  have hfin := hd1.deriv
  rw [hfin]
  ring

/-- The derivative series is bounded by `ζ(2)/c²`. -/
theorem norm_tsum_deriv_series_le {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) {s : ℂ} (hs : c ≤ s.re) :
    ‖∑' j : ℕ, (1 : ℂ) / ((j : ℂ) + s + 1) ^ 2‖ ≤ Real.pi ^ 2 / 6 / c ^ 2 := by
  have hu : Summable (fun j : ℕ => 1 / (c ^ 2 * ((j : ℝ) + 1) ^ 2)) := by
    have h := hasSum_one_div_add_one_sq.summable.mul_left (1 / c ^ 2)
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
  have hterm : ∀ j : ℕ, ‖(1 : ℂ) / ((j : ℂ) + s + 1) ^ 2‖
      ≤ 1 / (c ^ 2 * ((j : ℝ) + 1) ^ 2) := fun j => norm_term_deriv_le hc hc1 hs j
  have hsumm : Summable (fun j : ℕ => (1 : ℂ) / ((j : ℂ) + s + 1) ^ 2) :=
    Summable.of_norm_bounded hu hterm
  have hle : ∑' j : ℕ, ‖(1 : ℂ) / ((j : ℂ) + s + 1) ^ 2‖
      ≤ ∑' j : ℕ, 1 / (c ^ 2 * ((j : ℝ) + 1) ^ 2) :=
    hasSum_le hterm hsumm.norm.hasSum hu.hasSum
  calc ‖∑' j : ℕ, (1 : ℂ) / ((j : ℂ) + s + 1) ^ 2‖
      ≤ ∑' j : ℕ, ‖(1 : ℂ) / ((j : ℂ) + s + 1) ^ 2‖ :=
        norm_tsum_le_tsum_norm hsumm.norm
    _ ≤ ∑' j : ℕ, 1 / (c ^ 2 * ((j : ℝ) + 1) ^ 2) := hle
    _ = (1 / c ^ 2) * (Real.pi ^ 2 / 6) := by
        rw [show (fun j : ℕ => 1 / (c ^ 2 * ((j : ℝ) + 1) ^ 2))
              = (fun j : ℕ => (1 / c ^ 2) * ((1 : ℝ) / ((j : ℝ) + 1) ^ 2)) from by
              funext j; field_simp]
        rw [tsum_mul_left, hasSum_one_div_add_one_sq.tsum_eq]
    _ = Real.pi ^ 2 / 6 / c ^ 2 := by ring

/-- **The bound**: `‖ψ'(s)‖ ≤ (1 + ζ(2))/c²` for `Re s ≥ c`. -/
theorem norm_deriv_digamma_le {c : ℝ} (hc : 1 / 4 < c) (hc1 : c ≤ 1) {s : ℂ} (hs : c ≤ s.re) :
    ‖deriv Complex.digamma s‖ ≤ (1 + Real.pi ^ 2 / 6) / c ^ 2 := by
  rw [deriv_digamma_eq (by linarith)]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖(1 : ℂ) / s ^ 2‖ ≤ 1 / c ^ 2 := by
    rw [norm_div, norm_one, norm_pow]
    have hcs : c ≤ ‖s‖ := le_trans hs (Complex.re_le_norm _)
    have hc0 : (0 : ℝ) < c := by linarith
    refine one_div_le_one_div_of_le (by positivity : (0 : ℝ) < c ^ 2) ?_
    nlinarith [hcs, hc0]
  have h2 := norm_tsum_deriv_series_le (by linarith : (0 : ℝ) < c) hc1 hs
  have h3 : (1 : ℝ) / c ^ 2 + Real.pi ^ 2 / 6 / c ^ 2 = (1 + Real.pi ^ 2 / 6) / c ^ 2 := by ring
  linarith [h1, h2]

end GoldbachPsi

