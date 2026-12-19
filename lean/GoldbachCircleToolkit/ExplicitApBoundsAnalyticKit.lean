import Mathlib

/-!
# Explicit Arithmetic-Progression Bounds Analytic Kit

Pure-Mathlib Lean 4 formalization of the general analytic, smoothing-kernel,
conductor-average, monotone node-interpolation, rational-log, and truncated
Linnik convolution identities underlying explicit prime-power error bounds in
arithmetic progressions.

Adapted and formalized in Lean 4 from the mathematical lemmas and appendix
identities of `fchvvjchvccj-cmyk / -goldbach-ap-prime-error-bounds`
(commit `f186bc4ccbb570a432b17b4dfa50499c00955044`, MIT):

1. **Logarithmic error-bound comparison & monotonicity** (§3, Lemma 3.1, eqs. (10)–(15)):
   - `logBound d x = x / (d * Real.log x)`
   - `logBound_sub`, `log_pow_div_sqrt_antitoneOn`, `logBound_div_sqrt_monotoneOn`
   - `logBound_3361_ge_sqrt`, `logBound_3361_le_3360_sub_log`,
     `sqrt_1745_le_logBound_3360_sub_log`
2. **Quadratic smoothing kernel `K_δ(1)` & error transfer** (§4.2, Lemma 4.1, eqs. (21), (27)–(30)):
   - `smoothKernelAtOne`, `smoothKernelAtOne_eq_cosh`, `one_le_smoothKernelAtOne`,
     `smoothKernelAtOne_le`, `exp_half_mul_kernel_bound_le`,
     `exp_mul_smoothKernelAtOne_sub_one_le`, `one_sub_exp_neg_mul_smoothKernelAtOne_le`,
     `smoothed_error_transfer`
3. **Prime-power average log conductor** (§4.3, Lemma 4.2, eqs. (31)–(32)):
   - `prime_power_totient_gap_sum`, `avgLogConductorPrimePower`,
     `avgLogConductorPrimePower_eq`
4. **Monotone node-to-interval interpolation** (§6.2 & Appendix A.3, eqs. (48)–(49), (59)–(61)):
   - `monotone_ap_error_interval_bounds`, `monotone_ap_error_abs_le`,
     `monotone_ap_error_rel_step_le`, `mod105_node_interp_const_lt`,
     `prime_power_grid_interp_const_lt`
5. **One-sided rational log series & dyadic reduction** (Appendix A.1, eq. (52)):
   - `log_one_add_div_one_sub_bounds`, `dyadic_log_bounds`
6. **Dirichlet convolution log-derivative, coprime filter, truncated Linnik identity,
   and log-binning** (Appendix A.4, eqs. (62)–(66)):
   - `logDeriv`, `logDeriv_mul`, `coprimeFilter`, `coprimeFilterInv`,
     `coprimeFilter_mul_inv`, `logDeriv_coprimeFilter_mul_inv`,
     `logDeriv_pow`, `pow_eq_zero_of_support_ge`,
     `truncated_linnik_conv_identity`, `truncated_linnik_conv_identity_37_8`,
     `log_binning_prod_bounds`

MIT License

Copyright (c) 2026 fchvvjchvccj-cmyk

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

namespace GoldbachCircleToolkit.ExplicitApBoundsAnalytic

open scoped BigOperators
open Finset

/-! ## Section 1: Logarithmic Error-Bound Comparison & Monotonicity (§3, Lemma 3.1) -/

/-- The logarithmic error bound `B_d(x) = x / (d * log x)`. -/
noncomputable def logBound (d x : ℝ) : ℝ :=
  x / (d * Real.log x)

/-- Exact difference between two logarithmic error bounds with different denominators. -/
theorem logBound_sub {d₁ d₂ x : ℝ} (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) (hlog : Real.log x ≠ 0) :
    logBound d₁ x - logBound d₂ x = (d₂ - d₁) * x / (d₁ * d₂ * Real.log x) := by
  unfold logBound
  field_simp [hd₁, hd₂, hlog]

/-- For every `k : ℕ`, `(log x)^k / √x` is antitone on `[exp(2k), ∞)`. -/
theorem log_pow_div_sqrt_antitoneOn (k : ℕ) :
    AntitoneOn (fun x : ℝ => (Real.log x) ^ k / Real.sqrt x)
      (Set.Ici (Real.exp (2 * (k : ℝ)))) := by
  have ha_pos : 0 < Real.exp (2 * (k : ℝ)) := Real.exp_pos _
  have hcont : ContinuousOn (fun x : ℝ => (Real.log x) ^ k / Real.sqrt x)
      (Set.Ici (Real.exp (2 * (k : ℝ)))) := by
    refine ContinuousOn.div ?_ (Real.continuous_sqrt.continuousOn) ?_
    · exact (Real.continuousOn_log.mono (fun x hx => ne_of_gt (lt_of_lt_of_le ha_pos hx))).pow k
    · intro x hx
      exact ne_of_gt (Real.sqrt_pos.mpr (lt_of_lt_of_le ha_pos hx))
  have hderiv : ∀ x ∈ interior (Set.Ici (Real.exp (2 * (k : ℝ)))),
      HasDerivAt (fun t : ℝ => (Real.log t) ^ k / Real.sqrt t)
        (((k : ℝ) * (Real.log x) ^ (k - 1) * x⁻¹ * Real.sqrt x -
          (Real.log x) ^ k * (1 / (2 * Real.sqrt x))) / (Real.sqrt x) ^ 2) x := by
    intro x hx
    rw [interior_Ici] at hx
    have hx_pos : 0 < x := lt_trans ha_pos hx
    have hlog : HasDerivAt (fun t : ℝ => (Real.log t) ^ k)
        ((k : ℝ) * (Real.log x) ^ (k - 1) * x⁻¹) x := by
      have h := (Real.hasDerivAt_log hx_pos.ne').pow k
      exact h.congr_deriv (by ring)
    have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x :=
      Real.hasDerivAt_sqrt hx_pos.ne'
    exact hlog.div hsqrt (Real.sqrt_pos.mpr hx_pos).ne'
  refine antitoneOn_of_deriv_nonpos (convex_Ici _) hcont ?_ ?_
  · intro x hx
    exact (hderiv x hx).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [(hderiv x hx).deriv]
    rw [interior_Ici] at hx
    have hx_pos : 0 < x := lt_trans ha_pos hx
    have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
    have hlog_gt : 2 * (k : ℝ) < Real.log x := by
      have := Real.log_lt_log ha_pos hx
      rwa [Real.log_exp] at this
    have hlog_nonneg : 0 ≤ Real.log x := by
      have hk0 : (0 : ℝ) ≤ 2 * (k : ℝ) := by positivity
      linarith
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    cases k with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, pow_zero, zero_sub, one_mul]
      linarith [div_pos one_pos (mul_pos two_pos hsqrt_pos)]
    | succ m =>
      have hpow : (Real.log x) ^ (m + 1) = (Real.log x) ^ m * Real.log x := pow_succ _ _
      have hsq : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx_pos.le
      have hrew :
          ((m + 1 : ℕ) : ℝ) * (Real.log x) ^ m * x⁻¹ * Real.sqrt x -
            (Real.log x) ^ (m + 1) * (1 / (2 * Real.sqrt x)) =
          (Real.log x) ^ m * (2 * ((m + 1 : ℕ) : ℝ) - Real.log x) / (2 * Real.sqrt x) := by
        rw [hpow]
        field_simp [hx_pos.ne', hsqrt_pos.ne']
        rw [hsq]
        ring
      rw [Nat.add_sub_cancel, hrew]
      refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
      exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hlog_nonneg m) (by linarith)

/-- For `d > 0`, `B_d(x) / √x` is monotone increasing on `[exp 2, ∞)`. -/
theorem logBound_div_sqrt_monotoneOn {d : ℝ} (hd : 0 < d) :
    MonotoneOn (fun x : ℝ => logBound d x / Real.sqrt x) (Set.Ici (Real.exp 2)) := by
  intro x hx y hy hxy
  dsimp only
  have ha_pos : 0 < Real.exp 2 := Real.exp_pos 2
  have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx
  have hy_pos : 0 < y := lt_of_lt_of_le ha_pos hy
  have hlogx : 2 ≤ Real.log x := by
    have := Real.log_le_log ha_pos hx
    rwa [Real.log_exp] at this
  have hlogy : 2 ≤ Real.log y := by
    have := Real.log_le_log ha_pos hy
    rwa [Real.log_exp] at this
  have hanti := log_pow_div_sqrt_antitoneOn 1
    (by simpa using hx) (by simpa using hy) hxy
  simp only [pow_one] at hanti
  have hlogx_pos : 0 < Real.log x := by linarith
  have hlogy_pos : 0 < Real.log y := by linarith
  have hsqrtx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hsqrty_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy_pos
  have hrewx : logBound d x / Real.sqrt x = (1 / d) * (Real.sqrt x / Real.log x) := by
    unfold logBound
    have hsq : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx_pos.le
    field_simp [hd.ne', hlogx_pos.ne', hsqrtx_pos.ne']
    rw [hsq]
  have hrewy : logBound d y / Real.sqrt y = (1 / d) * (Real.sqrt y / Real.log y) := by
    unfold logBound
    have hsq : (Real.sqrt y) ^ 2 = y := Real.sq_sqrt hy_pos.le
    field_simp [hd.ne', hlogy_pos.ne', hsqrty_pos.ne']
    rw [hsq]
  rw [hrewx, hrewy]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_div_iff₀ hlogx_pos hlogy_pos]
  rw [div_le_div_iff₀ hsqrty_pos hsqrtx_pos] at hanti
  linarith

/-- Helper bound: `Real.log 10 ≤ 231 / 100`. -/
private theorem log_ten_le : Real.log 10 ≤ 231 / 100 := by
  rw [Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 10)]
  have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 231 / 100) 10
  have hcalc : (10 : ℝ) ≤ ∑ i ∈ Finset.range 10, (231 / 100 : ℝ) ^ i / (i.factorial : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith

/-- Helper bound: `Real.exp 2 ≤ 10 ^ 12`. -/
private theorem exp_two_le_ten_pow_twelve : Real.exp 2 ≤ (10 : ℝ) ^ 12 := by
  have he1 : Real.exp 1 ≤ 3 := by
    have := Real.exp_one_lt_d9
    linarith
  have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  rw [he2]
  nlinarith [Real.exp_pos 1]

/-- For `x ≥ 10^12`, `10.7 * √x ≤ B_3361(x)` (Lemma 3.1, eq. (13)). -/
theorem logBound_3361_ge_sqrt {x : ℝ} (hx : (10 : ℝ) ^ 12 ≤ x) :
    (107 / 10 : ℝ) * Real.sqrt x ≤ logBound 3361 x := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  rw [← le_div_iff₀ hsqrt_pos]
  have hmono := logBound_div_sqrt_monotoneOn (by norm_num : (0 : ℝ) < 3361)
    exp_two_le_ten_pow_twelve (le_trans exp_two_le_ten_pow_twelve hx) hx
  refine le_trans ?_ hmono
  dsimp only
  have hsqrt12 : Real.sqrt ((10 : ℝ) ^ 12) = (10 : ℝ) ^ 6 := by
    rw [show (10 : ℝ) ^ 12 = ((10 : ℝ) ^ 6) ^ 2 by norm_num]
    exact Real.sqrt_sq (by positivity)
  have hlog12 : Real.log ((10 : ℝ) ^ 12) = 12 * Real.log 10 := by
    rw [Real.log_pow]
    norm_num
  have hlog10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  unfold logBound
  rw [hsqrt12, hlog12]
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (10 : ℝ) ^ 6)]
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 3361 * (12 * Real.log 10))]
  have h10 := log_ten_le
  nlinarith

/-- For `x ≥ 10^12`, `B_3361(x) ≤ B_3360(x) - log x` (Lemma 3.1, eq. (15)). -/
theorem logBound_3361_le_3360_sub_log {x : ℝ} (hx : (10 : ℝ) ^ 12 ≤ x) :
    logBound 3361 x ≤ logBound 3360 x - Real.log x := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith [show (1 : ℝ) < 10 ^ 12 by norm_num])
  have hsub := logBound_sub (by norm_num : (3360 : ℝ) ≠ 0) (by norm_num : (3361 : ℝ) ≠ 0)
    hlog_pos.ne'
  have hdiff : logBound 3360 x - logBound 3361 x = x / (3360 * 3361 * Real.log x) := by
    rw [hsub]
    ring
  have hanti := log_pow_div_sqrt_antitoneOn 1
    (by simpa using exp_two_le_ten_pow_twelve)
    (by simpa using le_trans exp_two_le_ten_pow_twelve hx) hx
  simp only [pow_one] at hanti
  have hsqrt12 : Real.sqrt ((10 : ℝ) ^ 12) = (10 : ℝ) ^ 6 := by
    rw [show (10 : ℝ) ^ 12 = ((10 : ℝ) ^ 6) ^ 2 by norm_num]
    exact Real.sqrt_sq (by positivity)
  have hlog12 : Real.log ((10 : ℝ) ^ 12) = 12 * Real.log 10 := by
    rw [Real.log_pow]
    norm_num
  have hratio : Real.log x / Real.sqrt x ≤ 12 * (231 / 100) / (10 : ℝ) ^ 6 := by
    refine le_trans hanti ?_
    rw [hsqrt12, hlog12]
    gcongr
    exact log_ten_le
  have hsq_ratio : (Real.log x) ^ 2 / x ≤ (12 * (231 / 100) / (10 : ℝ) ^ 6) ^ 2 := by
    have hnn : 0 ≤ Real.log x / Real.sqrt x := by positivity
    have hsq := mul_self_le_mul_self hnn hratio
    have hrew : (Real.log x / Real.sqrt x) * (Real.log x / Real.sqrt x) = (Real.log x) ^ 2 / x := by
      rw [div_mul_div_comm, ← sq, Real.mul_self_sqrt hx_pos.le]
    rw [hrew, ← sq] at hsq
    exact hsq
  have hbound : 3360 * 3361 * (Real.log x) ^ 2 ≤ x := by
    have hconst : (3360 : ℝ) * 3361 * (12 * (231 / 100) / (10 : ℝ) ^ 6) ^ 2 ≤ 1 := by norm_num
    have h1 : (Real.log x) ^ 2 ≤ (12 * (231 / 100) / (10 : ℝ) ^ 6) ^ 2 * x :=
      (div_le_iff₀ hx_pos).mp hsq_ratio
    nlinarith
  have hlog_le : Real.log x ≤ x / (3360 * 3361 * Real.log x) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  linarith

/-- Combined chain for `x ≥ 10^12`: `1.745 * √x ≤ B_3360(x) - log x` (Lemma 3.1). -/
theorem sqrt_1745_le_logBound_3360_sub_log {x : ℝ} (hx : (10 : ℝ) ^ 12 ≤ x) :
    (1745 / 1000 : ℝ) * Real.sqrt x ≤ logBound 3360 x - Real.log x := by
  have h1 := logBound_3361_ge_sqrt hx
  have h2 := logBound_3361_le_3360_sub_log hx
  have hsqrt : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  linarith

/-! ## Section 2: Quadratic Smoothing Kernel `K_δ(1)` & Error Transfer (§4.2, Lemma 4.1) -/

/-- The quadratic smoothing kernel evaluated at `s = 1`:
`K_δ(1) = ((exp(δ/2) - exp(-δ/2)) / δ)^2`. -/
noncomputable def smoothKernelAtOne (δ : ℝ) : ℝ :=
  ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2

/-- Hyperbolic cosine identity `K_δ(1) = 2 * (cosh δ - 1) / δ^2` (eq. (29)). -/
theorem smoothKernelAtOne_eq_cosh {δ : ℝ} (hδ : δ ≠ 0) :
    smoothKernelAtOne δ = 2 * (Real.cosh δ - 1) / δ ^ 2 := by
  unfold smoothKernelAtOne
  rw [Real.cosh_eq]
  have h1 : Real.exp (δ / 2) * Real.exp (δ / 2) = Real.exp δ := by
    rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp (-(δ / 2)) * Real.exp (-(δ / 2)) = Real.exp (-δ) := by
    rw [← Real.exp_add]; ring_nf
  have h3 : Real.exp (δ / 2) * Real.exp (-(δ / 2)) = 1 := by
    rw [← Real.exp_add]; simp
  field_simp [hδ]
  nlinarith [h1, h2, h3]

/-- Helper: if `f 0 = 0` and `f' ≥ 0` on `[0, b]`, then `f ≥ 0` on `[0, b]`. -/
private lemma nonneg_of_deriv_nonneg_Icc {f f' : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (h0 : f 0 = 0)
    (hderiv : ∀ x ∈ Set.Icc 0 b, HasDerivAt f (f' x) x)
    (hnonneg : ∀ x ∈ Set.Icc 0 b, 0 ≤ f' x) :
    ∀ x ∈ Set.Icc 0 b, 0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Icc 0 b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 b) ?_ ?_ ?_
    · intro x hx
      exact (hderiv x hx).continuousAt.continuousWithinAt
    · intro x hx
      exact (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hderiv x (interior_subset hx)).deriv]
      exact hnonneg x (interior_subset hx)
  intro x hx
  rw [← h0]
  exact hmono ⟨le_refl 0, hb⟩ hx hx.1

/-- Helper: `HasDerivAt` for `x ↦ x ^ n`. -/
private lemma hasDerivAt_pow_id (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => y ^ n) ((n : ℝ) * x ^ (n - 1)) x :=
  ((hasDerivAt_id x).pow n).congr_deriv (by simp)

/-- Helper: `HasDerivAt` for `x ↦ Real.exp (-x)`. -/
private lemma hasDerivAt_exp_neg (x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
  have h := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
  exact h.congr_deriv (by ring)

/-- Lower bound `1 ≤ K_δ(1)` for all `δ > 0` (eq. (28)). -/
theorem one_le_smoothKernelAtOne {δ : ℝ} (hδ : 0 < δ) :
    1 ≤ smoothKernelAtOne δ := by
  have hsinh : ∀ t ∈ Set.Icc 0 (δ / 2), 0 ≤ Real.exp t - Real.exp (-t) - 2 * t := by
    refine nonneg_of_deriv_nonneg_Icc (by linarith) (by simp)
      (f' := fun t => Real.exp t + Real.exp (-t) - 2) ?_ ?_
    · intro x _
      have h1 := Real.hasDerivAt_exp x
      have h2 := hasDerivAt_exp_neg x
      have h3 := (hasDerivAt_id x).const_mul (2 : ℝ)
      exact ((h1.sub h2).sub h3).congr_deriv (by ring)
    · intro x _
      have hsq : 0 ≤ (Real.exp (x / 2) - Real.exp (-(x / 2))) ^ 2 := sq_nonneg _
      have ha : Real.exp (x / 2) * Real.exp (x / 2) = Real.exp x := by
        rw [← Real.exp_add]; ring_nf
      have hb : Real.exp (-(x / 2)) * Real.exp (-(x / 2)) = Real.exp (-x) := by
        rw [← Real.exp_add]; ring_nf
      have hc : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by
        rw [← Real.exp_add]; simp
      nlinarith
  have hge : δ ≤ Real.exp (δ / 2) - Real.exp (-(δ / 2)) := by
    have := hsinh (δ / 2) ⟨by linarith, le_refl _⟩
    linarith
  unfold smoothKernelAtOne
  have h1 : 1 ≤ (Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ := by
    rwa [one_le_div hδ]
  nlinarith

/-- Helper: `exp t ≤ 1 + t + t^2` for `0 ≤ t ≤ 1 / 2`. -/
private theorem exp_le_quad {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp t ≤ 1 + t + t ^ 2 := by
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    have he1 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have h1 : ∀ x ∈ Set.Icc 0 (1 / 2 : ℝ), 0 ≤ 1 + 2 * x - Real.exp x := by
    refine nonneg_of_deriv_nonneg_Icc (by norm_num) (by simp)
      (f' := fun x => 2 - Real.exp x) ?_ ?_
    · intro x _
      have ha := (hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id x).const_mul (2 : ℝ))
      exact (ha.sub (Real.hasDerivAt_exp x)).congr_deriv (by ring)
    · intro x hx
      have := Real.exp_le_exp.mpr hx.2
      linarith
  have h2 : ∀ x ∈ Set.Icc 0 (1 / 2 : ℝ), 0 ≤ 1 + x + x ^ 2 - Real.exp x := by
    refine nonneg_of_deriv_nonneg_Icc (by norm_num) (by simp)
      (f' := fun x => 1 + 2 * x - Real.exp x) ?_ h1
    · intro x _
      have hlin := (hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)
      have hsq := hasDerivAt_pow_id 2 x
      exact ((hlin.add hsq).sub (Real.hasDerivAt_exp x)).congr_deriv (by norm_num)
  linarith [h2 t ⟨ht0, ht1⟩]

/-- Upper bound `K_δ(1) ≤ 1 + δ^2 / 8` for `0 < δ ≤ 0.01` (eq. (28)). -/
theorem smoothKernelAtOne_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 100) :
    smoothKernelAtOne δ ≤ 1 + δ ^ 2 / 8 := by
  have h3 : ∀ x ∈ Set.Icc 0 (1 / 100 : ℝ), 0 ≤ 3 * x - (Real.exp x - Real.exp (-x)) := by
    refine nonneg_of_deriv_nonneg_Icc (by norm_num) (by simp)
      (f' := fun x => 3 - (Real.exp x + Real.exp (-x))) ?_ ?_
    · intro x _
      have hlin := (hasDerivAt_id x).const_mul (3 : ℝ)
      have he1 := Real.hasDerivAt_exp x
      have he2 := hasDerivAt_exp_neg x
      exact (hlin.sub (he1.sub he2)).congr_deriv (by ring)
    · intro x hx
      have hex : Real.exp x ≤ 1 + x + x ^ 2 := exp_le_quad hx.1 (by linarith [hx.2])
      have hen : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hx.1])
      nlinarith [hx.1, hx.2]
  have h2 : ∀ x ∈ Set.Icc 0 (1 / 100 : ℝ),
      0 ≤ 2 + (3 / 2) * x ^ 2 - (Real.exp x + Real.exp (-x)) := by
    refine nonneg_of_deriv_nonneg_Icc (by norm_num) (by norm_num)
      (f' := fun x => 3 * x - (Real.exp x - Real.exp (-x))) ?_ h3
    · intro x _
      have hp := (hasDerivAt_const x (2 : ℝ)).add ((hasDerivAt_pow_id 2 x).const_mul (3 / 2 : ℝ))
      have he1 := Real.hasDerivAt_exp x
      have he2 := hasDerivAt_exp_neg x
      exact (hp.sub (he1.add he2)).congr_deriv (by norm_num; ring)
  have h1 : ∀ x ∈ Set.Icc 0 (1 / 100 : ℝ),
      0 ≤ 2 * x + (1 / 2) * x ^ 3 - (Real.exp x - Real.exp (-x)) := by
    refine nonneg_of_deriv_nonneg_Icc (by norm_num) (by simp)
      (f' := fun x => 2 + (3 / 2) * x ^ 2 - (Real.exp x + Real.exp (-x))) ?_ h2
    · intro x _
      have hp := ((hasDerivAt_id x).const_mul (2 : ℝ)).add
        ((hasDerivAt_pow_id 3 x).const_mul (1 / 2 : ℝ))
      have he1 := Real.hasDerivAt_exp x
      have he2 := hasDerivAt_exp_neg x
      exact (hp.sub (he1.sub he2)).congr_deriv (by norm_num; ring)
  have h0 : ∀ x ∈ Set.Icc 0 (1 / 100 : ℝ),
      0 ≤ 2 + x ^ 2 + (1 / 8) * x ^ 4 - (Real.exp x + Real.exp (-x)) := by
    refine nonneg_of_deriv_nonneg_Icc (by norm_num) (by norm_num)
      (f' := fun x => 2 * x + (1 / 2) * x ^ 3 - (Real.exp x - Real.exp (-x))) ?_ h1
    · intro x _
      have hp := ((hasDerivAt_const x (2 : ℝ)).add (hasDerivAt_pow_id 2 x)).add
        ((hasDerivAt_pow_id 4 x).const_mul (1 / 8 : ℝ))
      have he1 := Real.hasDerivAt_exp x
      have he2 := hasDerivAt_exp_neg x
      exact (hp.sub (he1.add he2)).congr_deriv (by norm_num; ring)
  have hcosh := h0 δ ⟨hδ0.le, hδ1⟩
  rw [smoothKernelAtOne_eq_cosh hδ0.ne', Real.cosh_eq, div_le_iff₀ (sq_pos_of_pos hδ0)]
  nlinarith

/-- Inequality `exp(δ/2) * (1 + δ^2 / 8) ≤ 1 + 0.55 * δ` for `0 < δ ≤ 0.01` (eq. (28)). -/
theorem exp_half_mul_kernel_bound_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 100) :
    Real.exp (δ / 2) * (1 + δ ^ 2 / 8) ≤ 1 + (55 / 100 : ℝ) * δ := by
  have hexp : Real.exp (δ / 2) ≤ 1 + δ / 2 + (δ / 2) ^ 2 :=
    exp_le_quad (by linarith) (by linarith)
  have h1 : Real.exp (δ / 2) * (1 + δ ^ 2 / 8) ≤ (1 + δ / 2 + (δ / 2) ^ 2) * (1 + δ ^ 2 / 8) :=
    mul_le_mul_of_nonneg_right hexp (by positivity)
  have h2 : (1 + δ / 2 + (δ / 2) ^ 2) * (1 + δ ^ 2 / 8) ≤ 1 + (55 / 100 : ℝ) * δ := by
    have hsq : δ ^ 2 ≤ (1 / 100 : ℝ) * δ := by nlinarith
    have hcu : δ ^ 3 ≤ (1 / 10000 : ℝ) * δ := by nlinarith
    have hqu : δ ^ 4 ≤ (1 / 1000000 : ℝ) * δ := by nlinarith
    nlinarith
  linarith

/-- Upper-endpoint kernel error bound `exp(δ) * K_δ(1) - 1 ≤ δ * (1 + 1.2 * δ)`
for `0 < δ ≤ 0.01` (eq. (30)). -/
theorem exp_mul_smoothKernelAtOne_sub_one_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 100) :
    Real.exp δ * smoothKernelAtOne δ - 1 ≤ δ * (1 + (6 / 5 : ℝ) * δ) := by
  have hexp : Real.exp δ ≤ 1 + δ + δ ^ 2 := exp_le_quad hδ0.le (by linarith)
  have hK : smoothKernelAtOne δ ≤ 1 + δ ^ 2 / 8 := smoothKernelAtOne_le hδ0 hδ1
  have hK_nn : 0 ≤ smoothKernelAtOne δ := le_trans (by norm_num) (one_le_smoothKernelAtOne hδ0)
  have h1 : Real.exp δ * smoothKernelAtOne δ ≤ (1 + δ + δ ^ 2) * (1 + δ ^ 2 / 8) :=
    mul_le_mul hexp hK hK_nn (by positivity)
  have hsq : δ ^ 3 ≤ (1 / 100 : ℝ) * δ ^ 2 := by nlinarith
  have hqu : δ ^ 4 ≤ (1 / 10000 : ℝ) * δ ^ 2 := by nlinarith
  nlinarith

/-- Lower-endpoint kernel error bound `1 - exp(-δ) * K_δ(1) ≤ δ` for all `δ > 0`. -/
theorem one_sub_exp_neg_mul_smoothKernelAtOne_le {δ : ℝ} (hδ0 : 0 < δ) :
    1 - Real.exp (-δ) * smoothKernelAtOne δ ≤ δ := by
  have hK : 1 ≤ smoothKernelAtOne δ := one_le_smoothKernelAtOne hδ0
  have he : 1 - δ ≤ Real.exp (-δ) := by
    have := Real.add_one_le_exp (-δ)
    linarith
  have hprod : Real.exp (-δ) ≤ Real.exp (-δ) * smoothKernelAtOne δ :=
    le_mul_of_one_le_right (Real.exp_pos _).le hK
  linarith

/-- Abstract smoothed-sandwich error transfer (Lemma 4.1, eq. (27)):
combining `S_neg ≤ ψ_x ≤ S_pos` with the two smoothed bounds at `y = x * exp(±δ)`
and `δ = 4 * v / √x ≤ 0.01` yields the normalized error estimate. -/
theorem smoothed_error_transfer
    {x v δ Z R ψ_x S_neg S_pos : ℝ}
    (hx : 0 < x) (hv : 0 < v) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 100)
    (hδ_def : δ = 4 * v / Real.sqrt x)
    (hZ : 0 ≤ Z)
    (hlo : S_neg ≤ ψ_x) (hhi : ψ_x ≤ S_pos)
    (hpos : |S_pos - (x * Real.exp δ) * smoothKernelAtOne δ / v| ≤
      Real.sqrt (x * Real.exp δ) * (1 + δ ^ 2 / 8) * Z + R)
    (hneg : |S_neg - (x * Real.exp (-δ)) * smoothKernelAtOne δ / v| ≤
      Real.sqrt (x * Real.exp (-δ)) * (1 + δ ^ 2 / 8) * Z + R) :
    |ψ_x - x / v| / Real.sqrt x ≤
      (1 + (55 / 100 : ℝ) * δ) * Z + R / Real.sqrt x + 4 * (1 + (6 / 5 : ℝ) * δ) := by
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hxv_δ : x * δ / v = 4 * Real.sqrt x := by
    rw [hδ_def]
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
    field_simp [hv.ne', hsqrt_pos.ne']
    nlinarith [hsq]
  have hsqrt_pos_exp : Real.sqrt (x * Real.exp δ) = Real.sqrt x * Real.exp (δ / 2) := by
    rw [Real.sqrt_mul hx.le]
    congr 1
    rw [show Real.exp δ = (Real.exp (δ / 2)) ^ 2 by rw [sq, ← Real.exp_add]; ring_nf]
    exact Real.sqrt_sq (Real.exp_pos _).le
  have hsqrt_neg_exp : Real.sqrt (x * Real.exp (-δ)) ≤ Real.sqrt x * Real.exp (δ / 2) := by
    rw [Real.sqrt_mul hx.le]
    have h1 : Real.sqrt (Real.exp (-δ)) ≤ Real.exp (δ / 2) := by
      rw [show Real.exp (-δ) = (Real.exp (-(δ / 2))) ^ 2 by rw [sq, ← Real.exp_add]; ring_nf]
      rw [Real.sqrt_sq (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (by linarith)
    exact mul_le_mul_of_nonneg_left h1 hsqrt_pos.le
  have hcoef : Real.exp (δ / 2) * (1 + δ ^ 2 / 8) ≤ 1 + (55 / 100 : ℝ) * δ :=
    exp_half_mul_kernel_bound_le hδ0 hδ1
  have hupper_k : Real.exp δ * smoothKernelAtOne δ - 1 ≤ δ * (1 + (6 / 5 : ℝ) * δ) :=
    exp_mul_smoothKernelAtOne_sub_one_le hδ0 hδ1
  have hlower_k : 1 - Real.exp (-δ) * smoothKernelAtOne δ ≤ δ :=
    one_sub_exp_neg_mul_smoothKernelAtOne_le hδ0
  rw [div_le_iff₀ hsqrt_pos, abs_le]
  constructor
  · have hneg' := (abs_le.mp hneg).1
    have hZ_term : Real.sqrt (x * Real.exp (-δ)) * (1 + δ ^ 2 / 8) * Z ≤
        Real.sqrt x * ((1 + (55 / 100 : ℝ) * δ) * Z) := by
      have hstep1 : Real.sqrt (x * Real.exp (-δ)) * (1 + δ ^ 2 / 8) * Z ≤
          Real.sqrt x * Real.exp (δ / 2) * (1 + δ ^ 2 / 8) * Z := by
        gcongr
      calc Real.sqrt (x * Real.exp (-δ)) * (1 + δ ^ 2 / 8) * Z
          ≤ Real.sqrt x * (Real.exp (δ / 2) * (1 + δ ^ 2 / 8)) * Z := by linarith
        _ ≤ Real.sqrt x * (1 + (55 / 100 : ℝ) * δ) * Z := by gcongr
        _ = Real.sqrt x * ((1 + (55 / 100 : ℝ) * δ) * Z) := by ring
    have hmain : x / v - (x * Real.exp (-δ)) * smoothKernelAtOne δ / v ≤
        4 * (1 + (6 / 5 : ℝ) * δ) * Real.sqrt x := by
      have hrew : x / v - (x * Real.exp (-δ)) * smoothKernelAtOne δ / v =
          (x / v) * (1 - Real.exp (-δ) * smoothKernelAtOne δ) := by ring
      rw [hrew]
      have h1 : (x / v) * (1 - Real.exp (-δ) * smoothKernelAtOne δ) ≤ (x / v) * δ :=
        mul_le_mul_of_nonneg_left hlower_k (by positivity)
      have h2 : (x / v) * δ = 4 * Real.sqrt x := by
        rw [← hxv_δ]; ring
      nlinarith
    have hR : R / Real.sqrt x * Real.sqrt x = R := div_mul_cancel₀ R hsqrt_pos.ne'
    nlinarith
  · have hpos' := (abs_le.mp hpos).2
    have hZ_term : Real.sqrt (x * Real.exp δ) * (1 + δ ^ 2 / 8) * Z ≤
        Real.sqrt x * ((1 + (55 / 100 : ℝ) * δ) * Z) := by
      rw [hsqrt_pos_exp]
      calc Real.sqrt x * Real.exp (δ / 2) * (1 + δ ^ 2 / 8) * Z
          = Real.sqrt x * (Real.exp (δ / 2) * (1 + δ ^ 2 / 8)) * Z := by ring
        _ ≤ Real.sqrt x * (1 + (55 / 100 : ℝ) * δ) * Z := by gcongr
        _ = Real.sqrt x * ((1 + (55 / 100 : ℝ) * δ) * Z) := by ring
    have hmain : (x * Real.exp δ) * smoothKernelAtOne δ / v - x / v ≤
        4 * (1 + (6 / 5 : ℝ) * δ) * Real.sqrt x := by
      have hrew : (x * Real.exp δ) * smoothKernelAtOne δ / v - x / v =
          (x / v) * (Real.exp δ * smoothKernelAtOne δ - 1) := by ring
      rw [hrew]
      have h1 : (x / v) * (Real.exp δ * smoothKernelAtOne δ - 1) ≤
          (x / v) * (δ * (1 + (6 / 5 : ℝ) * δ)) :=
        mul_le_mul_of_nonneg_left hupper_k (by positivity)
      have h2 : (x / v) * (δ * (1 + (6 / 5 : ℝ) * δ)) =
          (x * δ / v) * (1 + (6 / 5 : ℝ) * δ) := by ring
      rw [h2, hxv_δ] at h1
      linarith
    have hR : R / Real.sqrt x * Real.sqrt x = R := div_mul_cancel₀ R hsqrt_pos.ne'
    nlinarith

/-! ## Section 3: Prime-Power Average Log Conductor (§4.3, Lemma 4.2) -/

/-- Sum of totients over prime powers `1, p, …, p^(m-1)` equals `p^(m-1)`. -/
private theorem sum_totient_prime_pow {p : ℕ} (hp : Nat.Prime p) :
    ∀ m : ℕ, 1 ≤ m → ∑ j ∈ Finset.Icc 1 m, Nat.totient (p ^ (j - 1)) = p ^ (m - 1) := by
  intro m hm
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp
    | succ r =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have ih' := ih (by omega)
      rw [ih']
      simp only [Nat.add_sub_cancel]
      rw [Nat.totient_prime_pow hp (by omega : 0 < r + 1)]
      simp only [Nat.add_sub_cancel]
      have hp1 : 1 ≤ p := hp.one_le
      zify [hp1]
      ring

/-- Conductor exponent sum for a prime-power modulus `q = p^m` (eq. (32)):
`∑_{j=1}^m (φ(p^m) - φ(p^(j-1))) = m * φ(p^m) - p^(m-1)`. -/
theorem prime_power_totient_gap_sum {p m : ℕ} (hp : Nat.Prime p) (hm : 1 ≤ m) :
    ∑ j ∈ Finset.Icc 1 m, (Nat.totient (p ^ m) - Nat.totient (p ^ (j - 1))) =
      m * Nat.totient (p ^ m) - p ^ (m - 1) := by
  have hle : ∀ j ∈ Finset.Icc 1 m, Nat.totient (p ^ (j - 1)) ≤ Nat.totient (p ^ m) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    exact Nat.le_of_dvd (Nat.totient_pos.mpr (pow_pos hp.pos m))
      (Nat.totient_dvd_of_dvd (pow_dvd_pow p (by omega)))
  have hadd :
      (∑ j ∈ Finset.Icc 1 m, (Nat.totient (p ^ m) - Nat.totient (p ^ (j - 1)))) +
        (∑ j ∈ Finset.Icc 1 m, Nat.totient (p ^ (j - 1))) =
      ∑ _j ∈ Finset.Icc 1 m, Nat.totient (p ^ m) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro j hj
    exact Nat.sub_add_cancel (hle j hj)
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul,
    sum_totient_prime_pow hp m hm] at hadd
  omega

/-- Average log conductor `A_{p^m}` for a prime-power modulus `p^m`. -/
noncomputable def avgLogConductorPrimePower (p m : ℕ) : ℝ :=
  ((∑ j ∈ Finset.Icc 1 m, (Nat.totient (p ^ m) - Nat.totient (p ^ (j - 1))) : ℕ) : ℝ) /
    (Nat.totient (p ^ m) : ℝ) * Real.log (p : ℝ)

/-- Closed form `A_{p^m} = (m - 1 / (p - 1)) * log p` for any prime `p` and `m ≥ 1`
(Lemma 4.2, eq. (31)). -/
theorem avgLogConductorPrimePower_eq {p m : ℕ} (hp : Nat.Prime p) (hm : 1 ≤ m) :
    avgLogConductorPrimePower p m = ((m : ℝ) - 1 / ((p : ℝ) - 1)) * Real.log (p : ℝ) := by
  unfold avgLogConductorPrimePower
  rw [prime_power_totient_gap_sum hp hm]
  have htot : Nat.totient (p ^ m) = p ^ (m - 1) * (p - 1) :=
    Nat.totient_prime_pow hp (by omega)
  have hpm_le : p ^ (m - 1) ≤ m * Nat.totient (p ^ m) := by
    rw [htot]
    have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
    calc p ^ (m - 1) = 1 * (p ^ (m - 1) * 1) := by ring
      _ ≤ m * (p ^ (m - 1) * (p - 1)) := by gcongr
  rw [Nat.cast_sub hpm_le, Nat.cast_mul, htot]
  have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hpm_pos : (0 : ℝ) < (p : ℝ) ^ (m - 1) := by positivity
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hcast : ((p ^ (m - 1) * (p - 1) : ℕ) : ℝ) = (p : ℝ) ^ (m - 1) * ((p : ℝ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.one_le, Nat.cast_one]
  rw [hcast, Nat.cast_pow]
  field_simp [hpm_pos.ne', hp1_pos.ne']

/-! ## Section 4: Monotone Node-to-Interval Interpolation (§6.2 & Appendix A.3) -/

/-- Two-sided interval bound for `E(x) = ψ(x) - x / v` from monotonicity of `ψ`
on `[u, w]` (eq. (48)). -/
theorem monotone_ap_error_interval_bounds
    {ψ : ℝ → ℝ} {u x w v : ℝ}
    (hv : 0 < v) (hψ_lo : ψ u ≤ ψ x) (hψ_hi : ψ x ≤ ψ w) :
    (ψ u - u / v) - (x - u) / v ≤ ψ x - x / v ∧
      ψ x - x / v ≤ (ψ w - w / v) + (w - x) / v := by
  have h1 : (ψ u - u / v) - (x - u) / v = ψ u - x / v := by field_simp [hv.ne']; ring
  have h2 : (ψ w - w / v) + (w - x) / v = ψ w - x / v := by field_simp [hv.ne']; ring
  constructor <;> linarith

/-- Absolute error interpolation across `[u, w]`:
`|ψ(x) - x / v| ≤ max E_u E_w + (w - u) / v`. -/
theorem monotone_ap_error_abs_le
    {ψ : ℝ → ℝ} {u x w v E_u E_w : ℝ}
    (hv : 0 < v) (hux : u ≤ x) (hxw : x ≤ w)
    (hψ_lo : ψ u ≤ ψ x) (hψ_hi : ψ x ≤ ψ w)
    (hEu : |ψ u - u / v| ≤ E_u) (hEw : |ψ w - w / v| ≤ E_w) :
    |ψ x - x / v| ≤ max E_u E_w + (w - u) / v := by
  have ⟨hlo, hhi⟩ := monotone_ap_error_interval_bounds hv hψ_lo hψ_hi
  have hEu' := abs_le.mp hEu
  have hEw' := abs_le.mp hEw
  have hxu_le : (x - u) / v ≤ (w - u) / v := by gcongr
  have hwx_le : (w - x) / v ≤ (w - u) / v := by gcongr
  rw [abs_le]
  constructor
  · have : -max E_u E_w ≤ -E_u := by linarith [le_max_left E_u E_w]
    linarith
  · have : E_w ≤ max E_u E_w := le_max_right E_u E_w
    linarith

/-- Relative step interpolation bound (eqs. (49) & (60)):
if `w ≤ (1 + η) * u` and `|E(u)| ≤ c * u`, `|E(w)| ≤ c * w`, then for every `x ∈ [u, w]`,
`|E(x)| ≤ x * ((1 + η) * c + η / v)`. -/
theorem monotone_ap_error_rel_step_le
    {ψ : ℝ → ℝ} {u x w v c η : ℝ}
    (hv : 0 < v) (hc : 0 ≤ c) (hη : 0 ≤ η)
    (hux : u ≤ x) (hxw : x ≤ w) (hstep : w ≤ (1 + η) * u)
    (hψ_lo : ψ u ≤ ψ x) (hψ_hi : ψ x ≤ ψ w)
    (hEu : |ψ u - u / v| ≤ c * u) (hEw : |ψ w - w / v| ≤ c * w) :
    |ψ x - x / v| ≤ x * ((1 + η) * c + η / v) := by
  have habs := monotone_ap_error_abs_le hv hux hxw hψ_lo hψ_hi hEu hEw
  have hmax : max (c * u) (c * w) = c * w := max_eq_right (mul_le_mul_of_nonneg_left (by linarith) hc)
  rw [hmax] at habs
  have hw_le : c * w ≤ c * ((1 + η) * x) := by
    have : w ≤ (1 + η) * x := by nlinarith
    exact mul_le_mul_of_nonneg_left this hc
  have hdiff : (w - u) / v ≤ x * (η / v) := by
    have : w - u ≤ η * x := by nlinarith
    calc (w - u) / v ≤ (η * x) / v := by gcongr
      _ = x * (η / v) := by ring
  linarith

/-- Explicit constant check for modulus `q = 105` (`φ(105) = 48`, `η = 1/16380`, `c = 1/122000`,
eq. (49)): `(1 + η) * c + η / 48 < 9.47 * 10⁻⁶`. -/
theorem mod105_node_interp_const_lt :
    (1 + (1 / 16380 : ℝ)) * (1 / 122000) + (1 / 16380) / 48 < 947 / 100000000 := by
  norm_num

/-- Explicit constant check for prime-power grid interpolation (`φ(q) ≤ 42`, `c = 1/500000`,
eq. (60)): `(1 + 42/128000) * (1/500000) + 1/128000 < 1 / 101000`. -/
theorem prime_power_grid_interp_const_lt :
    (1 + (42 / 128000 : ℝ)) * (1 / 500000) + 1 / 128000 < 1 / 101000 := by
  norm_num

/-! ## Section 5: One-Sided Rational Log Series & Dyadic Reduction (Appendix A.1) -/

/-- One-sided rational Taylor bounds for `log((1 + z) / (1 - z))` at any truncation order `N`
and `0 ≤ z < 1` (Appendix A.1, eq. (52)). -/
theorem log_one_add_div_one_sub_bounds (N : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    2 * (∑ j ∈ Finset.range N, z ^ (2 * j + 1) / (2 * (j : ℝ) + 1)) ≤
      Real.log ((1 + z) / (1 - z)) ∧
    Real.log ((1 + z) / (1 - z)) ≤
      2 * (∑ j ∈ Finset.range N, z ^ (2 * j + 1) / (2 * (j : ℝ) + 1)) +
        2 * z ^ (2 * N + 1) / ((2 * (N : ℝ) + 1) * (1 - z ^ 2)) := by
  have hderiv_log : ∀ t ∈ Set.Icc 0 z,
      HasDerivAt (fun u : ℝ => Real.log ((1 + u) / (1 - u))) (2 / (1 - t ^ 2)) t := by
    intro t ht
    have h1p : 0 < 1 + t := by linarith [ht.1]
    have h1m : 0 < 1 - t := by linarith [ht.2, hz1]
    have h1sq : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2, hz1]
    have h1 : HasDerivAt (fun u : ℝ => Real.log (1 + u)) (1 / (1 + t)) t := by
      have ha := (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)
      exact ((Real.hasDerivAt_log h1p.ne').comp t ha).congr_deriv (by ring)
    have h2 : HasDerivAt (fun u : ℝ => Real.log (1 - u)) (-(1 / (1 - t))) t := by
      have hb := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
      exact ((Real.hasDerivAt_log h1m.ne').comp t hb).congr_deriv (by ring)
    have heq : (fun u : ℝ => Real.log ((1 + u) / (1 - u))) =ᶠ[nhds t]
        (fun u : ℝ => Real.log (1 + u) - Real.log (1 - u)) := by
      have hopen : Set.Ioo (-1 : ℝ) 1 ∈ nhds t :=
        Ioo_mem_nhds (by linarith [ht.1]) (by linarith [ht.2, hz1])
      filter_upwards [hopen] with u hu
      exact Real.log_div (by linarith [hu.1]) (by linarith [hu.2])
    refine (h1.sub h2).congr_of_eventuallyEq heq |>.congr_deriv ?_
    field_simp [h1p.ne', h1m.ne', h1sq.ne']
    ring
  have hderiv_sum : ∀ t : ℝ,
      HasDerivAt (fun u : ℝ => 2 * ∑ j ∈ Finset.range N, u ^ (2 * j + 1) / (2 * (j : ℝ) + 1))
        (2 * ∑ j ∈ Finset.range N, (t ^ 2) ^ j) t := by
    intro t
    have hterm : ∀ j ∈ Finset.range N,
        HasDerivAt (fun u : ℝ => u ^ (2 * j + 1) / (2 * (j : ℝ) + 1)) ((t ^ 2) ^ j) t := by
      intro j _
      have hp := (hasDerivAt_pow_id (2 * j + 1) t).div_const (2 * (j : ℝ) + 1)
      refine hp.congr_deriv ?_
      have hne : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
      simp only [Nat.add_sub_cancel]
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
        mul_div_cancel_left₀ _ hne, pow_mul]
    simpa [Finset.sum_fn] using (HasDerivAt.sum hterm).const_mul (2 : ℝ)
  have hgeom : ∀ t ∈ Set.Icc 0 z,
      2 / (1 - t ^ 2) - 2 * ∑ j ∈ Finset.range N, (t ^ 2) ^ j =
        2 * t ^ (2 * N) / (1 - t ^ 2) := by
    intro t ht
    have ht2 : 1 - t ^ 2 ≠ 0 := by
      have : t ^ 2 < 1 := by nlinarith [ht.1, ht.2, hz1]
      linarith
    have hgs := geom_sum_mul (t ^ 2) N
    have hsum : (∑ j ∈ Finset.range N, (t ^ 2) ^ j) * (1 - t ^ 2) = 1 - (t ^ 2) ^ N := by
      linarith
    rw [← pow_mul] at hsum
    field_simp [ht2]
    linarith
  constructor
  · have hlo := nonneg_of_deriv_nonneg_Icc hz0
      (f := fun u : ℝ => Real.log ((1 + u) / (1 - u)) -
        2 * ∑ j ∈ Finset.range N, u ^ (2 * j + 1) / (2 * (j : ℝ) + 1))
      (f' := fun t : ℝ => 2 * t ^ (2 * N) / (1 - t ^ 2))
      (by simp)
      (fun t ht => by
        rw [← hgeom t ht]
        exact (hderiv_log t ht).sub (hderiv_sum t))
      (fun t ht => by
        have ht0 : 0 ≤ t := ht.1
        have hden : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2, hz1]
        positivity)
      z ⟨hz0, le_refl z⟩
    linarith
  · have hhi := nonneg_of_deriv_nonneg_Icc hz0
      (f := fun u : ℝ =>
        2 * ∑ j ∈ Finset.range N, u ^ (2 * j + 1) / (2 * (j : ℝ) + 1) +
        2 * u ^ (2 * N + 1) / ((2 * (N : ℝ) + 1) * (1 - u ^ 2)) -
        Real.log ((1 + u) / (1 - u)))
      (f' := fun t : ℝ =>
        4 * t ^ (2 * N + 2) / ((2 * (N : ℝ) + 1) * (1 - t ^ 2) ^ 2))
      (by simp)
      (fun t ht => by
        have hden : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2, hz1]
        have hnum := (hasDerivAt_pow_id (2 * N + 1) t).const_mul (2 : ℝ)
        have hden_d := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow_id 2 t)).const_mul
          (2 * (N : ℝ) + 1)
        have hrem := hnum.div hden_d (by positivity : (2 * (N : ℝ) + 1) * (1 - t ^ 2) ≠ 0)
        have hcomb := ((hderiv_sum t).add hrem).sub (hderiv_log t ht)
        refine hcomb.congr_deriv ?_
        have hgs := hgeom t ht
        have hN : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
        simp only [Pi.sub_apply, Nat.add_sub_cancel, Nat.cast_ofNat]
        have hcast : ((2 * N + 1 : ℕ) : ℝ) = 2 * (N : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        have hsum_eq : 2 * ∑ j ∈ Finset.range N, (t ^ 2) ^ j - 2 / (1 - t ^ 2) =
            -(2 * t ^ (2 * N) / (1 - t ^ 2)) := by linarith
        have hstep : 2 * ∑ j ∈ Finset.range N, (t ^ 2) ^ j +
            (2 * ((2 * (N : ℝ) + 1) * t ^ (2 * N)) * ((2 * (N : ℝ) + 1) * (1 - t ^ 2)) -
              2 * t ^ (2 * N + 1) * ((2 * (N : ℝ) + 1) * (0 - (2 : ℝ) * t ^ (2 - 1)))) /
            ((2 * (N : ℝ) + 1) * (1 - t ^ 2)) ^ 2 - 2 / (1 - t ^ 2) =
            -(2 * t ^ (2 * N) / (1 - t ^ 2)) +
            (2 * ((2 * (N : ℝ) + 1) * t ^ (2 * N)) * ((2 * (N : ℝ) + 1) * (1 - t ^ 2)) -
              2 * t ^ (2 * N + 1) * ((2 * (N : ℝ) + 1) * (0 - (2 : ℝ) * t ^ (2 - 1)))) /
            ((2 * (N : ℝ) + 1) * (1 - t ^ 2)) ^ 2 := by linarith
        rw [hstep]
        norm_num
        field_simp [hN, hden.ne']
        ring)
      (fun t ht => by
        have ht0 : 0 ≤ t := ht.1
        have hden : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2, hz1]
        positivity)
      z ⟨hz0, le_refl z⟩
    linarith

/-- Dyadic reduction for `log n` with `2^e ≤ n < 2^(e+1)` and
`z = (n - 2^e) / (n + 2^e) ∈ [0, 1/3]` (Appendix A.1, eq. (52)). -/
theorem dyadic_log_bounds (N e n : ℕ) (hlo : 2 ^ e ≤ n) (hhi : n < 2 ^ (e + 1)) :
    let z : ℝ := ((n : ℝ) - (2 : ℝ) ^ e) / ((n : ℝ) + (2 : ℝ) ^ e)
    0 ≤ z ∧ z ≤ 1 / 3 ∧
    (e : ℝ) * Real.log 2 + 2 * (∑ j ∈ Finset.range N, z ^ (2 * j + 1) / (2 * (j : ℝ) + 1)) ≤
      Real.log (n : ℝ) ∧
    Real.log (n : ℝ) ≤
      (e : ℝ) * Real.log 2 + 2 * (∑ j ∈ Finset.range N, z ^ (2 * j + 1) / (2 * (j : ℝ) + 1)) +
        2 * z ^ (2 * N + 1) / ((2 * (N : ℝ) + 1) * (1 - z ^ 2)) := by
  intro z
  have h2e_pos : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
  have hloR : (2 : ℝ) ^ e ≤ (n : ℝ) := by exact_mod_cast hlo
  have hhiR : (n : ℝ) < (2 : ℝ) ^ (e + 1) := by exact_mod_cast hhi
  have hhiR' : (n : ℝ) < 2 * (2 : ℝ) ^ e := by
    simpa [pow_succ, mul_comm] using hhiR
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le h2e_pos hloR
  have hden_pos : (0 : ℝ) < (n : ℝ) + (2 : ℝ) ^ e := by linarith
  have hz0 : 0 ≤ z := div_nonneg (by linarith) hden_pos.le
  have hz13 : z ≤ 1 / 3 := by
    change ((n : ℝ) - (2 : ℝ) ^ e) / ((n : ℝ) + (2 : ℝ) ^ e) ≤ 1 / 3
    rw [div_le_iff₀ hden_pos]
    linarith
  have hz1 : z < 1 := lt_of_le_of_lt hz13 (by norm_num)
  have hratio : (1 + z) / (1 - z) = (n : ℝ) / (2 : ℝ) ^ e := by
    change (1 + ((n : ℝ) - (2 : ℝ) ^ e) / ((n : ℝ) + (2 : ℝ) ^ e)) /
      (1 - ((n : ℝ) - (2 : ℝ) ^ e) / ((n : ℝ) + (2 : ℝ) ^ e)) = (n : ℝ) / (2 : ℝ) ^ e
    field_simp [hden_pos.ne', h2e_pos.ne']
    ring
  have hlog_eq : Real.log (n : ℝ) = (e : ℝ) * Real.log 2 + Real.log ((1 + z) / (1 - z)) := by
    rw [hratio, Real.log_div hn_pos.ne' h2e_pos.ne', Real.log_pow]
    ring
  have ⟨hb_lo, hb_hi⟩ := log_one_add_div_one_sub_bounds N hz0 hz1
  exact ⟨hz0, hz13, by linarith, by linarith⟩

/-! ## Section 6: Dirichlet Convolution Log-Derivative, Coprime Filter,
Truncated Linnik Identity, and Log-Binning (Appendix A.4) -/

/-- Pointwise product of two arithmetic functions. -/
def pointwiseMul (f g : ArithmeticFunction ℝ) : ArithmeticFunction ℝ where
  toFun n := f n * g n
  map_zero' := by simp

@[simp]
theorem pointwiseMul_apply (f g : ArithmeticFunction ℝ) (n : ℕ) :
    pointwiseMul f g n = f n * g n := rfl

/-- Scalar multiple of an arithmetic function. -/
def scaleAF (c : ℝ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ where
  toFun n := c * f n
  map_zero' := by simp

@[simp]
theorem scaleAF_apply (c : ℝ) (f : ArithmeticFunction ℝ) (n : ℕ) :
    scaleAF c f n = c * f n := rfl

private theorem scaleAF_mul_left (c : ℝ) (f g : ArithmeticFunction ℝ) :
    scaleAF c f * g = scaleAF c (f * g) := by
  ext n
  simp only [ArithmeticFunction.mul_apply, scaleAF_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro x _
  ring

private theorem scaleAF_mul_right (c : ℝ) (f g : ArithmeticFunction ℝ) :
    f * scaleAF c g = scaleAF c (f * g) := by
  rw [mul_comm, scaleAF_mul_left, mul_comm]

private theorem eval_finset_sum {ι : Type*} (s : Finset ι) (F : ι → ArithmeticFunction ℝ) (n : ℕ) :
    (∑ i ∈ s, F i) n = ∑ i ∈ s, F i n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

/-- Logarithmic derivative `(D f)(n) = f(n) * log n` on `ArithmeticFunction ℝ`. -/
noncomputable def logDeriv (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ where
  toFun n := f n * Real.log (n : ℝ)
  map_zero' := by simp

@[simp]
theorem logDeriv_apply (f : ArithmeticFunction ℝ) (n : ℕ) :
    logDeriv f n = f n * Real.log (n : ℝ) := rfl

@[simp]
theorem logDeriv_one : logDeriv 1 = 0 := by
  ext n
  rcases eq_or_ne n 1 with rfl | hn
  · simp
  · simp [ArithmeticFunction.one_apply_ne hn]

theorem logDeriv_add (f g : ArithmeticFunction ℝ) :
    logDeriv (f + g) = logDeriv f + logDeriv g := by
  ext n
  simp [add_mul]

/-- Leibniz rule for Dirichlet convolution (Appendix A.4, eq. (62)):
`D(f * g) = (D f) * g + f * (D g)`. -/
theorem logDeriv_mul (f g : ArithmeticFunction ℝ) :
    logDeriv (f * g) = logDeriv f * g + f * logDeriv g := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp only [logDeriv_apply, ArithmeticFunction.mul_apply, add_apply,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro x hx
    rw [Nat.mem_divisorsAntidiagonal] at hx
    have hx1 : x.1 ≠ 0 := by intro h; rw [h, zero_mul] at hx; exact hn hx.1.symm
    have hx2 : x.2 ≠ 0 := by intro h; rw [h, mul_zero] at hx; exact hn hx.1.symm
    have hlog : Real.log (n : ℝ) = Real.log (x.1 : ℝ) + Real.log (x.2 : ℝ) := by
      rw [← hx.1, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr hx1) (Nat.cast_ne_zero.mpr hx2)]
    rw [hlog]
    ring

/-- Power rule `D(f^k) = k · (D(f) * f^(k-1))` for `k ≥ 1`. -/
theorem logDeriv_pow (f : ArithmeticFunction ℝ) :
    ∀ k : ℕ, 1 ≤ k → logDeriv (f ^ k) = scaleAF (k : ℝ) (logDeriv f * f ^ (k - 1)) := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      ext n
      simp
    | succ r =>
      have ih' := ih (by omega)
      rw [pow_succ, logDeriv_mul, ih', scaleAF_mul_left]
      simp only [Nat.add_sub_cancel]
      ext n
      simp only [add_apply, scaleAF_apply]
      have hcomm1 : (logDeriv f * f ^ r * f) n = (logDeriv f * f ^ (r + 1)) n := by
        rw [mul_assoc, ← pow_succ]
      have hcomm2 : (f ^ (r + 1) * logDeriv f) n = (logDeriv f * f ^ (r + 1)) n := by
        rw [mul_comm]
      rw [hcomm1, hcomm2]
      push_cast
      ring

/-- Coprime indicator `F_W(n) = 1_{gcd(n, W) = 1}` for `n ≥ 1`, and `0` for `n = 0`. -/
def coprimeFilter (W : ℕ) : ArithmeticFunction ℝ where
  toFun n := if n = 0 then 0 else if Nat.Coprime n W then 1 else 0
  map_zero' := rfl

/-- Complete multiplicativity of `F_W` on all naturals. -/
theorem coprimeFilter_mul (W m n : ℕ) :
    coprimeFilter W (m * n) = coprimeFilter W m * coprimeFilter W n := by
  by_cases hm : m = 0
  · subst hm; simp [coprimeFilter]
  by_cases hn : n = 0
  · subst hn; simp [coprimeFilter]
  have hmn : m * n ≠ 0 := mul_ne_zero hm hn
  simp only [coprimeFilter, ArithmeticFunction.coe_mk, hm, hn, hmn, ↓reduceIte,
    Nat.coprime_mul_iff_left]
  split_ifs <;> simp_all

/-- Convolution inverse `F_W^{-1}(n) = μ(n) * F_W(n)`. -/
def coprimeFilterInv (W : ℕ) : ArithmeticFunction ℝ where
  toFun n := (ArithmeticFunction.moebius n : ℝ) * coprimeFilter W n
  map_zero' := by simp

/-- Pointwise multiplication by the completely multiplicative filter `F_W` distributes over
Dirichlet convolution. -/
private theorem coprimeFilter_pointwise_mul_conv (W : ℕ) (f g : ArithmeticFunction ℝ) :
    pointwiseMul (coprimeFilter W) f * pointwiseMul (coprimeFilter W) g =
      pointwiseMul (coprimeFilter W) (f * g) := by
  ext n
  simp only [ArithmeticFunction.mul_apply, pointwiseMul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro x hx
  rw [Nat.mem_divisorsAntidiagonal] at hx
  rw [← hx.1, coprimeFilter_mul]
  ring

/-- Real-valued Möbius function as an `ArithmeticFunction ℝ`. -/
def moebiusReal : ArithmeticFunction ℝ where
  toFun n := (ArithmeticFunction.moebius n : ℝ)
  map_zero' := by simp

/-- `F_W * (μ · F_W) = ε` (Appendix A.4). -/
theorem coprimeFilter_mul_inv (W : ℕ) :
    coprimeFilter W * coprimeFilterInv W = 1 := by
  have h1 : coprimeFilter W = pointwiseMul (coprimeFilter W) (ArithmeticFunction.zeta : ArithmeticFunction ℝ) := by
    ext k
    rcases eq_or_ne k 0 with rfl | hk
    · simp [coprimeFilter]
    · simp [ArithmeticFunction.zeta_apply, hk]
  have h2 : coprimeFilterInv W = pointwiseMul (coprimeFilter W) moebiusReal := by
    ext k
    simp [coprimeFilterInv, pointwiseMul, moebiusReal, mul_comm]
  rw [h1, h2, coprimeFilter_pointwise_mul_conv]
  have hzm : (ArithmeticFunction.zeta : ArithmeticFunction ℝ) * moebiusReal = 1 := by
    have hz : ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) *
        (ArithmeticFunction.moebius : ArithmeticFunction ℤ)) = 1 := by
      rw [mul_comm]
      exact ArithmeticFunction.moebius_mul_coe_zeta
    ext n
    have hzn := congrArg (fun (f : ArithmeticFunction ℤ) => (f n : ℝ)) hz
    simp only [ArithmeticFunction.mul_apply, Int.cast_sum, Int.cast_mul] at hzn ⊢
    convert hzn using 1
    · refine Finset.sum_congr rfl ?_
      intro x _
      simp [moebiusReal, ArithmeticFunction.zeta_apply]
    · rcases eq_or_ne n 1 with rfl | hn
      · simp
      · simp [ArithmeticFunction.one_apply_ne hn]
  rw [hzm]
  ext n
  rcases eq_or_ne n 1 with rfl | hn
  · simp [pointwiseMul, coprimeFilter]
  · simp [pointwiseMul, ArithmeticFunction.one_apply_ne hn]

/-- `(D F_W) * F_W^{-1} = F_W · Λ` (Appendix A.4). -/
theorem logDeriv_coprimeFilter_mul_inv (W : ℕ) :
    logDeriv (coprimeFilter W) * coprimeFilterInv W =
      pointwiseMul (coprimeFilter W) ArithmeticFunction.vonMangoldt := by
  have hbase : pointwiseMul (coprimeFilter W) ArithmeticFunction.vonMangoldt *
      coprimeFilter W = logDeriv (coprimeFilter W) := by
    have hfw : coprimeFilter W =
        pointwiseMul (coprimeFilter W) (ArithmeticFunction.zeta : ArithmeticFunction ℝ) := by
      ext k
      rcases eq_or_ne k 0 with rfl | hk
      · simp [coprimeFilter]
      · simp [ArithmeticFunction.zeta_apply, hk]
    conv_lhs => arg 2; rw [hfw]
    rw [coprimeFilter_pointwise_mul_conv]
    ext n
    simp only [pointwiseMul_apply, logDeriv_apply]
    rw [ArithmeticFunction.vonMangoldt_mul_zeta]
    rfl
  calc logDeriv (coprimeFilter W) * coprimeFilterInv W
      = (pointwiseMul (coprimeFilter W) ArithmeticFunction.vonMangoldt *
          coprimeFilter W) * coprimeFilterInv W := by rw [hbase]
    _ = pointwiseMul (coprimeFilter W) ArithmeticFunction.vonMangoldt *
          (coprimeFilter W * coprimeFilterInv W) := by rw [mul_assoc]
    _ = pointwiseMul (coprimeFilter W) ArithmeticFunction.vonMangoldt := by
          rw [coprimeFilter_mul_inv, mul_one]

/-- Support propagation under Dirichlet convolution powers: if `A(n) = 0` for all `n < m`,
then `(A^k)(n) = 0` for all `n < m^k`. -/
theorem pow_eq_zero_of_support_ge {A : ArithmeticFunction ℝ} {m : ℕ}
    (hA : ∀ n < m, A n = 0) :
    ∀ k n : ℕ, n < m ^ k → (A ^ k) n = 0 := by
  intro k
  induction k with
  | zero =>
    intro n hn
    have : n = 0 := by simpa using hn
    subst this
    simp
  | succ r ih =>
    intro n hn
    rw [pow_succ, ArithmeticFunction.mul_apply]
    refine Finset.sum_eq_zero ?_
    intro x hx
    rw [Nat.mem_divisorsAntidiagonal] at hx
    by_cases h1 : x.1 < m ^ r
    · rw [ih x.1 h1, zero_mul]
    · by_cases h2 : x.2 < m
      · rw [hA x.2 h2, mul_zero]
      · exfalso
        have hge : m ^ (r + 1) ≤ x.1 * x.2 := by
          rw [pow_succ]
          exact Nat.mul_le_mul (Nat.le_of_not_lt h1) (Nat.le_of_not_lt h2)
        omega

/-- Truncated Linnik convolution identity (Appendix A.4, eq. (65)):
if `A(n) = 0` for all `n < m`, then for every `n < m^(K+1)`,
`(D(1 + A) * ∑_{k=0}^K (-1)^k A^k)(n) = ∑_{k=1}^K ((-1)^(k-1) / k) * D(A^k)(n)`. -/
theorem truncated_linnik_conv_identity {A : ArithmeticFunction ℝ} {m K : ℕ}
    (hA : ∀ n < m, A n = 0) {n : ℕ} (hn : n < m ^ (K + 1)) :
    (logDeriv (1 + A) * ∑ k ∈ Finset.range (K + 1), scaleAF ((-1 : ℝ) ^ k) (A ^ k)) n =
      ∑ k ∈ Finset.Icc (1 : ℕ) K, ((-1 : ℝ) ^ (k - 1) / (k : ℝ)) * logDeriv (A ^ k) n := by
  rw [logDeriv_add, logDeriv_one, zero_add, Finset.mul_sum, eval_finset_sum]
  simp only [scaleAF_mul_right, scaleAF_apply]
  rw [Finset.sum_range_succ]
  have hlast : (logDeriv A * A ^ K) n = 0 := by
    rw [ArithmeticFunction.mul_apply]
    refine Finset.sum_eq_zero ?_
    intro x hx
    rw [Nat.mem_divisorsAntidiagonal] at hx
    by_cases h1 : x.1 < m
    · simp [logDeriv_apply, hA x.1 h1]
    · by_cases h2 : x.2 < m ^ K
      · rw [pow_eq_zero_of_support_ge hA K x.2 h2, mul_zero]
      · exfalso
        have hge : m ^ (K + 1) ≤ x.1 * x.2 := by
          rw [pow_succ']
          exact Nat.mul_le_mul (Nat.le_of_not_lt h1) (Nat.le_of_not_lt h2)
        omega
  rw [hlast, mul_zero, add_zero]
  refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Icc]
    omega
  · intro a _ b _ hab
    omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro k _
    have hpow := logDeriv_pow A (k + 1) (by omega)
    have hval := congrArg (fun h : ArithmeticFunction ℝ => h n) hpow
    simp only [Nat.add_sub_cancel, scaleAF_apply] at hval
    rw [hval]
    have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hne]
    simp only [Nat.add_sub_cancel]
    ring

/-- Specialization of the truncated Linnik identity to `m = 37, K = 8` on `n < 37^9`
(Appendix A.4, eq. (65)). -/
theorem truncated_linnik_conv_identity_37_8 {A : ArithmeticFunction ℝ}
    (hA : ∀ n < 37, A n = 0) {n : ℕ} (hn : n < 37 ^ 9) :
    (logDeriv (1 + A) * ∑ k ∈ Finset.range 9, scaleAF ((-1 : ℝ) ^ k) (A ^ k)) n =
      ∑ k ∈ Finset.Icc (1 : ℕ) 8, ((-1 : ℝ) ^ (k - 1) / (k : ℝ)) * logDeriv (A ^ k) n :=
  truncated_linnik_conv_identity hA hn

/-- Log-binning inequality for products (Appendix A.4, eq. (66)):
with `J(b) = ⌊S * log b⌋`, for any nonempty finite family of positive reals `b_j`,
`∑ J(b_j) ≤ S * log(∏ b_j) < ∑ J(b_j) + |s|`. -/
theorem log_binning_prod_bounds {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {S : ℝ} {b : ι → ℝ} (hb : ∀ j ∈ s, 0 < b j) :
    (∑ j ∈ s, (⌊S * Real.log (b j)⌋ : ℝ)) ≤ S * Real.log (∏ j ∈ s, b j) ∧
      S * Real.log (∏ j ∈ s, b j) < (∑ j ∈ s, (⌊S * Real.log (b j)⌋ : ℝ)) + (s.card : ℝ) := by
  have hlog_prod : S * Real.log (∏ j ∈ s, b j) = ∑ j ∈ s, S * Real.log (b j) := by
    rw [Real.log_prod (fun j hj => (hb j hj).ne'), Finset.mul_sum]
  rw [hlog_prod]
  constructor
  · exact Finset.sum_le_sum (fun j _ => Int.floor_le (S * Real.log (b j)))
  · have hlt : ∑ j ∈ s, S * Real.log (b j) < ∑ j ∈ s, ((⌊S * Real.log (b j)⌋ : ℝ) + 1) :=
      Finset.sum_lt_sum_of_nonempty hs (fun j _ => Int.lt_floor_add_one (S * Real.log (b j)))
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hlt
    exact hlt

end GoldbachCircleToolkit.ExplicitApBoundsAnalytic
