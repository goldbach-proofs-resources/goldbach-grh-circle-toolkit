import Mathlib

/-!
# Smoothstep cutoff and local endpoint integration toolkit

This pure-Mathlib kit packages an explicit Hermite/smoothstep cutoff and a
set of local endpoint estimates that are specialised to the explicit
concentrated-weight argument of the Goldbach project's R2 local endpoint
analysis:

* `hderiv`, `clamp01`, `chiDeriv`, `chi`: a concrete piecewise-quintic cutoff
  supported on `[0.99, 1.26]`, with derivative bounds (`|chiDeriv u| ≤ 75`),
  endpoint values and integral normalizations;
* `hstep`, `hstep_hasDerivAt`: the Hermite smoothstep `3t² - 2t³`;
* `phi`, `q`, `first_segment`, `second_segment` and `wI_deriv_bound`: auxiliary
  comparison inequalities for the weight majorants below;
* `boundary_ideal_const`: integration by parts for a weight `w` with derivative
  `v`, assuming the explicit majorants
  `|w u| ≤ 4u²e^{20(1-u)}` and
  `|v u| ≤ C e^{84(1-u)}(64u⁶³ + 88u⁶⁴)` for `u > 0`;
* `integrated_error_general`: an integrated-error bound for the explicit main
  term `π/24·(Nu)³` and error shape
  `(4/5)K N^{5/2}(1+u)²u^{5/2} + (9/8)K²N²(1+u)⁴u²`.

The cutoff `hderiv`/`clamp01`/`chiDeriv`/`chi` and the smoothstep identities
are generic. The lemmas from `phi` onward are **specialised to the concrete
majorants and main-term normalization of that concentrated local-endpoint
argument**; they are not stated with those constants as parameters. Their
origin and the relation to the Goldbach task are recorded in
`docs/attribution.d/SmoothstepLocalEndpointKit.md`.

Authored for the Goldbach Toolkit contribution; released under Apache-2.0.
-/

open Set MeasureTheory Filter
open scoped Topology

set_option maxRecDepth 10000

namespace GoldbachCircleToolkit.SmoothstepLocalEndpoint

/-! ### Smoothstep derivative, clamping and the Hermite cutoff -/

/-- Smoothstep derivative polynomial. -/
noncomputable def hderiv (t : ℝ) : ℝ := 6 * t - 6 * t ^ 2

@[fun_prop]
lemma hderiv_continuous : Continuous hderiv := by
  unfold hderiv
  fun_prop

/-- Clamp to `[0,1]`. This agrees with `(Set.projIcc 0 1 zero_le_one x : ℝ)`. -/
noncomputable def clamp01 (x : ℝ) : ℝ := max 0 (min 1 x)

@[fun_prop]
lemma clamp01_continuous : Continuous clamp01 := by
  unfold clamp01
  fun_prop

lemma hderiv_abs_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |hderiv t| ≤ 3 / 2 := by
  unfold hderiv
  have h : 6 * t - 6 * t ^ 2 = 6 * t * (1 - t) := by ring
  rw [h, abs_of_nonneg (by nlinarith)]
  nlinarith [sq_nonneg (t - 1 / 2)]

lemma clamp01_mem (x : ℝ) : 0 ≤ clamp01 x ∧ clamp01 x ≤ 1 := by
  unfold clamp01
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

lemma hderiv_clamp_abs_le (x : ℝ) : |hderiv (clamp01 x)| ≤ 3 / 2 := by
  obtain ⟨h0, h1⟩ := clamp01_mem x
  exact hderiv_abs_le h0 h1

/-- Piecewise derivative of the Hermite cutoff, written as a difference of
clamped smoothstep derivatives. -/
noncomputable def chiDeriv (u : ℝ) : ℝ :=
  50 * (hderiv (clamp01 ((u - 99 / 100) / (1 / 50)))
    - hderiv (clamp01 ((126 / 100 - u) / (1 / 50))))

lemma chiDeriv_continuous : Continuous chiDeriv := by
  unfold chiDeriv
  fun_prop

lemma chiDeriv_abs_le (u : ℝ) : |chiDeriv u| ≤ 75 := by
  unfold chiDeriv
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 50)]
  have hleft : ∀ x : ℝ, x ≤ 101 / 100 →
      hderiv (clamp01 ((126 / 100 - x) / (1 / 50))) = 0 := by
    intro x hx
    have harg : (1 : ℝ) ≤ (126 / 100 - x) / (1 / 50) := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1 / 50)]
      linarith
    unfold clamp01
    rw [min_eq_left harg, max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
    unfold hderiv
    norm_num
  have hright : ∀ x : ℝ, 124 / 100 ≤ x →
      hderiv (clamp01 ((x - 99 / 100) / (1 / 50))) = 0 := by
    intro x hx
    have harg : (1 : ℝ) ≤ (x - 99 / 100) / (1 / 50) := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1 / 50)]
      linarith
    unfold clamp01
    rw [min_eq_left harg, max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
    unfold hderiv
    norm_num
  have hbound (x : ℝ) : |hderiv (clamp01 ((x - 99 / 100) / (1 / 50)))
      - hderiv (clamp01 ((126 / 100 - x) / (1 / 50)))| ≤ 3 / 2 := by
    by_cases h : x ≤ 101 / 100
    · rw [hleft x h, sub_zero]
      exact hderiv_clamp_abs_le _
    · have hx : 101 / 100 ≤ x := le_of_not_ge h
      by_cases h2 : 124 / 100 ≤ x
      · rw [hright x h2, zero_sub, abs_neg]
        exact hderiv_clamp_abs_le _
      · have h3 : x ≤ 124 / 100 := le_of_not_ge h2
        have harg1 : (1 : ℝ) ≤ (x - 99 / 100) / (1 / 50) := by
          rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1 / 50)]
          linarith
        have harg2 : (1 : ℝ) ≤ (126 / 100 - x) / (1 / 50) := by
          rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1 / 50)]
          linarith
        have h1 : hderiv (clamp01 ((x - 99 / 100) / (1 / 50))) = 0 := by
          unfold clamp01
          rw [min_eq_left harg1, max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
          unfold hderiv
          norm_num
        have h2' : hderiv (clamp01 ((126 / 100 - x) / (1 / 50))) = 0 := by
          unfold clamp01
          rw [min_eq_left harg2, max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
          unfold hderiv
          norm_num
        rw [h1, h2']
        norm_num
  calc
    _ = 50 * |hderiv (clamp01 ((u - 99 / 100) / (1 / 50)))
        - hderiv (clamp01 ((126 / 100 - u) / (1 / 50)))| := by ring
    _ ≤ 50 * (3 / 2) := mul_le_mul_of_nonneg_left (hbound u) (by norm_num)
    _ = 75 := by norm_num

/-- The Hermite cutoff, defined as the primitive of its derivative. -/
noncomputable def chi (u : ℝ) : ℝ := ∫ t in (0 : ℝ)..u, chiDeriv t

lemma chi_hasDerivAt (u : ℝ) : HasDerivAt chi (chiDeriv u) u := by
  unfold chi
  have hint : IntervalIntegrable chiDeriv volume (0 : ℝ) u :=
    chiDeriv_continuous.intervalIntegrable 0 u
  have hmeas : StronglyMeasurableAtFilter chiDeriv (𝓝 u) :=
    chiDeriv_continuous.stronglyMeasurableAtFilter volume (𝓝 u)
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas
    chiDeriv_continuous.continuousAt

/-! ### Cutoff values, support and endpoint integrals -/

noncomputable def hstep (t : ℝ) : ℝ := 3 * t ^ 2 - 2 * t ^ 3

lemma hstep_hasDerivAt (t : ℝ) : HasDerivAt hstep (hderiv t) t := by
  unfold hstep hderiv
  have h1 : HasDerivAt (fun t : ℝ => 3 * t ^ 2) (3 * (2 * t ^ 1 * 1)) t := by
    simpa using (hasDerivAt_pow 2 t).const_mul 3
  have h2 : HasDerivAt (fun t : ℝ => 2 * t ^ 3) (2 * (3 * t ^ 2 * 1)) t := by
    simpa using (hasDerivAt_pow 3 t).const_mul 2
  convert h1.sub h2 using 1
  ring

lemma chiDeriv_eq_zero_of_le_99 {t : ℝ} (ht : t ≤ 99 / 100) : chiDeriv t = 0 := by
  unfold chiDeriv clamp01 hderiv
  have h1 : (t - 99 / 100) / (1 / 50) ≤ 0 := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1 / 50)]
    nlinarith
  have h2 : (1 : ℝ) ≤ (126 / 100 - t) / (1 / 50) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1 / 50)]
    nlinarith
  have hx1 : (t - 99 / 100) / (1 / 50) ≤ 1 := by linarith
  rw [min_eq_right hx1, max_eq_left h1, min_eq_left h2,
    max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
  norm_num

lemma chiDeriv_eq_zero_of_ge_126 {t : ℝ} (ht : 126 / 100 ≤ t) : chiDeriv t = 0 := by
  unfold chiDeriv clamp01 hderiv
  have h1 : (1 : ℝ) ≤ (t - 99 / 100) / (1 / 50) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1 / 50)]
    nlinarith
  have h2 : (126 / 100 - t) / (1 / 50) ≤ 0 := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1 / 50)]
    nlinarith
  rw [min_eq_left h1, max_eq_right (by norm_num : (0 : ℝ) ≤ 1),
    min_eq_right (by linarith : (126 / 100 - t) / (1 / 50) ≤ 1), max_eq_left h2]
  norm_num

lemma chiDeriv_eq_left {t : ℝ} (ht0 : 99 / 100 ≤ t) (ht1 : t ≤ 101 / 100) :
    chiDeriv t = 50 * hderiv ((t - 99 / 100) / (1 / 50)) := by
  unfold chiDeriv clamp01 hderiv
  have hx0 : 0 ≤ (t - 99 / 100) / (1 / 50) := by
    rw [div_nonneg_iff]
    left
    constructor <;> nlinarith
  have hx1 : (t - 99 / 100) / (1 / 50) ≤ 1 := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1 / 50)]
    nlinarith
  have hy : (1 : ℝ) ≤ (126 / 100 - t) / (1 / 50) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1 / 50)]
    nlinarith
  rw [min_eq_right hx1, max_eq_right hx0, min_eq_left hy,
    max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
  norm_num

lemma chiDeriv_eq_right {t : ℝ} (ht0 : 124 / 100 ≤ t) (ht1 : t ≤ 126 / 100) :
    chiDeriv t = -50 * hderiv ((126 / 100 - t) / (1 / 50)) := by
  unfold chiDeriv clamp01 hderiv
  have hx : (1 : ℝ) ≤ (t - 99 / 100) / (1 / 50) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1 / 50)]
    nlinarith
  have hy0 : 0 ≤ (126 / 100 - t) / (1 / 50) := by
    rw [div_nonneg_iff]
    left
    constructor <;> nlinarith
  have hy1 : (126 / 100 - t) / (1 / 50) ≤ 1 := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1 / 50)]
    nlinarith
  rw [min_eq_left hx, max_eq_right (by norm_num : (0 : ℝ) ≤ 1),
    min_eq_right hy1, max_eq_right hy0]
  ring

lemma chiDeriv_eq_zero_mid {t : ℝ} (ht0 : 101 / 100 ≤ t) (ht1 : t ≤ 124 / 100) :
    chiDeriv t = 0 := by
  unfold chiDeriv clamp01 hderiv
  have hx : (1 : ℝ) ≤ (t - 99 / 100) / (1 / 50) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1 / 50)]
    nlinarith
  have hy : (1 : ℝ) ≤ (126 / 100 - t) / (1 / 50) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1 / 50)]
    nlinarith
  rw [min_eq_left hx, max_eq_right (by norm_num : (0 : ℝ) ≤ 1),
    min_eq_left hy, max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
  norm_num

set_option maxHeartbeats 2000000 in
private lemma hstep_on_left_hasDerivAt {t : ℝ} (ht0 : 99 / 100 ≤ t) (ht1 : t ≤ 101 / 100) :
    HasDerivAt (fun x : ℝ => hstep ((x - 99 / 100) / (1 / 50))) (chiDeriv t) t := by
  have h50 : (1 / (1 / 50 : ℝ)) = 50 := by norm_num
  have hlin : HasDerivAt (fun x : ℝ => (x - 99 / 100) / (1 / 50)) 50 t := by
    have h := ((hasDerivAt_id t).sub_const (99 / 100)).div_const (1 / 50)
    simpa [h50] using h
  have hcomp := (hstep_hasDerivAt ((t - 99 / 100) / (1 / 50))).comp t hlin
  have hval : hderiv (((t - 99 / 100) / (1 / 50))) * 50 = chiDeriv t := by
    rw [chiDeriv_eq_left ht0 ht1]
    ring
  exact hcomp.congr_deriv hval

set_option maxHeartbeats 2000000 in
private lemma hstep_on_right_hasDerivAt {t : ℝ} (ht0 : 124 / 100 ≤ t) (ht1 : t ≤ 126 / 100) :
    HasDerivAt (fun x : ℝ => hstep ((126 / 100 - x) / (1 / 50))) (chiDeriv t) t := by
  have h50 : ((0 : ℝ) - 1) / (1 / 50) = -50 := by norm_num
  have hlin : HasDerivAt (fun x : ℝ => (126 / 100 - x) / (1 / 50)) (-50) t := by
    have h := ((hasDerivAt_const t (126 / 100)).sub (hasDerivAt_id t)).div_const (1 / 50)
    simpa [h50] using h
  have hcomp := (hstep_hasDerivAt ((126 / 100 - t) / (1 / 50))).comp t hlin
  have hval : hderiv (((126 / 100 - t) / (1 / 50))) * (-50) = chiDeriv t := by
    rw [chiDeriv_eq_right ht0 ht1]
    ring
  exact hcomp.congr_deriv hval

private lemma chi_deriv_intervalIntegrable (a b : ℝ) :
    IntervalIntegrable chiDeriv volume a b :=
  chiDeriv_continuous.intervalIntegrable a b

lemma left_integral : (∫ t in (99 / 100 : ℝ)..(101 / 100), chiDeriv t) = 1 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (99 / 100 : ℝ)) (b := (101 / 100))
    (f := fun x : ℝ => hstep ((x - 99 / 100) / (1 / 50)))
    (f' := chiDeriv)
    (by
      intro x hx
      rw [uIcc_of_le (by norm_num : (99 / 100 : ℝ) ≤ 101 / 100)] at hx
      exact hstep_on_left_hasDerivAt hx.1 hx.2)
    (chi_deriv_intervalIntegrable _ _)
  rw [h]
  norm_num [hstep]

lemma right_integral : (∫ t in (124 / 100 : ℝ)..(126 / 100), chiDeriv t) = -1 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (124 / 100 : ℝ)) (b := (126 / 100))
    (f := fun x : ℝ => hstep ((126 / 100 - x) / (1 / 50)))
    (f' := chiDeriv)
    (by
      intro x hx
      rw [uIcc_of_le (by norm_num : (124 / 100 : ℝ) ≤ 126 / 100)] at hx
      exact hstep_on_right_hasDerivAt hx.1 hx.2)
    (chi_deriv_intervalIntegrable _ _)
  rw [h]
  norm_num [hstep]

lemma chi_eq_zero_of_le_99 {u : ℝ} (hu : u ≤ 99 / 100) : chi u = 0 := by
  unfold chi
  apply intervalIntegral.integral_zero_ae
  filter_upwards with t ht
  have htle : t ≤ max (0 : ℝ) u := by
    simpa [Set.uIoc] using ht.2
  exact chiDeriv_eq_zero_of_le_99
    (le_trans htle (max_le (by norm_num) hu))

lemma chi_at_99 : chi (99 / 100) = 0 :=
  chi_eq_zero_of_le_99 le_rfl

lemma chi_at_101 : chi (101 / 100) = 1 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (99 / 100 : ℝ)) (b := (101 / 100)) (f := chi) (f' := chiDeriv)
    (fun x _ => chi_hasDerivAt x) (chi_deriv_intervalIntegrable _ _)
  rw [left_integral] at h
  rw [chi_at_99] at h
  linarith

lemma chi_const_mid {u : ℝ} (h0 : 101 / 100 ≤ u) (h1 : u ≤ 124 / 100) :
    chi u = 1 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (101 / 100 : ℝ)) (b := u) (f := chi) (f' := chiDeriv)
    (fun x _ => chi_hasDerivAt x) (chi_deriv_intervalIntegrable _ _)
  have hzero : (∫ t in (101 / 100 : ℝ)..u, chiDeriv t) = 0 := by
    apply intervalIntegral.integral_zero_ae
    filter_upwards with t ht
    have ht' : t ∈ Set.Ioc (101 / 100 : ℝ) u := by
      simpa [Set.uIoc, min_eq_left h0, max_eq_right h0] using ht
    exact chiDeriv_eq_zero_mid (le_of_lt ht'.1) (le_trans ht'.2 h1)
  rw [hzero] at h
  rw [chi_at_101] at h
  linarith

lemma chi_at_126 : chi (126 / 100) = 0 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (124 / 100 : ℝ)) (b := (126 / 100)) (f := chi) (f' := chiDeriv)
    (fun x _ => chi_hasDerivAt x) (chi_deriv_intervalIntegrable _ _)
  rw [right_integral] at h
  have h124 : chi (124 / 100) = 1 :=
    chi_const_mid (by norm_num : (101 / 100 : ℝ) ≤ 124 / 100) le_rfl
  rw [h124] at h
  linarith

lemma chi_eq_zero_of_ge_126 {u : ℝ} (hu : 126 / 100 ≤ u) : chi u = 0 := by
  unfold chi
  have h := intervalIntegral.integral_add_adjacent_intervals
    (chi_deriv_intervalIntegrable (0 : ℝ) (126 / 100))
    (chi_deriv_intervalIntegrable (126 / 100) u)
  have htail : (∫ t in (126 / 100 : ℝ)..u, chiDeriv t) = 0 := by
    apply intervalIntegral.integral_zero_ae
    filter_upwards with t ht
    have ht' : t ∈ Set.Ioc (126 / 100 : ℝ) u := by
      simpa [Set.uIoc, min_eq_left hu, max_eq_right hu] using ht
    exact chiDeriv_eq_zero_of_ge_126 (le_of_lt ht'.1)
  rw [← h, htail, add_zero]
  simpa [chi] using chi_at_126

lemma chiDeriv_nonneg_left {t : ℝ} (h0 : 99 / 100 ≤ t) (h1 : t ≤ 101 / 100) :
    0 ≤ chiDeriv t := by
  rw [chiDeriv_eq_left h0 h1]
  set s : ℝ := (t - 99 / 100) / (1 / 50)
  have hs0 : 0 ≤ s := by
    rw [show s = (t - 99 / 100) / (1 / 50) from rfl]
    rw [div_nonneg_iff]
    left
    constructor <;> nlinarith
  have hs1 : s ≤ 1 := by
    rw [show s = (t - 99 / 100) / (1 / 50) from rfl]
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1 / 50)]
    nlinarith
  unfold hderiv
  nlinarith [mul_nonneg hs0 (sub_nonneg.mpr hs1)]

lemma chiDeriv_nonpos_right {t : ℝ} (h0 : 124 / 100 ≤ t) (h1 : t ≤ 126 / 100) :
    chiDeriv t ≤ 0 := by
  rw [chiDeriv_eq_right h0 h1]
  set s : ℝ := (126 / 100 - t) / (1 / 50)
  have hs0 : 0 ≤ s := by
    rw [show s = (126 / 100 - t) / (1 / 50) from rfl]
    rw [div_nonneg_iff]
    left
    constructor <;> nlinarith
  have hs1 : s ≤ 1 := by
    rw [show s = (126 / 100 - t) / (1 / 50) from rfl]
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1 / 50)]
    nlinarith
  unfold hderiv
  nlinarith [mul_nonneg hs0 (sub_nonneg.mpr hs1)]

lemma chi_mono_left : MonotoneOn chi (Set.Icc (99 / 100) (101 / 100)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc (99 / 100 : ℝ) (101 / 100))
  · intro x _
    exact (chi_hasDerivAt x).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (chi_hasDerivAt x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(chi_hasDerivAt x).deriv]
    exact chiDeriv_nonneg_left (le_of_lt hx.1) (le_of_lt hx.2)

lemma chi_mono_right_neg :
    MonotoneOn (fun x : ℝ => -chi x) (Set.Icc (124 / 100) (126 / 100)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc (124 / 100 : ℝ) (126 / 100))
  · intro x _
    exact (chi_hasDerivAt x).neg.continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (chi_hasDerivAt x).neg.differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hderiv' : deriv (fun x : ℝ => -chi x) x = -chiDeriv x := by
      simpa using (chi_hasDerivAt x).neg.deriv
    rw [hderiv']
    exact neg_nonneg.mpr (chiDeriv_nonpos_right (le_of_lt hx.1) (le_of_lt hx.2))

lemma chi_antitone_right : AntitoneOn chi (Set.Icc (124 / 100) (126 / 100)) := by
  intro x hx y hy hxy
  have h := chi_mono_right_neg hx hy hxy
  linarith

lemma chi_mem_Icc_left {u : ℝ} (h0 : 99 / 100 ≤ u) (h1 : u ≤ 101 / 100) :
    0 ≤ chi u ∧ chi u ≤ 1 := by
  constructor
  · have h := chi_mono_left
      (show (99 / 100 : ℝ) ∈ Set.Icc (99 / 100) (101 / 100) from ⟨le_rfl, by norm_num⟩)
      (show u ∈ Set.Icc (99 / 100) (101 / 100) from ⟨h0, h1⟩) h0
    rwa [chi_at_99] at h
  · have h := chi_mono_left
      (show u ∈ Set.Icc (99 / 100) (101 / 100) from ⟨h0, h1⟩)
      (show (101 / 100 : ℝ) ∈ Set.Icc (99 / 100) (101 / 100) from ⟨by norm_num, le_rfl⟩) h1
    rwa [chi_at_101] at h

lemma chi_mem_Icc_right {u : ℝ} (h0 : 124 / 100 ≤ u) (h1 : u ≤ 126 / 100) :
    0 ≤ chi u ∧ chi u ≤ 1 := by
  have h124 : chi (124 / 100) = 1 :=
    chi_const_mid (by norm_num : (101 / 100 : ℝ) ≤ 124 / 100) le_rfl
  constructor
  · have h := chi_antitone_right
      (show u ∈ Set.Icc (124 / 100) (126 / 100) from ⟨h0, h1⟩)
      (show (126 / 100 : ℝ) ∈ Set.Icc (124 / 100) (126 / 100) from ⟨by norm_num, le_rfl⟩) h1
    rw [chi_at_126] at h
    linarith
  · have h := chi_antitone_right
      (show (124 / 100 : ℝ) ∈ Set.Icc (124 / 100) (126 / 100) from ⟨le_rfl, by norm_num⟩)
      (show u ∈ Set.Icc (124 / 100) (126 / 100) from ⟨h0, h1⟩) h0
    rw [h124] at h
    linarith

lemma abs_chi_le_one (u : ℝ) : |chi u| ≤ 1 := by
  rw [abs_le]
  constructor
  · by_cases h99 : u ≤ 99 / 100
    · simp [chi_eq_zero_of_le_99 h99]
    · have h0 : 99 / 100 ≤ u := le_of_not_ge h99
      rcases le_or_gt u (101 / 100) with h1 | h1
      · linarith [(chi_mem_Icc_left h0 h1).1]
      · have h1' : 101 / 100 ≤ u := le_of_lt h1
        rcases le_or_gt u (124 / 100) with h2 | h2
        · rw [chi_const_mid h1' h2]
          norm_num
        · have h2' : 124 / 100 ≤ u := le_of_lt h2
          rcases le_or_gt u (126 / 100) with h3 | h3
          · linarith [(chi_mem_Icc_right h2' h3).1]
          · have h3' : 126 / 100 ≤ u := le_of_lt h3
            simp [chi_eq_zero_of_ge_126 h3']
  · by_cases h99 : u ≤ 99 / 100
    · simp [chi_eq_zero_of_le_99 h99]
    · have h0 : 99 / 100 ≤ u := le_of_not_ge h99
      rcases le_or_gt u (101 / 100) with h1 | h1
      · exact (chi_mem_Icc_left h0 h1).2
      · have h1' : 101 / 100 ≤ u := le_of_lt h1
        rcases le_or_gt u (124 / 100) with h2 | h2
        · rw [chi_const_mid h1' h2]
        · have h2' : 124 / 100 ≤ u := le_of_lt h2
          rcases le_or_gt u (126 / 100) with h3 | h3
          · exact (chi_mem_Icc_right h2' h3).2
          · have h3' : 126 / 100 ≤ u := le_of_lt h3
            simp [chi_eq_zero_of_ge_126 h3']

/-! ### Auxiliary weight comparison and segment inequalities -/

noncomputable def phi (u : ℝ) : ℝ := 64 * (u - 1) - 61 * Real.log u
noncomputable def q (u : ℝ) : ℝ := Real.exp (64 * (u - 1)) / u ^ 61

lemma phi_hasDerivAt {u : ℝ} (hu : 0 < u) :
    HasDerivAt phi (64 - 61 / u) u := by
  unfold phi
  have h1 : HasDerivAt (fun x : ℝ => 64 * (x - 1)) 64 u := by
    have h := ((hasDerivAt_id u).sub_const (1 : ℝ)).const_mul (64 : ℝ)
    simpa using h
  have h2 : HasDerivAt (fun x : ℝ => 61 * Real.log x) (61 / u) u := by
    have h := (Real.hasDerivAt_log hu.ne').const_mul (61 : ℝ)
    simpa [div_eq_mul_inv] using h
  have h := h1.sub h2
  convert h using 1

lemma phi_mono : MonotoneOn phi (Set.Icc (1 : ℝ) (126 / 100)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc (1 : ℝ) (126 / 100))
  · intro x hx
    exact (phi_hasDerivAt (by linarith [hx.1])).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hxpos : 0 < x := by linarith [hx.1]
    exact (phi_hasDerivAt hxpos).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hxpos : 0 < x := by linarith [hx.1]
    rw [(phi_hasDerivAt hxpos).deriv]
    have hx1 : (1 : ℝ) ≤ x := le_of_lt hx.1
    have hdiv : 61 / x ≤ 61 := by
      rw [div_le_iff₀ hxpos]
      nlinarith
    linarith

lemma q_eq_exp_phi {u : ℝ} (hu : 0 < u) : q u = Real.exp (phi u) := by
  unfold q phi
  rw [Real.exp_sub]
  have hlog : Real.exp (61 * Real.log u) = u ^ 61 := by
    have hlogeq : 61 * Real.log u = Real.log (u ^ 61) := by
      rw [Real.log_pow]
      ring
    rw [hlogeq, Real.exp_log (pow_pos hu 61)]
  rw [hlog]

lemma q_mono : MonotoneOn q (Set.Icc (1 : ℝ) (126 / 100)) := by
  intro x hx y hy hxy
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
  have hypos : 0 < y := lt_of_lt_of_le zero_lt_one hy.1
  rw [q_eq_exp_phi hxpos, q_eq_exp_phi hypos]
  exact Real.exp_le_exp.mpr (phi_mono hx hy hxy)

lemma q_endpoint_le30 : q (126 / 100) ≤ 30 := by
  unfold q
  have hpos : (0 : ℝ) < 126 / 100 := by norm_num
  have hexp : Real.exp (64 * (126 / 100 - 1)) ≤ 30000000 := by
    have hle : (64 : ℝ) * (126 / 100 - 1) ≤ 17 := by norm_num
    have h1 : Real.exp (64 * (126 / 100 - 1)) ≤ Real.exp 17 :=
      Real.exp_le_exp.mpr hle
    have he : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    have hpow : (Real.exp 1) ^ 17 ≤ (2.72 : ℝ) ^ 17 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le he.le 17
    have hval : (2.72 : ℝ) ^ 17 ≤ 30000000 := by norm_num
    have heq : Real.exp 17 = (Real.exp 1) ^ 17 := by
      simp
    exact h1.trans (heq.trans_le (hpow.trans hval))
  have hden : (1000000 : ℝ) ≤ (126 / 100) ^ 61 := by norm_num
  rw [div_le_iff₀ (pow_pos hpos 61)]
  nlinarith

lemma first_segment {u : ℝ} (h0 : 99 / 100 ≤ u) (h1 : u ≤ 1) :
    300 * u ^ 2 * Real.exp (64 * (u - 1))
      ≤ 63 * u ^ 63 * (64 + 88 * u) := by
  have hu0 : 0 ≤ u := by linarith
  have hexp : Real.exp (64 * (u - 1)) ≤ 1 := by
    have h := Real.exp_le_exp.mpr (show 64 * (u - 1) ≤ 0 by nlinarith)
    simpa using h
  have hpow : (99 / 100 : ℝ) ^ 63 ≤ u ^ 63 :=
    pow_le_pow_left₀ (by norm_num) h0 63
  have hbase : (1 / 3 : ℝ) ≤ (99 / 100 : ℝ) ^ 63 := by norm_num
  have hden : (50 : ℝ) ≤ u ^ 63 * (64 + 88 * u) := by
    have h63 : (1 / 3 : ℝ) ≤ u ^ 63 := hbase.trans hpow
    have hfac : (150 : ℝ) ≤ 64 + 88 * u := by nlinarith
    nlinarith [mul_le_mul h63 hfac (by norm_num) (by positivity : (0 : ℝ) ≤ u ^ 63)]
  have hu2 : u ^ 2 ≤ 1 := by nlinarith
  have hlhs : 300 * u ^ 2 * Real.exp (64 * (u - 1)) ≤ 300 := by
    have h := mul_le_mul hu2 hexp (Real.exp_pos _).le (by norm_num : (0 : ℝ) ≤ 1)
    nlinarith
  have hrhs : (300 : ℝ) ≤ 63 * (u ^ 63 * (64 + 88 * u)) := by
    nlinarith
  calc
    _ ≤ 300 := hlhs
    _ ≤ 63 * (u ^ 63 * (64 + 88 * u)) := hrhs
    _ = _ := by ring

lemma second_segment {u : ℝ} (h0 : 1 ≤ u) (h1 : u ≤ 126 / 100) :
    300 * u ^ 2 * Real.exp (64 * (u - 1))
      ≤ 63 * u ^ 63 * (64 + 88 * u) := by
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one h0
  have hq30 : q u ≤ 30 := by
    have hqmono := q_mono (show u ∈ Set.Icc (1 : ℝ) (126 / 100) from ⟨h0, h1⟩)
      (show (126 / 100 : ℝ) ∈ Set.Icc (1 : ℝ) (126 / 100) from ⟨by norm_num, le_rfl⟩) h1
    exact hqmono.trans q_endpoint_le30
  have hexp : Real.exp (64 * (u - 1)) ≤ 30 * u ^ 61 := by
    have := (div_le_iff₀ (pow_pos hu0 61)).mp hq30
    simpa [q] using this
  have hlhs : 300 * u ^ 2 * Real.exp (64 * (u - 1)) ≤ 9000 * u ^ 63 := by
    have h := mul_le_mul_of_nonneg_left hexp (by positivity : (0 : ℝ) ≤ 300 * u ^ 2)
    have hpow : u ^ 2 * u ^ 61 = u ^ 63 := by
      rw [← pow_add]
    nlinarith [sq_nonneg u]
  have hcoef : (9000 : ℝ) ≤ 63 * (64 + 88 * u) := by nlinarith
  have hrhs : 9000 * u ^ 63 ≤ 63 * u ^ 63 * (64 + 88 * u) := by
    have h := mul_le_mul_of_nonneg_right hcoef (pow_nonneg hu0.le 63)
    nlinarith
  exact hlhs.trans hrhs

/-- Conditional local-weight derivative bound: if `w` and its derivative obey the
concentrated weight bounds, then `w * chi` has derivative bounded by `64 B`. -/
lemma wI_deriv_bound (w w' : ℝ → ℝ) (u : ℝ) (hu : 0 < u)
    (hchi : |chi u| ≤ 1) (hchi' : |chiDeriv u| ≤ 75)
    (hw : |w u| ≤ 4 * u ^ 2 * Real.exp (20 * (1 - u)))
    (hw' : |w' u| ≤ Real.exp (84 * (1 - u)) * (64 * u ^ 63 + 88 * u ^ 64))
    (hsupp : u ∈ Set.Icc (99 / 100 : ℝ) (126 / 100)) :
    |w' u * chi u + w u * chiDeriv u|
      ≤ 64 * (Real.exp (84 * (1 - u)) * (64 * u ^ 63 + 88 * u ^ 64)) := by
  set B := Real.exp (84 * (1 - u)) * (64 * u ^ 63 + 88 * u ^ 64)
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hwB : |w' u| ≤ B := by dsimp [B]; exact hw'
  have term1 : |w' u * chi u| ≤ B := by
    rw [abs_mul]
    calc
      |w' u| * |chi u| ≤ B * 1 := mul_le_mul hwB hchi (abs_nonneg _) hB0
      _ = B := by ring
  have term2 : |w u * chiDeriv u| ≤ 63 * B := by
    rw [abs_mul]
    have h75 : |w u| * |chiDeriv u| ≤ |w u| * 75 := by
      gcongr
    have hww : |w u| * 75 ≤ 300 * u ^ 2 * Real.exp (20 * (1 - u)) := by
      nlinarith [hw]
    have hseg : 300 * u ^ 2 * Real.exp (20 * (1 - u)) ≤ 63 * B := by
      have hu0 : 0 ≤ u := le_of_lt hu
      have hpow : u ^ 2 * Real.exp (20 * (1 - u)) = u ^ 2 * Real.exp (20 * (1 - u)) := rfl
      -- reduce to exp(64(u-1)) via exp(20(1-u)) = exp(64(u-1)) * exp(84(1-u))
      have hexp_eq : Real.exp (20 * (1 - u)) = Real.exp (64 * (u - 1)) * Real.exp (84 * (1 - u)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hexp_eq]
      dsimp [B]
      have hu' : 99 / 100 ≤ u := hsupp.1
      have hseg' : 300 * u ^ 2 * Real.exp (64 * (u - 1))
          ≤ 63 * u ^ 63 * (64 + 88 * u) := by
        by_cases hle : u ≤ 1
        · exact first_segment hu' hle
        · exact second_segment (le_of_not_ge hle) hsupp.2
      calc
        300 * u ^ 2 * (Real.exp (64 * (u - 1)) * Real.exp (84 * (1 - u)))
            = (300 * u ^ 2 * Real.exp (64 * (u - 1))) * Real.exp (84 * (1 - u)) := by ring
        _ ≤ (63 * u ^ 63 * (64 + 88 * u)) * Real.exp (84 * (1 - u)) :=
          mul_le_mul_of_nonneg_right hseg' (Real.exp_pos _).le
        _ = 63 * (Real.exp (84 * (1 - u)) * (64 * u ^ 63 + 88 * u ^ 64)) := by
          rw [pow_succ]
          ring
    exact (h75.trans hww).trans hseg
  have hsum : |w' u * chi u + w u * chiDeriv u| ≤ B + 63 * B := by
    have h1 := abs_le.mp term1
    have h2 := abs_le.mp term2
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hB : B + 63 * B = 64 * B := by ring
  exact hsum.trans_eq hB

/-! ### Integration by parts and general integrated-error bounds -/

private theorem expo_integrable84 (k : ℕ) :
    IntegrableOn (fun u : ℝ => u ^ k * Real.exp (84 * (1 - u))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow
    (p := (1 : ℝ)) (s := (k : ℝ)) (b := (84 : ℝ))
    (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by norm_num) (by norm_num)
  have hi : IntegrableOn (fun u : ℝ => u ^ k * Real.exp (-(84 * u))) (Ioi 0) := by
    simpa only [Real.rpow_one, Real.rpow_natCast, neg_mul] using h
  have heq : (fun u : ℝ => u ^ k * Real.exp (84 * (1 - u))) =
      fun u : ℝ => Real.exp 84 * (u ^ k * Real.exp (-(84 * u))) := by
    funext u
    rw [show 84 * (1 - u) = 84 + (-(84 * u)) by ring, Real.exp_add]
    ring
  rw [heq]
  exact hi.const_mul (Real.exp 84)

private theorem integrate_dominated {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : IntegrableOn g (Ioi (0 : ℝ))) (h : ∀ u > 0, |f u| ≤ g u) :
    IntegrableOn f (Ioi (0 : ℝ)) := by
  apply hg.mono' hf.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  simpa [Real.norm_eq_abs] using h u hu

/-- Integration-by-parts identity for the concentrated weight, with an arbitrary
constant `C` in the derivative majorant. -/
theorem boundary_ideal_const (w v : ℝ → ℝ) (C : ℝ)
    (hw' : ∀ u, HasDerivAt w (v u) u) (hcv : Continuous v)
    (hw : ∀ u > 0, |w u| ≤ 4 * u ^ 2 * Real.exp (20 * (1 - u)))
    (hv : ∀ u > 0, |v u| ≤ C * Real.exp (84 * (1 - u)) * (64 * u ^ 63 + 88 * u ^ 64)) :
    IntegrableOn (fun u => u ^ 3 * (-v u)) (Ioi (0 : ℝ)) ∧
      (∫ u in Ioi (0 : ℝ), u ^ 3 * (-v u)) =
        3 * (∫ u in Ioi (0 : ℝ), u ^ 2 * w u) := by
  have hcw : Continuous w :=
    continuous_iff_continuousAt.mpr (fun u => (hw' u).continuousAt)
  have hi₁ : IntegrableOn (fun u => 3 * u ^ 2 * w u) (Ioi (0 : ℝ)) := by
    apply integrate_dominated (g := fun u => 12 * (u ^ 4 * Real.exp (20 * (1 - u))))
      (by
        have h3 : Continuous (fun u : ℝ => 3 * u ^ 2) := by fun_prop
        exact h3.mul hcw)
      (by
        have hbase : IntegrableOn (fun u : ℝ => u ^ 4 * Real.exp (20 * (1 - u))) (Ioi 0) := by
          have h := integrableOn_rpow_mul_exp_neg_mul_rpow
            (p := (1 : ℝ)) (s := (4 : ℝ)) (b := (20 : ℝ))
            (by norm_num) (by norm_num) (by norm_num)
          have hi' : IntegrableOn (fun u : ℝ => u ^ (4 : ℝ) * Real.exp (-(20 * u))) (Ioi 0) := by
            simpa only [Real.rpow_one, neg_mul] using h
          have hi : IntegrableOn (fun u : ℝ => u ^ 4 * Real.exp (-(20 * u))) (Ioi 0) := by
            convert hi' using 1
            funext u
            exact congrArg (fun z : ℝ => z * Real.exp (-(20 * u)))
              (Real.rpow_natCast (x := u) (n := 4)).symm
          have heq : (fun u : ℝ => u ^ 4 * Real.exp (20 * (1 - u))) =
              fun u : ℝ => Real.exp 20 * (u ^ 4 * Real.exp (-(20 * u))) := by
            funext u
            rw [show 20 * (1 - u) = 20 + (-(20 * u)) by ring, Real.exp_add]
            ring
          rw [heq]
          exact hi.const_mul (Real.exp 20)
        have h12 := hbase.const_mul (12 : ℝ)
        simpa only [IntegrableOn, mul_assoc] using h12)
    intro u hu
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 * u ^ 2)]
    calc
      _ ≤ 3 * u ^ 2 * (4 * u ^ 2 * Real.exp (20 * (1 - u))) :=
        mul_le_mul_of_nonneg_left (hw _ hu) (by positivity)
      _ = _ := by ring
  have hi₂ : IntegrableOn (fun u => u ^ 3 * v u) (Ioi (0 : ℝ)) := by
    apply integrate_dominated
      (g := fun u : ℝ => C * 64 * (u ^ 66 * Real.exp (84 * (1 - u))) +
        C * 88 * (u ^ 67 * Real.exp (84 * (1 - u))))
      ((continuous_id.pow 3).mul hcv)
      (by
        have h := (((expo_integrable84 66).const_mul (C * 64)).add
          ((expo_integrable84 67).const_mul (C * 88)))
        have h' : Integrable (fun u : ℝ => C * 64 * (u ^ 66 * Real.exp (84 * (1 - u))) +
            C * 88 * (u ^ 67 * Real.exp (84 * (1 - u)))) (volume.restrict (Ioi 0)) := by
          convert h using 1
        exact h')
    intro u hu
    change |u ^ 3 * v u| ≤ C * 64 * (u ^ 66 * Real.exp (84 * (1 - u))) +
      C * 88 * (u ^ 67 * Real.exp (84 * (1 - u)))
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ u ^ 3)]
    calc
      _ ≤ u ^ 3 * (C * Real.exp (84 * (1 - u)) * (64 * u ^ 63 + 88 * u ^ 64)) :=
        mul_le_mul_of_nonneg_left (hv _ hu) (by positivity : 0 ≤ u ^ 3)
      _ = _ := by
        have h66 : u ^ 66 = u ^ 3 * u ^ 63 := by rw [← pow_add]
        have h67 : u ^ 67 = u ^ 3 * u ^ 64 := by rw [← pow_add]
        rw [h66, h67]
        ring
  have hzero : Tendsto (fun u => u ^ 3 * w u) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have c : Continuous (fun u : ℝ => u ^ 3 * w u) := by fun_prop
    simpa using (c.tendsto 0).mono_left nhdsWithin_le_nhds
  have hinfty : Tendsto (fun u => u ^ 3 * w u) atTop (𝓝 0) := by
    have he : Tendsto (fun u : ℝ => u ^ 5 * Real.exp (-(20 * u))) atTop (𝓝 0) := by
      have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((5 : ℕ) : ℝ) 20 (by norm_num)
      simpa only [Real.rpow_natCast, neg_mul] using ht
    have ht : Tendsto (fun u : ℝ => 4 * u ^ 5 * Real.exp (20 * (1 - u))) atTop (𝓝 0) := by
      convert (tendsto_const_nhds (x := (4 * Real.exp 20 : ℝ))).mul he using 1
      · ext u
        rw [show 20 * (1 - u) = 20 + (-(20 * u)) by ring, Real.exp_add]
        ring
      · simp
    apply squeeze_zero_norm' _ ht
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ u ^ 3)]
    calc
      _ ≤ u ^ 3 * (4 * u ^ 2 * Real.exp (20 * (1 - u))) :=
        mul_le_mul_of_nonneg_left (hw _ hu) (by positivity)
      _ = _ := by ring
  have hh := integral_Ioi_mul_deriv_eq_deriv_mul
    (u := fun u : ℝ => u ^ 3) (u' := fun u : ℝ => 3 * u ^ 2) (v := w) (v' := v)
    (a := (0 : ℝ)) (a' := (0 : ℝ)) (b' := (0 : ℝ))
    (fun u _ => by simpa using (hasDerivAt_pow 3 u)) (fun u _ => hw' u)
    hi₂ hi₁ hzero hinfty
  constructor
  · simp_rw [mul_neg]
    change IntegrableOn (-(fun u : ℝ => u ^ 3 * v u)) (Ioi 0)
    exact hi₂.neg
  · simp_rw [mul_neg]
    rw [integral_neg, hh, sub_self, zero_sub, neg_neg]
    have hc : (∫ u in Ioi (0 : ℝ), 3 * u ^ 2 * w u) =
        3 * (∫ u in Ioi (0 : ℝ), u ^ 2 * w u) := by
      simp_rw [mul_assoc, integral_const_mul]
    exact hc

/-- General integrated-error bound with arbitrary moment constants. -/
theorem integrated_error_general (G v : ℝ → ℝ) (K N M1 M2 : ℝ)
    (hK : 0 ≤ K) (hN : 1 ≤ N)
    (hG : ∀ u > 0, |G (N * u) - Real.pi / 24 * (N * u) ^ 3| ≤
      ((4 / 5) * K * N ^ (5 / 2 : ℝ)) * ((1 + u) ^ 2 * u ^ (5 / 2 : ℝ)) +
      ((9 / 8) * K ^ 2 * N ^ 2) * ((1 + u) ^ 4 * u ^ 2))
    (hiG : IntegrableOn (fun u => G (N * u) * (-v u)) (Ioi (0 : ℝ)))
    (hiv : IntegrableOn (fun u => u ^ 3 * (-v u)) (Ioi (0 : ℝ)))
    (hi1 : IntegrableOn (fun u => (1 + u) ^ 2 * u ^ (5 / 2 : ℝ) * |v u|) (Ioi (0 : ℝ)))
    (hi2 : IntegrableOn (fun u => (1 + u) ^ 4 * u ^ 2 * |v u|) (Ioi (0 : ℝ)))
    (hm1 : (∫ u in Ioi (0 : ℝ), (1 + u) ^ 2 * u ^ (5 / 2 : ℝ) * |v u|) ≤ M1)
    (hm2 : (∫ u in Ioi (0 : ℝ), (1 + u) ^ 4 * u ^ 2 * |v u|) ≤ M2) :
    |(∫ u in Ioi (0 : ℝ), G (N * u) * (-v u)) -
      (Real.pi / 24 * N ^ 3) * (∫ u in Ioi (0 : ℝ), u ^ 3 * (-v u))| ≤
      (4 / 5) * K * N ^ (5 / 2 : ℝ) * M1 +
      (9 / 8) * K ^ 2 * N ^ 2 * M2 := by
  let A := (4 / 5) * K * N ^ (5 / 2 : ℝ)
  let B := (9 / 8) * K ^ 2 * N ^ 2
  let P := fun u : ℝ => (1 + u) ^ 2 * u ^ (5 / 2 : ℝ) * |v u|
  let Q := fun u : ℝ => (1 + u) ^ 4 * u ^ 2 * |v u|
  let E := fun u : ℝ => G (N * u) * (-v u) - (Real.pi / 24 * N ^ 3) * (u ^ 3 * (-v u))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hE : IntegrableOn E (Ioi (0 : ℝ)) := hiG.sub (hiv.const_mul (Real.pi / 24 * N ^ 3))
  have hPt : ∀ u ∈ Ioi (0 : ℝ), |E u| ≤ A * P u + B * Q u := by
    intro u hu
    have hu' : 0 < u := hu
    change |G (N * u) * (-v u) - (Real.pi / 24 * N ^ 3) * (u ^ 3 * (-v u))| ≤ A * P u + B * Q u
    rw [show G (N * u) * (-v u) - (Real.pi / 24 * N ^ 3) * (u ^ 3 * (-v u)) =
        (G (N * u) - Real.pi / 24 * (N * u) ^ 3) * (-v u) by ring, abs_mul, abs_neg]
    calc
      _ ≤ (A * ((1 + u) ^ 2 * u ^ (5 / 2 : ℝ)) + B * ((1 + u) ^ 4 * u ^ 2)) * |v u| :=
        mul_le_mul_of_nonneg_right (hG u hu') (abs_nonneg _)
      _ = A * P u + B * Q u := by dsimp [P, Q]; ring
  have hcompare := setIntegral_mono_on hE.abs
    ((hi1.const_mul A).add (hi2.const_mul B)) measurableSet_Ioi hPt
  calc
    _ = |∫ u in Ioi (0 : ℝ), E u| := by
      rw [show (∫ u in Ioi (0 : ℝ), E u) =
          (∫ u in Ioi (0 : ℝ), G (N * u) * (-v u)) -
          (Real.pi / 24 * N ^ 3) * (∫ u in Ioi (0 : ℝ), u ^ 3 * (-v u)) by
        unfold E
        rw [integral_sub hiG (hiv.const_mul (Real.pi / 24 * N ^ 3)), integral_const_mul]]
    _ ≤ ∫ u in Ioi (0 : ℝ), |E u| := abs_integral_le_integral_abs
    _ ≤ ∫ u in Ioi (0 : ℝ), A * P u + B * Q u := hcompare
    _ = A * (∫ u in Ioi (0 : ℝ), P u) + B * (∫ u in Ioi (0 : ℝ), Q u) := by
      rw [integral_add (hi1.const_mul A) (hi2.const_mul B), integral_const_mul, integral_const_mul]
    _ ≤ A * M1 + B * M2 := by
      exact add_le_add (mul_le_mul_of_nonneg_left hm1 hA)
        (mul_le_mul_of_nonneg_left hm2 hB)

end GoldbachCircleToolkit.SmoothstepLocalEndpoint
