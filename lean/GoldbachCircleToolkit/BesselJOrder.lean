import GoldbachCircleToolkit.KuznetsovBesselTransformsKit
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The Bessel J order derivative and the Maass J kernel at zero

The regularized series is locally uniformly convergent in the order near
zero. Its derivative determines the removable value of the normalized
Maass kernel at spectral parameter zero.
-/

public section

open Complex Set Filter
open scoped Topology

namespace GoldbachCircleToolkit.BesselJ

set_option maxHeartbeats 450000 in
/-- At any nonzero argument, the Bessel function is complex differentiable in
its order at zero. -/
theorem differentiableAt_besselJ_order_zero {z : ℂ} (hz : z ≠ 0) :
    DifferentiableAt ℂ (fun ν : ℂ ↦ besselJ ν z) 0 := by
  let w : ℂ := -(z / 2) ^ 2
  let F (n : ℕ) (ν : ℂ) : ℂ :=
    w ^ n * (n.factorial : ℂ)⁻¹ * (Gamma (ν + 1 + n))⁻¹
  let U := Metric.ball (0 : ℂ) (1 / 2)
  let K := Metric.closedBall (0 : ℂ) (1 / 2)
  have hΓ (a : ℂ) :
      Differentiable ℂ (fun ν : ℂ ↦ (Gamma (ν + a))⁻¹) :=
    differentiable_one_div_Gamma.comp (differentiable_id.add_const a)
  have hF (n : ℕ) : Differentiable ℂ (F n) := by
    have h := (hΓ (1 + (n : ℂ))).const_mul (w ^ n * (n.factorial : ℂ)⁻¹)
    simpa only [F, add_assoc] using h
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : ℂ) (1 / 2)).bddAbove_image
    (((hΓ 1).continuous.norm).add ((hΓ 2).continuous.norm)).continuousOn)
  have hb (ν : ℂ) (hν : ν ∈ U) :
      ‖(Gamma (ν + 1))⁻¹‖ + ‖(Gamma (ν + 2))⁻¹‖ ≤ C :=
    hC (mem_image_of_mem _ (show ν ∈ K from Metric.ball_subset_closedBall hν))
  have hU0 : (0 : ℂ) ∈ U := Metric.mem_ball_self (by norm_num)
  have hC0 : 0 ≤ C := le_trans (by positivity) (hb 0 hU0)
  have hbound (n : ℕ) (ν : ℂ) (hν : ν ∈ U) : ‖(Gamma (ν + 1 + n))⁻¹‖ ≤ C := by
    cases n with
    | zero =>
      simpa only [Nat.cast_zero, add_zero] using
        (le_add_of_nonneg_right (norm_nonneg _)).trans (hb ν hν)
    | succ n =>
      have hν' : ‖ν‖ < 1 / 2 := by
        simpa [U, Metric.mem_ball, dist_eq_norm] using hν
      have hνre : -‖ν‖ ≤ ν.re := by
        have h : -ν.re ≤ ‖ν‖ := by simpa using (re_le_norm (-ν))
        linarith
      have hs : 1 ≤ (ν + 2).re := by simp; linarith
      have hle := norm_Gamma_le_norm_Gamma_add_of_one_le_re hs n
      have hpos : 0 < ‖Gamma (ν + 2)‖ :=
        norm_pos_iff.mpr (Gamma_ne_zero_of_re_pos (by linarith))
      have hh : ‖(Gamma (ν + 2 + (n : ℂ)))⁻¹‖ ≤ ‖(Gamma (ν + 2))⁻¹‖ := by
        simp only [norm_inv]
        exact inv_anti₀ hpos hle
      rw [Nat.cast_succ, show ν + 1 + ((n : ℂ) + 1) = ν + 2 + n by ring]
      exact hh.trans ((le_add_of_nonneg_left (norm_nonneg _)).trans (hb ν hν))
  have hexp : Summable (fun n : ℕ ↦ ‖w‖ ^ n / n.factorial) := by
    exact (NormedSpace.expSeries_div_hasSum_exp ‖w‖).summable
  have hsum := Complex.differentiableOn_tsum_of_summable_norm
    (hexp.mul_right C) (fun n ↦ (hF n).differentiableOn) Metric.isOpen_ball
    (show ∀ n (ν : ℂ), ν ∈ U → ‖F n ν‖ ≤ (‖w‖ ^ n / n.factorial) * C from
      fun n ν hν ↦ by
        simp only [F, norm_mul, norm_pow, norm_inv, Complex.norm_natCast, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (by simpa only [norm_inv] using hbound n ν hν)
          (by positivity))
  have hseries (ν : ℂ) :
      besselJ ν z = (z / 2) ^ ν * ∑' n, F n ν := by
    simp only [besselJ_def]
    apply congrArg ((z / 2) ^ ν * ·)
    unfold regularizedHGFun regularizedHGFunSeries
    rw [← FormalMultilinearSeries.ofScalarsSum, FormalMultilinearSeries.ofScalarsSum_eq_tsum]
    simp [F, w, regularizedHGFunCoeff, div_eq_mul_inv, smul_eq_mul, add_comm ν 1,
      mul_assoc, mul_left_comm, mul_comm]
  have hp : DifferentiableAt ℂ (fun ν : ℂ ↦ (z / 2) ^ ν) 0 := by
    have hz2 : z / 2 ≠ 0 := div_ne_zero hz (by norm_num)
    exact differentiableAt_id.const_cpow (Or.inl hz2)
  simp only [hseries]
  exact hp.mul (hsum.differentiableAt (Metric.isOpen_ball.mem_nhds hU0))

end GoldbachCircleToolkit.BesselJ

namespace GoldbachCircleToolkit.KuznetsovBesselTransforms

private theorem hasDerivAt_comp_ofReal_mul {F : ℂ → ℂ} {d : ℂ} (hF : HasDerivAt F d 0)
    (c : ℂ) : HasDerivAt (fun r : ℝ ↦ F (c * (r : ℂ))) (d * c) 0 := by
  have hlin : HasDerivAt (fun ν : ℂ ↦ c * ν) c 0 := by
    simpa only [mul_one] using (hasDerivAt_id' (0 : ℂ)).const_mul c
  have hF' : HasDerivAt F d (c * (0 : ℂ)) := by simpa using hF
  have hc : HasDerivAt (fun ν : ℂ ↦ F (c * ν)) (d * c) 0 := hF'.comp 0 hlin
  have hc' : HasDerivAt (fun ν : ℂ ↦ F (c * ν)) (d * c) ((0 : ℝ) : ℂ) := by simpa using hc
  exact hc'.comp_ofReal

private theorem hasDerivAt_ofReal_sinh_pi :
    HasDerivAt (fun r : ℝ ↦ (Real.sinh (Real.pi * r) : ℂ)) (Real.pi : ℂ) 0 := by
  have h := ((hasDerivAt_id' (0 : ℝ)).const_mul Real.pi).sinh.ofReal_comp
  simpa using h

private theorem tendsto_div_of_hasDerivAt_zero {u : ℝ → ℂ} {d : ℂ}
    (hu : HasDerivAt u d 0) (hu0 : u 0 = 0) :
    Tendsto (fun r : ℝ ↦ u r / (r : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝 d) := by
  have heq : slope u 0 = fun r : ℝ ↦ u r / (r : ℂ) := by
    funext r
    rw [slope_def_module, sub_zero, hu0, sub_zero, real_smul, ofReal_inv, div_eq_mul_inv, mul_comm]
  exact heq ▸ hu.tendsto_slope

private theorem tendsto_normalized_quotient {f g : ℝ → ℂ} {df dg : ℂ}
    (hf : HasDerivAt f df 0) (hf0 : f 0 = 0)
    (hg : HasDerivAt g dg 0) (hg0 : g 0 = 0) (hdg : dg ≠ 0) :
    Tendsto (fun r : ℝ ↦ dg * ((f r / (r : ℂ)) / (g r / (r : ℂ)))) (𝓝[≠] (0 : ℝ)) (𝓝 df) := by
  have h := (tendsto_div_of_hasDerivAt_zero hf hf0).div
    (tendsto_div_of_hasDerivAt_zero hg hg0) hdg
  have h2 : Tendsto (fun r : ℝ ↦ dg * ((f r / (r : ℂ)) / (g r / (r : ℂ)))) (𝓝[≠] (0 : ℝ))
      (𝓝 (dg * (df / dg))) := (tendsto_const_nhds (x := dg)).mul h
  rwa [mul_div_cancel₀ df hdg] at h2

private theorem normalized_quotient_eq {f g : ℝ → ℂ} {dg : ℂ} {r : ℝ}
    (hr : r ≠ 0) (hgr : g r ≠ 0) :
    dg * ((f r / (r : ℂ)) / (g r / (r : ℂ))) = dg / g r * f r := by
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  field_simp

set_option maxHeartbeats 450000 in
/-- At spectral parameter zero the normalized Bessel difference has limit
twice the Bessel order derivative. This is the kernel before multiplication
by the test function and the logarithmic integration weight. -/
theorem tendsto_maassJ_normalized_difference_zero {x : ℝ} (hx : 0 < x) :
    Tendsto (fun r : ℝ ↦
      ((Real.pi / Real.sinh (Real.pi * r) : ℝ) : ℂ) *
        ((besselJ (2 * I * (r : ℂ)) (x : ℂ) -
          besselJ (-2 * I * (r : ℂ)) (x : ℂ)) * (2 * I)⁻¹))
      (𝓝[≠] (0 : ℝ)) (𝓝 (2 * deriv (fun ν : ℂ ↦ besselJ ν (x : ℂ)) 0)) := by
  let J : ℂ → ℂ := fun ν ↦ besselJ ν (x : ℂ)
  let D : ℂ := deriv J 0
  let f : ℝ → ℂ := fun r ↦ (J (2 * I * (r : ℂ)) - J (-2 * I * (r : ℂ))) * (2 * I)⁻¹
  let g : ℝ → ℂ := fun r ↦ (Real.sinh (Real.pi * r) : ℂ)
  have hJ : HasDerivAt J D 0 :=
    (BesselJ.differentiableAt_besselJ_order_zero
      (Complex.ofReal_ne_zero.mpr hx.ne')).hasDerivAt
  have hA : (2 : ℂ) * I ≠ 0 := mul_ne_zero (by norm_num) I_ne_zero
  have hf : HasDerivAt f (2 * D) 0 := by
    refine (((hasDerivAt_comp_ofReal_mul hJ (2 * I)).sub
      (hasDerivAt_comp_ofReal_mul hJ (-2 * I))).mul_const (2 * I)⁻¹).congr_deriv ?_
    calc ((D * (2 * I) - D * (-2 * I)) * (2 * I)⁻¹)
        = 2 * D * (2 * I) * (2 * I)⁻¹ := by ring
      _ = 2 * D := by rw [mul_assoc, mul_inv_cancel₀ hA, mul_one]
  have hf0 : f 0 = 0 := by simp [f]
  have hg : HasDerivAt g (Real.pi : ℂ) 0 := hasDerivAt_ofReal_sinh_pi
  have hg0 : g 0 = 0 := by simp [g]
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  refine (tendsto_normalized_quotient hf hf0 hg hg0 hπ).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr0 : r ≠ 0 := hr
  have hgr : g r ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (fun h' ↦ (mul_ne_zero Real.pi_ne_zero hr0) (Real.sinh_eq_zero.mp h'))
  rw [normalized_quotient_eq hr0 hgr, ofReal_div]

end GoldbachCircleToolkit.KuznetsovBesselTransforms
