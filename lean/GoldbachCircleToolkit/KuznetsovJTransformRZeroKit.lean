import GoldbachCircleToolkit.BesselJOrder
import GoldbachCircleToolkit.KuznetsovBesselTransformsKit

/-!
# The windowed Maass `J` transform at spectral parameter zero

Deshouillers--Iwaniec, *Kloosterman sums and Fourier coefficients of cusp forms*,
Invent. Math. **70** (1982), 219--288.  The upstream module
`KuznetsovBesselTransformsKit` defines the three Bessel transforms that its own
docstring attributes to (1.21)--(1.23) of that paper; this file works with the
windowed form of the second one.

`BesselJOrder` proves the pointwise removable value of the normalized Maass `J`
kernel at spectral parameter zero: for `0 < x`,

```text
(pi / sinh (pi r)) * ((J_{2ir}(x) - J_{-2ir}(x)) / (2i))
  -> 2 * (d/dnu) J_nu(x) at nu = 0        as r -> 0 with r != 0.
```

Its scope note records that this pointwise statement does not by itself extend
the windowed transform of (1.22) to `r = 0`: exchanging the limit with the
integral needs a bound that is uniform in `r` near zero and in `x` on the
window.  This module proves that uniform control and the resulting limit of the
windowed transform.

## The uniform control

Write the order factor of the Bessel series as

```text
h(nu, n, x) = (x/2)^nu * (Gamma (nu + 1 + n))^(-1),
```

so that `J_nu(x) = sum_n (w^n / n!) * h(nu, n, x)` with `w = -(x/2)^2`.  For a
window `[a,b]` with `0 < a` and `|r| <= 1/2`, the segment from `-2ir` to `2ir`
lies in the disc of radius `1`.  On the circle of radius `1/2` around any point
of that segment the modulus of `h(., n, x)` is at most
`C_1 * exp (3/2 * M)`, where `C_1` bounds `(Gamma (w + 1 + n))^(-1)` on the
disc of radius `3/2` uniformly in `n`, and `M = max (|log (a/2)|) (|log (b/2)|)`.
Cauchy then bounds the order derivative, the mean value theorem along the
segment gives `|h(2ir, n, x) - h(-2ir, n, x)| <= 8 * C_2 * |r|`, and summing
against `|w|^n / n!` gives `|J_{2ir}(x) - J_{-2ir}(x)| <= C * |r|` uniformly on
the window.  The normalization `pi / sinh (pi r)` is absorbed by
`|sinh (pi r)| >= pi * |r|`.

## What is proved

* `exists_norm_maassJ_normalized_kernel_le` -- the uniform control on the
  normalized kernel of (1.22).
* `tendsto_maassJTransform_zero` -- the windowed transform of (1.22) on `[a,b]`
  with `0 < a` and a continuous test function tends, as `r -> 0`, to the
  integral over `[a,b]` of `2 * (d/dnu) J_nu(x)|_{nu=0} * phi(x) dx / x`.

## What is not proved

The positive-axis transform `maassJPositiveAxisTransform` is not extended here.
No Kuznetsov identity is proved, the `K` transform is untouched, and nothing in
this file touches any estimate of Deshouillers--Iwaniec.
-/

public section

open Complex Set Filter MeasureTheory
open scoped Topology

namespace GoldbachCircleToolkit
namespace KuznetsovJTransformRZero

open KuznetsovBesselTransforms

/-! ## 1. The order factor of the Bessel series -/

/-- The `n`-th order factor of the Bessel `J` series at a positive real
argument.  This is an auxiliary quantity, not a statement of the module. -/
private noncomputable def hTerm (n : ℕ) (x : ℝ) (ν : ℂ) : ℂ :=
  ((x / 2 : ℝ) : ℂ) ^ ν * (Gamma (ν + 1 + (n : ℂ)))⁻¹

/-- The argument weight of the Bessel `J` series.  Auxiliary. -/
private noncomputable def wOf (x : ℝ) : ℂ := -(((x : ℂ) / 2) ^ 2)

private theorem norm_two_complex : ‖(2 : ℂ)‖ = 2 := by
  have h : (2 : ℂ) = ((2 : ℕ) : ℂ) := by norm_num
  rw [h, Complex.norm_natCast]
  norm_num

private theorem norm_four_complex : ‖(4 : ℂ)‖ = 4 := by
  have h : (4 : ℂ) = ((4 : ℕ) : ℂ) := by norm_num
  rw [h, Complex.norm_natCast]
  norm_num

private theorem differentiable_hTerm (n : ℕ) {x : ℝ} (hx : 0 < x) :
    Differentiable ℂ (hTerm n x) := by
  unfold hTerm
  have hb : ((x / 2 : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    exact div_ne_zero hx.ne' (by norm_num)
  have h1 : Differentiable ℂ (fun ν : ℂ ↦ ((x / 2 : ℝ) : ℂ) ^ ν) :=
    fun ν ↦ differentiableAt_id.const_cpow (Or.inl hb)
  have h2 : Differentiable ℂ (fun ν : ℂ ↦ (Gamma (ν + 1 + (n : ℂ)))⁻¹) :=
    differentiable_one_div_Gamma.comp ((differentiable_id.add_const 1).add_const (n : ℂ))
  exact h1.mul h2

private theorem norm_cpow_ofReal {x : ℝ} (hx : 0 < x) (w : ℂ) :
    ‖((x : ℝ) : ℂ) ^ w‖ = Real.exp (w.re * Real.log x) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    ← Complex.ofReal_log hx.le, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re]
  ring

/-! ## 2. A uniform bound for the reciprocal Gamma factor -/

private theorem exists_norm_gamma_inv_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (w : ℂ), ‖w‖ ≤ 3 / 2 →
      ‖(Gamma (w + 1 + (n : ℂ)))⁻¹‖ ≤ C := by
  have hcont (n : ℕ) : Continuous (fun w : ℂ ↦ ‖(Gamma (w + 1 + (n : ℂ)))⁻¹‖) :=
    (differentiable_one_div_Gamma.comp
      ((differentiable_id.add_const 1).add_const (n : ℂ))).continuous.norm
  have hbound (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, ‖w‖ ≤ 3 / 2 →
      ‖(Gamma (w + 1 + (n : ℂ)))⁻¹‖ ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) (3 / 2)).bddAbove_image
      (hcont n).continuousOn
    have h0 : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) (3 / 2) := by
      rw [Metric.mem_closedBall, dist_self]
      norm_num
    refine ⟨C, ?_, fun w hw ↦ hC ⟨w, ?_, rfl⟩⟩
    · exact le_trans (norm_nonneg _) (hC ⟨0, h0, rfl⟩)
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact hw
  obtain ⟨C₀, hC₀n, hC₀⟩ := hbound 0
  obtain ⟨C₁, hC₁n, hC₁⟩ := hbound 1
  obtain ⟨C₂, hC₂n, hC₂⟩ := hbound 2
  refine ⟨max (max C₀ C₁) C₂, ?_, fun n w hw ↦ ?_⟩
  · exact le_trans hC₀n (le_trans (le_max_left _ _) (le_max_left _ _))
  · rcases n with _ | _ | _ | m
    · exact (hC₀ w hw).trans (le_trans (le_max_left _ _) (le_max_left _ _))
    · exact (hC₁ w hw).trans (le_trans (le_max_right _ _) (le_max_left _ _))
    · exact (hC₂ w hw).trans (le_max_right _ _)
    · have hwre : -‖w‖ ≤ w.re := by
        have h : -w.re ≤ ‖w‖ := by simpa using (Complex.re_le_norm (-w))
        linarith
      have hs : 1 ≤ (w + ((3 : ℕ) : ℂ)).re := by
        simp only [Complex.add_re, Complex.natCast_re]
        push_cast
        linarith
      have hmono : ‖Gamma (w + ((3 : ℕ) : ℂ))‖ ≤
          ‖Gamma (w + ((3 : ℕ) : ℂ) + ((m + 1 : ℕ) : ℂ))‖ :=
        norm_Gamma_le_norm_Gamma_add_of_one_le_re hs (m + 1)
      have hpos : 0 < ‖Gamma (w + ((3 : ℕ) : ℂ))‖ :=
        norm_pos_iff.mpr (Gamma_ne_zero_of_re_pos (by
          simp only [Complex.add_re, Complex.natCast_re]
          push_cast
          linarith))
      have hinv : ‖(Gamma (w + ((3 : ℕ) : ℂ) + ((m + 1 : ℕ) : ℂ)))⁻¹‖ ≤
          ‖(Gamma (w + ((3 : ℕ) : ℂ)))⁻¹‖ := by
        simp only [norm_inv]
        exact inv_anti₀ hpos hmono
      have heq : w + ((3 : ℕ) : ℂ) + ((m + 1 : ℕ) : ℂ) = w + 1 + ((m + 3 : ℕ) : ℂ) := by
        push_cast
        ring
      have h3 : ‖(Gamma (w + ((3 : ℕ) : ℂ)))⁻¹‖ ≤ C₂ := by
        have h23 : w + ((3 : ℕ) : ℂ) = w + 1 + ((2 : ℕ) : ℂ) := by
          push_cast
          ring
        rw [h23]
        exact hC₂ w hw
      rw [← heq]
      exact hinv.trans (h3.trans (le_max_right _ _))

/-! ## 3. The order difference on a compact window -/

private theorem norm_hTerm_le {a b : ℝ} (ha : 0 < a) {C₁ : ℝ}
    (hC₁ : ∀ (n : ℕ) (w : ℂ), ‖w‖ ≤ 3 / 2 → ‖(Gamma (w + 1 + (n : ℂ)))⁻¹‖ ≤ C₁)
    (n : ℕ) {x : ℝ} (hx : x ∈ Icc a b) {ν : ℂ} (hν : ‖ν‖ ≤ 3 / 2) :
    ‖hTerm n x ν‖ ≤ C₁ * Real.exp (3 / 2 * max |Real.log (a / 2)| |Real.log (b / 2)|) := by
  set M : ℝ := max |Real.log (a / 2)| |Real.log (b / 2)|
  have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
  have hlog : |Real.log (x / 2)| ≤ M := by
    have h1 : Real.log (a / 2) ≤ Real.log (x / 2) :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hx.1 (by norm_num))
    have h2 : Real.log (x / 2) ≤ Real.log (b / 2) :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hx.2 (by norm_num))
    have hM1 : |Real.log (a / 2)| ≤ M := le_max_left _ _
    have hM2 : |Real.log (b / 2)| ≤ M := le_max_right _ _
    rw [abs_le]
    constructor
    · have h3 : -M ≤ -|Real.log (a / 2)| := neg_le_neg hM1
      have h4 : -|Real.log (a / 2)| ≤ Real.log (a / 2) := neg_abs_le _
      linarith
    · have h3 : Real.log (b / 2) ≤ |Real.log (b / 2)| := le_abs_self _
      linarith
  have hcpow : ‖((x / 2 : ℝ) : ℂ) ^ ν‖ ≤ Real.exp (3 / 2 * M) := by
    rw [norm_cpow_ofReal (by positivity : 0 < x / 2)]
    apply Real.exp_le_exp.mpr
    have hre : |ν.re| ≤ 3 / 2 := by
      rw [abs_le]
      constructor
      · have h : -ν.re ≤ ‖ν‖ := by simpa using (Complex.re_le_norm (-ν))
        linarith
      · exact (Complex.re_le_norm ν).trans hν
    have h1 : ν.re * Real.log (x / 2) ≤ |ν.re * Real.log (x / 2)| := le_abs_self _
    have h2 : |ν.re * Real.log (x / 2)| = |ν.re| * |Real.log (x / 2)| := abs_mul _ _
    have h3 : |ν.re| * |Real.log (x / 2)| ≤ (3 / 2) * M :=
      mul_le_mul hre hlog (abs_nonneg _) (by norm_num)
    linarith
  calc ‖hTerm n x ν‖
      = ‖((x / 2 : ℝ) : ℂ) ^ ν‖ * ‖(Gamma (ν + 1 + (n : ℂ)))⁻¹‖ := by
        simp only [hTerm, norm_mul]
    _ ≤ Real.exp (3 / 2 * M) * C₁ :=
        mul_le_mul hcpow (hC₁ n ν hν) (norm_nonneg _) (by positivity)
    _ = C₁ * Real.exp (3 / 2 * M) := by ring

private theorem norm_deriv_hTerm_le {a b : ℝ} (ha : 0 < a) {C₁ : ℝ}
    (hC₁ : ∀ (n : ℕ) (w : ℂ), ‖w‖ ≤ 3 / 2 → ‖(Gamma (w + 1 + (n : ℂ)))⁻¹‖ ≤ C₁)
    (n : ℕ) {x : ℝ} (hx : x ∈ Icc a b) {ν : ℂ} (hν : ‖ν‖ ≤ 1) :
    ‖deriv (hTerm n x) ν‖ ≤
      2 * (C₁ * Real.exp (3 / 2 * max |Real.log (a / 2)| |Real.log (b / 2)|)) := by
  set M : ℝ := max |Real.log (a / 2)| |Real.log (b / 2)|
  have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
  have hdiff : Differentiable ℂ (hTerm n x) := differentiable_hTerm n hxpos
  have hbound : ∀ w ∈ Metric.sphere ν (1 / 2 : ℝ),
      ‖hTerm n x w‖ ≤ C₁ * Real.exp (3 / 2 * M) := by
    intro w hw
    have hdist : ‖w - ν‖ = 1 / 2 := by
      simpa [Metric.mem_sphere, dist_eq_norm] using hw
    have hwn : ‖w‖ ≤ 3 / 2 := by
      have htri : ‖w‖ ≤ ‖ν‖ + ‖w - ν‖ := norm_le_insert' w ν
      linarith
    exact norm_hTerm_le ha hC₁ n hx hwn
  have hd := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (show (0 : ℝ) < 1 / 2 by norm_num) hdiff.diffContOnCl hbound
  calc ‖deriv (hTerm n x) ν‖
      ≤ (C₁ * Real.exp (3 / 2 * M)) / (1 / 2) := hd
    _ = 2 * (C₁ * Real.exp (3 / 2 * M)) := by ring

private theorem norm_hTerm_diff_le {a b : ℝ} (ha : 0 < a) {C₁ : ℝ}
    (hC₁ : ∀ (n : ℕ) (w : ℂ), ‖w‖ ≤ 3 / 2 → ‖(Gamma (w + 1 + (n : ℂ)))⁻¹‖ ≤ C₁)
    (n : ℕ) {x : ℝ} (hx : x ∈ Icc a b) {r : ℝ} (hr : |r| ≤ 1 / 2) :
    ‖hTerm n x (2 * I * (r : ℂ)) - hTerm n x (-2 * I * (r : ℂ))‖ ≤
      8 * (C₁ * Real.exp (3 / 2 * max |Real.log (a / 2)| |Real.log (b / 2)|)) * |r| := by
  set M : ℝ := max |Real.log (a / 2)| |Real.log (b / 2)|
  set C₂ : ℝ := C₁ * Real.exp (3 / 2 * M)
  have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
  have hdiff : Differentiable ℂ (hTerm n x) := differentiable_hTerm n hxpos
  have hn1 : ‖(2 * I * (r : ℂ))‖ = 2 * |r| := by
    rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, norm_two_complex]
    ring
  have hn2 : ‖(-2 * I * (r : ℂ))‖ = 2 * |r| := by
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      norm_two_complex]
    ring
  have hm1 : (2 * I * (r : ℂ)) ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, hn1]
    linarith
  have hm2 : (-2 * I * (r : ℂ)) ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, hn2]
    linarith
  have hbound : ∀ ν ∈ Metric.closedBall (0 : ℂ) 1, ‖deriv (hTerm n x) ν‖ ≤ 2 * C₂ := by
    intro ν hν
    rw [Metric.mem_closedBall, dist_zero_right] at hν
    exact norm_deriv_hTerm_le ha hC₁ n hx hν
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun ν _ ↦ hdiff ν) hbound (convex_closedBall (0 : ℂ) 1) hm2 hm1
  have hdist : ‖(2 * I * (r : ℂ)) - (-2 * I * (r : ℂ))‖ = 4 * |r| := by
    have heq : (2 * I * (r : ℂ)) - (-2 * I * (r : ℂ)) = (4 : ℂ) * I * (r : ℂ) := by ring
    rw [heq, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      norm_four_complex]
    ring
  calc ‖hTerm n x (2 * I * (r : ℂ)) - hTerm n x (-2 * I * (r : ℂ))‖
      ≤ 2 * C₂ * ‖(2 * I * (r : ℂ)) - (-2 * I * (r : ℂ))‖ := hmv
    _ = 2 * C₂ * (4 * |r|) := by rw [hdist]
    _ = 8 * C₂ * |r| := by ring

/-! ## 4. The Bessel difference on a compact window -/

private theorem besselJ_eq_tsum (x : ℝ) (ν : ℂ) :
    besselJ ν (x : ℂ) = ∑' n, (wOf x) ^ n * (n.factorial : ℂ)⁻¹ * hTerm n x ν := by
  let F : ℕ → ℂ → ℂ := fun n μ ↦
    (wOf x) ^ n * (n.factorial : ℂ)⁻¹ * (Gamma (μ + 1 + (n : ℂ)))⁻¹
  have hseries : besselJ ν (x : ℂ) = ((x : ℂ) / 2) ^ ν * ∑' n, F n ν := by
    simp only [besselJ_def]
    apply congrArg (((x : ℂ) / 2) ^ ν * ·)
    unfold regularizedHGFun regularizedHGFunSeries
    rw [← FormalMultilinearSeries.ofScalarsSum, FormalMultilinearSeries.ofScalarsSum_eq_tsum]
    simp [F, wOf, regularizedHGFunCoeff, div_eq_mul_inv, smul_eq_mul, add_comm ν 1, mul_assoc,
      mul_left_comm, mul_comm]
  rw [hseries, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  simp only [hTerm, F]
  push_cast
  ring

private theorem summable_besselTerm (ν : ℂ) {x : ℝ} {C : ℝ}
    (hbound : ∀ n : ℕ, ‖hTerm n x ν‖ ≤ C) :
    Summable (fun n : ℕ ↦ (wOf x) ^ n * (n.factorial : ℂ)⁻¹ * hTerm n x ν) := by
  have hexp : Summable (fun n : ℕ ↦ ‖wOf x‖ ^ n / (n.factorial : ℝ)) :=
    (NormedSpace.expSeries_div_hasSum_exp ‖wOf x‖).summable
  refine Summable.of_norm_bounded (hexp.mul_right C) fun n ↦ ?_
  calc ‖(wOf x) ^ n * (n.factorial : ℂ)⁻¹ * hTerm n x ν‖
      = ‖wOf x‖ ^ n * (n.factorial : ℝ)⁻¹ * ‖hTerm n x ν‖ := by
        rw [norm_mul, norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
    _ ≤ ‖wOf x‖ ^ n * (n.factorial : ℝ)⁻¹ * C :=
        mul_le_mul_of_nonneg_left (hbound n) (by positivity)
    _ = (‖wOf x‖ ^ n / (n.factorial : ℝ)) * C := by ring

private theorem norm_besselJ_diff_le {a b : ℝ} (ha : 0 < a) {C₁ : ℝ}
    (hC₁ : ∀ (n : ℕ) (w : ℂ), ‖w‖ ≤ 3 / 2 → ‖(Gamma (w + 1 + (n : ℂ)))⁻¹‖ ≤ C₁)
    {x : ℝ} (hx : x ∈ Icc a b) {r : ℝ} (hr : |r| ≤ 1 / 2) :
    ‖besselJ (2 * I * (r : ℂ)) (x : ℂ) - besselJ (-2 * I * (r : ℂ)) (x : ℂ)‖ ≤
      8 * (C₁ * Real.exp (3 / 2 * max |Real.log (a / 2)| |Real.log (b / 2)|)) * |r| *
        Real.exp ((x / 2) ^ 2) := by
  set M : ℝ := max |Real.log (a / 2)| |Real.log (b / 2)|
  set C₂ : ℝ := C₁ * Real.exp (3 / 2 * M)
  have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
  have hn1 : ‖(2 * I * (r : ℂ))‖ ≤ 3 / 2 := by
    have h : ‖(2 * I * (r : ℂ))‖ = 2 * |r| := by
      rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, norm_two_complex]
      ring
    linarith
  have hn2 : ‖(-2 * I * (r : ℂ))‖ ≤ 3 / 2 := by
    have h : ‖(-2 * I * (r : ℂ))‖ = 2 * |r| := by
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      norm_two_complex]
      ring
    linarith
  have hs1 : Summable (fun n : ℕ ↦
      (wOf x) ^ n * (n.factorial : ℂ)⁻¹ * hTerm n x (2 * I * (r : ℂ))) :=
    summable_besselTerm _ (fun n ↦ norm_hTerm_le ha hC₁ n hx hn1)
  have hs2 : Summable (fun n : ℕ ↦
      (wOf x) ^ n * (n.factorial : ℂ)⁻¹ * hTerm n x (-2 * I * (r : ℂ))) :=
    summable_besselTerm _ (fun n ↦ norm_hTerm_le ha hC₁ n hx hn2)
  have hsub : besselJ (2 * I * (r : ℂ)) (x : ℂ) - besselJ (-2 * I * (r : ℂ)) (x : ℂ) =
      ∑' n, ((wOf x) ^ n * (n.factorial : ℂ)⁻¹ * hTerm n x (2 * I * (r : ℂ)) -
        (wOf x) ^ n * (n.factorial : ℂ)⁻¹ * hTerm n x (-2 * I * (r : ℂ))) := by
    rw [besselJ_eq_tsum x, besselJ_eq_tsum x, Summable.tsum_sub hs1 hs2]
  have hexp : Summable (fun n : ℕ ↦ ‖wOf x‖ ^ n / (n.factorial : ℝ)) :=
    (NormedSpace.expSeries_div_hasSum_exp ‖wOf x‖).summable
  have hnorm : Summable (fun n : ℕ ↦
      ‖(wOf x) ^ n * (n.factorial : ℂ)⁻¹ * hTerm n x (2 * I * (r : ℂ)) -
        (wOf x) ^ n * (n.factorial : ℂ)⁻¹ * hTerm n x (-2 * I * (r : ℂ))‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (hexp.mul_right (8 * C₂ * |r|))
    have hle := norm_hTerm_diff_le ha hC₁ n hx hr
    have hnn : 0 ≤ ‖(wOf x) ^ n * (n.factorial : ℂ)⁻¹‖ := norm_nonneg _
    calc ‖(wOf x) ^ n * (n.factorial : ℂ)⁻¹ * hTerm n x (2 * I * (r : ℂ)) -
            (wOf x) ^ n * (n.factorial : ℂ)⁻¹ * hTerm n x (-2 * I * (r : ℂ))‖
        = ‖(wOf x) ^ n * (n.factorial : ℂ)⁻¹‖ *
            ‖hTerm n x (2 * I * (r : ℂ)) - hTerm n x (-2 * I * (r : ℂ))‖ := by
          rw [← mul_sub, norm_mul]
      _ ≤ ‖(wOf x) ^ n * (n.factorial : ℂ)⁻¹‖ * (8 * C₂ * |r|) :=
          mul_le_mul_of_nonneg_left hle hnn
      _ = (‖wOf x‖ ^ n / (n.factorial : ℝ)) * (8 * C₂ * |r|) := by
          rw [norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
          ring
  rw [hsub]
  calc ‖∑' n, ((wOf x) ^ n * (n.factorial : ℂ)⁻¹ * hTerm n x (2 * I * (r : ℂ)) -
          (wOf x) ^ n * (n.factorial : ℂ)⁻¹ * hTerm n x (-2 * I * (r : ℂ)))‖
      ≤ ∑' n, ‖(wOf x) ^ n * (n.factorial : ℂ)⁻¹ * hTerm n x (2 * I * (r : ℂ)) -
          (wOf x) ^ n * (n.factorial : ℂ)⁻¹ * hTerm n x (-2 * I * (r : ℂ))‖ :=
        norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' n, (‖wOf x‖ ^ n / (n.factorial : ℝ)) * (8 * C₂ * |r|) := by
        refine Summable.tsum_le_tsum (fun n ↦ ?_) hnorm (hexp.mul_right _)
        have hle := norm_hTerm_diff_le ha hC₁ n hx hr
        have hnn : 0 ≤ ‖(wOf x) ^ n * (n.factorial : ℂ)⁻¹‖ := norm_nonneg _
        calc ‖(wOf x) ^ n * (n.factorial : ℂ)⁻¹ * hTerm n x (2 * I * (r : ℂ)) -
                (wOf x) ^ n * (n.factorial : ℂ)⁻¹ * hTerm n x (-2 * I * (r : ℂ))‖
            = ‖(wOf x) ^ n * (n.factorial : ℂ)⁻¹‖ *
                ‖hTerm n x (2 * I * (r : ℂ)) - hTerm n x (-2 * I * (r : ℂ))‖ := by
              rw [← mul_sub, norm_mul]
          _ ≤ ‖(wOf x) ^ n * (n.factorial : ℂ)⁻¹‖ * (8 * C₂ * |r|) :=
              mul_le_mul_of_nonneg_left hle hnn
          _ = (‖wOf x‖ ^ n / (n.factorial : ℝ)) * (8 * C₂ * |r|) := by
              rw [norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
              ring
    _ = (8 * C₂ * |r|) * ∑' n, ‖wOf x‖ ^ n / (n.factorial : ℝ) := by
        rw [tsum_mul_right]
        ring
    _ = (8 * C₂ * |r|) * Real.exp ‖wOf x‖ := by
        have hexpval : ∑' n : ℕ, ‖wOf x‖ ^ n / (n.factorial : ℝ) = Real.exp ‖wOf x‖ := by
          rw [(NormedSpace.expSeries_div_hasSum_exp ‖wOf x‖).tsum_eq]
          exact (congrFun Real.exp_eq_exp_ℝ ‖wOf x‖).symm
        rw [hexpval]
    _ = 8 * C₂ * |r| * Real.exp ((x / 2) ^ 2) := by
        have hw : ‖wOf x‖ = (x / 2) ^ 2 := by
          simp only [wOf, norm_neg, norm_pow, norm_div]
          rw [Complex.norm_real, Real.norm_eq_abs, norm_two_complex, abs_of_pos hxpos]
        rw [hw]

private theorem exists_norm_besselJ_diff_le {a b : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : ℝ), x ∈ Icc a b → ∀ (r : ℝ), |r| ≤ 1 / 2 →
      ‖besselJ (2 * I * (r : ℂ)) (x : ℂ) - besselJ (-2 * I * (r : ℂ)) (x : ℂ)‖ ≤
        C * |r| := by
  obtain ⟨C₁, hC₁n, hC₁⟩ := exists_norm_gamma_inv_le
  let K : ℝ := 8 * (C₁ * Real.exp (3 / 2 * max |Real.log (a / 2)| |Real.log (b / 2)|))
  have hK : 0 ≤ K :=
    mul_nonneg (by norm_num) (mul_nonneg hC₁n (Real.exp_pos _).le)
  refine ⟨K * Real.exp ((b / 2) ^ 2), mul_nonneg hK (Real.exp_pos _).le, fun x hx r hr ↦ ?_⟩
  have h := norm_besselJ_diff_le ha hC₁ hx hr
  have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
  have hx0 : 0 ≤ x / 2 := div_nonneg (le_of_lt hxpos) (by norm_num)
  have hxpow : Real.exp ((x / 2) ^ 2) ≤ Real.exp ((b / 2) ^ 2) :=
    Real.exp_le_exp.mpr (pow_le_pow_left₀ hx0 (div_le_div_of_nonneg_right hx.2 (by norm_num)) 2)
  calc ‖besselJ (2 * I * (r : ℂ)) (x : ℂ) - besselJ (-2 * I * (r : ℂ)) (x : ℂ)‖
      ≤ K * |r| * Real.exp ((x / 2) ^ 2) := h
    _ ≤ K * |r| * Real.exp ((b / 2) ^ 2) :=
        mul_le_mul_of_nonneg_left hxpow (mul_nonneg hK (abs_nonneg r))
    _ = (K * Real.exp ((b / 2) ^ 2)) * |r| := by ring

/-! ## 5. The uniform control of the normalized kernel -/

private theorem abs_le_abs_sinh (u : ℝ) : |u| ≤ |Real.sinh u| := by
  rw [Real.abs_sinh]
  exact Real.self_le_sinh_iff.mpr (abs_nonneg u)

/-- The normalized Maass `J` kernel of (1.22) is bounded uniformly in the
spectral parameter near zero and in the argument on a compact positive
window.  The constant is not made explicit; only its existence is used. -/
theorem exists_norm_maassJ_normalized_kernel_le {a b : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r x : ℝ), 0 < |r| → |r| ≤ 1 / 2 → x ∈ Icc a b →
      ‖((Real.pi / Real.sinh (Real.pi * r) : ℝ) : ℂ) *
        ((besselJ (2 * I * (r : ℂ)) (x : ℂ) - besselJ (-2 * I * (r : ℂ)) (x : ℂ)) *
          (2 * I)⁻¹)‖ ≤ C := by
  obtain ⟨C, hCn, hC⟩ := exists_norm_besselJ_diff_le ha
  refine ⟨4 * C, by positivity, fun r x hr hr2 hx ↦ ?_⟩
  have hsh : Real.pi * |r| ≤ |Real.sinh (Real.pi * r)| := by
    have h := abs_le_abs_sinh (Real.pi * r)
    rwa [abs_mul, abs_of_pos Real.pi_pos] at h
  have hsh2 : 0 < |Real.sinh (Real.pi * r)| := lt_of_lt_of_le (mul_pos Real.pi_pos hr) hsh
  have h2I : ‖(2 * I)⁻¹‖ = 1 / 2 := by
    rw [norm_inv, norm_mul, Complex.norm_I, norm_two_complex]
    norm_num
  calc ‖((Real.pi / Real.sinh (Real.pi * r) : ℝ) : ℂ) *
        ((besselJ (2 * I * (r : ℂ)) (x : ℂ) - besselJ (-2 * I * (r : ℂ)) (x : ℂ)) *
          (2 * I)⁻¹)‖
      = (Real.pi / |Real.sinh (Real.pi * r)|) *
          (‖besselJ (2 * I * (r : ℂ)) (x : ℂ) - besselJ (-2 * I * (r : ℂ)) (x : ℂ)‖ *
            ‖(2 * I)⁻¹‖) := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
          abs_of_pos Real.pi_pos]
    _ ≤ (Real.pi / |Real.sinh (Real.pi * r)|) * (C * |r| * (1 / 2)) := by
        rw [h2I]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hC x hx r hr2) (by norm_num)) (by positivity)
    _ = (Real.pi * |r| / |Real.sinh (Real.pi * r)|) * (C / 2) := by ring
    _ ≤ 1 * (C / 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [div_le_one hsh2]
        exact hsh
    _ ≤ 4 * C := by linarith

/-! ## 6. The windowed transform at spectral parameter zero -/

private theorem continuousOn_besselJ_ofReal (ν : ℂ) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun x : ℝ ↦ besselJ ν (x : ℂ)) (Icc a b) := by
  intro x hx
  have hxpos : (0 : ℝ) < x := lt_of_lt_of_le ha hx.1
  have hcont : ContinuousAt (fun y : ℝ ↦ besselJ ν (y : ℂ)) x := by
    have h1 : ContinuousAt (besselJ ν) (x : ℂ) :=
      (Complex.analyticAt_besselJ ν (Complex.ofReal_mem_slitPlane.mpr hxpos)).continuousAt
    exact h1.comp Complex.continuous_ofReal.continuousAt
  exact hcont.continuousWithinAt

set_option maxHeartbeats 1000000 in
/-- The windowed Maass `J` transform of (1.22) has a removable value at
spectral parameter zero.  For a compact window `[a,b]` with `0 < a` and a
continuous test function `φ`, the transform tends, as `r -> 0`, to the integral
over `[a,b]` of `2 * (d/dnu) J_nu(x)|_{nu = 0} * φ(x) dx / x`. -/
theorem tendsto_maassJTransform_zero {a b : ℝ} (ha : 0 < a)
    {φ : ℝ → ℂ} (hφ : Continuous φ) :
    Tendsto (fun r : ℝ ↦ if hr : r ≠ 0 then maassJTransform r hr φ a b else 0)
      (𝓝[≠] (0 : ℝ))
      (𝓝 (∫ x in Icc a b,
        (2 * deriv (fun ν : ℂ ↦ besselJ ν (x : ℂ)) 0) * φ x * ((x⁻¹ : ℝ) : ℂ))) := by
  obtain ⟨C, hCn, hC⟩ := exists_norm_maassJ_normalized_kernel_le ha
  let F : ℝ → ℝ → ℂ := fun r x ↦
    ((Real.pi / Real.sinh (Real.pi * r) : ℝ) : ℂ) *
      (((besselJ (2 * I * (r : ℂ)) (x : ℂ) - besselJ (-2 * I * (r : ℂ)) (x : ℂ)) *
        (2 * I)⁻¹) * φ x * ((x⁻¹ : ℝ) : ℂ))
  let f : ℝ → ℂ := fun x ↦
    (2 * deriv (fun ν : ℂ ↦ besselJ ν (x : ℂ)) 0) * φ x * ((x⁻¹ : ℝ) : ℂ)
  let bound : ℝ → ℝ := fun x ↦ C * ‖φ x‖ / a
  have hFcont : ∀ r : ℝ, ContinuousOn (F r) (Icc a b) := by
    intro r
    have h1 : ContinuousOn (fun x : ℝ ↦ besselJ (2 * I * (r : ℂ)) (x : ℂ)) (Icc a b) :=
      continuousOn_besselJ_ofReal _ ha
    have h2 : ContinuousOn (fun x : ℝ ↦ besselJ (-2 * I * (r : ℂ)) (x : ℂ)) (Icc a b) :=
      continuousOn_besselJ_ofReal _ ha
    have h3 : ContinuousOn (fun x : ℝ ↦ ((x⁻¹ : ℝ) : ℂ)) (Icc a b) := by
      intro x hx
      have hxpos : (0 : ℝ) < x := lt_of_lt_of_le ha hx.1
      have hc : ContinuousAt (fun y : ℝ ↦ ((y⁻¹ : ℝ) : ℂ)) x := by
        have hinv : ContinuousAt (fun y : ℝ ↦ (y⁻¹ : ℝ)) x := continuousAt_id.inv₀ hxpos.ne'
        exact Complex.continuous_ofReal.continuousAt.comp hinv
      exact hc.continuousWithinAt
    have h4 : ContinuousOn (fun x : ℝ ↦
        (besselJ (2 * I * (r : ℂ)) (x : ℂ) - besselJ (-2 * I * (r : ℂ)) (x : ℂ)) *
          (2 * I)⁻¹) (Icc a b) := (h1.sub h2).mul continuousOn_const
    have h5 : ContinuousOn (fun x : ℝ ↦
        ((besselJ (2 * I * (r : ℂ)) (x : ℂ) - besselJ (-2 * I * (r : ℂ)) (x : ℂ)) *
          (2 * I)⁻¹) * φ x * ((x⁻¹ : ℝ) : ℂ)) (Icc a b) :=
      (h4.mul hφ.continuousOn).mul h3
    exact continuousOn_const.mul h5
  have hmeas : ∀ᶠ r in 𝓝[≠] (0 : ℝ),
      AEStronglyMeasurable (F r) (volume.restrict (Icc a b)) :=
    Filter.Eventually.of_forall fun r ↦ (hFcont r).integrableOn_Icc.aestronglyMeasurable
  have hbound : ∀ᶠ r in 𝓝[≠] (0 : ℝ),
      ∀ᵐ x ∂volume.restrict (Icc a b), ‖F r x‖ ≤ bound x := by
    have hev : ∀ᶠ r in 𝓝[≠] (0 : ℝ), |r| ≤ 1 / 2 := by
      have hmem : Metric.ball (0 : ℝ) (1 / 2) ∈ 𝓝 (0 : ℝ) :=
        Metric.ball_mem_nhds 0 (by norm_num)
      have hsub : Metric.ball (0 : ℝ) (1 / 2) ∩ {0}ᶜ ⊆ {r : ℝ | |r| ≤ 1 / 2} := by
        intro r hr
        have h1 : dist r 0 < 1 / 2 := Metric.mem_ball.mp hr.1
        rw [Real.dist_eq, sub_zero] at h1
        exact le_of_lt h1
      exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨Metric.ball (0 : ℝ) (1 / 2), hmem, hsub⟩
    filter_upwards [hev] with r hr
    refine ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦ ?_
    have hxpos : (0 : ℝ) < x := lt_of_lt_of_le ha hx.1
    by_cases hr0 : r = 0
    · subst hr0
      have hsh : Real.sinh (Real.pi * 0) = 0 := by simp
      have hF0 : F 0 x = 0 := by
        simp only [F, hsh, div_zero, Complex.ofReal_zero, zero_mul]
      rw [hF0, norm_zero]
      exact div_nonneg (mul_nonneg hCn (norm_nonneg _)) (le_of_lt ha)
    · have hrpos : 0 < |r| := abs_pos.mpr hr0
      have hker := hC r x hrpos hr hx
      have hinv : ‖((x⁻¹ : ℝ) : ℂ)‖ ≤ 1 / a := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (le_of_lt hxpos)),
          inv_eq_one_div]
        exact one_div_le_one_div_of_le ha hx.1
      calc ‖F r x‖
          = ‖((Real.pi / Real.sinh (Real.pi * r) : ℝ) : ℂ) *
              ((besselJ (2 * I * (r : ℂ)) (x : ℂ) -
                besselJ (-2 * I * (r : ℂ)) (x : ℂ)) * (2 * I)⁻¹)‖ *
            ‖φ x‖ * ‖((x⁻¹ : ℝ) : ℂ)‖ := by
            simp only [F, norm_mul]
            ring
        _ ≤ C * ‖φ x‖ * (1 / a) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hker (norm_nonneg _)) hinv
              (norm_nonneg _) (mul_nonneg hCn (norm_nonneg _))
        _ = bound x := by simp only [bound]; ring
  have hboundint : Integrable bound (volume.restrict (Icc a b)) := by
    have hcont : Continuous bound :=
      (continuous_const.mul hφ.norm).div_const a
    exact hcont.integrableOn_Icc
  have hlim : ∀ᵐ x ∂volume.restrict (Icc a b),
      Tendsto (fun r : ℝ ↦ F r x) (𝓝[≠] (0 : ℝ)) (𝓝 (f x)) := by
    refine ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦ ?_
    have hxpos : (0 : ℝ) < x := lt_of_lt_of_le ha hx.1
    have hpt := tendsto_maassJ_normalized_difference_zero hxpos
    have hmul := hpt.mul_const (φ x * ((x⁻¹ : ℝ) : ℂ))
    have heq : (2 * deriv (fun ν : ℂ ↦ besselJ ν (x : ℂ)) 0) *
        (φ x * ((x⁻¹ : ℝ) : ℂ)) = f x := by
      simp only [f]
      ring
    rw [heq] at hmul
    refine hmul.congr fun r ↦ ?_
    simp only [F]
    ring
  have hdct := tendsto_integral_filter_of_dominated_convergence (bound := bound)
    hmeas hbound hboundint hlim
  refine hdct.congr fun r ↦ ?_
  by_cases hr0 : r = 0
  · subst hr0
    rw [dite_eq_right (fun h : (0 : ℝ) ≠ 0 ↦ h rfl)]
    have hsh : Real.sinh (Real.pi * 0) = 0 := by simp
    have hF0 : ∀ x, F 0 x = 0 := fun x ↦ by
      simp only [F, hsh, div_zero, Complex.ofReal_zero, zero_mul]
    simp [hF0]
  · rw [dite_eq_left hr0]
    have heq : (fun x : ℝ ↦ F r x) =
        (fun x : ℝ ↦ ((Real.pi / Real.sinh (Real.pi * r) : ℝ) : ℂ) *
          maassJKernel r φ x) := by
      funext x
      simp only [F, maassJKernel]
    rw [heq, integral_const_mul, maassJTransform, Complex.real_smul]

end KuznetsovJTransformRZero
end GoldbachCircleToolkit
