import GoldbachCircleToolkit.BesselJOrder
import GoldbachCircleToolkit.KuznetsovBesselTransformsKit

/-!
# The windowed Maass `J` transform at spectral parameter zero for a window meeting the origin

Deshouillers--Iwaniec, *Kloosterman sums and Fourier coefficients of cusp forms*,
Invent. Math. **70** (1982), 219--288.  The module `KuznetsovJTransformRZeroKit`
proves the removable value at spectral parameter zero of the windowed form of the
Maass `J` transform of (1.22) on a compact window `[a,b]` with `0 < a`.  The bound
used there is uniform on the window but degenerates as `a` tends to zero, because
it controls the order factor `(x/2)^ν` by `exp (3/2 * |log (x/2)|)`.

This file removes the restriction `0 < a`: the window may start at the origin.  The
price is a logarithmic factor in the dominating function, so the test function has
to vanish at the origin fast enough for that function to be integrable.

## The uniform control at the origin

Write the order factor of the Bessel series as

```text
h(nu, n, x) = (x/2)^nu * (Gamma (nu + 1 + n))^(-1),
```

so that `J_nu(x) = sum_n (w^n / n!) * h(nu, n, x)` with `w = -(x/2)^2`.  For
`nu = 2 i r` the factor `(x/2)^nu` has modulus one, and for the two orders
`2 i r` and `-2 i r` the two factors are complex conjugates, so

```text
h(2ir, n, x) - h(-2ir, n, x)
  = z * (A - B) + B * (z - w),
```

with `z = (x/2)^(2ir)`, `w = (x/2)^(-2ir)`, `A = (Gamma (1 + n + 2ir))^(-1)` and
`B = (Gamma (1 + n - 2ir))^(-1)`.  The difference `A - B` is bounded by a constant
times `|r|` uniformly in `n`, because the reciprocal Gamma factor is bounded on the
disc of radius `3/2` and its derivative is bounded on the disc of radius `1`.  The
difference `z - w` is `2 i sin (2 r log (x/2))`, which is bounded by
`4 * |r| * |log (x/2)|`.  Summing against `|w|^n / n!` gives

```text
|J_{2ir}(x) - J_{-2ir}(x)| <= C * |r| * (2 + |log (x/2)|)
```

for `0 < x <= b` and `|r| <= 1/2`.  The normalization `pi / sinh (pi r)` is absorbed
by `|sinh (pi r)| >= pi * |r|`, so the normalized kernel of (1.22) is bounded by a
constant times `2 + |log (x/2)|` on the half-open window `(0,b]`.

## What is proved

* `exists_norm_maassJ_normalized_kernel_le_of_origin` -- the control above for the
  normalized kernel of (1.22) on `(0,b]`.
* `tendsto_maassJTransform_zero_of_origin` -- for `0 < b` and a continuous test
  function whose logarithmic weight `(2 + |log (x/2)|) * |phi x| / x` is integrable
  on `[0,b]`, the windowed transform of (1.22) on `[0,b]` tends, as `r -> 0`, to
  the integral over `[0,b]` of `2 * (d/dnu) J_nu(x)|_{nu=0} * phi(x) dx / x`.

## What is not proved

The positive-axis transform `maassJPositiveAxisTransform` is not extended here.  No
Kuznetsov identity is proved, the `K` transform is untouched, and nothing in this
file touches any estimate of Deshouillers--Iwaniec.
-/

public section

open Complex Set Filter MeasureTheory
open scoped Topology

namespace GoldbachCircleToolkit
namespace KuznetsovJTransformRZeroOrigin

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

/-! ## 3. The logarithmic factor of the order difference -/

/-- For a positive base and purely imaginary orders the two powers differ by
`2 i sin (2 r log (x/2))`, which is bounded by `4 * |r| * |log (x/2)|`. -/
private theorem norm_cpow_diff_le {x : ℝ} (hx : 0 < x) (r : ℝ) :
    ‖((x / 2 : ℝ) : ℂ) ^ (2 * I * (r : ℂ)) - ((x / 2 : ℝ) : ℂ) ^ (-2 * I * (r : ℂ))‖ ≤
      4 * |r| * |Real.log (x / 2)| := by
  have hx2 : (0 : ℝ) < x / 2 := by positivity
  have hb : ((x / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx2.ne'
  have hlog : Complex.log ((x / 2 : ℝ) : ℂ) = (Real.log (x / 2) : ℂ) :=
    (Complex.ofReal_log hx2.le).symm
  have h1 : ((x / 2 : ℝ) : ℂ) ^ (2 * I * (r : ℂ)) =
      Complex.exp ((Real.log (x / 2) : ℂ) * (2 * I * (r : ℂ))) := by
    rw [Complex.cpow_def_of_ne_zero hb, hlog]
  have h2 : ((x / 2 : ℝ) : ℂ) ^ (-2 * I * (r : ℂ)) =
      Complex.exp ((Real.log (x / 2) : ℂ) * (-2 * I * (r : ℂ))) := by
    rw [Complex.cpow_def_of_ne_zero hb, hlog]
  rw [h1, h2]
  set t : ℝ := 2 * r * Real.log (x / 2)
  have he1 : (Real.log (x / 2) : ℂ) * (2 * I * (r : ℂ)) = (t : ℂ) * I := by
    simp only [t]
    push_cast
    ring
  have he2 : (Real.log (x / 2) : ℂ) * (-2 * I * (r : ℂ)) = (-(t : ℂ)) * I := by
    simp only [t]
    push_cast
    ring
  rw [he1, he2]
  have hexp1 : Complex.exp ((t : ℂ) * I) = Complex.cos (t : ℂ) + Complex.sin (t : ℂ) * I :=
    Complex.exp_mul_I (t : ℂ)
  have hexp2 : Complex.exp ((-(t : ℂ)) * I) =
      Complex.cos (-(t : ℂ)) + Complex.sin (-(t : ℂ)) * I := Complex.exp_mul_I (-(t : ℂ))
  rw [hexp1, hexp2, Complex.cos_neg, Complex.sin_neg]
  have hdiff : Complex.cos (t : ℂ) + Complex.sin (t : ℂ) * I -
      (Complex.cos (t : ℂ) + -(Complex.sin (t : ℂ)) * I) =
      (2 : ℂ) * Complex.sin (t : ℂ) * I := by ring
  rw [hdiff]
  have hsin : Complex.sin (t : ℂ) = (Real.sin t : ℂ) := (Complex.ofReal_sin t).symm
  rw [hsin]
  have hnorm : ‖(2 : ℂ) * (Real.sin t : ℂ) * I‖ = 2 * |Real.sin t| := by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, norm_two_complex, Complex.norm_real,
      Real.norm_eq_abs]
  rw [hnorm]
  have hsinle : |Real.sin t| ≤ |t| := Real.abs_sin_le_abs
  have habs : |t| = 2 * |r| * |Real.log (x / 2)| := by
    simp only [t, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc 2 * |Real.sin t| ≤ 2 * |t| := by linarith
    _ = 4 * |r| * |Real.log (x / 2)| := by rw [habs]; ring

/-- The reciprocal Gamma factor at the two purely imaginary orders differs by a
constant times `|r|`, uniformly in `n`. -/
private theorem norm_gamma_inv_diff_le {C₁ : ℝ}
    (hC₁ : ∀ (n : ℕ) (w : ℂ), ‖w‖ ≤ 3 / 2 → ‖(Gamma (w + 1 + (n : ℂ)))⁻¹‖ ≤ C₁)
    (n : ℕ) {r : ℝ} (hr : |r| ≤ 1 / 2) :
    ‖(Gamma (2 * I * (r : ℂ) + 1 + (n : ℂ)))⁻¹ -
      (Gamma (-2 * I * (r : ℂ) + 1 + (n : ℂ)))⁻¹‖ ≤ 8 * C₁ * |r| := by
  let G : ℂ → ℂ := fun ν ↦ (Gamma (ν + 1 + (n : ℂ)))⁻¹
  have hGdiff : Differentiable ℂ G :=
    differentiable_one_div_Gamma.comp ((differentiable_id.add_const 1).add_const (n : ℂ))
  have hderiv : ∀ ν : ℂ, ‖ν‖ ≤ 1 → ‖deriv G ν‖ ≤ 2 * C₁ := by
    intro ν hν
    have hbound : ∀ w ∈ Metric.sphere ν (1 / 2 : ℝ), ‖G w‖ ≤ C₁ := by
      intro w hw
      have hdist : ‖w - ν‖ = 1 / 2 := by
        simpa [Metric.mem_sphere, dist_eq_norm] using hw
      have hwn : ‖w‖ ≤ 3 / 2 := by
        have htri : ‖w‖ ≤ ‖ν‖ + ‖w - ν‖ := norm_le_insert' w ν
        linarith
      exact hC₁ n w hwn
    have hd := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (show (0 : ℝ) < 1 / 2 by norm_num) hGdiff.diffContOnCl hbound
    calc ‖deriv G ν‖ ≤ C₁ / (1 / 2) := hd
      _ = 2 * C₁ := by ring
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
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun ν _ ↦ hGdiff ν)
    (fun ν hν ↦ hderiv ν (by rw [Metric.mem_closedBall, dist_zero_right] at hν; exact hν))
    (convex_closedBall (0 : ℂ) 1) hm2 hm1
  have hdist : ‖(2 * I * (r : ℂ)) - (-2 * I * (r : ℂ))‖ = 4 * |r| := by
    have heq : (2 * I * (r : ℂ)) - (-2 * I * (r : ℂ)) = (4 : ℂ) * I * (r : ℂ) := by ring
    rw [heq, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      norm_four_complex]
    ring
  calc ‖(Gamma (2 * I * (r : ℂ) + 1 + (n : ℂ)))⁻¹ -
        (Gamma (-2 * I * (r : ℂ) + 1 + (n : ℂ)))⁻¹‖
      = ‖G (2 * I * (r : ℂ)) - G (-2 * I * (r : ℂ))‖ := rfl
    _ ≤ 2 * C₁ * ‖(2 * I * (r : ℂ)) - (-2 * I * (r : ℂ))‖ := hmv
    _ = 2 * C₁ * (4 * |r|) := by rw [hdist]
    _ = 8 * C₁ * |r| := by ring

/-- The order factor at the two purely imaginary orders differs by
`4 * C₁ * |r| * (2 + |log (x/2)|)` for every positive argument. -/
private theorem norm_hTerm_diff_le {C₁ : ℝ}
    (hC₁ : ∀ (n : ℕ) (w : ℂ), ‖w‖ ≤ 3 / 2 → ‖(Gamma (w + 1 + (n : ℂ)))⁻¹‖ ≤ C₁)
    (n : ℕ) {x : ℝ} (hx : 0 < x) {r : ℝ} (hr : |r| ≤ 1 / 2) :
    ‖hTerm n x (2 * I * (r : ℂ)) - hTerm n x (-2 * I * (r : ℂ))‖ ≤
      4 * C₁ * |r| * (2 + |Real.log (x / 2)|) := by
  have hC₁n : 0 ≤ C₁ := le_trans (norm_nonneg _) (hC₁ n 0 (by norm_num))
  set z : ℂ := ((x / 2 : ℝ) : ℂ) ^ (2 * I * (r : ℂ))
  set w : ℂ := ((x / 2 : ℝ) : ℂ) ^ (-2 * I * (r : ℂ))
  set A : ℂ := (Gamma (2 * I * (r : ℂ) + 1 + (n : ℂ)))⁻¹
  set B : ℂ := (Gamma (-2 * I * (r : ℂ) + 1 + (n : ℂ)))⁻¹
  have hz : ‖z‖ = 1 := by
    simp only [z, norm_cpow_ofReal (by positivity : 0 < x / 2)]
    have hre : (2 * I * (r : ℂ)).re = 0 := by simp
    rw [hre, zero_mul, Real.exp_zero]
  have hn2 : ‖(-2 * I * (r : ℂ))‖ = 2 * |r| := by
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      norm_two_complex]
    ring
  have hB : ‖B‖ ≤ C₁ := hC₁ n (-2 * I * (r : ℂ)) (by linarith)
  have hAB : ‖A - B‖ ≤ 8 * C₁ * |r| := norm_gamma_inv_diff_le hC₁ n hr
  have hzw : ‖z - w‖ ≤ 4 * |r| * |Real.log (x / 2)| := norm_cpow_diff_le hx r
  have hdecomp : hTerm n x (2 * I * (r : ℂ)) - hTerm n x (-2 * I * (r : ℂ)) =
      z * (A - B) + B * (z - w) := by
    simp only [hTerm, z, w, A, B]
    ring
  rw [hdecomp]
  calc ‖z * (A - B) + B * (z - w)‖
      ≤ ‖z * (A - B)‖ + ‖B * (z - w)‖ := norm_add_le _ _
    _ = ‖z‖ * ‖A - B‖ + ‖B‖ * ‖z - w‖ := by rw [norm_mul, norm_mul]
    _ ≤ 1 * (8 * C₁ * |r|) + C₁ * (4 * |r| * |Real.log (x / 2)|) := by
        rw [hz]
        exact add_le_add (mul_le_mul_of_nonneg_left hAB (by positivity))
          (mul_le_mul hB hzw (norm_nonneg _) hC₁n)
    _ = 4 * C₁ * |r| * (2 + |Real.log (x / 2)|) := by ring

/-! ## 4. The Bessel difference on a window meeting the origin -/

private theorem norm_hTerm_le_of_pos {C₁ : ℝ}
    (hC₁ : ∀ (n : ℕ) (w : ℂ), ‖w‖ ≤ 3 / 2 → ‖(Gamma (w + 1 + (n : ℂ)))⁻¹‖ ≤ C₁)
    (n : ℕ) {x : ℝ} (hx : 0 < x) {ν : ℂ} (hν : ‖ν‖ ≤ 3 / 2) :
    ‖hTerm n x ν‖ ≤ C₁ * Real.exp (3 / 2 * |Real.log (x / 2)|) := by
  have hcpow : ‖((x / 2 : ℝ) : ℂ) ^ ν‖ ≤ Real.exp (3 / 2 * |Real.log (x / 2)|) := by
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
    have h3 : |ν.re| * |Real.log (x / 2)| ≤ (3 / 2) * |Real.log (x / 2)| :=
      mul_le_mul_of_nonneg_right hre (abs_nonneg _)
    linarith
  calc ‖hTerm n x ν‖
      = ‖((x / 2 : ℝ) : ℂ) ^ ν‖ * ‖(Gamma (ν + 1 + (n : ℂ)))⁻¹‖ := by
        simp only [hTerm, norm_mul]
    _ ≤ Real.exp (3 / 2 * |Real.log (x / 2)|) * C₁ :=
        mul_le_mul hcpow (hC₁ n ν hν) (norm_nonneg _) (Real.exp_pos _).le
    _ = C₁ * Real.exp (3 / 2 * |Real.log (x / 2)|) := by ring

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

private theorem norm_besselJ_diff_le {C₁ : ℝ}
    (hC₁ : ∀ (n : ℕ) (w : ℂ), ‖w‖ ≤ 3 / 2 → ‖(Gamma (w + 1 + (n : ℂ)))⁻¹‖ ≤ C₁)
    {x : ℝ} (hx : 0 < x) {r : ℝ} (hr : |r| ≤ 1 / 2) :
    ‖besselJ (2 * I * (r : ℂ)) (x : ℂ) - besselJ (-2 * I * (r : ℂ)) (x : ℂ)‖ ≤
      4 * C₁ * |r| * (2 + |Real.log (x / 2)|) * Real.exp ((x / 2) ^ 2) := by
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
    summable_besselTerm _ (fun n ↦ norm_hTerm_le_of_pos hC₁ n hx hn1)
  have hs2 : Summable (fun n : ℕ ↦
      (wOf x) ^ n * (n.factorial : ℂ)⁻¹ * hTerm n x (-2 * I * (r : ℂ))) :=
    summable_besselTerm _ (fun n ↦ norm_hTerm_le_of_pos hC₁ n hx hn2)
  have hsub : besselJ (2 * I * (r : ℂ)) (x : ℂ) - besselJ (-2 * I * (r : ℂ)) (x : ℂ) =
      ∑' n, ((wOf x) ^ n * (n.factorial : ℂ)⁻¹ * hTerm n x (2 * I * (r : ℂ)) -
        (wOf x) ^ n * (n.factorial : ℂ)⁻¹ * hTerm n x (-2 * I * (r : ℂ))) := by
    rw [besselJ_eq_tsum x, besselJ_eq_tsum x, Summable.tsum_sub hs1 hs2]
  have hexp : Summable (fun n : ℕ ↦ ‖wOf x‖ ^ n / (n.factorial : ℝ)) :=
    (NormedSpace.expSeries_div_hasSum_exp ‖wOf x‖).summable
  set K : ℝ := 4 * C₁ * |r| * (2 + |Real.log (x / 2)|)
  have hnorm : Summable (fun n : ℕ ↦
      ‖(wOf x) ^ n * (n.factorial : ℂ)⁻¹ * hTerm n x (2 * I * (r : ℂ)) -
        (wOf x) ^ n * (n.factorial : ℂ)⁻¹ * hTerm n x (-2 * I * (r : ℂ))‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (hexp.mul_right K)
    have hle := norm_hTerm_diff_le hC₁ n hx hr
    have hnn : 0 ≤ ‖(wOf x) ^ n * (n.factorial : ℂ)⁻¹‖ := norm_nonneg _
    calc ‖(wOf x) ^ n * (n.factorial : ℂ)⁻¹ * hTerm n x (2 * I * (r : ℂ)) -
            (wOf x) ^ n * (n.factorial : ℂ)⁻¹ * hTerm n x (-2 * I * (r : ℂ))‖
        = ‖(wOf x) ^ n * (n.factorial : ℂ)⁻¹‖ *
            ‖hTerm n x (2 * I * (r : ℂ)) - hTerm n x (-2 * I * (r : ℂ))‖ := by
          rw [← mul_sub, norm_mul]
      _ ≤ ‖(wOf x) ^ n * (n.factorial : ℂ)⁻¹‖ * K :=
          mul_le_mul_of_nonneg_left hle hnn
      _ = (‖wOf x‖ ^ n / (n.factorial : ℝ)) * K := by
          rw [norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
          ring
  rw [hsub]
  calc ‖∑' n, ((wOf x) ^ n * (n.factorial : ℂ)⁻¹ * hTerm n x (2 * I * (r : ℂ)) -
          (wOf x) ^ n * (n.factorial : ℂ)⁻¹ * hTerm n x (-2 * I * (r : ℂ)))‖
      ≤ ∑' n, ‖(wOf x) ^ n * (n.factorial : ℂ)⁻¹ * hTerm n x (2 * I * (r : ℂ)) -
          (wOf x) ^ n * (n.factorial : ℂ)⁻¹ * hTerm n x (-2 * I * (r : ℂ))‖ :=
        norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' n, (‖wOf x‖ ^ n / (n.factorial : ℝ)) * K := by
        refine Summable.tsum_le_tsum (fun n ↦ ?_) hnorm (hexp.mul_right _)
        have hle := norm_hTerm_diff_le hC₁ n hx hr
        have hnn : 0 ≤ ‖(wOf x) ^ n * (n.factorial : ℂ)⁻¹‖ := norm_nonneg _
        calc ‖(wOf x) ^ n * (n.factorial : ℂ)⁻¹ * hTerm n x (2 * I * (r : ℂ)) -
                (wOf x) ^ n * (n.factorial : ℂ)⁻¹ * hTerm n x (-2 * I * (r : ℂ))‖
            = ‖(wOf x) ^ n * (n.factorial : ℂ)⁻¹‖ *
                ‖hTerm n x (2 * I * (r : ℂ)) - hTerm n x (-2 * I * (r : ℂ))‖ := by
              rw [← mul_sub, norm_mul]
          _ ≤ ‖(wOf x) ^ n * (n.factorial : ℂ)⁻¹‖ * K :=
              mul_le_mul_of_nonneg_left hle hnn
          _ = (‖wOf x‖ ^ n / (n.factorial : ℝ)) * K := by
              rw [norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
              ring
    _ = K * ∑' n, ‖wOf x‖ ^ n / (n.factorial : ℝ) := by
        rw [tsum_mul_right]
        ring
    _ = K * Real.exp ‖wOf x‖ := by
        have hexpval : ∑' n : ℕ, ‖wOf x‖ ^ n / (n.factorial : ℝ) = Real.exp ‖wOf x‖ := by
          rw [(NormedSpace.expSeries_div_hasSum_exp ‖wOf x‖).tsum_eq]
          exact (congrFun Real.exp_eq_exp_ℝ ‖wOf x‖).symm
        rw [hexpval]
    _ = K * Real.exp ((x / 2) ^ 2) := by
        have hw : ‖wOf x‖ = (x / 2) ^ 2 := by
          simp only [wOf, norm_neg, norm_pow, norm_div]
          rw [Complex.norm_real, Real.norm_eq_abs, norm_two_complex, abs_of_pos hx]
        rw [hw]

private theorem exists_norm_besselJ_diff_le {b : ℝ} (_hb : 0 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : ℝ), x ∈ Ioc 0 b → ∀ (r : ℝ), |r| ≤ 1 / 2 →
      ‖besselJ (2 * I * (r : ℂ)) (x : ℂ) - besselJ (-2 * I * (r : ℂ)) (x : ℂ)‖ ≤
        C * |r| * (2 + |Real.log (x / 2)|) := by
  obtain ⟨C₁, hC₁n, hC₁⟩ := exists_norm_gamma_inv_le
  refine ⟨4 * C₁ * Real.exp ((b / 2) ^ 2), by positivity, fun x hx r hr ↦ ?_⟩
  have h := norm_besselJ_diff_le hC₁ hx.1 hr
  have hx0 : 0 ≤ x / 2 := div_nonneg (le_of_lt hx.1) (by norm_num)
  have hxpow : Real.exp ((x / 2) ^ 2) ≤ Real.exp ((b / 2) ^ 2) :=
    Real.exp_le_exp.mpr (pow_le_pow_left₀ hx0 (div_le_div_of_nonneg_right hx.2 (by norm_num)) 2)
  calc ‖besselJ (2 * I * (r : ℂ)) (x : ℂ) - besselJ (-2 * I * (r : ℂ)) (x : ℂ)‖
      ≤ 4 * C₁ * |r| * (2 + |Real.log (x / 2)|) * Real.exp ((x / 2) ^ 2) := h
    _ ≤ 4 * C₁ * |r| * (2 + |Real.log (x / 2)|) * Real.exp ((b / 2) ^ 2) :=
        mul_le_mul_of_nonneg_left hxpow (by positivity)
    _ = (4 * C₁ * Real.exp ((b / 2) ^ 2)) * |r| * (2 + |Real.log (x / 2)|) := by ring

/-! ## 5. The normalized kernel on a window meeting the origin -/

private theorem abs_le_abs_sinh (u : ℝ) : |u| ≤ |Real.sinh u| := by
  rw [Real.abs_sinh]
  exact Real.self_le_sinh_iff.mpr (abs_nonneg u)

/-- The normalized Maass `J` kernel of (1.22) is bounded by a constant times
`2 + |log (x/2)|` uniformly in the spectral parameter near zero and in the
argument on the half-open window `(0,b]`.  This is the window-meeting-the-origin
form of `KuznetsovJTransformRZero.exists_norm_maassJ_normalized_kernel_le`, which
assumes `0 < a` and bounds the kernel by a constant without the logarithmic
factor. -/
theorem exists_norm_maassJ_normalized_kernel_le_of_origin {b : ℝ} (hb : 0 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r x : ℝ), 0 < |r| → |r| ≤ 1 / 2 → x ∈ Ioc 0 b →
      ‖((Real.pi / Real.sinh (Real.pi * r) : ℝ) : ℂ) *
        ((besselJ (2 * I * (r : ℂ)) (x : ℂ) - besselJ (-2 * I * (r : ℂ)) (x : ℂ)) *
          (2 * I)⁻¹)‖ ≤ C * (2 + |Real.log (x / 2)|) := by
  obtain ⟨C, hCn, hC⟩ := exists_norm_besselJ_diff_le hb
  refine ⟨C / 2, by positivity, fun r x hr hr2 hx ↦ ?_⟩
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
    _ ≤ (Real.pi / |Real.sinh (Real.pi * r)|) *
          (C * |r| * (2 + |Real.log (x / 2)|) * (1 / 2)) := by
        rw [h2I]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hC x hx r hr2) (by norm_num)) (by positivity)
    _ = ((Real.pi * |r|) / |Real.sinh (Real.pi * r)|) *
          ((C / 2) * (2 + |Real.log (x / 2)|)) := by ring
    _ ≤ 1 * ((C / 2) * (2 + |Real.log (x / 2)|)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [div_le_one hsh2]
        exact hsh
    _ = (C / 2) * (2 + |Real.log (x / 2)|) := by ring

/-! ## 6. The windowed transform at spectral parameter zero -/

private theorem continuousOn_besselJ_ofReal (ν : ℂ) :
    ContinuousOn (fun x : ℝ ↦ besselJ ν (x : ℂ)) (Ioi 0) := by
  intro x hx
  have hxpos : (0 : ℝ) < x := hx
  have hcont : ContinuousAt (fun y : ℝ ↦ besselJ ν (y : ℂ)) x := by
    have h1 : ContinuousAt (besselJ ν) (x : ℂ) :=
      (Complex.analyticAt_besselJ ν (Complex.ofReal_mem_slitPlane.mpr hxpos)).continuousAt
    exact h1.comp Complex.continuous_ofReal.continuousAt
  exact hcont.continuousWithinAt

set_option maxHeartbeats 1000000 in
/-- The windowed Maass `J` transform of (1.22) has a removable value at spectral
parameter zero on a window `[0,b]` that meets the origin, provided the
logarithmic weight `(2 + |log (x/2)|) * |phi x| / x` of the test function is
integrable on `[0,b]`.  This is the window-meeting-the-origin form of
`KuznetsovJTransformRZero.tendsto_maassJTransform_zero`, which assumes `0 < a`
and asks only for continuity of the test function. -/
theorem tendsto_maassJTransform_zero_of_origin {b : ℝ} (hb : 0 < b) {φ : ℝ → ℂ}
    (hφ : Continuous φ)
    (hint : IntegrableOn (fun x : ℝ ↦ (2 + |Real.log (x / 2)|) * ‖φ x‖ * x⁻¹) (Icc 0 b)) :
    Tendsto (fun r : ℝ ↦ if hr : r ≠ 0 then maassJTransform r hr φ 0 b else 0)
      (𝓝[≠] (0 : ℝ))
      (𝓝 (∫ x in Icc 0 b,
        (2 * deriv (fun ν : ℂ ↦ besselJ ν (x : ℂ)) 0) * φ x * ((x⁻¹ : ℝ) : ℂ))) := by
  obtain ⟨C, hCn, hC⟩ := exists_norm_maassJ_normalized_kernel_le_of_origin hb
  let F : ℝ → ℝ → ℂ := fun r x ↦
    ((Real.pi / Real.sinh (Real.pi * r) : ℝ) : ℂ) *
      (((besselJ (2 * I * (r : ℂ)) (x : ℂ) - besselJ (-2 * I * (r : ℂ)) (x : ℂ)) *
        (2 * I)⁻¹) * φ x * ((x⁻¹ : ℝ) : ℂ))
  let f : ℝ → ℂ := fun x ↦
    (2 * deriv (fun ν : ℂ ↦ besselJ ν (x : ℂ)) 0) * φ x * ((x⁻¹ : ℝ) : ℂ)
  let bound : ℝ → ℝ := fun x ↦ C * ((2 + |Real.log (x / 2)|) * ‖φ x‖ * x⁻¹)
  have hFcont : ∀ r : ℝ, ContinuousOn (F r) (Ioc 0 b) := by
    intro r
    have h1 : ContinuousOn (fun x : ℝ ↦ besselJ (2 * I * (r : ℂ)) (x : ℂ)) (Ioc 0 b) :=
      (continuousOn_besselJ_ofReal _).mono Ioc_subset_Ioi_self
    have h2 : ContinuousOn (fun x : ℝ ↦ besselJ (-2 * I * (r : ℂ)) (x : ℂ)) (Ioc 0 b) :=
      (continuousOn_besselJ_ofReal _).mono Ioc_subset_Ioi_self
    have h3 : ContinuousOn (fun x : ℝ ↦ ((x⁻¹ : ℝ) : ℂ)) (Ioc 0 b) := by
      intro x hx
      have hc : ContinuousAt (fun y : ℝ ↦ ((y⁻¹ : ℝ) : ℂ)) x := by
        have hinv : ContinuousAt (fun y : ℝ ↦ (y⁻¹ : ℝ)) x := continuousAt_id.inv₀ hx.1.ne'
        exact Complex.continuous_ofReal.continuousAt.comp hinv
      exact hc.continuousWithinAt
    have h4 : ContinuousOn (fun x : ℝ ↦
        (besselJ (2 * I * (r : ℂ)) (x : ℂ) - besselJ (-2 * I * (r : ℂ)) (x : ℂ)) *
          (2 * I)⁻¹) (Ioc 0 b) := (h1.sub h2).mul continuousOn_const
    have h5 : ContinuousOn (fun x : ℝ ↦
        ((besselJ (2 * I * (r : ℂ)) (x : ℂ) - besselJ (-2 * I * (r : ℂ)) (x : ℂ)) *
          (2 * I)⁻¹) * φ x * ((x⁻¹ : ℝ) : ℂ)) (Ioc 0 b) :=
      (h4.mul hφ.continuousOn).mul h3
    exact continuousOn_const.mul h5
  have hmeas : ∀ᶠ r in 𝓝[≠] (0 : ℝ),
      AEStronglyMeasurable (F r) (volume.restrict (Ioc 0 b)) :=
    Filter.Eventually.of_forall fun r ↦ (hFcont r).aestronglyMeasurable measurableSet_Ioc
  have hbound : ∀ᶠ r in 𝓝[≠] (0 : ℝ),
      ∀ᵐ x ∂volume.restrict (Ioc 0 b), ‖F r x‖ ≤ bound x := by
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
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_
    have hxpos : 0 < x := hx.1
    by_cases hr0 : r = 0
    · subst hr0
      have hsh : Real.sinh (Real.pi * 0) = 0 := by simp
      have hF0 : F 0 x = 0 := by
        simp only [F, hsh, div_zero, Complex.ofReal_zero, zero_mul]
      rw [hF0, norm_zero]
      exact mul_nonneg hCn (by positivity)
    · have hrpos : 0 < |r| := abs_pos.mpr hr0
      have hker := hC r x hrpos hr hx
      have hinv : ‖((x⁻¹ : ℝ) : ℂ)‖ = x⁻¹ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxpos)]
      calc ‖F r x‖
          = ‖((Real.pi / Real.sinh (Real.pi * r) : ℝ) : ℂ) *
              ((besselJ (2 * I * (r : ℂ)) (x : ℂ) -
                besselJ (-2 * I * (r : ℂ)) (x : ℂ)) * (2 * I)⁻¹)‖ *
            ‖φ x‖ * ‖((x⁻¹ : ℝ) : ℂ)‖ := by
            simp only [F, norm_mul]
            ring
        _ ≤ (C * (2 + |Real.log (x / 2)|)) * ‖φ x‖ * x⁻¹ := by
            rw [hinv]
            exact mul_le_mul (mul_le_mul_of_nonneg_right hker (norm_nonneg _)) le_rfl
              (inv_nonneg.mpr hxpos.le) (by positivity)
        _ = bound x := by simp only [bound]; ring
  have hboundint : Integrable bound (volume.restrict (Ioc 0 b)) := by
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact hint.const_mul C
  have hlim : ∀ᵐ x ∂volume.restrict (Ioc 0 b),
      Tendsto (fun r : ℝ ↦ F r x) (𝓝[≠] (0 : ℝ)) (𝓝 (f x)) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_
    have hxpos : (0 : ℝ) < x := hx.1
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
  have htarget : Tendsto (fun r : ℝ ↦ ∫ x in Icc 0 b, F r x) (𝓝[≠] (0 : ℝ))
      (𝓝 (∫ x in Icc 0 b, f x)) := by
    have h1 : (fun r : ℝ ↦ ∫ x in Icc 0 b, F r x) =
        (fun r : ℝ ↦ ∫ x in Ioc 0 b, F r x) := by
      funext r
      exact (setIntegral_congr_set Ioc_ae_eq_Icc (f := F r)).symm
    have h2 : ∫ x in Icc 0 b, f x = ∫ x in Ioc 0 b, f x :=
      (setIntegral_congr_set Ioc_ae_eq_Icc (f := f)).symm
    rw [h1, h2]
    exact hdct
  refine htarget.congr fun r ↦ ?_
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

end KuznetsovJTransformRZeroOrigin
end GoldbachCircleToolkit
