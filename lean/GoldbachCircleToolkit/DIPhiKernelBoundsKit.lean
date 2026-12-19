import Mathlib

/-!
# The trivial estimates that the printed (5.6) and (5.7) yield

Deshouillers--Iwaniec, *Kloosterman sums and Fourier coefficients of cusp forms*,
Invent. Math. **70** (1982), 219--288.

Printed p. 260 gives the kernel `Φ` of the hybrid large sieve in two forms

  (5.6)  `Φ(x) = √π i K³ ∫_0^∞ e^{-(ξK)²} ξ th ξ sin(x ch ξ) dξ`
  (5.7)  `x Φ(x) = √π i K³ ∫_0^∞ e^{-(ξK)²} (1 − ξ th ξ − 2ξ²K²) cos(x ch ξ) dξ/ch ξ`

and then writes

  When treated trivially (5.6) yields `Φ(x) ≪ 1` while (5.7) yields
  `Φ(x) ≪ x^{-1}K²`.  Therefore it is optimal to use (5.6) if `c > K^{-2}N`
  and (5.7) if `c ≦ K^{-2}N`.

## What this module does and does not do

This module does **not** prove (5.6) or (5.7).  Those identities are derived
from the printed definition

  `Φ(x) = ∫_{-∞}^{∞} t² e^{-(t/K)²} ∫_{-i}^{i} K_{2it}(x v) dv/v`,

whose printed line stops after `dv/v` and does not write the outer `dt`.  It
needs the contour integral of the modified Bessel function of imaginary order;
nothing here touches it.  What this module proves is the estimate step
that the printed sentence calls *treated trivially*: the absolute value of the
right-hand side of (5.6) is at most `π/4` for every `x`, and the absolute value
of the right-hand side of (5.7) is at most `π K² + π/4` for every `x`, so for
`1 ≤ K` it is at most `(5π/4) K²`.  Because (5.6) and (5.7) are not proved
here, the statements below are bounds on the displayed integrals themselves and
not on the function `Φ`.

## Where the constants come from

* `th ξ ≤ ξ` for `0 ≤ ξ`, and `|sin| ≤ 1`.  The (5.6) integrand is therefore
  bounded in absolute value by `ξ² e^{-(ξK)²}`, and
  `∫_0^∞ ξ² e^{-(ξK)²} dξ = √π / (4 K³)` for `K > 0`.  Multiplying by
  `√π K³` gives `π/4`.
* `1/ch ξ ≤ 1`, `|1 − ξ th ξ − 2ξ²K²| ≤ 1 + ξ² + 2ξ²K²`, and `|cos| ≤ 1`.  The
  (5.7) integrand is therefore bounded by `(1 + ξ² + 2ξ²K²) e^{-(ξK)²}`, and
  `∫_0^∞ e^{-(ξK)²} dξ = √π/(2K)`,
  `∫_0^∞ ξ² e^{-(ξK)²} dξ = √π/(4K³)`.  Multiplying by `√π K³` gives
  `π K²/2 + π(1 + 2K²)/4 = π K² + π/4`.

Both half-line Gaussian moments are `integral_rpow_mul_exp_neg_mul_rpow` at
`p = 2`, together with `Γ(1/2) = √π` and `Γ(3/2) = √π/2`.  Integrability on
`Ioi 0` is `integrableOn_rpow_mul_exp_neg_mul_sq`, and `tanh` is shown
continuous from `Real.tanh_eq_sinh_div_cosh`.

## What is this module's own hypothesis

`0 < K` is this module's own; the printed displays do not state it.  The
derivation divides by `K³` — the closed forms of the two moments contain `K⁻¹`
and `(K³)⁻¹` — so the constants `π/4` and `π K² + π/4` are obtained only for
`0 < K`, and the printed kernel `Φ` is itself undefined at `K = 0`, where its
integrand contains `e^{-(t/K)²}`.  The extra hypothesis `1 ≤ K` is used only
to turn `π K² + π/4` into `(5π/4) K²`, which is the printed `≪ K²`.

## Declarations

| Lean declaration | paper |
| :--- | :--- |
| `phiKernel56` | the right-hand side of the printed (5.6) |
| `phiKernel57` | the right-hand side of the printed (5.7) |
| `norm_phiKernel56_le` | `π/4` in the printed `Φ(x) ≪ 1` step (needs (5.6)) |
| `norm_phiKernel57_le` | `π K² + π/4` in the printed `x Φ(x) ≪ K²` step (needs (5.7)) |
| `norm_phiKernel57_le_of_one_le` | the same with `π K² + π/4 ≤ (5π/4) K²` for `1 ≤ K` |
-/

public section

open MeasureTheory Filter Set

open scoped Topology

namespace GoldbachCircleToolkit

namespace DIPhiKernelBounds

/-- The right-hand side of the printed (5.6):
`√π i K³ ∫_0^∞ e^{-(ξK)²} ξ th ξ sin(x ch ξ) dξ`. -/
noncomputable def phiKernel56 (K x : ℝ) : ℂ :=
  Complex.I * ((Real.sqrt Real.pi * K ^ 3 *
    ∫ ξ in Ioi (0 : ℝ), Real.exp (-(ξ * K) ^ 2) * ξ * Real.tanh ξ *
      Real.sin (x * Real.cosh ξ) : ℝ) : ℂ)

/-- The right-hand side of the printed (5.7):
`√π i K³ ∫_0^∞ e^{-(ξK)²} (1 − ξ th ξ − 2ξ²K²) cos(x ch ξ) dξ/ch ξ`. -/
noncomputable def phiKernel57 (K x : ℝ) : ℂ :=
  Complex.I * ((Real.sqrt Real.pi * K ^ 3 *
    ∫ ξ in Ioi (0 : ℝ), Real.exp (-(ξ * K) ^ 2) *
      (1 - ξ * Real.tanh ξ - 2 * ξ ^ 2 * K ^ 2) * Real.cos (x * Real.cosh ξ) /
      Real.cosh ξ : ℝ) : ℂ)

/-! ### Elementary bounds on `tanh` -/

/-- `0 ≤ tanh ξ` for `0 ≤ ξ`. -/
private theorem tanh_nonneg_of_nonneg {ξ : ℝ} (hξ : 0 ≤ ξ) : 0 ≤ Real.tanh ξ := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.mpr hξ) (Real.cosh_pos ξ).le

/-- The derivative of `t ↦ t cosh t − sinh t` is `t sinh t`. -/
private theorem hasDerivAt_mul_cosh_sub_sinh (t : ℝ) :
    HasDerivAt (fun s : ℝ => s * Real.cosh s - Real.sinh s) (t * Real.sinh t) t := by
  have h1 := (hasDerivAt_id' t).mul (Real.hasDerivAt_cosh t)
  have h2 := h1.sub (Real.hasDerivAt_sinh t)
  exact h2.congr_deriv (by ring)

/-- `tanh ξ ≤ ξ` for `0 ≤ ξ`. -/
private theorem tanh_le_self_of_nonneg {ξ : ℝ} (hξ : 0 ≤ ξ) : Real.tanh ξ ≤ ξ := by
  rw [Real.tanh_eq_sinh_div_cosh, div_le_iff₀ (Real.cosh_pos ξ)]
  have hmono : MonotoneOn (fun t : ℝ => t * Real.cosh t - Real.sinh t) (Set.Icc 0 ξ) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 ξ)
    · exact (by fun_prop : Continuous fun t : ℝ =>
        t * Real.cosh t - Real.sinh t).continuousOn
    · intro t ht
      rw [interior_Icc] at ht
      exact (hasDerivAt_mul_cosh_sub_sinh t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hasDerivAt_mul_cosh_sub_sinh t).deriv]
      exact mul_nonneg ht.1.le (Real.sinh_nonneg_iff.mpr ht.1.le)
  have h0 : (0 : ℝ) * Real.cosh 0 - Real.sinh 0 = 0 := by simp
  have hle := hmono (Set.left_mem_Icc.mpr hξ) (Set.right_mem_Icc.mpr hξ) hξ
  linarith

/-- `tanh` is continuous; the pinned Mathlib has no `Real.continuous_tanh`, so
this is `sinh / cosh` with `cosh ξ ≠ 0`. -/
private theorem continuous_tanh : Continuous Real.tanh := by
  refine Continuous.congr ?_ (fun ξ => (Real.tanh_eq_sinh_div_cosh ξ).symm)
  exact Real.continuous_sinh.div Real.continuous_cosh (fun ξ => (Real.cosh_pos ξ).ne')

/-! ### The two printed half-line Gaussian moments -/

/-- `∫_0^∞ e^{-(ξK)²} dξ = √π / (2K)` for `0 < K`. -/
private theorem integral_exp_neg_sq_mul {K : ℝ} (hK : 0 < K) :
    ∫ ξ in Ioi (0 : ℝ), Real.exp (-(K ^ 2) * ξ ^ 2) = Real.sqrt Real.pi / (2 * K) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 0) (b := K ^ 2)
    (by norm_num) (by norm_num) (by positivity)
  have hfun : ∫ ξ in Ioi (0 : ℝ), Real.exp (-(K ^ 2) * ξ ^ 2) =
      ∫ ξ in Ioi (0 : ℝ), ξ ^ (0 : ℝ) * Real.exp (-(K ^ 2) * ξ ^ (2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun ξ _ => ?_)
    rw [Real.rpow_zero, one_mul, Real.rpow_two]
  rw [hfun, h]
  have hpow : (K ^ 2) ^ (-((0 : ℝ) + 1) / 2) = K⁻¹ := by
    rw [show -((0 : ℝ) + 1) / 2 = (1 / 2 : ℝ) * (-1 : ℝ) by norm_num,
      Real.rpow_mul (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_sq hK.le,
      Real.rpow_neg hK.le, Real.rpow_one]
  have hg : Real.Gamma (((0 : ℝ) + 1) / 2) = Real.sqrt Real.pi := by
    have h1 : ((0 : ℝ) + 1) / 2 = 1 / 2 := by norm_num
    rw [h1, Real.Gamma_one_half_eq]
  rw [hpow, hg]
  have hfin : K⁻¹ * (1 / 2) * Real.sqrt Real.pi = Real.sqrt Real.pi / (2 * K) := by
    field_simp [hK.ne']
  exact hfin

/-- `∫_0^∞ ξ² e^{-(ξK)²} dξ = √π / (4K³)` for `0 < K`. -/
private theorem integral_sq_mul_exp_neg_sq_mul {K : ℝ} (hK : 0 < K) :
    ∫ ξ in Ioi (0 : ℝ), ξ ^ 2 * Real.exp (-(K ^ 2) * ξ ^ 2) =
      Real.sqrt Real.pi / (4 * K ^ 3) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2) (b := K ^ 2)
    (by norm_num) (by norm_num) (by positivity)
  have hfun : ∫ ξ in Ioi (0 : ℝ), ξ ^ 2 * Real.exp (-(K ^ 2) * ξ ^ 2) =
      ∫ ξ in Ioi (0 : ℝ), ξ ^ (2 : ℝ) * Real.exp (-(K ^ 2) * ξ ^ (2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun ξ _ => ?_)
    rw [Real.rpow_two]
  rw [hfun, h]
  have hpow : (K ^ 2) ^ (-((2 : ℝ) + 1) / 2) = (K ^ 3)⁻¹ := by
    rw [show -((2 : ℝ) + 1) / 2 = (1 / 2 : ℝ) * (-3 : ℝ) by norm_num,
      Real.rpow_mul (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_sq hK.le]
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hK.le,
      Real.rpow_natCast]
  have hg : Real.Gamma (((2 : ℝ) + 1) / 2) = Real.sqrt Real.pi / 2 := by
    have h1 := Real.Gamma_nat_add_half 1
    have h2 : (2 * 1 - 1 : ℕ).doubleFactorial = 1 := by decide
    rw [h2] at h1
    have h3 : (((1 : ℕ) : ℝ) + 1 / 2) = ((2 : ℝ) + 1) / 2 := by norm_num
    rw [h3] at h1
    have h4 : ((1 : ℕ) : ℝ) * Real.sqrt Real.pi / 2 ^ (1 : ℕ) = Real.sqrt Real.pi / 2 := by
      norm_num
    rw [h4] at h1
    exact h1
  rw [hpow, hg]
  have hfin : (K ^ 3)⁻¹ * (1 / 2) * (Real.sqrt Real.pi / 2) =
      Real.sqrt Real.pi / (4 * K ^ 3) := by
    field_simp [hK.ne']
    ring
  exact hfin

/-! ### Integrability of the dominating functions -/

/-- `e^{-(ξK)²}` is integrable on `Ioi 0` for `0 < K`. -/
private theorem integrable_exp_neg_sq_mul {K : ℝ} (hK : 0 < K) :
    Integrable (fun ξ : ℝ => Real.exp (-(K ^ 2) * ξ ^ 2)) (volume.restrict (Ioi (0 : ℝ))) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_sq (b := K ^ 2) (by positivity) (s := 0) (by norm_num)
  have h2 : (fun ξ : ℝ => Real.exp (-(K ^ 2) * ξ ^ 2)) =
      (fun ξ : ℝ => ξ ^ (0 : ℝ) * Real.exp (-(K ^ 2) * ξ ^ 2)) := by
    funext ξ
    rw [Real.rpow_zero, one_mul]
  rw [h2]
  exact h

/-- `ξ² e^{-(ξK)²}` is integrable on `Ioi 0` for `0 < K`. -/
private theorem integrable_sq_mul_exp_neg_sq_mul {K : ℝ} (hK : 0 < K) :
    Integrable (fun ξ : ℝ => ξ ^ 2 * Real.exp (-(K ^ 2) * ξ ^ 2))
      (volume.restrict (Ioi (0 : ℝ))) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_sq (b := K ^ 2) (by positivity) (s := 2) (by norm_num)
  have h2 : (fun ξ : ℝ => ξ ^ 2 * Real.exp (-(K ^ 2) * ξ ^ 2)) =
      (fun ξ : ℝ => ξ ^ (2 : ℝ) * Real.exp (-(K ^ 2) * ξ ^ 2)) := by
    funext ξ
    rw [Real.rpow_two]
  rw [h2]
  exact h

/-- `(1 + ξ² + 2ξ²K²) e^{-(ξK)²}` is integrable on `Ioi 0` for `0 < K`. -/
private theorem integrable_phiKernel57Dominator {K : ℝ} (hK : 0 < K) :
    Integrable (fun ξ : ℝ => Real.exp (-(K ^ 2) * ξ ^ 2) *
      (1 + ξ ^ 2 + 2 * ξ ^ 2 * K ^ 2)) (volume.restrict (Ioi (0 : ℝ))) := by
  have h0 := integrable_exp_neg_sq_mul hK
  have h2 := integrable_sq_mul_exp_neg_sq_mul hK
  have hsum : (fun ξ : ℝ => Real.exp (-(K ^ 2) * ξ ^ 2) *
      (1 + ξ ^ 2 + 2 * ξ ^ 2 * K ^ 2)) =
      (fun ξ : ℝ => (Real.exp (-(K ^ 2) * ξ ^ 2) + ξ ^ 2 * Real.exp (-(K ^ 2) * ξ ^ 2)) +
        2 * K ^ 2 * (ξ ^ 2 * Real.exp (-(K ^ 2) * ξ ^ 2))) := by
    funext ξ
    ring
  rw [hsum]
  exact (h0.add h2).add (h2.const_mul (2 * K ^ 2))

/-! ### Pointwise bounds on the two printed integrands -/

/-- The (5.6) integrand is bounded by `ξ² e^{-(ξK)²}` for `0 ≤ ξ`. -/
private theorem norm_phiKernel56Integrand_le (K x ξ : ℝ) (hξ : 0 ≤ ξ) :
    ‖Real.exp (-(ξ * K) ^ 2) * ξ * Real.tanh ξ * Real.sin (x * Real.cosh ξ)‖ ≤
      ξ ^ 2 * Real.exp (-(K ^ 2) * ξ ^ 2) := by
  rw [Real.norm_eq_abs]
  have hexp : Real.exp (-(ξ * K) ^ 2) = Real.exp (-(K ^ 2) * ξ ^ 2) := by
    congr 1
    ring
  have habs : |Real.exp (-(ξ * K) ^ 2) * ξ * Real.tanh ξ * Real.sin (x * Real.cosh ξ)| =
      Real.exp (-(ξ * K) ^ 2) * ξ * Real.tanh ξ * |Real.sin (x * Real.cosh ξ)| := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hξ,
      abs_of_nonneg (tanh_nonneg_of_nonneg hξ)]
  rw [habs, hexp]
  have hsin : |Real.sin (x * Real.cosh ξ)| ≤ 1 := Real.abs_sin_le_one _
  have htanh : Real.tanh ξ ≤ ξ := tanh_le_self_of_nonneg hξ
  calc Real.exp (-(K ^ 2) * ξ ^ 2) * ξ * Real.tanh ξ * |Real.sin (x * Real.cosh ξ)|
      ≤ Real.exp (-(K ^ 2) * ξ ^ 2) * ξ * Real.tanh ξ * 1 :=
        mul_le_mul_of_nonneg_left hsin
          (mul_nonneg (mul_nonneg (Real.exp_pos _).le hξ) (tanh_nonneg_of_nonneg hξ))
    _ = Real.exp (-(K ^ 2) * ξ ^ 2) * (ξ * Real.tanh ξ) := by ring
    _ ≤ Real.exp (-(K ^ 2) * ξ ^ 2) * (ξ * ξ) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htanh hξ) (Real.exp_pos _).le
    _ = ξ ^ 2 * Real.exp (-(K ^ 2) * ξ ^ 2) := by ring

/-- `|1 − ξ th ξ − 2ξ²K²| ≤ 1 + ξ² + 2ξ²K²` for `0 ≤ ξ`. -/
private theorem abs_one_sub_tanh_le (K ξ : ℝ) (hξ : 0 ≤ ξ) :
    |1 - ξ * Real.tanh ξ - 2 * ξ ^ 2 * K ^ 2| ≤ 1 + ξ ^ 2 + 2 * ξ ^ 2 * K ^ 2 := by
  have h1 : |1 - ξ * Real.tanh ξ - 2 * ξ ^ 2 * K ^ 2| ≤
      |1 - ξ * Real.tanh ξ| + |2 * ξ ^ 2 * K ^ 2| := abs_sub _ _
  have h2 : |1 - ξ * Real.tanh ξ| ≤ 1 + |ξ * Real.tanh ξ| := by
    simpa only [abs_one] using abs_sub (1 : ℝ) (ξ * Real.tanh ξ)
  have h3 : |ξ * Real.tanh ξ| = ξ * Real.tanh ξ :=
    abs_of_nonneg (mul_nonneg hξ (tanh_nonneg_of_nonneg hξ))
  have h4 : |2 * ξ ^ 2 * K ^ 2| = 2 * ξ ^ 2 * K ^ 2 := abs_of_nonneg (by positivity)
  have h5 : ξ * Real.tanh ξ ≤ ξ ^ 2 := by
    have h := mul_le_mul_of_nonneg_left (tanh_le_self_of_nonneg hξ) hξ
    rwa [← sq] at h
  linarith

/-- The (5.7) integrand is bounded by `(1 + ξ² + 2ξ²K²) e^{-(ξK)²}` for `0 ≤ ξ`. -/
private theorem norm_phiKernel57Integrand_le (K x ξ : ℝ) (hξ : 0 ≤ ξ) :
    ‖Real.exp (-(ξ * K) ^ 2) * (1 - ξ * Real.tanh ξ - 2 * ξ ^ 2 * K ^ 2) *
      Real.cos (x * Real.cosh ξ) / Real.cosh ξ‖ ≤
      Real.exp (-(K ^ 2) * ξ ^ 2) * (1 + ξ ^ 2 + 2 * ξ ^ 2 * K ^ 2) := by
  rw [Real.norm_eq_abs]
  have hexp : Real.exp (-(ξ * K) ^ 2) = Real.exp (-(K ^ 2) * ξ ^ 2) := by
    congr 1
    ring
  have hcosh : 0 < Real.cosh ξ := Real.cosh_pos ξ
  have habs : |Real.exp (-(ξ * K) ^ 2) * (1 - ξ * Real.tanh ξ - 2 * ξ ^ 2 * K ^ 2) *
      Real.cos (x * Real.cosh ξ) / Real.cosh ξ| =
      Real.exp (-(ξ * K) ^ 2) * |1 - ξ * Real.tanh ξ - 2 * ξ ^ 2 * K ^ 2| *
      |Real.cos (x * Real.cosh ξ)| * (Real.cosh ξ)⁻¹ := by
    rw [div_eq_mul_inv, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos (inv_pos.mpr hcosh)]
  rw [habs, hexp]
  have hmid := abs_one_sub_tanh_le K ξ hξ
  have hcos : |Real.cos (x * Real.cosh ξ)| ≤ 1 := Real.abs_cos_le_one _
  have hinv : (Real.cosh ξ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_cosh ξ)
  have hnn2 : 0 ≤ Real.exp (-(K ^ 2) * ξ ^ 2) * (1 + ξ ^ 2 + 2 * ξ ^ 2 * K ^ 2) := by
    positivity
  calc Real.exp (-(K ^ 2) * ξ ^ 2) * |1 - ξ * Real.tanh ξ - 2 * ξ ^ 2 * K ^ 2| *
        |Real.cos (x * Real.cosh ξ)| * (Real.cosh ξ)⁻¹
      ≤ Real.exp (-(K ^ 2) * ξ ^ 2) * (1 + ξ ^ 2 + 2 * ξ ^ 2 * K ^ 2) *
        |Real.cos (x * Real.cosh ξ)| * (Real.cosh ξ)⁻¹ := by
        refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hcosh.le)
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        exact mul_le_mul_of_nonneg_left hmid (Real.exp_pos _).le
    _ ≤ Real.exp (-(K ^ 2) * ξ ^ 2) * (1 + ξ ^ 2 + 2 * ξ ^ 2 * K ^ 2) *
        1 * (Real.cosh ξ)⁻¹ := by
        refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hcosh.le)
        exact mul_le_mul_of_nonneg_left hcos hnn2
    _ ≤ Real.exp (-(K ^ 2) * ξ ^ 2) * (1 + ξ ^ 2 + 2 * ξ ^ 2 * K ^ 2) * 1 * 1 := by
        exact mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = Real.exp (-(K ^ 2) * ξ ^ 2) * (1 + ξ ^ 2 + 2 * ξ ^ 2 * K ^ 2) := by ring

/-! ### Integrability of the two printed integrands -/

/-- The (5.6) integrand is strongly measurable on `Ioi 0`. -/
private theorem aestronglyMeasurable_phiKernel56Integrand (K x : ℝ) :
    AEStronglyMeasurable (fun ξ : ℝ => Real.exp (-(ξ * K) ^ 2) * ξ * Real.tanh ξ *
      Real.sin (x * Real.cosh ξ)) (volume.restrict (Ioi (0 : ℝ))) := by
  have h1 : Continuous (fun ξ : ℝ => Real.exp (-(ξ * K) ^ 2)) := by fun_prop
  have h4 : Continuous (fun ξ : ℝ => Real.sin (x * Real.cosh ξ)) :=
    Real.continuous_sin.comp (continuous_const.mul Real.continuous_cosh)
  exact (((h1.mul continuous_id).mul continuous_tanh).mul h4).aestronglyMeasurable

/-- The (5.7) integrand is strongly measurable on `Ioi 0`. -/
private theorem aestronglyMeasurable_phiKernel57Integrand (K x : ℝ) :
    AEStronglyMeasurable (fun ξ : ℝ => Real.exp (-(ξ * K) ^ 2) *
      (1 - ξ * Real.tanh ξ - 2 * ξ ^ 2 * K ^ 2) * Real.cos (x * Real.cosh ξ) /
      Real.cosh ξ) (volume.restrict (Ioi (0 : ℝ))) := by
  have h1 : Continuous (fun ξ : ℝ => Real.exp (-(ξ * K) ^ 2)) := by fun_prop
  have h2a : Continuous (fun ξ : ℝ => ξ * Real.tanh ξ) := continuous_id.mul continuous_tanh
  have h2b : Continuous (fun ξ : ℝ => 2 * ξ ^ 2 * K ^ 2) := by fun_prop
  have h2 : Continuous (fun ξ : ℝ => 1 - ξ * Real.tanh ξ - 2 * ξ ^ 2 * K ^ 2) := by
    have ha : Continuous (fun ξ : ℝ => 1 - ξ * Real.tanh ξ) := continuous_const.sub h2a
    exact ha.sub h2b
  have h3 : Continuous (fun ξ : ℝ => Real.cos (x * Real.cosh ξ)) :=
    Real.continuous_cos.comp (continuous_const.mul Real.continuous_cosh)
  have hnum : Continuous (fun ξ : ℝ => Real.exp (-(ξ * K) ^ 2) *
      (1 - ξ * Real.tanh ξ - 2 * ξ ^ 2 * K ^ 2) * Real.cos (x * Real.cosh ξ)) :=
    (h1.mul h2).mul h3
  exact (hnum.div Real.continuous_cosh (fun ξ => (Real.cosh_pos ξ).ne')).aestronglyMeasurable

/-- The (5.6) integrand is integrable on `Ioi 0` for `0 < K`. -/
private theorem integrable_phiKernel56Integrand {K : ℝ} (hK : 0 < K) (x : ℝ) :
    Integrable (fun ξ : ℝ => Real.exp (-(ξ * K) ^ 2) * ξ * Real.tanh ξ *
      Real.sin (x * Real.cosh ξ)) (volume.restrict (Ioi (0 : ℝ))) := by
  refine (integrable_sq_mul_exp_neg_sq_mul hK).mono'
    (aestronglyMeasurable_phiKernel56Integrand K x) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
  exact norm_phiKernel56Integrand_le K x ξ (le_of_lt hξ)

/-- The (5.7) integrand is integrable on `Ioi 0` for `0 < K`. -/
private theorem integrable_phiKernel57Integrand {K : ℝ} (hK : 0 < K) (x : ℝ) :
    Integrable (fun ξ : ℝ => Real.exp (-(ξ * K) ^ 2) *
      (1 - ξ * Real.tanh ξ - 2 * ξ ^ 2 * K ^ 2) * Real.cos (x * Real.cosh ξ) /
      Real.cosh ξ) (volume.restrict (Ioi (0 : ℝ))) := by
  refine (integrable_phiKernel57Dominator hK).mono'
    (aestronglyMeasurable_phiKernel57Integrand K x) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
  exact norm_phiKernel57Integrand_le K x ξ (le_of_lt hξ)

/-! ### The two printed estimates -/

/-- The estimate obtained by treating the printed (5.6) trivially: for `0 < K`
and every `x`,
`|√π i K³ ∫_0^∞ e^{-(ξK)²} ξ th ξ sin(x ch ξ) dξ| ≤ π/4`.  Conditional on
(5.6), which is not proved here, this is the `Φ(x) ≪ 1` of the printed
sentence, with the explicit constant. -/
theorem norm_phiKernel56_le {K : ℝ} (hK : 0 < K) (x : ℝ) :
    ‖phiKernel56 K x‖ ≤ Real.pi / 4 := by
  have hint := integrable_phiKernel56Integrand hK x
  have hdom := integrable_sq_mul_exp_neg_sq_mul hK
  have hnorm : ‖phiKernel56 K x‖ =
      Real.sqrt Real.pi * K ^ 3 *
        |∫ ξ in Ioi (0 : ℝ), Real.exp (-(ξ * K) ^ 2) * ξ * Real.tanh ξ *
          Real.sin (x * Real.cosh ξ)| := by
    rw [phiKernel56, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hK.le 3))]
  rw [hnorm]
  have h1 : |∫ ξ in Ioi (0 : ℝ), Real.exp (-(ξ * K) ^ 2) * ξ * Real.tanh ξ *
      Real.sin (x * Real.cosh ξ)| ≤
      ∫ ξ in Ioi (0 : ℝ), ‖Real.exp (-(ξ * K) ^ 2) * ξ * Real.tanh ξ *
        Real.sin (x * Real.cosh ξ)‖ := by
    simpa only [Real.norm_eq_abs] using
      (MeasureTheory.norm_integral_le_integral_norm
        (fun ξ : ℝ => Real.exp (-(ξ * K) ^ 2) * ξ * Real.tanh ξ * Real.sin (x * Real.cosh ξ))
        (μ := volume.restrict (Ioi (0 : ℝ))))
  have h2 : ∫ ξ in Ioi (0 : ℝ), ‖Real.exp (-(ξ * K) ^ 2) * ξ * Real.tanh ξ *
      Real.sin (x * Real.cosh ξ)‖ ≤
      ∫ ξ in Ioi (0 : ℝ), ξ ^ 2 * Real.exp (-(K ^ 2) * ξ ^ 2) := by
    refine MeasureTheory.integral_mono_ae hint.norm hdom ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
    exact norm_phiKernel56Integrand_le K x ξ (le_of_lt hξ)
  have h3 : ∫ ξ in Ioi (0 : ℝ), ξ ^ 2 * Real.exp (-(K ^ 2) * ξ ^ 2) =
      Real.sqrt Real.pi / (4 * K ^ 3) := integral_sq_mul_exp_neg_sq_mul hK
  calc Real.sqrt Real.pi * K ^ 3 *
        |∫ ξ in Ioi (0 : ℝ), Real.exp (-(ξ * K) ^ 2) * ξ * Real.tanh ξ *
          Real.sin (x * Real.cosh ξ)|
      ≤ Real.sqrt Real.pi * K ^ 3 *
          ∫ ξ in Ioi (0 : ℝ), ‖Real.exp (-(ξ * K) ^ 2) * ξ * Real.tanh ξ *
            Real.sin (x * Real.cosh ξ)‖ :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hK.le 3))
    _ ≤ Real.sqrt Real.pi * K ^ 3 *
          ∫ ξ in Ioi (0 : ℝ), ξ ^ 2 * Real.exp (-(K ^ 2) * ξ ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hK.le 3))
    _ = Real.sqrt Real.pi * K ^ 3 * (Real.sqrt Real.pi / (4 * K ^ 3)) := by rw [h3]
    _ = Real.pi / 4 := by
        have hsqrt : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
          Real.mul_self_sqrt Real.pi_pos.le
        have hne3 : K ^ 3 ≠ 0 := pow_ne_zero 3 hK.ne'
        have hq : K ^ 3 / (4 * K ^ 3) = 1 / 4 := by
          rw [div_eq_div_iff (mul_ne_zero (by norm_num) hne3) (by norm_num)]
          ring
        calc Real.sqrt Real.pi * K ^ 3 * (Real.sqrt Real.pi / (4 * K ^ 3))
            = (Real.sqrt Real.pi * Real.sqrt Real.pi) * (K ^ 3 / (4 * K ^ 3)) := by ring
          _ = (Real.sqrt Real.pi * Real.sqrt Real.pi) * (1 / 4) := by rw [hq]
          _ = Real.pi / 4 := by rw [hsqrt]; ring

/-- The estimate obtained by treating the printed (5.7) trivially: for `0 < K`
and every `x`,
`|√π i K³ ∫_0^∞ e^{-(ξK)²} (1 − ξ th ξ − 2ξ²K²) cos(x ch ξ) dξ/ch ξ| ≤ π K² + π/4`.
Conditional on (5.7), which is not proved here, the left-hand side is
`x Φ(x)`, so this is the `x Φ(x) ≪ K²` behind the printed
`Φ(x) ≪ x^{-1}K²`, with the explicit constant. -/
theorem norm_phiKernel57_le {K : ℝ} (hK : 0 < K) (x : ℝ) :
    ‖phiKernel57 K x‖ ≤ Real.pi * K ^ 2 + Real.pi / 4 := by
  have hint := integrable_phiKernel57Integrand hK x
  have hdom := integrable_phiKernel57Dominator hK
  have hnorm : ‖phiKernel57 K x‖ =
      Real.sqrt Real.pi * K ^ 3 *
        |∫ ξ in Ioi (0 : ℝ), Real.exp (-(ξ * K) ^ 2) *
          (1 - ξ * Real.tanh ξ - 2 * ξ ^ 2 * K ^ 2) * Real.cos (x * Real.cosh ξ) /
          Real.cosh ξ| := by
    rw [phiKernel57, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hK.le 3))]
  rw [hnorm]
  have h1 : |∫ ξ in Ioi (0 : ℝ), Real.exp (-(ξ * K) ^ 2) *
      (1 - ξ * Real.tanh ξ - 2 * ξ ^ 2 * K ^ 2) * Real.cos (x * Real.cosh ξ) /
      Real.cosh ξ| ≤
      ∫ ξ in Ioi (0 : ℝ), ‖Real.exp (-(ξ * K) ^ 2) *
        (1 - ξ * Real.tanh ξ - 2 * ξ ^ 2 * K ^ 2) * Real.cos (x * Real.cosh ξ) /
        Real.cosh ξ‖ := by
    rw [← Real.norm_eq_abs]
    exact MeasureTheory.norm_integral_le_integral_norm
      (fun ξ : ℝ => Real.exp (-(ξ * K) ^ 2) *
        (1 - ξ * Real.tanh ξ - 2 * ξ ^ 2 * K ^ 2) * Real.cos (x * Real.cosh ξ) /
        Real.cosh ξ)
      (μ := volume.restrict (Ioi (0 : ℝ)))
  have h2 : ∫ ξ in Ioi (0 : ℝ), ‖Real.exp (-(ξ * K) ^ 2) *
      (1 - ξ * Real.tanh ξ - 2 * ξ ^ 2 * K ^ 2) * Real.cos (x * Real.cosh ξ) /
      Real.cosh ξ‖ ≤
      ∫ ξ in Ioi (0 : ℝ), Real.exp (-(K ^ 2) * ξ ^ 2) *
        (1 + ξ ^ 2 + 2 * ξ ^ 2 * K ^ 2) := by
    refine MeasureTheory.integral_mono_ae hint.norm hdom ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
    exact norm_phiKernel57Integrand_le K x ξ (le_of_lt hξ)
  have h3 : ∫ ξ in Ioi (0 : ℝ), Real.exp (-(K ^ 2) * ξ ^ 2) *
      (1 + ξ ^ 2 + 2 * ξ ^ 2 * K ^ 2) =
      Real.sqrt Real.pi / (2 * K) + (1 + 2 * K ^ 2) * (Real.sqrt Real.pi / (4 * K ^ 3)) := by
    have hI1 := integrable_exp_neg_sq_mul hK
    have hI2' : Integrable (fun ξ : ℝ => (1 + 2 * K ^ 2) *
        (ξ ^ 2 * Real.exp (-(K ^ 2) * ξ ^ 2))) (volume.restrict (Ioi (0 : ℝ))) :=
      (integrable_sq_mul_exp_neg_sq_mul hK).const_mul (1 + 2 * K ^ 2)
    calc ∫ ξ in Ioi (0 : ℝ), Real.exp (-(K ^ 2) * ξ ^ 2) * (1 + ξ ^ 2 + 2 * ξ ^ 2 * K ^ 2)
        = ∫ ξ in Ioi (0 : ℝ), Real.exp (-(K ^ 2) * ξ ^ 2) +
            (1 + 2 * K ^ 2) * (ξ ^ 2 * Real.exp (-(K ^ 2) * ξ ^ 2)) := by
          refine setIntegral_congr_fun measurableSet_Ioi (fun ξ _ => ?_)
          ring
      _ = (∫ ξ in Ioi (0 : ℝ), Real.exp (-(K ^ 2) * ξ ^ 2)) +
            ∫ ξ in Ioi (0 : ℝ), (1 + 2 * K ^ 2) *
              (ξ ^ 2 * Real.exp (-(K ^ 2) * ξ ^ 2)) :=
          MeasureTheory.integral_add hI1 hI2'
      _ = Real.sqrt Real.pi / (2 * K) +
            (1 + 2 * K ^ 2) * (Real.sqrt Real.pi / (4 * K ^ 3)) := by
          rw [integral_exp_neg_sq_mul hK, MeasureTheory.integral_const_mul,
            integral_sq_mul_exp_neg_sq_mul hK]
  calc Real.sqrt Real.pi * K ^ 3 *
        |∫ ξ in Ioi (0 : ℝ), Real.exp (-(ξ * K) ^ 2) *
          (1 - ξ * Real.tanh ξ - 2 * ξ ^ 2 * K ^ 2) * Real.cos (x * Real.cosh ξ) /
          Real.cosh ξ|
      ≤ Real.sqrt Real.pi * K ^ 3 *
          ∫ ξ in Ioi (0 : ℝ), ‖Real.exp (-(ξ * K) ^ 2) *
            (1 - ξ * Real.tanh ξ - 2 * ξ ^ 2 * K ^ 2) * Real.cos (x * Real.cosh ξ) /
            Real.cosh ξ‖ :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hK.le 3))
    _ ≤ Real.sqrt Real.pi * K ^ 3 *
          ∫ ξ in Ioi (0 : ℝ), Real.exp (-(K ^ 2) * ξ ^ 2) *
            (1 + ξ ^ 2 + 2 * ξ ^ 2 * K ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hK.le 3))
    _ = Real.sqrt Real.pi * K ^ 3 *
          (Real.sqrt Real.pi / (2 * K) +
            (1 + 2 * K ^ 2) * (Real.sqrt Real.pi / (4 * K ^ 3))) := by rw [h3]
    _ = Real.pi * K ^ 2 + Real.pi / 4 := by
        have hsqrt : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
          Real.mul_self_sqrt Real.pi_pos.le
        have hne : K ≠ 0 := hK.ne'
        have hne3 : K ^ 3 ≠ 0 := pow_ne_zero 3 hne
        have hq1 : K ^ 3 / (2 * K) = K ^ 2 / 2 := by
          rw [div_eq_div_iff (mul_ne_zero (by norm_num) hne) (by norm_num)]
          ring
        have hq2 : K ^ 3 / (4 * K ^ 3) = 1 / 4 := by
          rw [div_eq_div_iff (mul_ne_zero (by norm_num) hne3) (by norm_num)]
          ring
        calc Real.sqrt Real.pi * K ^ 3 *
              (Real.sqrt Real.pi / (2 * K) +
                (1 + 2 * K ^ 2) * (Real.sqrt Real.pi / (4 * K ^ 3)))
            = (Real.sqrt Real.pi * Real.sqrt Real.pi) *
                (K ^ 3 / (2 * K) + (1 + 2 * K ^ 2) * (K ^ 3 / (4 * K ^ 3))) := by ring
          _ = (Real.sqrt Real.pi * Real.sqrt Real.pi) *
                (K ^ 2 / 2 + (1 + 2 * K ^ 2) * (1 / 4)) := by rw [hq1, hq2]
          _ = Real.pi * K ^ 2 + Real.pi / 4 := by rw [hsqrt]; ring

/-- The printed `≪ K²` form: for `1 ≤ K` and every `x`,
`|√π i K³ ∫_0^∞ e^{-(ξK)²} (1 − ξ th ξ − 2ξ²K²) cos(x ch ξ) dξ/ch ξ| ≤ (5π/4) K²`.
Conditional on (5.7), which is not proved here, this is `|x Φ(x)| ≤ (5π/4) K²`. -/
theorem norm_phiKernel57_le_of_one_le {K : ℝ} (hK : 1 ≤ K) (x : ℝ) :
    ‖phiKernel57 K x‖ ≤ (5 * Real.pi / 4) * K ^ 2 := by
  have h := norm_phiKernel57_le (by linarith) x
  have hK2 : 1 ≤ K ^ 2 := by nlinarith
  have hpi : 0 ≤ Real.pi / 4 := by positivity
  calc ‖phiKernel57 K x‖ ≤ Real.pi * K ^ 2 + Real.pi / 4 := h
    _ ≤ Real.pi * K ^ 2 + Real.pi / 4 * K ^ 2 := by
        linarith [mul_le_mul_of_nonneg_left hK2 hpi]
    _ = (5 * Real.pi / 4) * K ^ 2 := by ring

end DIPhiKernelBounds

end GoldbachCircleToolkit
