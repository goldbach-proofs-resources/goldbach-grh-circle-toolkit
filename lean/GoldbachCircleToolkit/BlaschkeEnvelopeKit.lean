/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Complex.ExponentialBounds
import GoldbachCircleToolkit.CosineTransferKit

/-!
Nonnegative trigonometric majorants from normalized Blaschke products.
The general theorem envelope consumes tangent moment bounds. Example.all_lengths
proves the ternary instance, including its moment bounds and explicit constants.
See docs/attribution.d/BlaschkeEnvelopeKit.md for sources and scope.
-/

namespace GoldbachCircleToolkit
/-!
Fourier cost in step 1 of `research_handoff/reports/blaschke_envelope.md`.
An expansion may repeat integer frequencies. This keeps multiplication
elementary. Use `TrigCost.collect` for the merged coefficients and mean.
-/

noncomputable section
namespace BlaschkeBound
open MeasureTheory

def wave (k : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (k * (2 * Real.pi * Complex.I) * x)

/-- The transfer module supplies the real part. Fourier multiplication also
needs the sine component of the complex character. -/
private theorem wave_components (k : ℤ) (x : ℝ) :
    wave k x = (CosineTransfer.wave k x : ℂ) +
      (Real.sin (2 * Real.pi * k * x) : ℂ) * Complex.I := by
  rw [wave, CosineTransfer.wave, Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I]
  congr 1
  push_cast
  ring

@[simp] theorem wave_norm (k : ℤ) (x : ℝ) : ‖wave k x‖ = 1 := by
  unfold wave
  convert Complex.norm_exp_ofReal_mul_I (k * (2 * Real.pi) * x) using 3
  push_cast
  ring

theorem wave_add (k l : ℤ) (x : ℝ) : wave (k+l) x = wave k x * wave l x := by
  simp only [wave, Int.cast_add, add_mul, Complex.exp_add]

def TrigCost (T : ℝ → ℝ) (B : ℕ) (C : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (k : ι → ℤ) (c : ι → ℂ),
    (∀ i, (k i).natAbs ≤ B) ∧ (∑ i, ‖c i‖) ≤ C ∧
    ∀ x, (T x : ℂ) = ∑ i, c i * wave (k i) x

namespace TrigCost
variable {T U : ℝ → ℝ} {B D : ℕ} {C E : ℝ}

theorem continuous (h : TrigCost T B C) : Continuous T := by
  obtain ⟨ι, _, k, c, _, _, he⟩ := h
  have hc : Continuous (fun x => (T x : ℂ)) := by
    simp_rw [he, wave_components]
    refine continuous_finsetSum _ fun i _ => continuous_const.mul
      ((Complex.continuous_ofReal.comp (CosineTransfer.continuous_wave (k i))).add ?_)
    fun_prop
  simpa [Function.comp_def] using Complex.continuous_re.comp hc

theorem abs_le (h : TrigCost T B C) (x : ℝ) : |T x| ≤ C := by
  obtain ⟨ι, _, k, c, _, hc, he⟩ := h
  rw [← Real.norm_eq_abs, ← Complex.norm_real, he]
  exact (norm_sum_le _ _).trans (by simpa [norm_mul] using hc)

theorem mono (h : TrigCost T B C) (hb : B ≤ D) (hc : C ≤ E) : TrigCost T D E := by
  obtain ⟨ι, inst, k, c, hk, hn, he⟩ := h
  exact ⟨ι, inst, k, c, fun i => (hk i).trans hb, hn.trans hc, he⟩

theorem const (a : ℝ) : TrigCost (fun _ => a) 0 |a| := by
  refine ⟨Unit, inferInstance, fun _ => 0, fun _ => a, ?_, ?_, ?_⟩ <;>
    simp [wave_components, CosineTransfer.wave_zero]

theorem add (h : TrigCost T B C) (g : TrigCost U B E) :
    TrigCost (fun x => T x + U x) B (C + E) := by
  obtain ⟨ι, _, k, c, hk, hn, he⟩ := h
  obtain ⟨κ, _, l, d, hl, hm, hf⟩ := g
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim k l, Sum.elim c d, ?_, ?_, ?_⟩
  · exact Sum.rec hk hl
  · simpa [Fintype.sum_sum_type] using add_le_add hn hm
  · intro x
    simp [Fintype.sum_sum_type, he, hf]

theorem mul (h : TrigCost T B C) (g : TrigCost U D E) :
    TrigCost (fun x => T x * U x) (B + D) (C * E) := by
  have hc := (abs_nonneg _).trans (h.abs_le 0)
  obtain ⟨ι, _, k, c, hk, hn, he⟩ := h
  obtain ⟨κ, _, l, d, hl, hm, hf⟩ := g
  refine ⟨ι × κ, inferInstance, fun p => k p.1 + l p.2, fun p => c p.1 * d p.2, ?_, ?_, ?_⟩
  · exact fun p => (Int.natAbs_add_le _ _).trans (Nat.add_le_add (hk _) (hl _))
  · rw [Fintype.sum_prod_type]
    simp only [norm_mul, ← Fintype.sum_mul_sum]
    exact mul_le_mul hn hm (Finset.sum_nonneg fun _ _ => norm_nonneg _) hc
  · intro x
    rw [Complex.ofReal_mul, he, hf, Fintype.sum_mul_sum, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [wave_add]
    ring

theorem pow (h : TrigCost T B C) (n : ℕ) :
    TrigCost (fun x => T x ^ n) (n * B) (C ^ n) := by
  induction n with
  | zero => simpa using const 1
  | succ n ih => simpa only [Nat.succ_mul, pow_succ] using ih.mul h

theorem sum_range (f : ℕ → ℝ → ℝ) (m : ℕ) (hf : ∀ i < m, TrigCost (f i) B C) :
    TrigCost (fun x => ∑ i ∈ Finset.range m, f i x) B (m * C) := by
  induction m with
  | zero => simpa using (const 0).mono (Nat.zero_le B) le_rfl
  | succ m ih =>
    simpa [Finset.sum_range_succ, add_mul] using
      (ih fun i hi => hf i (Nat.lt_succ_of_lt hi)).add (hf m (Nat.lt_succ_self _))

theorem square_poly (h : TrigCost T B 1) (L : ℕ) (p : ℕ → ℝ) (hC : 0 ≤ C)
    (hp : ∀ n, |p n| ^ 2 ≤ C) :
    TrigCost (fun x => 4 * (∑ n ∈ Finset.range (L ^ 2 + 1), p n * T x ^ n) ^ 2)
      (2 * L ^ 2 * B) (4 * ((L : ℝ) ^ 2 + 1) ^ 2 * C) := by
  have hsum := sum_range (B := L^2 * B) (C := √C)
    (fun n x => p n * T x ^ n) (L ^ 2 + 1) (by
      intro n hn
      apply ((const (p n)).mul (h.pow n)).mono
      · rw [zero_add]
        exact Nat.mul_le_mul_right _ (Nat.le_of_lt_succ hn)
      · rw [one_pow, mul_one]
        exact (Real.le_sqrt (abs_nonneg _) hC).mpr (hp n))
  simpa only [zero_add, Nat.cast_add, Nat.cast_pow, Nat.cast_one, mul_pow,
    Real.sq_sqrt hC, abs_of_pos (by norm_num : (0:ℝ) < 4), mul_assoc] using
    (const 4).mul (hsum.pow 2)

private theorem sine_mean (k : ℤ) :
    (∫ x in Set.Ioc (0 : ℝ) 1, Real.sin (2 * Real.pi * k * x)) = 0 := by
  by_cases hk : k = 0
  · simp [hk]
  have hc : 2 * Real.pi * (k : ℝ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hk)
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_left Real.sin hc, integral_sin, mul_zero, mul_one,
    mul_comm (2 * Real.pi) (k : ℝ), Real.cos_int_mul_two_pi, Real.cos_zero, sub_self, smul_zero]

/-- Collect terms in the full integer band. This gives a single coefficient
per frequency, with the coefficient at zero computed using Lebesgue measure. -/
theorem collect (h : TrigCost T B C) :
    ∃ c : ℤ → ℂ, (∀ j, B < j.natAbs → c j = 0) ∧
      (∑ j ∈ Finset.Icc (-(B : ℤ)) B, ‖c j‖) ≤ C ∧
      (∀ x, (T x : ℂ) = ∑ j ∈ Finset.Icc (-(B : ℤ)) B, c j * wave j x) ∧
      c 0 = ((∫ x in Set.Ioc (0 : ℝ) 1, T x : ℝ) : ℂ) := by
  obtain ⟨ι, _, k, d, hk, hn, he⟩ := h
  have hmem : ∀ i ∈ Finset.univ, k i ∈ Finset.Icc (-(B : ℤ)) B := by
    intro i _
    have := hk i
    rw [Finset.mem_Icc]
    omega
  refine ⟨fun j => ∑ i with k i = j, d i, ?_, ?_, ?_, ?_⟩
  · intro j hj
    apply Finset.sum_eq_zero
    intro i hi
    have hki := (Finset.mem_filter.mp hi).2
    exact ((Nat.not_lt_of_ge (hk i)) (hki.symm ▸ hj)).elim
  · exact (Finset.sum_le_sum fun j _ => norm_sum_le _ _).trans
      ((Finset.sum_fiberwise_of_maps_to hmem (fun i => ‖d i‖)).le.trans hn)
  · intro x
    rw [he, ← Finset.sum_fiberwise_of_maps_to hmem (fun i => d i * wave (k i) x)]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [(Finset.mem_filter.mp hi).2]
  · rw [← integral_complex_ofReal]
    simp_rw [he]
    rw [integral_finsetSum]
    · have mean (j : ℤ) : (∫ x in Set.Ioc (0 : ℝ) 1, wave j x) =
          ((∫ x in Set.Ioc (0 : ℝ) 1, CosineTransfer.wave j x : ℝ) : ℂ) := by
        simp_rw [wave_components]
        rw [integral_add, integral_mul_const, integral_complex_ofReal, integral_complex_ofReal,
          sine_mean, Complex.ofReal_zero, zero_mul, add_zero]
        · exact (Complex.continuous_ofReal.comp (CosineTransfer.continuous_wave j)).integrableOn_Ioc
        · exact Continuous.integrableOn_Ioc (by fun_prop)
      simp_rw [integral_const_mul, mean, CosineTransfer.integral_wave]
      simp [Finset.sum_filter, apply_ite Complex.ofReal]
    · intro i _
      exact Continuous.integrableOn_Ioc (by unfold wave; fun_prop)

end TrigCost
end BlaschkeBound
end
end GoldbachCircleToolkit

namespace GoldbachCircleToolkit
/-!
Real estimates for the normalized finite Blaschke products of
`research_handoff/reports/blaschke_envelope.md`, steps 2 and 3.
The tangent argument works at both endpoints. A root is handled separately,
so the convention for the value of the real logarithm at zero is immaterial.
-/

noncomputable section
namespace BlaschkeBound
open Set

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def factor (a x : ℝ) := (x - a) / (1 - a * x)

def R (a w : ι → ℝ) (s : ℝ) (L : ℕ) (x : ℝ) :=
  ∏ i, (factor (a i) x / factor (a i) s) ^ ⌈w i * L / 2⌉₊

def g (a w : ι → ℝ) (s x : ℝ) :=
  ∑ i, w i * Real.log |factor (a i) x / factor (a i) s|

def slope (a w : ι → ℝ) (t : ℝ) :=
  ∑ i, w i * ((1 - (a i)^2) / ((t - a i) * (1 - a i * t)))

def rounding (a : ι → ℝ) (s : ℝ) := ∏ i, ((factor (a i) s)^2)⁻¹

/-- A point in the same component is available for every nonroot.
This version permits repeated roots and needs no sorting convention. -/
def Covers (a : ι → ℝ) (t : κ → ℝ) : Prop :=
  ∀ x ∈ Icc (-1 : ℝ) 1, (∀ i, x ≠ a i) →
    ∃ k, t k ∈ Icc (-1 : ℝ) 1 ∧ ∀ i, 0 < (x - a i) * (t k - a i)

section Single
variable {a s x y t : ℝ}

theorem denom_pos (ha : a ∈ Ioo (-1 : ℝ) 1) (hx : x ∈ Icc (-1 : ℝ) 1) :
    0 < 1 - a * x := by
  have h₁ := abs_lt.mpr ha
  have h₂ := abs_le.mpr hx
  have h : |a| * |x| < 1 :=
    (mul_le_of_le_one_right (abs_nonneg a) h₂).trans_lt h₁
  rw [← abs_mul] at h
  exact sub_pos.mpr ((le_abs_self _).trans_lt h)

theorem factor_pos (ha : a ∈ Ioo (-1 : ℝ) s) (hs : s < 1) : 0 < factor a s :=
  div_pos (sub_pos.mpr ha.2)
    (denom_pos ⟨ha.1, ha.2.trans hs⟩ ⟨(ha.1.trans ha.2).le, hs.le⟩)

theorem abs_factor_le_one (ha : a ∈ Ioo (-1 : ℝ) 1) (hx : x ∈ Icc (-1 : ℝ) 1) :
    |factor a x| ≤ 1 := by
  have hd := denom_pos ha hx
  rw [factor, abs_div, abs_of_pos hd, div_le_iff₀ hd, one_mul, abs_le]
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr ha.2.le) (sub_nonneg.mpr hx.1)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr ha.1.le) (sub_nonneg.mpr hx.2)]

theorem factor_mono (ha : a ∈ Ioo (-1 : ℝ) 1) (hx : x ∈ Icc (-1 : ℝ) 1)
    (hy : y ∈ Icc (-1 : ℝ) 1) (hxy : x ≤ y) : factor a x ≤ factor a y := by
  rw [factor, factor, div_le_div_iff₀ (denom_pos ha hx) (denom_pos ha hy)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (denom_pos ha (Ioo_subset_Icc_self ha)).le]
end Single

variable {a w : ι → ℝ} {t : κ → ℝ} {s x : ℝ} {L : ℕ}

theorem rounding_pos (ha : ∀ i, a i ∈ Ioo (-1 : ℝ) s) (hs : s < 1) :
    0 < rounding a s :=
  Finset.prod_pos fun i _ => inv_pos.mpr (pow_pos (factor_pos (ha i) hs) _)

theorem one_le_R (ha : ∀ i, a i ∈ Ioo (-1 : ℝ) s) (hs : s < 1) (hx : x ∈ Icc s 1) :
    1 ≤ R a w s L x := by
  apply Finset.one_le_prod₀
  intro i _
  apply one_le_pow₀
  rw [le_div_iff₀ (factor_pos (ha i) hs), one_mul]
  have hi := ha i
  have hs' := (hi.1.trans hi.2).le
  exact factor_mono ⟨hi.1, hi.2.trans hs⟩ ⟨hs', hs.le⟩ ⟨hs'.trans hx.1, hx.2⟩ hx.1

theorem R_at_root (hw : ∀ i, 0 < w i) (hL : 1 ≤ L) (i : ι) :
    R a w s L (a i) = 0 := by
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  have h : 0 < ⌈w i * L / 2⌉₊ := Nat.ceil_pos.mpr (by have := hw i; positivity)
  simp [factor, zero_pow h.ne']

section Tangent
variable {b u v : ℝ}

private def D (b u : ℝ) := (1 - b^2) / ((u - b) * (1 - b * u))

private theorem D_anti (hb : b ∈ Ioo (-1 : ℝ) 1) (hu : u ∈ Icc (-1 : ℝ) 1)
    (hv : v ∈ Icc (-1 : ℝ) 1) (huv : u ≤ v) (h : 0 < (u-b)*(v-b)) :
    D b v ≤ D b u := by
  have hp : 0 < ((u-b)*(1-b*u))*((v-b)*(1-b*v)) := by
    rw [mul_mul_mul_comm]
    exact mul_pos h (mul_pos (denom_pos hb hu) (denom_pos hb hv))
  have h₁ : 0 ≤ 1 - b^2 := by
    simpa [pow_two] using (denom_pos hb (Ioo_subset_Icc_self hb)).le
  have h₂ : 0 ≤ 1 + b^2 - b*(u+v) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hb.2.le) (sub_nonneg.mpr hb.2.le),
      mul_nonneg (sub_nonneg.mpr hb.1.le) (sub_nonneg.mpr hb.1.le),
      mul_nonneg (sub_nonneg.mpr hu.1) (sub_nonneg.mpr hu.2),
      mul_nonneg (sub_nonneg.mpr hv.1) (sub_nonneg.mpr hv.2), sq_nonneg (b-u), sq_nonneg (b-v)]
  apply sub_nonneg.mp
  rw [D, D, div_sub_div _ _ (left_ne_zero_of_mul hp.ne') (right_ne_zero_of_mul hp.ne')]
  apply div_nonneg _ hp.le
  convert mul_nonneg (mul_nonneg h₁ (sub_nonneg.mpr huv)) h₂ using 1
  ring

private theorem deriv_log_factor (hb : b ∈ Ioo (-1 : ℝ) 1)
    (hu : u ∈ Icc (-1 : ℝ) 1) (hne : u ≠ b) :
    HasDerivAt (fun z => Real.log (factor b z)) (D b u) u := by
  have hdu := (denom_pos hb hu).ne'
  have hnu := sub_ne_zero.mpr hne
  have hn : HasDerivAt (fun z : ℝ => z - b) 1 u := (hasDerivAt_id' u).sub_const b
  have hd : HasDerivAt (fun z : ℝ => 1 - b*z) (-(b*1)) u :=
    ((hasDerivAt_id' u).const_mul b).const_sub 1
  have hf : HasDerivAt (factor b)
      ((1*(1-b*u) - (u-b)*(-(b*1))) / (1-b*u)^2) u := hn.div hd hdu
  convert hf.log (div_ne_zero hnu hdu) using 1
  unfold D factor
  field_simp
  ring

private theorem slope_pair (hb : b ∈ Ioo (-1 : ℝ) 1) (hu : u ∈ Icc (-1 : ℝ) 1)
    (hv : v ∈ Icc (-1 : ℝ) 1) (huv : u < v) (h : 0 < (u-b)*(v-b)) :
    D b v * (v-u) ≤ Real.log (factor b v) - Real.log (factor b u) ∧
      Real.log (factor b v) - Real.log (factor b u) ≤ D b u * (v-u) := by
  have inside (z : ℝ) (hz : z ∈ Icc u v) : z ∈ Icc (-1 : ℝ) 1 :=
    ⟨hu.1.trans hz.1, hz.2.trans hv.2⟩
  have side (z : ℝ) (hz : z ∈ Icc u v) :
      0 < (u-b)*(z-b) ∧ 0 < (z-b)*(v-b) := by
    rcases mul_pos_iff.mp h with ⟨hu',hv'⟩ | ⟨hu',hv'⟩
    · have hz' := hu'.trans_le (sub_le_sub hz.1 (le_refl b))
      exact ⟨mul_pos hu' hz', mul_pos hz' hv'⟩
    · have hz' : z-b < 0 := (sub_le_sub hz.2 (le_refl b)).trans_lt hv'
      exact ⟨mul_pos_of_neg_of_neg hu' hz', mul_pos_of_neg_of_neg hz' hv'⟩
  have hd (z : ℝ) (hz : z ∈ Icc u v) :=
    deriv_log_factor hb (inside z hz) (sub_ne_zero.mp (right_ne_zero_of_mul (side z hz).1.ne'))
  obtain ⟨z,hz,heq⟩ := exists_hasDerivAt_eq_slope (fun y => Real.log (factor b y)) (D b) huv
    (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
    (fun y hy => hd y (Ioo_subset_Icc_self hy))
  have hz' := Ioo_subset_Icc_self hz
  have ⟨hs₁,hs₂⟩ := side z hz'
  have hp := sub_pos.mpr huv
  rw [← (eq_div_iff hp.ne').mp heq]
  exact ⟨mul_le_mul_of_nonneg_right (D_anti hb (inside z hz') hv hz.2.le hs₂) hp.le,
    mul_le_mul_of_nonneg_right (D_anti hb hu (inside z hz') hz.1.le hs₁) hp.le⟩

theorem log_factor_tangent (hb : b ∈ Ioo (-1 : ℝ) 1) (hu : u ∈ Icc (-1 : ℝ) 1)
    (hv : v ∈ Icc (-1 : ℝ) 1) (h : 0 < (u-b)*(v-b)) :
    Real.log (factor b u) ≤ Real.log (factor b v) +
      ((1 - b^2) / ((v - b) * (1 - b * v))) * (u-v) := by
  change _ ≤ _ + D b v * (u-v)
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · linarith only [(slope_pair hb hu hv hlt h).1]
  · simp
  · rw [mul_comm] at h
    linarith only [(slope_pair hb hv hu hgt h).2]
end Tangent

/-- Tangent bound on the whole component, including any endpoints ±1 it contains. -/
theorem g_tangent (ha : ∀ i, a i ∈ Ioo (-1 : ℝ) s) (hs : s < 1)
    (hw : ∀ i, 0 < w i) {u : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1)
    (hu : u ∈ Icc (-1 : ℝ) 1) (h : ∀ i, 0 < (x - a i) * (u - a i)) :
    g a w s x ≤ g a w s u + slope a w u * (x-u) := by
  unfold g slope
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hi : a i ∈ Ioo (-1 : ℝ) 1 := ⟨(ha i).1, (ha i).2.trans hs⟩
  have hix : factor (a i) x ≠ 0 :=
    div_ne_zero (left_ne_zero_of_mul (h i).ne') (denom_pos hi hx).ne'
  have hiu : factor (a i) u ≠ 0 :=
    div_ne_zero (right_ne_zero_of_mul (h i).ne') (denom_pos hi hu).ne'
  have his := (factor_pos (ha i) hs).ne'
  rw [Real.log_abs, Real.log_abs, Real.log_div hix his, Real.log_div hiu his,
    mul_assoc (w i) _ (x-u), ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hw i).le
  linarith only [log_factor_tangent hi hx hu (h i)]

/-- Ceiling loss for one factor. The numerator and denominator are at most
one, so the two directions of the ceiling inequality are used separately. -/
theorem rounded_sq_le {u v p : ℝ} (hu : u ≠ 0) (hu' : |u| ≤ 1)
    (hv : 0 < v) (hv' : v ≤ 1) (hp : 0 ≤ p) :
    |(u/v)^⌈p/2⌉₊|^2 ≤ (v^2)⁻¹ * Real.exp (p * Real.log |u/v|) := by
  have hu0 := abs_pos.mpr hu
  have h₁ := Real.log_nonpos hu0.le hu'
  have h₂ := Real.log_nonpos hv.le hv'
  have hl := Nat.le_ceil (p/2)
  have hr := Nat.ceil_lt_add_one (show 0 ≤ p/2 by positivity)
  rw [abs_pow, abs_div, abs_of_pos hv]
  have hpw : 0 < |u| / v := div_pos hu0 hv
  apply (Real.log_le_log_iff (pow_pos (pow_pos hpw _) _)
    (mul_pos (inv_pos.mpr (pow_pos hv _)) (Real.exp_pos _))).mp
  rw [Real.log_mul (inv_pos.mpr (pow_pos hv _)).ne' (Real.exp_pos _).ne',
    Real.log_inv, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_exp,
    Real.log_div hu0.ne' hv.ne']
  push_cast
  linarith only [mul_le_mul_of_nonpos_right hl h₁, mul_le_mul_of_nonpos_right hr.le h₂]

/-- This estimate is meaningful for nonroots. At a root the left side vanishes. -/
theorem sq_R_le_exp (ha : ∀ i, a i ∈ Ioo (-1 : ℝ) s) (hs : s < 1)
    (hw : ∀ i, 0 < w i) (hL : 1 ≤ L) (hx : x ∈ Icc (-1 : ℝ) 1) :
    |R a w s L x|^2 ≤ rounding a s * Real.exp ((L : ℝ) * g a w s x) := by
  by_cases h : ∀ i, x ≠ a i
  · unfold R rounding g
    rw [Finset.abs_prod, ← Finset.prod_pow, Finset.mul_sum, Real.exp_sum,
      ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _)
    intro i _
    have hi : a i ∈ Ioo (-1 : ℝ) 1 := ⟨(ha i).1, (ha i).2.trans hs⟩
    have hix : factor (a i) x ≠ 0 :=
      div_ne_zero (sub_ne_zero.mpr (h i)) (denom_pos hi hx).ne'
    have hs' : s ∈ Icc (-1 : ℝ) 1 := ⟨((ha i).1.trans (ha i).2).le, hs.le⟩
    rw [← mul_assoc (L : ℝ), mul_comm (L : ℝ) (w i)]
    exact rounded_sq_le hix (abs_factor_le_one hi hx) (factor_pos (ha i) hs)
      ((le_abs_self _).trans (abs_factor_le_one hi hs'))
      (mul_nonneg (hw i).le (Nat.cast_nonneg L))
  · push Not at h
    obtain ⟨i,rfl⟩ := h
    rw [R_at_root hw hL, abs_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact (mul_pos (rounding_pos ha hs) (Real.exp_pos _)).le

/-- Positive pointwise majorant by finitely many tangent exponentials.
All factors due to rounding are independent of the length. -/
theorem sq_R_le (ha : ∀ i, a i ∈ Ioo (-1 : ℝ) s) (hs : s < 1)
    (hw : ∀ i, 0 < w i) (ht : Covers a t) (hL : 1 ≤ L) (hx : x ∈ Icc (-1 : ℝ) 1) :
    |R a w s L x|^2 ≤ rounding a s * ∑ k, Real.exp ((L : ℝ) *
      (g a w s (t k) + slope a w (t k) * (x - t k))) := by
  by_cases h : ∀ i, x ≠ a i
  · obtain ⟨k,hk,hsame⟩ := ht x hx h
    refine (sq_R_le_exp ha hs hw hL hx).trans
      (mul_le_mul_of_nonneg_left ?_ (rounding_pos ha hs).le)
    refine le_trans ?_ (Finset.single_le_sum (f := fun j => Real.exp ((L : ℝ) *
      (g a w s (t j) + slope a w (t j) * (x - t j))))
      (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ k))
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (g_tangent ha hs hw hx hk hsame) (Nat.cast_nonneg L))
  · push Not at h
    obtain ⟨i,rfl⟩ := h
    rw [R_at_root hw hL, abs_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact mul_nonneg (rounding_pos ha hs).le (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

end BlaschkeBound
end
end GoldbachCircleToolkit

namespace GoldbachCircleToolkit
/-! Cauchy bounds on two circles for a single Taylor polynomial. -/

noncomputable section
namespace BlaschkeBound

open Metric

def taylorCoeff (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0

theorem taylorCoeff_le {f : ℂ → ℂ} {r M : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (closedBall 0 r))
    (hM : ∀ z : ℂ, ‖z‖ = r → ‖f z‖ ≤ M) (n : ℕ) :
    ‖taylorCoeff f n‖ ≤ M / r ^ n := by
  have hn : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr
    (hf.diffContOnCl_ball (subset_refl _)) (C := M)
    (fun z hz => hM z (by simpa [mem_sphere] using hz))
  rw [taylorCoeff, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hn, ← mul_div_assoc]
  exact h

/-- Geometric remainder on the closed unit disk, including its boundary. -/
theorem taylor_tail_le {f : ℂ → ℂ} {r M : ℝ} (hr : 1 < r)
    (hf : DifferentiableOn ℂ f (closedBall 0 r))
    (hM : ∀ z : ℂ, ‖z‖ = r → ‖f z‖ ≤ M) (N : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖f z - ∑ n ∈ Finset.range (N + 1), taylorCoeff f n * z ^ n‖ ≤ M / r ^ N / (r - 1) := by
  have hr0 : 0 < r := by linarith
  have hz' : z ∈ ball (0 : ℂ) r := by simpa [mem_ball] using hz.trans_lt hr
  have hs : HasSum (fun n => taylorCoeff f n * z ^ n) (f z) := by
    refine (Complex.hasSum_taylorSeries_on_ball (hf.mono ball_subset_closedBall) hz').congr_fun ?_
    intro n
    simp only [sub_zero, smul_eq_mul, taylorCoeff]
    ring
  have hg := (hasSum_geometric_of_lt_one (inv_nonneg.mpr hr0.le)
    (inv_lt_one_of_one_lt₀ hr)).mul_left (M / r ^ (N + 1))
  have htail := (hasSum_nat_add_iff' (N + 1)).mpr hs
  calc
    _ ≤ M / r ^ (N + 1) * (1 - r⁻¹)⁻¹ := by
      refine htail.norm_le_of_bounded hg ?_
      intro i
      rw [norm_mul, norm_pow]
      calc
        _ ≤ ‖taylorCoeff f (i + (N + 1))‖ :=
          mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)
        _ ≤ M / r ^ (i + (N + 1)) := taylorCoeff_le hr0 hf hM _
        _ = _ := by rw [pow_add, inv_pow]; field_simp
    _ = _ := by
      have hr1 : 0 < r - 1 := sub_pos.mpr hr
      rw [pow_succ]
      field_simp

/-- The real parts of the Taylor coefficients are bounded using the inner circle.
The outer circle independently controls the truncation error. -/
theorem two_circle_taylor {f : ℂ → ℂ} {r M B : ℝ} (hr : 1 < r)
    (hf : DifferentiableOn ℂ f (closedBall 0 r))
    (hB : ∀ z : ℂ, ‖z‖ = 1 → ‖f z‖ ≤ B)
    (hM : ∀ z : ℂ, ‖z‖ = r → ‖f z‖ ≤ M) (N : ℕ) :
    ∃ p : ℕ → ℝ, (∀ n, |p n| ≤ B) ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        |(f x).re - ∑ n ∈ Finset.range (N + 1), p n * x ^ n| ≤ M / r ^ N / (r - 1) := by
  refine ⟨fun n => (taylorCoeff f n).re, fun n => ?_, fun x hx => ?_⟩
  · refine (Complex.abs_re_le_norm _).trans ?_
    simpa using taylorCoeff_le zero_lt_one (hf.mono (closedBall_subset_closedBall hr.le)) hB n
  · have hx' : ‖(x : ℂ)‖ ≤ 1 := by simpa using (abs_le.mpr hx : |x| ≤ 1)
    have h := (Complex.abs_re_le_norm _).trans (taylor_tail_le hr hf hM N hx')
    simpa only [Complex.sub_re, Complex.re_sum, ← Complex.ofReal_pow, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] using h

end BlaschkeBound
end
end GoldbachCircleToolkit

namespace GoldbachCircleToolkit
/-! Two-circle approximation of the normalized Blaschke products in
`research_handoff/reports/blaschke_envelope.md`. The coefficient budget retains
the rounding factor separately. The radius and the outer growth bound are
chosen once, before the length and the Taylor degree. -/

noncomputable section
namespace BlaschkeBound

open Metric Filter Set
open scoped Topology

variable {ι : Type*} [Fintype ι]

def c (a w : ι → ℝ) (s : ℝ) : ℝ :=
  -∑ i, w i * Real.log (factor (a i) s)

def normalizedFactor (a s : ℝ) (z : ℂ) : ℂ :=
  ((z - a) / (1 - a * z)) / (factor a s : ℂ)

def complexR (a w : ι → ℝ) (s : ℝ) (L : ℕ) (z : ℂ) : ℂ :=
  ∏ i, normalizedFactor (a i) s z ^ ⌈w i * L / 2⌉₊

theorem complexR_real (a w : ι → ℝ) (s : ℝ) (L : ℕ) (x : ℝ) :
    complexR a w s L x = (R a w s L x : ℂ) := by
  simp [complexR, normalizedFactor, R, factor, Complex.ofReal_prod]

theorem norm_normalizedFactor {a s : ℝ} (ha : a ∈ Ioo (-1) s) (hs : s < 1)
    {z : ℂ} (hz : ‖z‖ = 1) :
    ‖normalizedFactor a s z‖ = (factor a s)⁻¹ := by
  have ha' : |a| < 1 := abs_lt.mpr ⟨ha.1, ha.2.trans hs⟩
  have hz' : Complex.normSq z = 1 := by rw [← Complex.sq_norm, hz, one_pow]
  have heq : ‖z - a‖ = ‖1 - a * z‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_mul,
      Complex.normSq_ofReal, hz', Complex.mul_re]
    ring
  have hne : ‖1 - (a : ℂ) * z‖ ≠ 0 := by
    refine ne_of_gt (lt_of_lt_of_le ?_ (norm_sub_norm_le _ _))
    simpa [norm_mul, hz] using sub_pos.mpr ha'
  rw [normalizedFactor, norm_div, norm_div, heq, div_self hne, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (factor_pos ha hs), one_div]

theorem normalizedFactor_diff {a r : ℝ} (hr : |a| * r < 1) (s : ℝ) :
    DifferentiableOn ℂ (normalizedFactor a s) (closedBall 0 r) := by
  have hn : ∀ z ∈ closedBall (0 : ℂ) r, 1 - (a : ℂ) * z ≠ 0 := by
    intro z hz
    have h : ‖z‖ ≤ r := by simpa [mem_closedBall] using hz
    apply sub_ne_zero.mpr
    intro e
    have hh : 1 < (1 : ℝ) := calc
      1 = ‖(a : ℂ) * z‖ := by rw [← e, norm_one]
      _ = |a| * ‖z‖ := by simp
      _ < 1 := (mul_le_mul_of_nonneg_left h (abs_nonneg a)).trans_lt hr
    exact (lt_irrefl _ hh)
  exact ((differentiableOn_id.sub (differentiableOn_const _)).div
    ((differentiableOn_const _).sub ((differentiableOn_const _).mul differentiableOn_id))
    hn).div_const _

variable {a w : ι → ℝ} {s : ℝ}

/-- Existence of a common closed disk strictly larger than the unit disk. -/
theorem exists_blaschke_radius (ha : ∀ i, a i ∈ Ioo (-1) s) (hs : s < 1) :
    ∃ r : ℝ, 1 < r ∧ ∀ i, |a i| * r < 1 := by
  have h : ∀ᶠ r : ℝ in 𝓝[>] (1 : ℝ), ∀ i, |a i| * r < 1 := by
    refine eventually_all.mpr fun i => ?_
    have hi : |a i| < 1 := abs_lt.mpr ⟨(ha i).1, (ha i).2.trans hs⟩
    exact ((continuous_const.mul continuous_id).continuousWithinAt.eventually
      (gt_mem_nhds (show |a i| * (1 : ℝ) < 1 by simpa)))
  have h' : ∀ᶠ r : ℝ in 𝓝[>] (1 : ℝ), 1 < r := self_mem_nhdsWithin
  exact (h'.and h).exists

theorem complexR_diff {r : ℝ} (hr : ∀ i, |a i| * r < 1) (w : ι → ℝ) (s : ℝ) (L : ℕ) :
    DifferentiableOn ℂ (complexR a w s L) (closedBall 0 r) :=
  DifferentiableOn.fun_finsetProd fun i _ => (normalizedFactor_diff (hr i) s).pow _

/-- A single outer exponential bound uniform in all lengths. -/
theorem complexR_outer_bound {r : ℝ} (hr : ∀ i, |a i| * r < 1) (w : ι → ℝ) (s : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ L : ℕ, ∀ z : ℂ, ‖z‖ = r → ‖complexR a w s L z‖ ≤ A ^ (L + 1) := by
  choose M hM using fun i => (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
    (normalizedFactor_diff (hr i) s).continuousOn
  have hpos (i : ι) : 0 < max 1 (M i) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨∏ i, max 1 (M i) ^ ⌈w i⌉₊, Finset.prod_pos (fun i _ => pow_pos (hpos i) _), ?_⟩
  intro L z hz
  rw [complexR, norm_prod, ← Finset.prod_pow]
  apply Finset.prod_le_prod₀ (fun i _ => norm_nonneg _)
  intro i _
  have hz' : z ∈ closedBall (0 : ℂ) r := by simp [mem_closedBall, hz]
  rw [norm_pow, ← pow_mul]
  refine (pow_le_pow_left₀ (norm_nonneg _) ((hM i z hz').trans (le_max_right 1 (M i))) _).trans ?_
  apply pow_le_pow_right₀ (le_max_left _ _)
  apply Nat.ceil_le.mpr
  push_cast
  have hc := Nat.le_ceil (w i)
  have h0 : 0 ≤ (⌈w i⌉₊ : ℝ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) L),
    mul_nonneg h0 (Nat.cast_nonneg (α := ℝ) L)]

private theorem rounded_power_le {u v : ℝ} (hu : 0 < u) (hu' : u ≤ 1) (hv : 0 ≤ v)
    (L : ℕ) :
    (u⁻¹ ^ ⌈v * L / 2⌉₊) ^ 2 ≤ (u ^ 2)⁻¹ * Real.exp (-(v * Real.log u) * L) := by
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_inv, Real.log_mul (by positivity) (by positivity), Real.log_inv, Real.log_pow,
    Real.log_exp]
  push_cast
  have h := Nat.ceil_lt_add_one (show 0 ≤ v * L / 2 by positivity)
  linarith [mul_le_mul_of_nonpos_right h.le (Real.log_nonpos hu.le hu')]

/-- The unit-circle modulus bound, squared so that the rounding loss is
exactly the same product that appears in the real-variable estimates. -/
theorem complexR_unit_bound (ha : ∀ i, a i ∈ Ioo (-1) s) (hs : s < 1)
    (hw : ∀ i, 0 ≤ w i) (L : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖complexR a w s L z‖ ^ 2 ≤ rounding a s * Real.exp (c a w s * L) := by
  rw [complexR, norm_prod, ← Finset.prod_pow, rounding, c, ← Finset.sum_neg_distrib,
    Finset.sum_mul, Real.exp_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀ (fun i _ => sq_nonneg _)
  intro i _
  rw [norm_pow, norm_normalizedFactor (ha i) hs hz]
  apply rounded_power_le (factor_pos (ha i) hs) _ (hw i)
  exact (le_abs_self _).trans (abs_factor_le_one ⟨(ha i).1, (ha i).2.trans hs⟩
    ⟨((ha i).1.trans (ha i).2).le, hs.le⟩)

/-- Coefficients and uniform error for the degree-`L²` approximation of the
normalized product. Both constants are chosen uniformly in `L`. -/
theorem exists_R_taylor (ha : ∀ i, a i ∈ Ioo (-1) s) (hs : s < 1)
    (hw : ∀ i, 0 ≤ w i) :
    ∃ r A : ℝ, 1 < r ∧ 0 < A ∧ ∀ L : ℕ, ∃ p : ℕ → ℝ,
      (∀ n, |p n| ^ 2 ≤ rounding a s * Real.exp (c a w s * L)) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, |R a w s L x - ∑ n ∈ Finset.range (L ^ 2 + 1), p n * x ^ n| ≤
        A ^ (L + 1) / r ^ (L ^ 2) / (r - 1)) := by
  obtain ⟨r, hr, hr'⟩ := exists_blaschke_radius ha hs
  obtain ⟨A, hA, hA'⟩ := complexR_outer_bound hr' w s
  refine ⟨r, A, hr, hA, fun L => ?_⟩
  have hpos := mul_pos (rounding_pos ha hs) (Real.exp_pos (c a w s * L))
  have hB (z : ℂ) (hz : ‖z‖ = 1) :
      ‖complexR a w s L z‖ ≤ Real.sqrt (rounding a s * Real.exp (c a w s * L)) :=
    (Real.le_sqrt (norm_nonneg _) hpos.le).mpr (complexR_unit_bound ha hs hw L hz)
  obtain ⟨p, hp, hx⟩ := two_circle_taylor hr (complexR_diff hr' w s L) hB (hA' L) (L ^ 2)
  refine ⟨p, fun n => (Real.le_sqrt (abs_nonneg _) hpos.le).mp (hp n), fun x h => ?_⟩
  simpa only [complexR_real, Complex.ofReal_re] using hx x h

end BlaschkeBound
end
end GoldbachCircleToolkit

namespace GoldbachCircleToolkit
/-! An explicit sufficient length for both Taylor remainder estimates.
No sign restriction is needed on the target rate `d`. -/

namespace BlaschkeBound

open Filter

/-- The quadratic decay on the larger circle absorbs any fixed exponential
growth and the geometric tail prefactor. -/
theorem remainder_small {r A : ℝ} (hr : 1 < r) (hA : 0 < A) (d : ℝ) {L : ℕ}
    (hL : 1 ≤ (L : ℝ))
    (hcut : (Real.log A + |Real.log A - Real.log (r - 1)| + 1 + |d|) / Real.log r ≤ L) :
    A ^ (L + 1) / r ^ (L ^ 2) / (r - 1) ≤ 1 / 2 ∧
    (A ^ (L + 1) / r ^ (L ^ 2) / (r - 1)) ^ 2 ≤ Real.exp (-(d * (L : ℝ))) := by
  have hr0 : 0 < r := by linarith
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  have hpos : 0 < A ^ (L + 1) / r ^ (L ^ 2) / (r - 1) := by positivity
  have hmain : Real.log (A ^ (L + 1) / r ^ (L ^ 2) / (r - 1)) ≤ -(1 + |d|) * L := by
    rw [Real.log_div (by positivity) hr1.ne', Real.log_div (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast
    have hquad := mul_le_mul_of_nonneg_right
      ((div_le_iff₀ (Real.log_pos hr)).mp hcut) (Nat.cast_nonneg (α := ℝ) L)
    have hconst := (le_abs_self (Real.log A - Real.log (r - 1))).trans
      (le_mul_of_one_le_right (abs_nonneg _) hL)
    linarith
  have habs := mul_nonneg (abs_nonneg d) (Nat.cast_nonneg (α := ℝ) L)
  constructor
  · rw [← Real.log_le_log_iff hpos (by positivity), one_div, Real.log_inv]
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  · rw [← Real.log_le_iff_le_exp (pow_pos hpos 2), Real.log_pow]
    push_cast
    linarith [mul_le_mul_of_nonneg_right (le_abs_self d) (Nat.cast_nonneg (α := ℝ) L)]

theorem eventually_small {r A : ℝ} (hr : 1 < r) (hA : 0 < A) (d : ℝ) :
    ∀ᶠ L : ℕ in atTop, A ^ (L + 1) / r ^ (L ^ 2) / (r - 1) ≤ 1 / 2 ∧
      (A ^ (L + 1) / r ^ (L ^ 2) / (r - 1)) ^ 2 ≤ Real.exp (-(d * (L : ℝ))) := by
  have ht : Tendsto (fun L : ℕ => (L : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (1 : ℝ)),
    ht.eventually (eventually_ge_atTop
      ((Real.log A + |Real.log A - Real.log (r - 1)| + 1 + |d|) / Real.log r))]
    using fun _ hL hcut => remainder_small hr hA d hL hcut

end BlaschkeBound
end GoldbachCircleToolkit

namespace GoldbachCircleToolkit
/-!
# Mean bound for a squared approximation

This file combines the tangent estimate in `BlaschkeReal` with an exponential
moment bound at each tangent slope. The normalization is Lebesgue measure
on (0,1]. All assumptions are at the same length `L`.
-/

namespace BlaschkeBound
open Set MeasureTheory

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {a w : ι → ℝ} {t C ρ : κ → ℝ} {s δ d : ℝ} {L : ℕ} {T P : ℝ → ℝ}

/-- Incorporate the intercept of one tangent. Nonnegativity of the moment
prefactor follows from the given bound. -/
theorem tangent_moment {u v r A z : ℝ} (hr : 0 < r)
    (hd : d ≤ v * z - u - Real.log r)
    (hm : (∫ x in Ioc (0 : ℝ) 1, Real.exp ((L : ℝ) * v * T x)) ≤ A * r^L) :
    (∫ x in Ioc (0 : ℝ) 1, Real.exp ((L : ℝ) * (u + v * (T x - z)))) ≤
      A * Real.exp (-(d * L)) := by
  have hA : 0 ≤ A :=
    nonneg_of_mul_nonneg_left
      ((integral_nonneg fun _ => (Real.exp_pos _).le).trans hm) (pow_pos hr L)
  have he (x : ℝ) : Real.exp ((L : ℝ) * (u + v * (T x - z))) =
      Real.exp ((L : ℝ) * (u - v*z)) * Real.exp ((L : ℝ) * v * T x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [he, integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm, ← Real.exp_log (pow_pos hr L), Real.log_pow, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hA
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg L : (0 : ℝ) ≤ L)]

/-- A uniform half-unit error suffices to majorize the event. -/
theorem majorize_event (ha : ∀ i, a i ∈ Ioo (-1 : ℝ) s) (hs : s < 1)
    (hT1 : ∀ x, |T x| ≤ 1)
    (herr : ∀ x, |R a w s L (T x) - P x| ≤ δ) (hδ : δ ≤ 1/2) :
    ∀ x, s ≤ T x → 1 ≤ 4 * (P x)^2 := by
  intro x hx
  have hr : 1 ≤ R a w s L (T x) := one_le_R ha hs ⟨hx, (abs_le.mp (hT1 x)).2⟩
  have hl : 1/2 ≤ P x := by linarith only [hr, (abs_le.mp (herr x)).2, hδ]
  nlinarith only [hl, sq_nonneg (P x - 1/2)]

private theorem square_control {p r y e : ℝ} (h : |r-p| ≤ δ) (hd : δ^2 ≤ e)
    (hr : |r|^2 ≤ y) : 4*p^2 ≤ 8*y + 8*e := by
  have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hsq hr
  nlinarith only [hsq, hd, hr, sq_nonneg (2*r-p)]

/-- If an approximant meets both error tolerances, then four times its
square majorizes the event and has the claimed exponentially scaled mean. -/
theorem majorize_mean (ha : ∀ i, a i ∈ Ioo (-1 : ℝ) s) (hs : s < 1)
    (hw : ∀ i, 0 < w i) (ht : Covers a t) (hL : 1 ≤ L)
    (hT : Continuous T) (hT1 : ∀ x, |T x| ≤ 1) (hP : Continuous P)
    (herr : ∀ x, |R a w s L (T x) - P x| ≤ δ)
    (hδ : δ ≤ 1/2) (hδ2 : δ^2 ≤ Real.exp (-(d*L))) (hρ : ∀ k, 0 < ρ k)
    (hd : ∀ k, d ≤ slope a w (t k) * t k - g a w s (t k) - Real.log (ρ k))
    (hm : ∀ k, (∫ x in Ioc (0 : ℝ) 1, Real.exp ((L : ℝ) * slope a w (t k) * T x))
      ≤ C k * (ρ k)^L) :
    (∀ x, s ≤ T x → 1 ≤ 4 * (P x)^2) ∧
    (∫ x in Ioc (0 : ℝ) 1, 4 * (P x)^2) ≤
      (8 * rounding a s * (∑ k, C k) + 8) * Real.exp (-(d * L)) := by
  refine ⟨majorize_event ha hs hT1 herr hδ, ?_⟩
  let F (k : κ) (x : ℝ) :=
    Real.exp ((L : ℝ) * (g a w s (t k) + slope a w (t k) * (T x - t k)))
  let E := Real.exp (-(d * L))
  have hF (k : κ) : Continuous (F k) :=
    (continuous_const.mul (continuous_const.add
      (continuous_const.mul (hT.sub continuous_const)))).rexp
  have hi : IntegrableOn (fun x => 8 * rounding a s * ∑ k, F k x) (Ioc (0 : ℝ) 1) :=
    (continuous_const.mul (continuous_finsetSum _ fun k _ => hF k)).integrableOn_Ioc
  have hi' : IntegrableOn (fun _ : ℝ => 8 * E) (Ioc (0 : ℝ) 1) :=
    continuous_const.integrableOn_Ioc
  have hpoint (x : ℝ) : 4 * (P x)^2 ≤ 8 * rounding a s * (∑ k, F k x) + 8 * E := by
    rw [mul_assoc]
    exact square_control (herr x) hδ2 (sq_R_le ha hs hw ht hL (abs_le.mp (hT1 x)))
  have hsum : (∑ k, ∫ x in Ioc (0 : ℝ) 1, F k x) ≤ (∑ k, C k) * E := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun k _ => tangent_moment (hρ k) (hd k) (hm k)
  calc
    _ ≤ ∫ x in Ioc (0 : ℝ) 1, 8 * rounding a s * (∑ k, F k x) + 8 * E :=
      integral_mono (continuous_const.mul (hP.pow 2)).integrableOn_Ioc
        (hi.add hi') hpoint
    _ = 8 * rounding a s * (∑ k, ∫ x in Ioc (0 : ℝ) 1, F k x) + 8 * E := by
      rw [integral_add hi hi', integral_const_mul, integral_finsetSum _ (f := F)
        (fun k _ => (hF k).integrableOn_Ioc), setIntegral_const, Real.volume_real_Ioc]
      simp
    _ ≤ _ := by
      rw [add_mul, mul_assoc (8 * rounding a s)]
      exact add_le_add_left (mul_le_mul_of_nonneg_left hsum
        (mul_nonneg (by norm_num) (rounding_pos ha hs).le)) _

end BlaschkeBound
end GoldbachCircleToolkit

namespace GoldbachCircleToolkit
/-!
# Positive trigonometric majorants

The portable bound in `research_handoff/reports/blaschke_envelope.md`.
Taking `c0 = c a w s` gives the exact coefficient exponent. Larger
certified upper bounds and smaller mean decay rates work as well.
Use `TrigCost.collect` to read the mean as the zero Fourier coefficient.
-/

namespace BlaschkeBound
open Set Filter MeasureTheory

/-- The roots and tangent witnesses are fixed across all lengths.
Only positive lengths need Fourier and exponential moment input. -/
theorem envelope {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a w : ι → ℝ} {t C ρ : κ → ℝ} {s c0 d : ℝ}
    {T : ℕ → ℝ → ℝ} {B : ℕ → ℕ}
    (ha : ∀ i, a i ∈ Ioo (-1 : ℝ) s) (hs : s < 1)
    (hw : ∀ i, 0 < w i) (ht : Covers a t) (hc : c a w s ≤ c0)
    (hρ : ∀ k, 0 < ρ k)
    (hd : ∀ k, d ≤ slope a w (t k) * t k - g a w s (t k) - Real.log (ρ k))
    (hT : ∀ L, 1 ≤ L → TrigCost (T L) (B L) 1)
    (hm : ∀ L : ℕ, 1 ≤ L → ∀ k,
      (∫ x in Ioc (0 : ℝ) 1, Real.exp ((L : ℝ) * slope a w (t k) * T L x)) ≤ C k * (ρ k)^L) :
    ∀ᶠ L : ℕ in atTop, ∃ P : ℝ → ℝ,
      TrigCost P (2 * L^2 * B L)
        (4 * ((L : ℝ)^2 + 1)^2 * (rounding a s * Real.exp (c0 * L))) ∧
      (∀ x, 0 ≤ P x) ∧ (∀ x, s ≤ T L x → 1 ≤ P x) ∧
      (∫ x in Ioc (0 : ℝ) 1, P x) ≤
        (8 * rounding a s * (∑ k, C k) + 8) * Real.exp (-(d * (L : ℝ))) := by
  obtain ⟨r, A, hr, hA, happrox⟩ := exists_R_taylor ha hs (fun i => (hw i).le)
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_small hr hA d] with L hL hδ
  obtain ⟨p, hp, herr⟩ := happrox L
  let Q (x : ℝ) := ∑ n ∈ Finset.range (L^2 + 1), p n * T L x ^ n
  have h := hT L hL
  have hQ : Continuous Q :=
    continuous_finsetSum _ fun n _ => continuous_const.mul (h.continuous.pow n)
  refine ⟨fun x => 4 * Q x ^ 2, ?_, fun x => mul_nonneg (by norm_num) (sq_nonneg _), ?_⟩
  · apply h.square_poly L p (mul_pos (rounding_pos ha hs) (Real.exp_pos _)).le
    intro n
    exact (hp n).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg L)))
      (rounding_pos ha hs).le)
  · exact majorize_mean ha hs hw ht hL h.continuous h.abs_le hQ
      (fun x => herr _ (abs_le.mp (h.abs_le x))) hδ.1 hδ.2 hρ hd (hm L hL)

end BlaschkeBound
end GoldbachCircleToolkit

namespace GoldbachCircleToolkit
/-! Two roots and three tangents from the base-three worked example.
Only the real-variable inequalities are asserted here. -/

noncomputable section
namespace BlaschkeBound.Example
open Set

def roots (i : Bool) : ℝ := if i then 1/4 else -1/4

def weights (_ : Bool) : ℝ := 1/10

def points : Option Bool → ℝ
  | none => 0
  | some true => 1/2
  | some false => -1/2

theorem cover : Covers roots points := by
  intro x _ h
  have hl := h false
  have hr := h true
  norm_num [roots] at hl hr
  rcases lt_or_gt_of_ne hl with hx | hx
  · refine ⟨some false, by norm_num [points, mem_Icc], ?_⟩
    intro i
    cases i <;> apply mul_pos_of_neg_of_neg <;> norm_num [points, roots] <;> linarith
  rcases lt_or_gt_of_ne hr with hx' | hx'
  · refine ⟨none, by norm_num [points, mem_Icc], ?_⟩
    intro i
    cases i
    · apply mul_pos <;> norm_num [points, roots]; linarith
    · apply mul_pos_of_neg_of_neg <;> norm_num [points, roots]; linarith
  · refine ⟨some true, by norm_num [points, mem_Icc], ?_⟩
    intro i
    cases i <;> apply mul_pos <;> norm_num [points, roots] <;> linarith

theorem slopes :
    slope roots weights (-1/2) = -34/63 ∧
    slope roots weights 0 = 0 ∧
    slope roots weights (1/2) = 34/63 := by
  norm_num [slope, roots, weights, Fintype.sum_bool]

theorem majorant {L : ℕ} (hL : 1 ≤ L) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |R roots weights (1/2) L x|^2 ≤ rounding roots (1/2) *
      ∑ k, Real.exp ((L : ℝ) * (g roots weights (1/2) (points k) +
        slope roots weights (points k) * (x - points k))) := by
  apply sq_R_le _ (by norm_num) _ cover hL hx
  · intro i
    cases i <;> norm_num [roots, mem_Ioo]
  · intro i
    norm_num [weights]

end BlaschkeBound.Example
end
end GoldbachCircleToolkit

namespace GoldbachCircleToolkit
/-! Fourier cost and exponential normalization of the lacunary cosine average. -/

namespace BlaschkeBound

noncomputable def family (b L : ℕ) (x : ℝ) :=
  (∑ i ∈ Finset.range L, CosineTransfer.wave 1 ((b : ℝ)^i * x)) / L

/-- A cosine has two frequencies of weight one half each. -/
theorem cosine_cost (m : ℕ) :
    TrigCost (fun x => CosineTransfer.wave 1 ((m : ℝ) * x)) m 1 := by
  refine ⟨Bool, inferInstance, fun t => if t then (m : ℤ) else -(m : ℤ),
    fun _ => 1/2, ?_, ?_, ?_⟩
  · intro t
    cases t <;> simp
  · norm_num [Fintype.sum_bool, norm_div]
  · intro x
    dsimp only
    rw [Fintype.sum_bool, CosineTransfer.wave, Complex.ofReal_cos, Complex.cos]
    simp only [wave, ite_true, Bool.false_eq_true, ite_false]
    push_cast
    ring_nf

theorem family_cost {b L : ℕ} (hb : 2 ≤ b) (hL : 1 ≤ L) :
    TrigCost (family b L) (b^(L-1)) 1 := by
  have hl : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L from hL)
  have hs := TrigCost.sum_range (B := b^(L-1)) (C := 1)
    (fun i x => CosineTransfer.wave 1 ((b : ℝ)^i * x)) L (by
      intro i hi
      have h := (cosine_cost (b^i)).mono
        (Nat.pow_le_pow_right (show 0 < b by omega) (show i ≤ L-1 by omega)) le_rfl
      simpa using h)
  have h := hs.mul (TrigCost.const (L : ℝ)⁻¹)
  unfold family
  simpa [div_eq_mul_inv, abs_of_pos hl, hl.ne'] using h

theorem family_mul {b L : ℕ} (hL : 1 ≤ L) (u x : ℝ) :
    (L : ℝ) * u * family b L x =
      ∑ i ∈ Finset.range L, u * CosineTransfer.wave 1 ((b : ℝ)^i * x) := by
  have hl : (L : ℝ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
  rw [family, ← Finset.mul_sum, mul_comm (L : ℝ), mul_assoc, mul_div_cancel₀ _ hl]

end BlaschkeBound
end GoldbachCircleToolkit

namespace GoldbachCircleToolkit
/-! Sharp one-sided logarithm enclosures for #839. The reduced argument
may equal 2, which also certifies the scale correction itself. -/
noncomputable section
namespace CosineTransfer
open Set Real Finset

def logPoly (n : ℕ) (v : ℝ) : ℝ :=
  2 * ∑ i ∈ range n, v ^ (2 * i + 1) / (2 * (i : ℝ) + 1)

def logRest (n : ℕ) (v : ℝ) : ℝ :=
  2 * v ^ (2*n+1) / ((2*(n : ℝ)+1) * (1-v^2))

theorem log_series {v : ℝ} (hv : 0 ≤ v) (hv' : v < 1) (n : ℕ) :
    log ((1+v)/(1-v)) ∈ Icc (logPoly n v) (logPoly n v + logRest n v) := by
  constructor
  · unfold logPoly
    linarith only [sum_range_le_log_div hv hv' n]
  have hd : 0 < 1 - v^2 := by nlinarith
  let F (x : ℝ) := x^(2*n+1) / ((2*(n : ℝ)+1)*(1-v^2)) -
    (1/2 * log ((1+x)/(1-x)) - ∑ i ∈ range n, x^(2*i+1) / (2*(i : ℝ)+1))
  let D (x : ℝ) := (x^2)^n / (1-v^2) - (x^2)^n / (1-x^2)
  have hF (x : ℝ) (hx : x ∈ Icc 0 v) : HasDerivAt F (D x) x := by
    have hp : HasDerivAt (fun y : ℝ => y^(2*n+1) / ((2*(n : ℝ)+1)*(1-v^2)))
        ((x^2)^n / (1-v^2)) x := by
      convert (hasDerivAt_pow (2*n+1) x).div_const ((2*(n : ℝ)+1)*(1-v^2)) using 1
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat,
        ← pow_mul]
      field_simp
    exact hp.sub (hasDerivAt_half_log_one_add_div_one_sub_sub_sum_range n
      (lt_of_lt_of_le (by norm_num) hx.1) (hx.2.trans_lt hv'))
  have hm : MonotoneOn F (Icc 0 v) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := D) (convex_Icc 0 v)
      (fun x hx => (hF x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hF x (interior_subset hx)).hasDerivWithinAt) ?_
    intro x hx
    have hx' : x ∈ Icc 0 v := interior_subset hx
    exact sub_nonneg.mpr (div_le_div_of_nonneg_left (by positivity) hd
      (sub_le_sub_left (pow_le_pow_left₀ hx'.1 hx'.2 2) _))
  have h := hm ⟨le_rfl,hv⟩ ⟨hv,le_rfl⟩ hv
  have hz : F 0 = 0 := by simp [F]
  rw [hz] at h
  unfold F at h
  unfold logPoly logRest
  rw [mul_div_assoc]
  linarith only [h]

def reduced (u : ℝ) := (u-1)/(u+1)

theorem log_reduced {u : ℝ} (hu : 1 ≤ u) (n : ℕ) :
    log u ∈ Icc (logPoly n (reduced u)) (logPoly n (reduced u) + logRest n (reduced u)) := by
  have hp : 0 < u+1 := by linarith
  have h₀ : 0 ≤ reduced u := div_nonneg (sub_nonneg.mpr hu) hp.le
  have h₁ : reduced u < 1 := (div_lt_iff₀ hp).mpr (by linarith)
  have he : (1+reduced u)/(1-reduced u) = u := by
    apply (div_eq_iff (sub_pos.mpr h₁).ne').mpr
    unfold reduced
    field_simp
    ring
  simpa only [he] using log_series h₀ h₁ n

def logLo (u : ℝ) := logPoly 21 (reduced u)
def logHi (u : ℝ) := logLo u + 2*(reduced u)^43 / (43*(1-(reduced u)^2))

theorem log41 {u : ℝ} (hu : 1 ≤ u) : log u ∈ Icc (logLo u) (logHi u) := by
  have h := log_reduced hu 21
  unfold logHi logLo
  norm_num only [logRest, Nat.cast_ofNat] at h
  exact h

theorem log41_scale {x u : ℝ} (e : ℤ) (hx : x = u * 2^e) (hu : 1 ≤ u) :
    log x ∈ Icc (logLo u + e * (if e < 0 then logHi 2 else logLo 2))
      (logHi u + e * (if e < 0 then logLo 2 else logHi 2)) := by
  have h := log41 hu
  have h₂ := log41 (u := 2) (by norm_num)
  rw [hx, log_mul (by linarith) (by positivity), log_zpow]
  split
  · rename_i he
    have he' : (e : ℝ) ≤ 0 := by exact_mod_cast he.le
    exact ⟨add_le_add h.1 (mul_le_mul_of_nonpos_left h₂.2 he'),
      add_le_add h.2 (mul_le_mul_of_nonpos_left h₂.1 he')⟩
  · rename_i he
    have he' : (0 : ℝ) ≤ e := by exact_mod_cast le_of_not_gt he
    exact ⟨add_le_add h.1 (mul_le_mul_of_nonneg_left h₂.1 he'),
      add_le_add h.2 (mul_le_mul_of_nonneg_left h₂.2 he')⟩
end CosineTransfer
end
end GoldbachCircleToolkit

namespace GoldbachCircleToolkit
/-! Outward rational comparisons in the base-three example of #839.
Here 11/10 suffices at either exterior point. These inequalities do
not require the much tighter decimal rates of the Python verifier. -/

noncomputable section
namespace BlaschkeBound.Example
open CosineTransfer Real

def rate : Option Bool → ℝ
  | none => 1
  | some _ => 11/10

private theorem small_log : log (21/16) < 0.273 := by
  have h := (log_reduced (u := 21/16) (by norm_num) 2).2
  refine h.trans_lt ?_
  norm_num [logPoly, logRest, reduced, Finset.sum_range_succ]

theorem cost : (-∑ i, weights i * log (factor (roots i) (1/2))) < 0.166 := by
  have h : log (2/3) + log (2/7) = -(log (21/16) + 2*log 2) := by
    rw [← log_mul (by norm_num) (by norm_num), ← log_four_eq,
      ← log_mul (by norm_num) (by norm_num), ← log_inv]
    norm_num
  norm_num [Fintype.sum_bool, weights, factor, roots]
  linarith only [small_log, log_two_lt_d9, h]

theorem decay (k : Option Bool) : 0.111 <
    slope roots weights (points k) * points k - g roots weights (1/2) (points k) -
      log (rate k) := by
  have hr := log_le_sub_one_of_pos (show (0 : ℝ) < 11/10 by norm_num)
  rcases k with _ | b
  · have h : log (3/8) + log (7/8) = log (21/16) - 2*log 2 := by
      rw [← log_mul (by norm_num) (by norm_num), ← log_four_eq, ← log_div (by norm_num) (by norm_num)]
      norm_num
    norm_num [points, slopes.2.1, rate, g, weights, roots, factor, Fintype.sum_bool]
    linarith only [h, log_two_gt_d9, small_log]
  cases b
  · have h : log (3/7) + log (7/3) = 0 := by
      rw [← log_mul (by norm_num) (by norm_num)]
      norm_num
    simp only [points, slopes.1]
    norm_num [rate, g, weights, roots, factor, Fintype.sum_bool]
    linarith only [hr, h]
  · norm_num [points, slopes.2.2, rate, g, weights, roots, factor, Fintype.sum_bool]
    linarith only [hr]
end BlaschkeBound.Example
end
end GoldbachCircleToolkit

namespace GoldbachCircleToolkit
/-! Fractional endpoints printed by the base-three verifier of #839.
The two exterior estimates are separated from the zero-slope one so
that the common lower bound can also use the simpler rate 11/10. -/
noncomputable section
namespace BlaschkeBound.Example
open CosineTransfer Real

set_option maxHeartbeats 1500000 in
private theorem log2_bounds :
    0.69314718055994 ≤ log 2 ∧ log 2 ≤ 0.69314718055995 := by
  have h := log_reduced (u := 2) (by norm_num) 15
  refine ⟨le_trans ?_ h.1, h.2.trans ?_⟩ <;>
    norm_num [logPoly, logRest, reduced, Finset.sum_range_succ]

private theorem log21_bound : log (21/16) ≤ 0.27193371548365 := by
  refine (log_reduced (u := 21/16) (by norm_num) 8).2.trans ?_
  norm_num [logPoly, logRest, reduced, Finset.sum_range_succ]

private theorem logRate_bound :
    log (10808211783893/10000000000000) ≤ 0.07772110257671 := by
  refine (log_reduced (u := 10808211783893/10000000000000) (by norm_num) 5).2.trans ?_
  norm_num [logPoly, logRest, reduced, Finset.sum_range_succ]

theorem cost_exact : (-∑ i, weights i * log (factor (roots i) (1/2))) ≤
    414557019151/2500000000000 := by
  have h : log (2/3) + log (2/7) = -(log (21/16) + 2*log 2) := by
    rw [← log_mul (by norm_num) (by norm_num), ← log_four_eq,
      ← log_mul (by norm_num) (by norm_num), ← log_inv]
    norm_num
  norm_num [Fintype.sum_bool, weights, factor, roots]
  linarith only [log21_bound, log2_bounds.2, h]

private theorem outer_value (b : Bool) :
    slope roots weights (points (some b)) * points (some b) -
      g roots weights (1/2) (points (some b)) = 17/63 := by
  cases b
  · have h : log (3/7) + log (7/3) = 0 := by
      rw [← log_mul (by norm_num) (by norm_num)]
      norm_num
    simp only [points, slopes.1]
    norm_num [g, weights, roots, factor, Fintype.sum_bool]
    linarith only [h]
  · norm_num [points, slopes.2.2, g, weights, roots, factor, Fintype.sum_bool]

theorem decay_outer_exact (b : Bool) : 384240334529/2000000000000 ≤
    slope roots weights (points (some b)) * points (some b) -
      g roots weights (1/2) (points (some b)) - log (10808211783893/10000000000000) := by
  rw [outer_value]
  linarith only [logRate_bound]

theorem decay_exact (k : Option Bool) : 278590161409/2500000000000 ≤
    slope roots weights (points k) * points k - g roots weights (1/2) (points k) -
      log (rate k) := by
  rcases k with _ | b
  · have h : log (3/8) + log (7/8) = log (21/16) - 2*log 2 := by
      rw [← log_mul (by norm_num) (by norm_num), ← log_four_eq, ← log_div (by norm_num) (by norm_num)]
      norm_num
    norm_num [points, slopes.2.1, rate, g, weights, roots, factor, Fintype.sum_bool]
    linarith only [h, log2_bounds.1, log21_bound]
  · rw [outer_value, rate]
    linarith only [log_le_sub_one_of_pos (show (0 : ℝ) < 11/10 by norm_num)]

end BlaschkeBound.Example
end
end GoldbachCircleToolkit

namespace GoldbachCircleToolkit
/-! Exact integer witnesses for the ternary transfer certificates.
The centers, residuals and outward bounds are all rechecked by Lean. -/

namespace CosineTransfer.Dense

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

theorem outer_left (L : ℕ) :
    (1.06 : ℝ)^L / (1 + (0:ℝ)/1) ≤
      (∫ x in Set.Ioc (0:ℝ) 1, Real.exp (∑ i ∈ Finset.range L,
        potential (-34) 0 63 ((3:ℝ)^i * x))) ∧
    (∫ x in Set.Ioc (0:ℝ) 1, Real.exp (∑ i ∈ Finset.range L,
        potential (-34) 0 63 ((3:ℝ)^i * x))) ≤
        (1.0808211783893 : ℝ)^L / (1 - (0:ℝ)/1) := by
  refine certified (-34) 0 63 0 1
    170869250340117271168985621137972158786572300089480591151301598145721401344
    159073835616246543611172646289927186327018740801424840524515253797519360000
    0
    168796447782553274530283947552428664618690712240408015797930090829359619451486673769574400250846864268040287761234393522685331391937888827473920000
    16 24 [1]
    (2929856131044584899843873128878951791296851634593351329340777721563 / 439218372274125860346760676023951906430466239526419295679315968000000)
    1.06 1.0808211783893
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_ ?_ ?_ ?_ ?_ ?_ ?_ L <;> norm_num [denom, Nat.factorial]

theorem outer_right (L : ℕ) :
    (1.06 : ℝ)^L / (1 + (0:ℝ)/1) ≤
      (∫ x in Set.Ioc (0:ℝ) 1, Real.exp (∑ i ∈ Finset.range L,
        potential 34 0 63 ((3:ℝ)^i * x))) ∧
    (∫ x in Set.Ioc (0:ℝ) 1, Real.exp (∑ i ∈ Finset.range L,
        potential 34 0 63 ((3:ℝ)^i * x))) ≤
        (1.0808211783893 : ℝ)^L / (1 - (0:ℝ)/1) := by
  refine certified 34 0 63 0 1
    170869250340117271168985621137972158786572300089480591151301598145721401344
    159073835616246543611172646289927186327018740801424840524515253797519360000
    0
    168796447782553274530283947552428664618690712240408015797930090829359619451486673769574400250846864268040287761234393522685331391937888827473920000
    16 24 [1]
    (2929856131044584899843873128878951791296851634593351329340777721563 / 439218372274125860346760676023951906430466239526419295679315968000000)
    1.06 1.0808211783893
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_ ?_ ?_ ?_ ?_ ?_ ?_ L <;> norm_num [denom, Nat.factorial]

end CosineTransfer.Dense
end GoldbachCircleToolkit

namespace GoldbachCircleToolkit
/-! Connect both exterior Taylor witnesses to the *same* orbit. The middle
slope vanishes exactly. This proves the moment premises for all lengths. -/

namespace BlaschkeBound.Example
open Set Filter CosineTransfer.Dense

theorem outer_mgf {a : ℤ} (ha : a = -34 ∨ a = 34) (L : ℕ) :
    (∫ x in Ioc (0:ℝ) 1, Real.exp (∑ i ∈ Finset.range L,
      ((a:ℝ) / 63) * CosineTransfer.wave 1 ((3:ℝ)^i * x))) ≤
      (1.0808211783893 : ℝ)^L := by
  have he (x : ℝ) : (a:ℝ)/63 * CosineTransfer.wave 1 x =
      CosineTransfer.potential a 0 63 x := by
    simp only [CosineTransfer.potential, Int.cast_zero, zero_mul, add_zero, Int.cast_ofNat]
    ring
  simp_rw [he]
  rcases ha with rfl | rfl
  · simpa only [zero_div, sub_zero, div_one] using (outer_left L).2
  · simpa only [zero_div, sub_zero, div_one] using (outer_right L).2

theorem all_mgf (L : ℕ) (hL : 1 ≤ L) (k : Option Bool) :
    (∫ x in Ioc (0 : ℝ) 1, Real.exp ((L : ℝ) * slope roots weights (points k)
      * family 3 L x)) ≤ 1 * (rate k)^L := by
  rw [one_mul]
  rcases k with _ | b
  · simp [points, slopes.2.1, rate]
  simp_rw [family_mul hL, Nat.cast_ofNat]
  have hu : (1.0808211783893 : ℝ)^L ≤ (11/10 : ℝ)^L :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  cases b
  · simp only [points, slopes.1, rate]
    simpa only [Int.cast_neg, Int.cast_ofNat] using
      (outer_mgf (a:=-34) (Or.inl rfl) L).trans hu
  · simp only [points, slopes.2.2, rate]
    simpa only [Int.cast_ofNat] using (outer_mgf (a:=34) (Or.inr rfl) L).trans hu

/-- A portable end-to-end version, so the decimal rounding can be sharpened
without proving the two orbit estimates a second time. -/
theorem envelope_at {c₀ d : ℝ}
    (hc : c roots weights (1/2) ≤ c₀)
    (hd : ∀ k, d ≤ slope roots weights (points k) * points k -
      g roots weights (1/2) (points k) - Real.log (rate k)) :
    ∀ᶠ L : ℕ in atTop, ∃ P : ℝ → ℝ,
      TrigCost P (2 * L^2 * 3^(L-1))
        (4 * ((L : ℝ)^2 + 1)^2 * (rounding roots (1/2) * Real.exp (c₀ * L))) ∧
      (∀ x, 0 ≤ P x) ∧ (∀ x, 1/2 ≤ family 3 L x → 1 ≤ P x) ∧
      (∫ x in Ioc (0 : ℝ) 1, P x) ≤
        (8 * rounding roots (1/2) * (∑ _k : Option Bool, (1:ℝ)) + 8) *
        Real.exp (-(d * (L : ℝ))) := by
  refine envelope (C := fun _ => 1) (T := family 3) (B := fun L => 3^(L-1))
    ?_ (by norm_num) ?_ cover hc ?_ hd (fun L hL => family_cost (by decide) hL) all_mgf
  · intro i
    cases i <;> norm_num [roots, mem_Ioo]
  · intro i
    norm_num [weights]
  · intro k
    cases k <;> norm_num [rate]

end BlaschkeBound.Example
end GoldbachCircleToolkit

namespace GoldbachCircleToolkit
/-! The complete two-root ternary example, with the original outward-rounded
rational exponents, the finite bandwidth, and explicit prefactors. -/
namespace BlaschkeBound.Example
open Set Filter

theorem certified :
    ∀ᶠ L : ℕ in atTop, ∃ P : ℝ → ℝ,
      TrigCost P (2 * L^2 * 3^(L-1))
        (441 / 4 * ((L : ℝ)^2 + 1)^2 * Real.exp (0.1658228076604 * L)) ∧
      (∀ x, 0 ≤ P x) ∧ (∀ x, 1/2 ≤ family 3 L x → 1 ≤ P x) ∧
      (∫ x in Ioc (0 : ℝ) 1, P x) ≤
        1339 / 2 * Real.exp (-(0.1114360645636 * (L : ℝ))) := by
  have hc : c roots weights (1/2) ≤ 0.1658228076604 :=
    le_trans cost_exact (by norm_num)
  have hd (k : Option Bool) : 0.1114360645636 ≤ slope roots weights (points k) * points k -
      g roots weights (1/2) (points k) - Real.log (rate k) :=
    le_trans (by norm_num) (decay_exact k)
  have hR : rounding roots (1/2) = 441 / 16 := by
    norm_num [rounding, roots, factor, Fintype.prod_bool]
  filter_upwards [envelope_at hc hd] with L h
  obtain ⟨P, hP, hpos, hevent, hmean⟩ := h
  refine ⟨P, hP.mono le_rfl ?_, hpos, hevent, hmean.trans ?_⟩
  · rw [hR]
    exact le_of_eq (by ring)
  · rw [hR]
    norm_num

end BlaschkeBound.Example
end GoldbachCircleToolkit

namespace GoldbachCircleToolkit
/-! The two-root example has poles at ±4. On the circle of radius 2 the
normalized factors have modulus at most 16. The resulting geometric remainder
works at every length from 20 onwards. -/

namespace BlaschkeBound.Example

open Set

theorem factor_on_two (i : Bool) {z : ℂ} (hz : ‖z‖ = 2) :
    ‖normalizedFactor (roots i) (1/2) z‖ ≤ 16 := by
  have hi : ‖(roots i : ℂ)‖ = 1 / 4 := by cases i <;> norm_num [roots]
  have hs : 2 / 7 ≤ ‖(factor (roots i) (1/2) : ℂ)‖ := by
    cases i <;> norm_num [factor, roots]
  have hn : ‖z - roots i‖ ≤ 9 / 4 := by
    apply (norm_sub_le _ _).trans
    rw [hz, hi]
    norm_num
  have hd : 1 / 2 ≤ ‖1 - (roots i : ℂ) * z‖ := by
    apply le_trans _ (norm_sub_norm_le _ _)
    rw [norm_one, norm_mul, hi, hz]
    norm_num
  rw [normalizedFactor, norm_div, norm_div]
  calc
    _ ≤ (9 / 4) / (1 / 2) / (2 / 7 : ℝ) :=
      div_le_div₀ (by norm_num) (div_le_div₀ (by norm_num) hn (by norm_num) hd) (by norm_num) hs
    _ ≤ 16 := by norm_num

theorem product_on_two (L : ℕ) (z : ℂ) (hz : ‖z‖ = 2) :
    ‖complexR roots weights (1/2) L z‖ ≤ 256 ^ (L + 1) := by
  have hpow (i : Bool) :
      ‖normalizedFactor (roots i) (1/2) z ^ ⌈weights i * L / 2⌉₊‖ ≤ 16 ^ (L + 1) := by
    rw [norm_pow]
    refine (pow_le_pow_left₀ (norm_nonneg _) (factor_on_two i hz) _).trans ?_
    apply pow_le_pow_right₀ (by norm_num)
    apply Nat.ceil_le.mpr
    rw [weights]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) L]
  rw [complexR, Fintype.prod_bool, norm_mul]
  refine (mul_le_mul (hpow true) (hpow false) (norm_nonneg _) (by positivity)).trans ?_
  rw [← mul_pow]
  norm_num

theorem example_remainder (L : ℕ) (hL : 20 ≤ L) :
    256 ^ (L + 1) / (2 : ℝ) ^ (L ^ 2) ≤ 1 / 2 ∧
    (256 ^ (L + 1) / (2 : ℝ) ^ (L ^ 2)) ^ 2 ≤ Real.exp (-(0.1114360645636 * (L : ℝ))) := by
  have h20 : (20 : ℝ) ≤ L := by exact_mod_cast hL
  have h2 := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have h256 : Real.log 256 = 8 * Real.log 2 := by
    rw [show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow]
    norm_num
  have hcut : (Real.log 256 + |Real.log 256 - Real.log (2 - 1)| + 1 +
      |(0.1114360645636 : ℝ)|) / Real.log 2 ≤ L := by
    apply le_trans _ h20
    rw [div_le_iff₀ h2, h256, show (2 : ℝ) - 1 = 1 by norm_num, Real.log_one, sub_zero,
      abs_of_pos (show 0 < 8 * Real.log 2 by positivity), abs_of_pos (by norm_num)]
    have hl := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have h := remainder_small (r := 2) (A := 256) (by norm_num) (by norm_num)
    0.1114360645636 (L := L) (by linarith) hcut
  simpa only [show (2 : ℝ) - 1 = 1 by norm_num, div_one] using h

theorem finite_approx (L : ℕ) (hL : 20 ≤ L) :
    ∃ p : ℕ → ℝ,
      (∀ n, |p n| ^ 2 ≤ rounding roots (1/2) * Real.exp (c roots weights (1/2) * L)) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1,
        |R roots weights (1/2) L x - ∑ n ∈ Finset.range (L ^ 2 + 1), p n * x ^ n| ≤
          256 ^ (L + 1) / (2 : ℝ) ^ (L ^ 2)) ∧
      (256 ^ (L + 1) / (2 : ℝ) ^ (L ^ 2) ≤ 1 / 2) ∧
      (256 ^ (L + 1) / (2 : ℝ) ^ (L ^ 2)) ^ 2 ≤ Real.exp (-(0.1114360645636 * (L : ℝ))) := by
  have ha : ∀ i, roots i ∈ Ioo (-1 : ℝ) (1/2) := by
    intro i
    cases i <;> norm_num [roots, mem_Ioo]
  have hs : (1/2 : ℝ) < 1 := by norm_num
  have hw : ∀ i, 0 ≤ weights i := by intro i; norm_num [weights]
  have hr : ∀ i, |roots i| * 2 < 1 := by intro i; cases i <;> norm_num [roots]
  have hpos := mul_pos (rounding_pos ha hs) (Real.exp_pos (c roots weights (1/2) * L))
  have hB (z : ℂ) (hz : ‖z‖ = 1) :
      ‖complexR roots weights (1/2) L z‖ ≤
        Real.sqrt (rounding roots (1/2) * Real.exp (c roots weights (1/2) * L)) :=
    (Real.le_sqrt (norm_nonneg _) hpos.le).mpr (complexR_unit_bound ha hs hw L hz)
  obtain ⟨p, hp, hx⟩ := two_circle_taylor (by norm_num : (1 : ℝ) < 2)
    (complexR_diff hr weights (1/2) L) hB (product_on_two L) (L ^ 2)
  refine ⟨p, fun n => (Real.le_sqrt (abs_nonneg _) hpos.le).mp (hp n),
    fun x h => ?_, example_remainder L hL⟩
  simpa only [complexR_real, Complex.ofReal_re, show (2 : ℝ) - 1 = 1 by norm_num,
    div_one] using hx x h

end BlaschkeBound.Example
end GoldbachCircleToolkit

namespace GoldbachCircleToolkit
/-!
For the two-root ternary example, the Taylor approximation already works
from length 20. For the remaining lengths the constant polynomial suffices.
-/

namespace BlaschkeBound.Example
open Set

private theorem trivial_mean {L : ℕ} (hL : L < 20) :
    1 ≤ 1339 / 2 * Real.exp (-(0.1114360645636 * (L : ℝ))) := by
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), one_mul]
  have h : (L:ℝ) < 20 := by exact_mod_cast hL
  calc
    _ ≤ Real.exp (1+1+1) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ (3 : ℝ) * 3 * 3 := by
      rw [Real.exp_add, Real.exp_add]
      have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      exact mul_le_mul (mul_le_mul he he (Real.exp_pos _).le (by norm_num)) he
        (Real.exp_pos _).le (by norm_num)
    _ ≤ _ := by norm_num

/-- A concrete nonnegative upper bound with simultaneous bandwidth, total
Fourier mass and zero-frequency control at every positive length. -/
theorem all_lengths (L : ℕ) (hL : 1 ≤ L) :
    ∃ P : ℝ → ℝ,
      TrigCost P (2 * L^2 * 3^(L-1))
        (441 / 4 * ((L : ℝ)^2 + 1)^2 * Real.exp (0.1658228076604 * L)) ∧
      (∀ x, 0 ≤ P x) ∧ (∀ x, 1/2 ≤ family 3 L x → 1 ≤ P x) ∧
      (∫ x in Ioc (0 : ℝ) 1, P x) ≤
        1339 / 2 * Real.exp (-(0.1114360645636 * (L : ℝ))) := by
  by_cases large : 20 ≤ L
  · obtain ⟨p,hp,herr,hδ,hδ2⟩ := finite_approx L large
    have ha : ∀ i, roots i ∈ Ioo (-1 : ℝ) (1/2) := by
      intro i
      cases i <;> norm_num [roots, mem_Ioo]
    have hR : rounding roots (1/2) = 441 / 16 := by
      norm_num [rounding, roots, factor, Fintype.prod_bool]
    have hc : c roots weights (1/2) ≤ 0.1658228076604 :=
      le_trans cost_exact (by norm_num)
    have hd (k : Option Bool) : 0.1114360645636 ≤ slope roots weights (points k) * points k -
        g roots weights (1/2) (points k) - Real.log (rate k) :=
      le_trans (by norm_num) (decay_exact k)
    let Q (x : ℝ) := ∑ j ∈ Finset.range (L^2 + 1), p j * family 3 L x ^ j
    have h := family_cost (b := 3) (by decide) hL
    have hQ : Continuous Q :=
      continuous_finsetSum _ fun i _ => continuous_const.mul (h.continuous.pow i)
    have hρ : ∀ k, 0 < rate k := by intro k; cases k <;> norm_num [rate]
    have hw : ∀ i, 0 < weights i := by intro i; norm_num [weights]
    have hpair := majorize_mean (C := fun _ => 1) ha (by norm_num) hw cover hL
      h.continuous h.abs_le hQ (fun x => herr _ (abs_le.mp (h.abs_le x))) hδ hδ2 hρ hd (all_mgf L hL)
    refine ⟨fun x => 4 * Q x ^ 2, ?_, fun x => mul_nonneg (by norm_num) (sq_nonneg _),
      hpair.1, hpair.2.trans ?_⟩
    · have hpos := (mul_pos (rounding_pos ha (by norm_num)) (Real.exp_pos (c roots weights (1/2) * L))).le
      refine (h.square_poly L p hpos hp).mono le_rfl ?_
      rw [hR, ← mul_assoc]
      apply mul_le_mul _ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg L)))
        (Real.exp_pos _).le (by positivity)
      exact le_of_eq (by ring)
    · rw [hR]
      norm_num
  · refine ⟨fun _ => 1, (TrigCost.const 1).mono (Nat.zero_le _) ?_,
      fun _ => zero_le_one, fun _ _ => le_rfl, ?_⟩
    · rw [abs_one]
      exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num)
          (one_le_pow₀ (by nlinarith [sq_nonneg (L:ℝ)])))
        (Real.one_le_exp (by positivity))
    · simpa using trivial_mean (lt_of_not_ge large)

end BlaschkeBound.Example
end GoldbachCircleToolkit
