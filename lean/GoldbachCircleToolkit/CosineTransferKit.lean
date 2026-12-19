/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
Two-sided exponential moment certificates for expanding circle maps.
Use moment_bounds_of_spectrum for arbitrary finite rational cosine spectra,
or Dense.certified for integer witnesses in base three. The private grid
average is adapted from the same author’s GridAliasBudgetKit (#831).
See docs/attribution.d/CosineTransferKit.md for sources and scope.
-/

namespace GoldbachCircleToolkit
/-! The normalized average over the inverse branches of multiplication by `b`. -/

namespace CosineTransfer

noncomputable def avg (b : ℕ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  (b : ℝ)⁻¹ * ∑ j ∈ Finset.range b, f ((y + j) / b)

end CosineTransfer
end GoldbachCircleToolkit

namespace GoldbachCircleToolkit
/-! Uniform factorial remainder for the cosine transfer certificates (#832 and #839). -/
namespace CosineTransfer

private theorem exp_sum (x : ℝ) :
    HasSum (fun i : ℕ => x^i / (i.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact (NormedSpace.expSeries_div_summable x).hasSum

theorem exp_tail {x R : ℝ} (hx : |x| ≤ R) (n : ℕ) :
    |Real.exp x - ∑ j ∈ Finset.range n, x^j / (j.factorial : ℝ)| ≤
      Real.exp R * R^n / (n.factorial : ℝ) := by
  have hR := (abs_nonneg _).trans hx
  have h := (hasSum_nat_add_iff' n).mpr (exp_sum x)
  have hb := (exp_sum R).mul_right (R^n / (n.factorial : ℝ))
  rw [← h.tsum_eq, ← Real.norm_eq_abs, mul_div_assoc, ← hb.tsum_eq]
  refine (norm_tsum_le_tsum_norm h.summable.norm).trans
    (h.summable.norm.tsum_le_tsum (fun i => ?_) hb.summable)
  rw [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast, div_mul_div_comm, ← pow_add]
  have hf : (i.factorial : ℝ) * n.factorial ≤ (↑(i+n).factorial : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add i n)
  exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg x) hx _) (by positivity) hf

theorem exp_error {x R : ℝ} (hx : |x| ≤ R) (hR : R ≤ 2) (p : ℕ) :
    |Real.exp x - ∑ j ∈ Finset.range (p+1), x^j / (j.factorial : ℝ)| ≤
      8 * R^(p+1) / ((p+1).factorial : ℝ) := by
  have hr := (abs_nonneg _).trans hx
  have h2 : Real.exp 2 ≤ 8 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  refine (exp_tail hx (p+1)).trans ?_
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr hR).trans h2) (by positivity)) (by positivity)

end CosineTransfer
end GoldbachCircleToolkit

namespace GoldbachCircleToolkit
/-!
# From inverse-branch averages to exponential moments

The witness need not itself be periodic. Only the potential has to be
one-periodic, because it is used at the subsequent iterates. We iterate
the weighted integral directly, without constructing operator powers.
-/

open MeasureTheory Set Finset

namespace CosineTransfer

variable {b : ℕ} {f g V W : ℝ → ℝ}

/-- Continuity of a finite average of inverse branches. -/
theorem continuous_avg (b : ℕ) (hf : Continuous f) : Continuous (avg b f) := by
  unfold avg
  exact continuous_const.mul (continuous_finsetSum (Finset.range b)
    (f := fun (j : ℕ) y => f ((y + j) / b)) fun j _ =>
    hf.comp ((continuous_id.add continuous_const).div_const _))

/-- Integrating the average over all inverse branches partitions the unit interval. -/
theorem integral_avg (hb : 2 ≤ b) (hf : Continuous f) :
    (∫ y in Ioc (0 : ℝ) 1, avg b f y) = ∫ x in Ioc (0 : ℝ) 1, f x := by
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let a (j : ℕ) : ℝ := (j : ℝ) / b
  let F (j : ℕ) (y : ℝ) := f ((y + j) / b)
  have hF (j : ℕ) : Continuous (F j) :=
    hf.comp ((continuous_id.add continuous_const).div_const _)
  have hpart (j : ℕ) :
      (b : ℝ)⁻¹ * (∫ y in Ioc (0 : ℝ) 1, F j y) = ∫ x in a j..a (j+1), f x := by
    unfold F a
    rw [← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_add_right (fun t => f (t / b)) (j : ℝ),
      ← smul_eq_mul, intervalIntegral.inv_smul_integral_comp_div]
    simp only [zero_add, Nat.cast_add, Nat.cast_one, add_comm (1 : ℝ)]
  change (∫ y in Ioc (0 : ℝ) 1, (b : ℝ)⁻¹ * ∑ j ∈ range b, F j y) = _
  rw [integral_const_mul, integral_finsetSum (range b) (f := F)
    (fun j _ => (hF j).integrableOn_Ioc), Finset.mul_sum]
  simp_rw [hpart]
  rw [intervalIntegral.sum_integral_adjacent_intervals (a := a)
    (fun _ _ => hf.intervalIntegrable _ _)]
  simp only [a, Nat.cast_zero, zero_div, div_self hb0,
    intervalIntegral.integral_of_le zero_le_one]

/-- Transfer identity. The factor moved to the left must be one-periodic. -/
theorem integral_mul_avg (hb : 2 ≤ b) (hf : Continuous f) (hg : Continuous g)
    (hper : Function.Periodic g 1) :
    (∫ y in Ioc (0 : ℝ) 1, g y * avg b f y) =
      ∫ x in Ioc (0 : ℝ) 1, g (b * x) * f x := by
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have he (y : ℝ) : g y * avg b f y = avg b (fun x => g (b * x) * f x) y := by
    unfold avg
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : g (y + j) = g y := by simpa only [mul_one] using hper.nat_mul j y
    simp only [mul_div_cancel₀ _ hb0, hj]
  simp_rw [he]
  exact integral_avg hb ((hg.comp (continuous_const.mul continuous_id)).mul hf)

/-- Pointwise exponential weight of the first L iterates. -/
noncomputable def orbitExp (b : ℕ) (V : ℝ → ℝ) (L : ℕ) (x : ℝ) : ℝ :=
  Real.exp (∑ i ∈ range L, V ((b : ℝ)^i * x))

theorem continuous_orbitExp (b : ℕ) (hV : Continuous V) (L : ℕ) :
    Continuous (orbitExp b V L) :=
  (continuous_finsetSum _ fun _ _ => hV.comp (continuous_const.mul continuous_id)).rexp

theorem periodic_orbitExp (b : ℕ) (hp : Function.Periodic V 1) (L : ℕ) :
    Function.Periodic (orbitExp b V L) 1 := by
  intro x
  unfold orbitExp
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_add]
  simpa only [Nat.cast_pow] using hp.nat_mul (b ^ i) ((b : ℝ)^i * x)

/-- Isolate the first digit, shifting the full remaining orbit by one step. -/
theorem orbitExp_succ (b : ℕ) (V : ℝ → ℝ) (L : ℕ) (x : ℝ) :
    orbitExp b V (L+1) x = orbitExp b V L (b * x) * Real.exp (V x) := by
  unfold orbitExp
  rw [Finset.sum_range_succ', Real.exp_add]
  simp only [pow_zero, one_mul, pow_succ, mul_assoc]

/-- The integral at the next length has exactly one application of the transfer
operator, to the witness only. -/
theorem weighted_step (hb : 2 ≤ b) (hV : Continuous V) (hp : Function.Periodic V 1)
    (hW : Continuous W) (L : ℕ) :
    (∫ x in Ioc (0 : ℝ) 1, orbitExp b V (L+1) x * W x) =
      ∫ y in Ioc (0 : ℝ) 1, orbitExp b V L y *
        avg b (fun x => Real.exp (V x) * W x) y := by
  rw [integral_mul_avg (f := fun x => Real.exp (V x) * W x)
    hb (hV.rexp.mul hW) (continuous_orbitExp b hV L)
    (periodic_orbitExp b hp L)]
  simp_rw [orbitExp_succ, mul_assoc]

private theorem weighted_mono (b : ℕ) (hV : Continuous V) (L : ℕ)
    (hf : Continuous f) (hg : Continuous g) (hfg : ∀ x, f x ≤ g x) :
    (∫ x in Ioc (0 : ℝ) 1, orbitExp b V L x * f x) ≤
      ∫ x in Ioc (0 : ℝ) 1, orbitExp b V L x * g x := by
  have hc := continuous_orbitExp b hV L
  exact integral_mono (hc.mul hf).integrableOn_Ioc (hc.mul hg).integrableOn_Ioc
    fun x => mul_le_mul_of_nonneg_left (hfg x) (Real.exp_pos _).le

private theorem weighted_scale (b : ℕ) (V W : ℝ → ℝ) (L : ℕ) (c : ℝ) :
    (∫ x in Ioc (0 : ℝ) 1, orbitExp b V L x * (c * W x)) =
      c * ∫ x in Ioc (0 : ℝ) 1, orbitExp b V L x * W x := by
  simp_rw [mul_left_comm (orbitExp b V L _) c, integral_const_mul]

/-- A pointwise supersolution alone gives the all-length upper estimate. -/
theorem moment_upper {m hi : ℝ}
    (hb : 2 ≤ b) (hV : Continuous V) (hp : Function.Periodic V 1)
    (hW : Continuous W) (hmean : (∫ x in Ioc (0 : ℝ) 1, W x) = 1)
    (hm : 0 < m) (hmin : ∀ x, m ≤ W x) (hhi : 0 ≤ hi)
    (hu : ∀ y, avg b (fun x => Real.exp (V x) * W x) y ≤ hi * W y)
    (L : ℕ) :
    (∫ x in Ioc (0 : ℝ) 1, Real.exp (∑ i ∈ range L, V ((b : ℝ)^i * x))) ≤ hi^L / m := by
  have hbound (k : ℕ) : (∫ x in Ioc (0 : ℝ) 1, orbitExp b V k x * W x) ≤ hi^k := by
    induction k with
    | zero => simp [orbitExp, hmean]
    | succ k ih =>
      rw [weighted_step hb hV hp hW k, pow_succ']
      refine (weighted_mono b hV k (f := avg b (fun x => Real.exp (V x) * W x))
        (g := fun x => hi * W x) (continuous_avg b (hV.rexp.mul hW))
        (continuous_const.mul hW) hu).trans ?_
      rw [weighted_scale]
      exact mul_le_mul_of_nonneg_left ih hhi
  apply (le_div_iff₀ hm).mpr
  rw [← integral_mul_const]
  exact (weighted_mono b hV L continuous_const hW hmin).trans (hbound L)

/-- A pointwise subsolution suffices for a lower estimate. -/
theorem moment_lower {M lo : ℝ}
    (hb : 2 ≤ b) (hV : Continuous V) (hp : Function.Periodic V 1)
    (hW : Continuous W) (hmean : (∫ x in Ioc (0 : ℝ) 1, W x) = 1)
    (hM : 0 < M) (hmax : ∀ x, W x ≤ M) (hlo : 0 ≤ lo)
    (hl : ∀ y, lo * W y ≤ avg b (fun x => Real.exp (V x) * W x) y)
    (L : ℕ) :
    lo^L / M ≤ ∫ x in Ioc (0 : ℝ) 1, Real.exp (∑ i ∈ range L, V ((b : ℝ)^i * x)) := by
  have hbound (k : ℕ) : lo^k ≤ ∫ x in Ioc (0 : ℝ) 1, orbitExp b V k x * W x := by
    induction k with
    | zero => simp [orbitExp, hmean]
    | succ k ih =>
      rw [weighted_step hb hV hp hW k, pow_succ']
      refine le_trans ?_ (weighted_mono b hV k (g := avg b (fun x => Real.exp (V x) * W x))
        (f := fun x => lo * W x) (continuous_const.mul hW)
        (continuous_avg b (hV.rexp.mul hW)) hl)
      rw [weighted_scale]
      exact mul_le_mul_of_nonneg_left ih hlo
  apply (div_le_iff₀ hM).mpr
  rw [← integral_mul_const]
  exact (hbound L).trans (weighted_mono b hV L hW continuous_const hmax)

/-- Two-sided certificate on normalized Lebesgue measure, including L = 0. -/
theorem moment_bounds {m M lo hi : ℝ}
    (hb : 2 ≤ b) (hV : Continuous V) (hp : Function.Periodic V 1)
    (hW : Continuous W) (hmean : (∫ x in Ioc (0 : ℝ) 1, W x) = 1)
    (hm : 0 < m) (hmin : ∀ x, m ≤ W x) (hmax : ∀ x, W x ≤ M)
    (hlo : 0 ≤ lo) (hhi : 0 ≤ hi)
    (hl : ∀ y, lo * W y ≤ avg b (fun x => Real.exp (V x) * W x) y)
    (hu : ∀ y, avg b (fun x => Real.exp (V x) * W x) y ≤ hi * W y)
    (L : ℕ) :
    lo^L / M ≤ (∫ x in Ioc (0 : ℝ) 1, Real.exp (∑ i ∈ range L, V ((b : ℝ)^i * x))) ∧
    (∫ x in Ioc (0 : ℝ) 1, Real.exp (∑ i ∈ range L, V ((b : ℝ)^i * x))) ≤ hi^L / m :=
  ⟨moment_lower hb hV hp hW hmean (hm.trans_le ((hmin 0).trans (hmax 0))) hmax hlo hl L,
    moment_upper hb hV hp hW hmean hm hmin hhi hu L⟩

end CosineTransfer
end GoldbachCircleToolkit

namespace GoldbachCircleToolkit
/-!
# Conditional certificates for inverse-branch transfer

A finite check concerns the transfer of P times W. The approximation error
of P as a surrogate for exp(V) is charged only once per application of the
transfer, contributing M times the uniform error to the residual.
-/

open MeasureTheory Set

namespace CosineTransfer

variable {b : ℕ} {V W : ℝ → ℝ} {m M c r D : ℝ}

/-- The normalized finite average does not increase uniform absolute errors. -/
theorem abs_avg_sub_avg_le {f g : ℝ → ℝ} {B : ℝ} (hb : 2 ≤ b)
    (hfg : ∀ x, |f x - g x| ≤ B) (y : ℝ) :
    |avg b f y - avg b g y| ≤ B := by
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold avg
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (show (0 : ℝ) ≤ (b : ℝ)⁻¹ by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left
    ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ => hfg ((y + j) / b))) (by positivity)) ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, inv_mul_cancel_left₀ hb0]

/-- A uniform approximation and a finite residual imply both pointwise
transfer inequalities. The approximation need not be continuous. -/
theorem transfer_of_approximation {P : ℝ → ℝ} {E : ℝ}
    (hb : 2 ≤ b) (hm : 0 < m) (hmin : ∀ x, m ≤ W x) (hmax : ∀ x, W x ≤ M)
    (hr : 0 ≤ r) (herr : ∀ x, |Real.exp (V x) - P x| ≤ E)
    (hd : ∀ y, |avg b (fun x => P x * W x) y - c * W y| ≤ D)
    (hbudget : D + M * E ≤ r * m) (y : ℝ) :
    (c - r) * W y ≤ avg b (fun x => Real.exp (V x) * W x) y ∧
      avg b (fun x => Real.exp (V x) * W x) y ≤ (c + r) * W y := by
  have hdiff (x : ℝ) : |Real.exp (V x) * W x - P x * W x| ≤ M * E := by
    have hx := (hm.trans_le (hmin x)).le
    rw [← sub_mul, abs_mul, abs_of_nonneg hx, mul_comm M]
    exact mul_le_mul (herr x) (hmax x) hx ((abs_nonneg _).trans (herr x))
  have havg := abs_avg_sub_avg_le (f := fun x => Real.exp (V x) * W x)
    (g := fun x => P x * W x) hb hdiff y
  have hres : |avg b (fun x => Real.exp (V x) * W x) y - c * W y| ≤ r * W y := by
    refine (abs_sub_le _ (avg b (fun x => P x * W x) y) _).trans
      ((add_le_add havg (hd y)).trans ?_)
    rw [add_comm]
    exact hbudget.trans (mul_le_mul_of_nonneg_left (hmin y) hr)
  rw [sub_mul, add_mul]
  obtain ⟨hl, hu⟩ := abs_le.mp hres
  constructor <;> linarith

/-- A transfer residual for any uniform approximation to exp(V) suffices
for the all-length moment estimate. -/
theorem moment_bounds_of_approximation {P : ℝ → ℝ} {E : ℝ}
    (hb : 2 ≤ b) (hV : Continuous V) (hp : Function.Periodic V 1)
    (hW : Continuous W) (hmean : (∫ x in Ioc (0 : ℝ) 1, W x) = 1)
    (hm : 0 < m) (hmin : ∀ x, m ≤ W x) (hmax : ∀ x, W x ≤ M)
    (hr : 0 ≤ r) (hc : 0 ≤ c - r) (herr : ∀ x, |Real.exp (V x) - P x| ≤ E)
    (hd : ∀ y, |avg b (fun x => P x * W x) y - c * W y| ≤ D)
    (hbudget : D + M * E ≤ r * m) (L : ℕ) :
    (c-r)^L / M ≤
      (∫ x in Ioc (0 : ℝ) 1, Real.exp (∑ i ∈ Finset.range L, V ((b : ℝ)^i * x))) ∧
    (∫ x in Ioc (0 : ℝ) 1, Real.exp (∑ i ∈ Finset.range L, V ((b : ℝ)^i * x))) ≤
      (c+r)^L / m := by
  have h := transfer_of_approximation hb hm hmin hmax hr herr hd hbudget
  exact moment_bounds hb hV hp hW hmean hm hmin hmax hc (by linarith)
    (fun y => (h y).1) (fun y => (h y).2) L

/-- Factorial Taylor remainder specialized to |V| ≤ R ≤ 2. The remaining
certificate input hd is a pointwise bound on a finite average. -/
theorem moment_bounds_of_taylor {R : ℝ} {p : ℕ}
    (hb : 2 ≤ b) (hV : Continuous V) (hp : Function.Periodic V 1)
    (hW : Continuous W) (hmean : (∫ x in Ioc (0 : ℝ) 1, W x) = 1)
    (hm : 0 < m) (hmin : ∀ x, m ≤ W x) (hmax : ∀ x, W x ≤ M)
    (hr : 0 ≤ r) (hc : 0 ≤ c - r) (hR : R ≤ 2) (hVb : ∀ x, |V x| ≤ R)
    (hd : ∀ y, |avg b (fun x =>
      (∑ j ∈ Finset.range (p+1), (V x)^j / (j.factorial : ℝ)) * W x) y - c * W y| ≤ D)
    (hbudget : D + M * (8 * R^(p+1) / ((p+1).factorial : ℝ)) ≤ r * m) (L : ℕ) :
    (c-r)^L / M ≤
      (∫ x in Ioc (0 : ℝ) 1, Real.exp (∑ i ∈ Finset.range L, V ((b : ℝ)^i * x))) ∧
    (∫ x in Ioc (0 : ℝ) 1, Real.exp (∑ i ∈ Finset.range L, V ((b : ℝ)^i * x))) ≤
      (c+r)^L / m :=
  moment_bounds_of_approximation
    (P := fun x => ∑ j ∈ Finset.range (p+1), (V x)^j / (j.factorial : ℝ))
    hb hV hp hW hmean hm hmin hmax hr hc (fun x => exp_error (hVb x) hR p) hd hbudget L

end CosineTransfer
end GoldbachCircleToolkit

namespace GoldbachCircleToolkit
/-! Integer cosine modes on the unit circle. The inverse-branch identity uses the
complete grid average as in GridAliasBudgetKit, including negative frequencies. -/

namespace CosineTransfer

-- Adapted from the author’s #831. Keep this dependency private.
open Finset in
private theorem root_average {v : ℕ} (hv : 0 < v) {ω : ℂ} (hw : IsPrimitiveRoot ω v)
    (h : ℤ) :
    (v : ℂ)⁻¹ * (∑ j ∈ range v, (ω ^ h) ^ j) = if (v : ℤ) ∣ h then 1 else 0 := by
  have hn : (v : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hv.ne'
  split
  · rename_i hh
    rw [(hw.zpow_eq_one_iff_dvd h).mpr hh]
    simp [hn]
  · rename_i hh
    have hne : ω ^ h - 1 ≠ 0 := sub_ne_zero.mpr (mt (hw.zpow_eq_one_iff_dvd h).mp hh)
    have hp : (ω ^ h) ^ v = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hw.pow_eq_one, one_zpow]
    have hs := geom_sum_mul (ω ^ h) v
    rw [hp, sub_self] at hs
    rw [(mul_eq_zero.mp hs).resolve_right hne, mul_zero]

noncomputable def wave (k : ℤ) (x : ℝ) : ℝ := Real.cos (2 * Real.pi * k * x)

theorem continuous_wave (k : ℤ) : Continuous (wave k) :=
  Real.continuous_cos.comp (continuous_const.mul continuous_id)

theorem periodic_wave (k : ℤ) : Function.Periodic (wave k) 1 := by
  intro x
  unfold wave
  rw [show 2 * Real.pi * k * (x + 1) = 2 * Real.pi * k * x + k * (2 * Real.pi) by ring,
    Real.cos_add_int_mul_two_pi]

theorem abs_wave_le_one (k : ℤ) (x : ℝ) : |wave k x| ≤ 1 := Real.abs_cos_le_one _

@[simp] theorem wave_zero (x : ℝ) : wave 0 x = 1 := by simp [wave]

@[simp] theorem wave_neg (k : ℤ) (x : ℝ) : wave (-k) x = wave k x := by
  simp [wave, mul_neg, neg_mul]

theorem wave_mul (i j : ℤ) (x : ℝ) :
    wave i x * wave j x = (wave (i+j) x + wave (i-j) x)/2 := by
  simp only [wave, Int.cast_add, Int.cast_sub, mul_add, mul_sub, add_mul, sub_mul,
    Real.cos_add, Real.cos_sub]
  ring

theorem integral_wave (k : ℤ) :
    (∫ x in Set.Ioc (0:ℝ) 1, wave k x) = if k=0 then 1 else 0 := by
  rw [← intervalIntegral.integral_of_le zero_le_one]
  split
  · subst k
    simp
  · rename_i hk
    have hc : 2 * Real.pi * (k : ℝ) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hk)
    unfold wave
    rw [intervalIntegral.integral_comp_mul_left Real.cos hc, integral_cos, mul_zero, mul_one,
      show 2 * Real.pi * k = ((2 * k : ℤ) : ℝ) * Real.pi by push_cast; ring,
      Real.sin_int_mul_pi, Real.sin_zero, sub_zero, smul_zero]

theorem avg_wave {b : ℕ} (hb : 0 < b) (k : ℤ) (y : ℝ) :
    avg b (wave k) y = if (b:ℤ) ∣ k then wave (k / (b:ℤ)) y else 0 := by
  let z := Complex.exp (↑(2 * Real.pi * k * (y / b)) * Complex.I)
  let ω := Complex.exp (2 * Real.pi * Complex.I / b)
  have hterm (j : ℕ) : wave k ((y + j) / b) = (z * (ω ^ k) ^ j).re := by
    unfold wave z ω
    rw [← Complex.exp_ofReal_mul_I_re, ← Complex.exp_int_mul, ← Complex.exp_nat_mul,
      ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hgrid := root_average hb (Complex.isPrimitiveRoot_exp b hb.ne') k
  change (b:ℂ)⁻¹ * (∑ j ∈ Finset.range b, (ω ^ k) ^ j) = _ at hgrid
  unfold avg
  simp_rw [hterm]
  rw [← Complex.re_sum, ← Finset.mul_sum]
  have hreal (a : ℂ) : (b:ℝ)⁻¹ * a.re = ((b:ℂ)⁻¹ * a).re := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hreal, mul_left_comm, hgrid]
  split
  · rename_i hd
    have he : (↑(k / (b:ℤ)) : ℝ) * b = k := by exact_mod_cast Int.ediv_mul_cancel hd
    have hb' : (b:ℝ) ≠ 0 := by positivity
    unfold z wave
    rw [mul_one, Complex.exp_ofReal_mul_I_re]
    congr 1
    field_simp
    linear_combination -y * he
  · simp

end CosineTransfer
end GoldbachCircleToolkit

namespace GoldbachCircleToolkit
/-! A normalized two-mode witness and the corresponding two-mode potential. -/

namespace CosineTransfer

noncomputable def weight (u v q : ℤ) (x : ℝ) : ℝ :=
  1 + 2 * (u : ℝ) / q * wave 1 x + 2 * (v : ℝ) / q * wave 2 x

noncomputable def potential (a b d : ℤ) (x : ℝ) : ℝ :=
  ((a : ℝ) * wave 1 x + (b : ℝ) * wave 2 x) / d

theorem continuous_weight (u v q : ℤ) : Continuous (weight u v q) :=
  (continuous_const.add (continuous_const.mul (continuous_wave 1))).add
    (continuous_const.mul (continuous_wave 2))

theorem mean_weight (u v q : ℤ) :
    (∫ x in Set.Ioc (0:ℝ) 1, weight u v q x) = 1 := by
  have h (c : ℝ) (k : ℤ) : MeasureTheory.IntegrableOn
      (fun x => c * wave k x) (Set.Ioc (0:ℝ) 1) :=
    (continuous_const.mul (continuous_wave k)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have h1 : MeasureTheory.IntegrableOn (fun _ : ℝ => (1:ℝ)) (Set.Ioc (0:ℝ) 1) :=
    continuous_const.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have h2 : MeasureTheory.IntegrableOn (fun x => 1 + 2 * (u:ℝ) / q * wave 1 x) (Set.Ioc (0:ℝ) 1) := h1.add (h _ 1)
  unfold weight
  rw [MeasureTheory.integral_add h2 (h _ 2), MeasureTheory.integral_add h1 (h _ 1),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, integral_wave, integral_wave]
  simp

theorem continuous_potential (a b d : ℤ) : Continuous (potential a b d) :=
  ((continuous_const.mul (continuous_wave 1)).add
    (continuous_const.mul (continuous_wave 2))).div_const _

theorem periodic_potential (a b d : ℤ) : Function.Periodic (potential a b d) 1 := by
  intro x
  unfold potential
  rw [periodic_wave 1, periodic_wave 2]

private theorem two_modes_bound (a b x : ℝ) :
    |a * wave 1 x + b * wave 2 x| ≤ |a| + |b| := by
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (abs_wave_le_one 1 x))
    (mul_le_of_le_one_right (abs_nonneg _) (abs_wave_le_one 2 x))

theorem abs_potential (a b d : ℤ) (hd : 0 < d) (x : ℝ) :
    |potential a b d x| ≤ (|(a:ℝ)| + |(b:ℝ)|) / d := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  rw [potential, abs_div, abs_of_pos hd']
  exact div_le_div_of_nonneg_right (two_modes_bound _ _ _) hd'.le

theorem abs_weight (u v q : ℤ) (hq : 0 < q) (x : ℝ) :
    |weight u v q x - 1| ≤ 2 * (|(u:ℝ)| + |(v:ℝ)|) / q := by
  rw [show weight u v q x - 1 = 2 * potential u v q x by unfold weight potential; ring,
    abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (abs_potential _ _ _ hq x) (by norm_num)

end CosineTransfer
end GoldbachCircleToolkit

namespace GoldbachCircleToolkit
/-! Dense, integer-scaled Taylor recurrence for a two-mode cosine potential. -/

namespace CosineTransfer.Dense

noncomputable def val : ℤ → List ℤ → ℝ → ℝ
  | _, [], _ => 0
  | k, z :: zs, x => (z : ℝ) * wave k x + val (k+1) zs x

def add : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: add xs ys

def scale (c : ℤ) (v : List ℤ) := v.map (c * ·)

def step (a b : ℤ) (v : List ℤ) :=
  add (scale b (add v (0::0::0::0::v))) (scale a (add (0::v) (0::0::0::v)))

def pack (a b d : ℤ) (v : List ℤ) : ℕ → List ℤ × List ℤ
  | 0 => (v, v)
  | j+1 =>
    let t := pack a b d v j
    let u := step a b t.1
    (u, add u (scale (2*d*((j:ℤ)+1)) (0::0::t.2)))

theorem val_add (k : ℤ) (u v : List ℤ) (x : ℝ) :
    val k (add u v) x = val k u x + val k v x := by
  induction u generalizing k v with
  | nil => simp [add, val]
  | cons z zs ih =>
    cases v with
    | nil => simp [add, val]
    | cons w ws => rw [add, val, val, val, ih, Int.cast_add]; ring

theorem val_scale (k c : ℤ) (v : List ℤ) (x : ℝ) :
    val k (scale c v) x = c * val k v x := by
  induction v generalizing k with
  | nil => simp [scale, val]
  | cons z zs ih =>
    change val k (c*z :: scale c zs) x = _
    rw [val, val, ih, Int.cast_mul]
    ring

private theorem shift_pair (k j : ℤ) (v : List ℤ) (x : ℝ) :
    val (k-j) v x + val (k+j) v x = 2 * wave j x * val k v x := by
  induction v generalizing k with
  | nil => simp [val]
  | cons z zs ih =>
    rw [val, val, val, show k-j+1 = k+1-j by ring, show k+j+1 = k+1+j by ring]
    linear_combination ih (k+1) - 2 * (z:ℝ) * wave_mul k j x

theorem val_step (a b k : ℤ) (v : List ℤ) (x : ℝ) :
    val (k-2) (step a b v) x =
      2 * ((a : ℝ) * wave 1 x + (b : ℝ) * wave 2 x) * val k v x := by
  simp only [step, val_add, val_scale, val, Int.cast_zero, zero_mul, zero_add]
  rw [show k-2+1 = k-1 by ring, show k-1+1 = k by ring,
    show k+1+1 = k+2 by ring, shift_pair, shift_pair]
  ring

private theorem val_pack_pair (a b d k : ℤ) (v : List ℤ) (p : ℕ) (hd : 0 < d) (x : ℝ) :
    val (k - 2*(p:ℤ)) (pack a b d v p).1 x =
      ((2:ℝ) * d)^p * (potential a b d x)^p * val k v x ∧
    val (k - 2*(p:ℤ)) (pack a b d v p).2 x =
      ((2:ℝ) * d)^p * (p.factorial:ℝ) *
      ((∑ j ∈ Finset.range (p+1), (potential a b d x)^j / (j.factorial:ℝ)) * val k v x) := by
  induction p with
  | zero => simp [pack]
  | succ p ih =>
    have hd' : (d:ℝ) ≠ 0 := by positivity
    have he : 2 * ((a : ℝ) * wave 1 x + (b : ℝ) * wave 2 x) =
        2 * (d:ℝ) * potential a b d x := by
      unfold potential
      field_simp
    have hk : k - 2*((p+1 : ℕ):ℤ) = k - 2*(p:ℤ) - 2 := by push_cast; ring
    have hstep : val (k - 2*(p:ℤ) - 2) (step a b (pack a b d v p).1) x =
        ((2:ℝ) * d)^(p+1) * (potential a b d x)^(p+1) * val k v x := by
      rw [val_step, he, ih.1, pow_succ, pow_succ]
      ring
    rw [hk, pack]
    refine ⟨hstep, ?_⟩
    dsimp only
    rw [val_add, hstep, val_scale, val, val, show k - 2*(p:ℤ) - 2 + 1 + 1 = k - 2*(p:ℤ) by ring,
      Finset.sum_range_succ, ih.2, Nat.factorial_succ]
    push_cast
    have hf : (p.factorial : ℝ) ≠ 0 := by positivity
    field_simp
    ring

theorem val_pack (a b d k : ℤ) (v : List ℤ) (p : ℕ) (hd : 0 < d) (x : ℝ) :
    val (k - 2*(p:ℤ)) (pack a b d v p).2 x =
      (((2*d)^p * p.factorial : ℤ) : ℝ) *
        ((∑ j ∈ Finset.range (p+1), (potential a b d x)^j / (j.factorial:ℝ)) * val k v x) := by
  push_cast
  exact (val_pack_pair a b d k v p hd x).2

end CosineTransfer.Dense
end GoldbachCircleToolkit

namespace GoldbachCircleToolkit
/-! Normalized finite witnesses, with arbitrary starting frequency and integer coefficients. -/

namespace CosineTransfer.Dense

noncomputable def W (k : ℤ) (z : List ℤ) (q : ℤ) (x : ℝ) : ℝ := val k z x / q

def zeroMode : ℤ → List ℤ → ℤ
  | _, [] => 0
  | k, c :: cs => (if k = 0 then c else 0) + zeroMode (k+1) cs

def tailMass : ℤ → List ℤ → ℤ
  | _, [] => 0
  | k, c :: cs => (if k = 0 then 0 else |c|) + tailMass (k+1) cs

theorem continuous_val (k : ℤ) (z : List ℤ) : Continuous (val k z) := by
  induction z generalizing k with
  | nil => exact continuous_const
  | cons c cs ih =>
    exact (continuous_const.mul (continuous_wave k)).add (ih (k+1))

theorem continuous_W (k : ℤ) (z : List ℤ) (q : ℤ) : Continuous (W k z q) :=
  (continuous_val k z).div_const _

theorem integral_val (k : ℤ) (z : List ℤ) :
    (∫ x in Set.Ioc (0:ℝ) 1, val k z x) = (zeroMode k z : ℝ) := by
  induction z generalizing k with
  | nil => simp [val, zeroMode]
  | cons c cs ih =>
    have h : MeasureTheory.IntegrableOn (fun x => (c:ℝ) * wave k x) (Set.Ioc (0:ℝ) 1) :=
      (continuous_const.mul (continuous_wave k)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    simp only [val, zeroMode]
    rw [MeasureTheory.integral_add h
      ((continuous_val (k+1) cs).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self),
      MeasureTheory.integral_const_mul, integral_wave, ih]
    split <;> simp

theorem mean_W (k : ℤ) (z : List ℤ) (q : ℤ) (hq : 0 < q) (hz : zeroMode k z = q) :
    (∫ x in Set.Ioc (0:ℝ) 1, W k z q x) = 1 := by
  unfold W
  rw [MeasureTheory.integral_div, integral_val, hz, div_self (by positivity)]

theorem abs_val_sub_zeroMode (k : ℤ) (z : List ℤ) (x : ℝ) :
    |val k z x - (zeroMode k z : ℝ)| ≤ (tailMass k z : ℝ) := by
  induction z generalizing k with
  | nil => simp [val, zeroMode, tailMass]
  | cons c cs ih =>
    rw [val, zeroMode, tailMass, Int.cast_add, Int.cast_add, add_sub_add_comm]
    apply (abs_add_le _ _).trans
    refine add_le_add ?_ (ih _)
    split
    · subst k
      simp
    · simp only [Int.cast_zero, sub_zero, abs_mul, Int.cast_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_wave_le_one _ _)

theorem abs_W (k : ℤ) (z : List ℤ) (q : ℤ) (hq : 0 < q) (hz : zeroMode k z = q)
    (x : ℝ) : |W k z q x - 1| ≤ (tailMass k z : ℝ) / q := by
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have he : W k z q x - 1 = (val k z x - (zeroMode k z : ℝ)) / q := by
    rw [W, hz, sub_div, div_self hq'.ne']
  rw [he, abs_div, abs_of_pos hq']
  exact div_le_div_of_nonneg_right (abs_val_sub_zeroMode _ _ _) hq'.le

end CosineTransfer.Dense
end GoldbachCircleToolkit

namespace GoldbachCircleToolkit
/-!
An integer checker for ternary transfer. Frequencies start at a possibly negative
multiple of three. Zero padding aligns the witness with every surviving mode.
No result of a search, rounded eigenvalue, or runtime evaluation is trusted.
-/

namespace CosineTransfer.Dense

def third : List ℤ → List ℤ
  | [] => []
  | [x] => [x]
  | [x,_] => [x]
  | x :: _ :: _ :: xs => x :: third xs

def mass : List ℤ → ℤ
  | [] => 0
  | x :: xs => |x| + mass xs

theorem abs_val_le (k : ℤ) (v : List ℤ) (x : ℝ) : |val k v x| ≤ (mass v : ℝ) := by
  induction v generalizing k with
  | nil => simp [val, mass]
  | cons z zs ih =>
    rw [val, mass, Int.cast_add, Int.cast_abs]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (abs_wave_le_one _ _)) (ih _)

theorem val_zeros (k : ℤ) (n : ℕ) (v : List ℤ) (x : ℝ) :
    val k (List.replicate n 0 ++ v) x = val (k + n) v x := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append, val, Int.cast_zero, zero_mul, zero_add, ih]
    rw [show k + 1 + n = k + (↑(n + 1) : ℤ) by omega]

private theorem avg_cons (k z : ℤ) (v : List ℤ) (y : ℝ) :
    avg 3 (val k (z :: v)) y =
      (z:ℝ) * (if (3:ℤ) ∣ k then wave (k / 3) y else 0) + avg 3 (val (k+1) v) y := by
  rw [show (3:ℤ) = ((3:ℕ):ℤ) from rfl, ← avg_wave (b:=3) (by decide)]
  simp only [avg, val, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

private theorem avg_nil (k : ℤ) (y : ℝ) : avg 3 (val k []) y = 0 := by simp [avg, val]

theorem avg_third (k : ℤ) (v : List ℤ) (y : ℝ) :
    avg 3 (val (3*k) v) y = val k (third v) y := by
  induction v using third.induct generalizing k with
  | case1 => rw [avg_nil, third, val]
  | case2 x =>
    rw [avg_cons, avg_nil, third, val, val, ite_eq_left (dvd_mul_right _ _),
      Int.mul_ediv_cancel_left _ (by decide : (3:ℤ) ≠ 0)]
  | case3 x z =>
    rw [avg_cons, avg_cons, avg_nil, third, val, val, ite_eq_left (dvd_mul_right _ _),
      Int.mul_ediv_cancel_left _ (by decide : (3:ℤ) ≠ 0), ite_eq_right (by omega)]
    ring
  | case4 x z t xs ih =>
    rw [avg_cons, avg_cons, avg_cons, third, val, ite_eq_left (dvd_mul_right _ _),
      Int.mul_ediv_cancel_left _ (by decide : (3:ℤ) ≠ 0), ite_eq_right (by omega), ite_eq_right (by omega),
      show 3*k+1+1+1 = 3*(k+1) by ring, ih]
    ring

def denom (d : ℤ) (p : ℕ) := (2*d)^p * (p.factorial:ℤ)

/-- The comparison center is supplied as C/H. The difference is evaluated
on the common integer scale H * denom d p * q. -/
def residual (d C H : ℤ) (n p : ℕ) (v z : List ℤ) : ℤ :=
  mass (add (scale H (third z))
    (scale (-(C * denom d p)) (List.replicate n 0 ++ v)))

theorem residual_le (a b d k₀ q C H : ℤ) (n p : ℕ) (v z : List ℤ) (W : ℝ → ℝ)
    (hd : 0 < d) (hq : 0 < q) (hH : 0 < H) (hn : k₀-2*p = 3*(k₀-n))
    (hw : ∀ x, val k₀ v x = (q:ℝ) * W x)
    (hz : (pack a b d v p).2 = z) (y : ℝ) :
    |avg 3 (fun x => (∑ j ∈ Finset.range (p+1),
      (potential a b d x)^j / (j.factorial:ℝ)) * W x) y -
      C / (H:ℝ) * W y| ≤
      (residual d C H n p v z : ℝ) / (H * (denom d p:ℝ) * q) := by
  let k : ℤ := k₀ - n
  have hk : 3*k = k₀ - 2*(p:ℤ) := by dsimp [k]; omega
  have hv (x : ℝ) : val (3*k) z x =
      (denom d p : ℝ) * ((∑ j ∈ Finset.range (p+1),
      (potential a b d x)^j / (j.factorial:ℝ)) * ((q:ℝ) * W x)) := by
    rw [hk, ← hz, val_pack _ _ _ _ _ _ hd, hw]
    rfl
  have hpos : 0 < (H:ℝ) * (denom d p:ℝ) * q := by unfold denom; positivity
  have hH' : (H:ℝ) ≠ 0 := by positivity
  unfold residual
  rw [le_div_iff₀ hpos, ← abs_of_pos hpos, ← abs_mul]
  apply le_trans (le_of_eq _) (abs_val_le k _ y)
  rw [val_add, val_scale, val_scale, ← avg_third, val_zeros, show k+(n:ℤ) = k₀ by dsimp [k]; ring,
    hw, Int.cast_neg, Int.cast_mul]
  congr 1
  simp only [avg, hv, Finset.sum_range_succ, Finset.sum_range_zero]
  field_simp
  ring

end CosineTransfer.Dense
end GoldbachCircleToolkit

namespace GoldbachCircleToolkit
/-! Certificate interface. All checks are integer identities or rational inequalities.
The length is free and the polynomial is not truncated after sampling. -/

namespace CosineTransfer.Dense

def loss (a b d C H : ℤ) (n p : ℕ) (v : List ℤ) : ℤ :=
  residual d C H n p v (pack a b d v p).2

theorem certified (a b d k q C H U J : ℤ) (n p : ℕ) (v : List ℤ)
    (r lo hi : ℝ) (hd : 0 < d) (hq : 0 < q) (hH : 0 < H)
    (hn : k - 2*p = 3*(k-n)) (hv : zeroMode k v = q) (ht : tailMass k v = U)
    (hj : loss a b d C H n p v = J)
    (hm : 0 < 1 - (U:ℝ)/q)
    (hR : (|(a:ℝ)| + |(b:ℝ)|) / d ≤ 2)
    (hr : 0 ≤ r) (hl : 0 ≤ lo) (hlc : lo ≤ C / (H:ℝ) - r)
    (hch : C / (H:ℝ) + r ≤ hi)
    (hbudget : (J:ℝ) / (H * (denom d p:ℝ) * q) +
       (1 + (U:ℝ)/q) * (8 * ((|(a:ℝ)| + |(b:ℝ)|) / d)^(p+1) /
        ((p+1).factorial : ℝ)) ≤ r * (1 - (U:ℝ)/q)) (L : ℕ) :
    lo^L / (1+(U:ℝ)/q) ≤
      (∫ x in Set.Ioc (0:ℝ) 1, Real.exp (∑ i ∈ Finset.range L, potential a b d ((3:ℝ)^i * x))) ∧
    (∫ x in Set.Ioc (0:ℝ) 1, Real.exp (∑ i ∈ Finset.range L, potential a b d ((3:ℝ)^i * x))) ≤
      hi^L / (1-(U:ℝ)/q) := by
  have hw (x : ℝ) := abs_W k v q hq hv x
  simp only [ht, abs_le] at hw
  have hmin (x : ℝ) : 1 - (U:ℝ)/q ≤ W k v q x := by linarith only [(hw x).1]
  have hmax (x : ℝ) : W k v q x ≤ 1 + (U:ℝ)/q := by linarith only [(hw x).2]
  have hmax' := hm.trans_le ((hmin 0).trans (hmax 0))
  have hval (x : ℝ) : val k v x = q * W k v q x := by
    rw [W, mul_div_cancel₀ _ (by positivity : (q:ℝ) ≠ 0)]
  have hres := residual_le a b d k q C H n p v _ _ hd hq hH hn hval rfl
  unfold loss at hj
  rw [hj] at hres
  have h := moment_bounds_of_taylor (b:=3) (by decide)
    (continuous_potential a b d) (periodic_potential a b d)
    (continuous_W k v q) (mean_W k v q hq hv) hm hmin hmax hr (hl.trans hlc)
    hR (abs_potential a b d hd) hres hbudget L
  exact ⟨le_trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ hl hlc _) hmax'.le) h.1,
    h.2.trans (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by linarith only [hl, hlc, hr]) hch _) hm.le)⟩

end CosineTransfer.Dense
end GoldbachCircleToolkit

namespace GoldbachCircleToolkit
/-! Certified rational Laurent convolution for cosine transfer residuals.

Both signs of each integer frequency are kept. Only the potential must have
symmetric coefficients. The weight may use one-sided cosine coefficients.
-/

noncomputable section
namespace CosineTransfer

open AddMonoidAlgebra
abbrev Spectrum := AddMonoidAlgebra ℚ ℤ

/-- Real cosine evaluation of a finite Laurent series. -/
def evalAdd (x : ℝ) : Spectrum →+ ℝ where
  toFun S := S.coeff.sum fun k a => (a : ℝ) * wave k x
  map_zero' := by simp
  map_add' S T := by
    rw [coeff_add]
    exact Finsupp.sum_add_index (by simp) (by simp [add_mul])

def evalS (S : Spectrum) (x : ℝ) : ℝ := evalAdd x S

theorem evalS_eq (S : Spectrum) (x : ℝ) :
    evalS S x = ∑ k ∈ S.coeff.support, (S.coeff k : ℝ) * wave k x := rfl

@[simp] theorem evalS_single (k : ℤ) (a : ℚ) (x : ℝ) :
    evalS (single k a) x = (a : ℝ) * wave k x := by
  change (single k a).coeff.sum (fun j q => (q : ℝ) * wave j x) = _
  rw [coeff_single, Finsupp.sum_single_index (by simp)]

@[simp] theorem evalS_add (S T : Spectrum) (x : ℝ) :
    evalS (S+T) x = evalS S x + evalS T x := map_add (evalAdd x) _ _

@[simp] theorem evalS_zero (x : ℝ) : evalS 0 x = 0 := map_zero (evalAdd x)

theorem evalS_sum {ι : Type*} (s : Finset ι) (f : ι → Spectrum) (x : ℝ) :
    evalS (∑ i ∈ s, f i) x = ∑ i ∈ s, evalS (f i) x := map_sum (evalAdd x) _ _

theorem evalS_mul (V W : Spectrum) (hV : ∀ k, V.coeff (-k) = V.coeff k) (x : ℝ) :
    evalS (V * W) x = evalS V x * evalS W x := by
  induction W using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add W T hw ht => rw [mul_add, evalS_add, hw, ht, evalS_add, mul_add]
  | single j a =>
    have hneg (k : ℤ) (hk : k ∈ V.coeff.support) : -k ∈ V.coeff.support := by
      simpa only [Finsupp.mem_support_iff, hV] using hk
    let F := fun (k i : ℤ) => (V.coeff k : ℝ) * a * wave i x
    have hs : ∑ k ∈ V.coeff.support, F k (k+j) = ∑ k ∈ V.coeff.support, F k (k-j) := by
      refine Finset.sum_nbij' Neg.neg Neg.neg hneg hneg (by simp) (by simp) ?_
      intro k _
      simp only [F, hV, show -k - j = -(k+j) by omega, wave_neg]
    have hl : evalS (V * single j a) x = ∑ k ∈ V.coeff.support, F k (k+j) := by
      conv_lhs => rw [← V.sum_coeff_single, Finsupp.sum, Finset.sum_mul, evalS_sum]
      simp only [F, single_mul_single, evalS_single, Rat.cast_mul]
    rw [hl, evalS_single, evalS_eq, Finset.sum_mul]
    apply mul_left_cancel₀ (two_ne_zero (α := ℝ))
    rw [two_mul]
    conv_lhs => arg 2; rw [hs]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    dsimp only [F]
    linear_combination -2 * (V.coeff k : ℝ) * a * wave_mul k j x

/-- Rational coefficient mass over the entire signed spectrum. -/
def massS (S : Spectrum) : ℚ := ∑ k ∈ S.coeff.support, |S.coeff k|

theorem abs_evalS_le (S : Spectrum) (x : ℝ) : |evalS S x| ≤ (massS S : ℝ) := by
  rw [evalS_eq, massS, Rat.cast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul, Rat.cast_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_wave_le_one k x)

/-- Keep exactly those signed frequencies divisible by `b` and divide their indices. -/
def sampleS (b : ℕ) (S : Spectrum) : Spectrum :=
  ∑ k ∈ S.coeff.support, if (b : ℤ) ∣ k then single (k / (b : ℤ)) (S.coeff k) else 0

theorem evalS_sample {b : ℕ} (hb : 0 < b) (S : Spectrum) (y : ℝ) :
    evalS (sampleS b S) y = avg b (evalS S) y := by
  rw [sampleS, evalS_sum, avg]
  simp_rw [evalS_eq S]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.mul_sum, mul_left_comm, ← avg, avg_wave hb]
  split <;> simp

/-- Compute the product of the truncated exponential and the weight by
ordinary Laurent ring operations, with exact rational coefficients. -/
def taylorProduct (p : ℕ) (V W : Spectrum) : Spectrum :=
  (∑ j ∈ Finset.range (p+1), single 0 ((j.factorial : ℚ)⁻¹) * V^j) * W

theorem evalS_const_mul (c : ℚ) (S : Spectrum) (x : ℝ) :
    evalS (single 0 c * S) x = (c : ℝ) * evalS S x := by
  have hs : ∀ k : ℤ, (single (0 : ℤ) c).coeff (-k) = (single (0 : ℤ) c).coeff k := by
    intro k
    simp [Finsupp.single_apply, eq_comm]
  rw [evalS_mul _ _ hs, evalS_single, wave_zero, mul_one]

theorem evalS_taylorProduct (p : ℕ) (V W : Spectrum) (hV : ∀ k, V.coeff (-k) = V.coeff k)
    (x : ℝ) : evalS (taylorProduct p V W) x =
      (∑ j ∈ Finset.range (p+1), evalS V x ^ j / (j.factorial : ℝ)) * evalS W x := by
  have hpow (j : ℕ) : evalS (V^j * W) x = evalS V x ^ j * evalS W x := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', mul_assoc, evalS_mul _ _ hV, ih, pow_succ', mul_assoc]
  rw [taylorProduct, Finset.sum_mul, evalS_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_assoc, evalS_const_mul, hpow, Rat.cast_inv, Rat.cast_natCast, div_eq_mul_inv]
  ring

/-- Signed residual before taking absolute values. -/
def residualS (b p : ℕ) (c : ℚ) (V W : Spectrum) : Spectrum :=
  sampleS b (taylorProduct p V W) - single 0 c * W

def residualCost (b p : ℕ) (c : ℚ) (V W : Spectrum) : ℚ :=
  massS (residualS b p c V W)

theorem avg_residual_le {b : ℕ} (hb : 0 < b) (p : ℕ) (c : ℚ) (V W : Spectrum)
    (hV : ∀ k, V.coeff (-k) = V.coeff k) (y : ℝ) :
    |avg b (fun x => (∑ j ∈ Finset.range (p+1), evalS V x ^ j / (j.factorial : ℝ)) *
      evalS W x) y - c * evalS W y| ≤ (residualCost b p c V W : ℝ) := by
  have h := abs_evalS_le (residualS b p c V W) y
  have hsub (S T : Spectrum) : evalS (S-T) y = evalS S y - evalS T y :=
    map_sub (evalAdd y) _ _
  have he := funext (evalS_taylorProduct p V W hV)
  conv_lhs at h => rw [residualS, hsub, evalS_sample hb, evalS_const_mul, he]
  exact h

theorem sampleS_coeff {b : ℕ} (hb : 0 < b) (S : Spectrum) (k : ℤ) :
    (sampleS b S).coeff k = S.coeff (b * k) := by
  have hb' : (b : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hb.ne'
  rw [sampleS, coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single ((b : ℤ) * k)]
  · simp [Int.mul_ediv_cancel_left _ hb']
  · intro j _ hj
    split
    · rename_i hd
      have hn : j / (b : ℤ) ≠ k := by
        intro he
        exact hj (by rw [← he, Int.mul_ediv_cancel' hd])
      simp [hn]
    · simp
  · intro hz
    simp [Finsupp.notMem_support_iff.mp hz]

theorem residualS_coeff {b : ℕ} (hb : 0 < b) (p : ℕ) (c : ℚ) (V W : Spectrum) (k : ℤ) :
    (residualS b p c V W).coeff k =
      (taylorProduct p V W).coeff (b * k) - c * W.coeff k := by
  simp [residualS, sampleS_coeff hb]

theorem continuous_evalS (S : Spectrum) : Continuous (evalS S) := by
  simp_rw [show evalS S = fun x => ∑ k ∈ S.coeff.support,
    (S.coeff k : ℝ) * wave k x from rfl]
  exact continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_wave k)

theorem periodic_evalS (S : Spectrum) : Function.Periodic (evalS S) 1 := by
  intro x
  simp only [evalS_eq, periodic_wave _ x]

open MeasureTheory Set

theorem integral_evalS (S : Spectrum) :
    (∫ x in Ioc (0 : ℝ) 1, evalS S x) = (S.coeff 0 : ℝ) := by
  induction S using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add S T hS hT =>
    simp_rw [evalS_add]
    rw [integral_add (continuous_evalS S).integrableOn_Ioc
      (continuous_evalS T).integrableOn_Ioc, hS, hT]
    simp
  | single k a =>
    simp_rw [evalS_single]
    rw [integral_const_mul, integral_wave]
    by_cases hk : k = 0 <;> simp [hk]

/-- Cost of all deviations from the unit witness. -/
def fluct (W : Spectrum) : ℚ := massS (W - single 0 1)

theorem evalS_bounds (W : Spectrum) (x : ℝ) :
    1 - fluct W ≤ evalS W x ∧ evalS W x ≤ 1 + fluct W := by
  have h := abs_le.mp (abs_evalS_le (W - single 0 1) x)
  have hsub (S T : Spectrum) : evalS (S-T) x = evalS S x - evalS T x :=
    map_sub (evalAdd x) _ _
  rw [hsub, evalS_single, Rat.cast_one, wave_zero, one_mul] at h
  unfold fluct
  constructor <;> linarith

/-- All parts of the error budget are rational, including the uniform
truncation error after multiplication by the witness. -/
def checkCost (b p : ℕ) (c : ℚ) (V W : Spectrum) : ℚ :=
  residualCost b p c V W +
    (1 + fluct W) * (8 * massS V ^ (p+1) / ((p+1).factorial : ℚ))

variable {b p : ℕ} {c r : ℚ} {V W : Spectrum}

theorem transfer_of_spectrum (hb : 2 ≤ b) (hV : ∀ k, V.coeff (-k) = V.coeff k)
    (hm : fluct W < 1) (hr : 0 ≤ r) (hR : massS V ≤ 2)
    (hbudget : checkCost b p c V W ≤ r * (1 - fluct W)) (y : ℝ) :
    (c - (r : ℝ)) * evalS W y ≤
      avg b (fun x => Real.exp (evalS V x) * evalS W x) y ∧
    avg b (fun x => Real.exp (evalS V x) * evalS W x) y ≤
      (c + (r : ℝ)) * evalS W y := by
  have hm' : 0 < 1 - (fluct W : ℝ) := sub_pos.mpr (by exact_mod_cast hm)
  have hR' : (massS V : ℝ) ≤ 2 := by exact_mod_cast hR
  refine transfer_of_approximation hb hm' (fun x => (evalS_bounds W x).1)
    (fun x => (evalS_bounds W x).2) (by exact_mod_cast hr)
    (fun x => exp_error (abs_evalS_le V x) hR' p)
    (avg_residual_le (by omega : 0 < b) p c V W hV) ?_ y
  unfold checkCost at hbudget
  exact_mod_cast hbudget

private theorem mean_evalS (hW : W.coeff 0 = 1) :
    (∫ x in Ioc (0 : ℝ) 1, evalS W x) = 1 := by rw [integral_evalS, hW, Rat.cast_one]

/-- One-sided coefficient certificate. No nonnegativity of the lower rate is required. -/
theorem moment_upper_of_spectrum (hb : 2 ≤ b) (hV : ∀ k, V.coeff (-k) = V.coeff k)
    (hW : W.coeff 0 = 1) (hm : fluct W < 1) (hr : 0 ≤ r) (hc : 0 ≤ c + r)
    (hR : massS V ≤ 2) (hbudget : checkCost b p c V W ≤ r * (1 - fluct W)) (L : ℕ) :
    (∫ x in Ioc (0 : ℝ) 1, Real.exp (∑ i ∈ Finset.range L, evalS V ((b : ℝ)^i * x))) ≤
      (c + (r : ℝ))^L / (1 - fluct W) := by
  have hm' : 0 < 1 - (fluct W : ℝ) := sub_pos.mpr (by exact_mod_cast hm)
  exact moment_upper hb (continuous_evalS V) (periodic_evalS V) (continuous_evalS W)
    (mean_evalS hW) hm' (fun x => (evalS_bounds W x).1) (by exact_mod_cast hc)
    (fun y => (transfer_of_spectrum hb hV hm hr hR hbudget y).2) L

/-- Two-sided coefficient certificate. All hypotheses can be checked on rational
coefficients and natural numbers, independently of the orbit length. -/
theorem moment_bounds_of_spectrum (hb : 2 ≤ b) (hV : ∀ k, V.coeff (-k) = V.coeff k)
    (hW : W.coeff 0 = 1) (hm : fluct W < 1) (hr : 0 ≤ r) (hc : r ≤ c)
    (hR : massS V ≤ 2) (hbudget : checkCost b p c V W ≤ r * (1 - fluct W)) (L : ℕ) :
    (c - (r : ℝ))^L / (1 + fluct W) ≤
      (∫ x in Ioc (0 : ℝ) 1, Real.exp (∑ i ∈ Finset.range L, evalS V ((b : ℝ)^i * x))) ∧
    (∫ x in Ioc (0 : ℝ) 1, Real.exp (∑ i ∈ Finset.range L, evalS V ((b : ℝ)^i * x))) ≤
      (c + (r : ℝ))^L / (1 - fluct W) := by
  have hm' : 0 < 1 - (fluct W : ℝ) := sub_pos.mpr (by exact_mod_cast hm)
  have hM := hm'.trans_le ((evalS_bounds W 0).1.trans (evalS_bounds W 0).2)
  refine ⟨?_, moment_upper_of_spectrum hb hV hW hm hr (by linarith) hR hbudget L⟩
  exact moment_lower hb (continuous_evalS V) (periodic_evalS V) (continuous_evalS W)
    (mean_evalS hW) hM (fun x => (evalS_bounds W x).2) (sub_nonneg.mpr (by exact_mod_cast hc))
    (fun y => (transfer_of_spectrum hb hV hm hr hR hbudget y).1) L

end CosineTransfer
end
end GoldbachCircleToolkit

namespace GoldbachCircleToolkit
/-! Exact integer witnesses for the ternary transfer certificates.
The centers, residuals and outward bounds are all rechecked by Lean. -/

namespace CosineTransfer.Dense

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

theorem mixed_one (L : ℕ) :
    (1.02687932953 : ℝ)^L / (1 + (14060646120:ℝ)/1000000000000) ≤
      (∫ x in Set.Ioc (0:ℝ) 1, Real.exp (∑ i ∈ Finset.range L,
        potential 10 (-3) 30 ((3:ℝ)^i * x))) ∧
    (∫ x in Set.Ioc (0:ℝ) 1, Real.exp (∑ i ∈ Finset.range L,
        potential 10 (-3) 30 ((3:ℝ)^i * x))) ≤
        (1.02687932955 : ℝ)^L / (1 - (14060646120:ℝ)/1000000000000) := by
  refine certified 10 (-3) 30 (-4) 1000000000000
    606120554374080107825982619036145658201033276014938880
    590254898446570126049280000000000000000000000000000000
    14060646120
    992973510116020499403533453901625862862709442829759479912703583091240730624000000000000000000000
    8 16 [-4, 27867, -6483820, -7023811369, 1000000000000, -7023811369, -6483820, 27867, -4]
    (1675707758202826367312945985745381188519518364165109 / 579682269397358098725312525238272000000000000000000000000000000)
    1.02687932953 1.02687932955
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_ ?_ ?_ ?_ ?_ ?_ ?_ L <;> norm_num [denom, Nat.factorial]

theorem mixed_two (L : ℕ) :
    (1.09871476349 : ℝ)^L / (1 + (47302526668:ℝ)/1000000000000) ≤
      (∫ x in Set.Ioc (0:ℝ) 1, Real.exp (∑ i ∈ Finset.range L,
        potential 20 (-6) 30 ((3:ℝ)^i * x))) ∧
    (∫ x in Set.Ioc (0:ℝ) 1, Real.exp (∑ i ∈ Finset.range L,
        potential 20 (-6) 30 ((3:ℝ)^i * x))) ≤
        (1.09871476350 : ℝ)^L / (1 - (47302526668:ℝ)/1000000000000) := by
  refine certified 20 (-6) 30 (-7) 1000000000000
    648521771149221587514065176688585081376570014873681920
    590254898446570126049280000000000000000000000000000000
    47302526668
    868047803571823885699441632618779545255237075455904405644873664155589646745600000000000000000000
    6 16 [0, 0, -1, -1081, 550133, 24479910, -23626232209, 1000000000000, -23626232209, 24479910, 550133, -1081, -1, 0, 0]
    (894838505389756653796035990426714825009386529019 / 341880939828944971028849987712000000000000000000000000000000)
    1.09871476349 1.09871476350
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_ ?_ ?_ ?_ ?_ ?_ ?_ L <;> norm_num [denom, Nat.factorial]

end CosineTransfer.Dense
end GoldbachCircleToolkit
