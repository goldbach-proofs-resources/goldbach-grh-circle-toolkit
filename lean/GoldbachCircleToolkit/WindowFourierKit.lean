/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace GoldbachCircleToolkit.WindowFourier
open Finset Complex MeasureTheory
open scoped ComplexConjugate
noncomputable section

def avg (d : ℕ) (f : ℝ → ℂ) (y : ℝ) : ℂ :=
  (d : ℂ)⁻¹ * ∑ j ∈ range d, f ((y + j) / d)

def wave (k : ℤ) (y : ℝ) : ℂ :=
  exp ((k : ℂ) * y * (2 * Real.pi * I))

private theorem blocks (d v : ℕ) (f : ℕ → ℂ) :
    ∑ i ∈ range v, ∑ j ∈ range d, f (i * d + j) =
      ∑ j ∈ range (v * d), f j := by
  induction v with
  | zero => simp
  | succ v ih => rw [sum_range_succ, ih, Nat.succ_mul, sum_range_add]

/-- Averaging over the two fibres visits each representative once. -/
theorem compose {d v : ℕ} (hd : 0 < d) (hv : 0 < v) (f : ℝ → ℂ) :
    avg d (avg v f) = avg (v * d) f := by
  funext y
  unfold avg
  rw [← Finset.mul_sum, Finset.sum_comm, ← blocks d v (fun j => f ((y + j) / ↑(v*d))),
      Nat.cast_mul, mul_inv_rev, mul_assoc]
  apply congrArg ((d : ℂ)⁻¹ * ·)
  apply congrArg ((v : ℂ)⁻¹ * ·)
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  congr 1
  push_cast
  field_simp
  ring

/-- Complex extension of `GoldbachCircleToolkit.CosineTransfer.avg_wave`.
The average retains the full exponential, including the imaginary part
needed for coefficients of translated energies. -/
theorem avg_wave {d : ℕ} (hd : 0 < d) (k : ℤ) (y : ℝ) :
    avg d (wave k) y = if (d : ℤ) ∣ k then wave (k / d) y else 0 := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  let t : ℂ := 2 * Real.pi * I
  let r : ℂ := exp ((k : ℂ) / d * t)
  have fac (j : ℕ) : wave k ((y + j) / d) = exp ((k : ℂ) / d * y * t) * r ^ j := by
    unfold wave r
    rw [← Complex.exp_nat_mul, ← exp_add]
    congr 1
    push_cast
    unfold t
    ring
  unfold avg
  simp_rw [fac, ← Finset.mul_sum]
  split
  next h =>
    have eq : (k : ℂ) / d = ↑(k / (d : ℤ)) := by
      apply (div_eq_iff hd').mpr
      exact_mod_cast (Int.ediv_mul_cancel h).symm
    have hr : r = 1 := by
      unfold r
      rw [eq]
      exact exp_int_mul_two_pi_mul_I _
    rw [hr, eq]
    simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
    unfold wave t
    field_simp
  next h =>
    have hr : r ≠ 1 := by
      intro he
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp he
      have ht : t ≠ 0 := by
        unfold t
        exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero
      have eq : (k : ℂ) / d = m := mul_right_cancel₀ ht hm
      apply h
      refine ⟨m, ?_⟩
      have hk := (div_eq_iff hd').mp eq
      rw [mul_comm] at hk
      exact_mod_cast hk
    have he : r ^ d = 1 := by
      unfold r
      rw [← Complex.exp_nat_mul, ← mul_assoc, mul_div_cancel₀ _ hd']
      exact exp_int_mul_two_pi_mul_I _
    have hz := geom_sum_mul r d
    rw [he, sub_self] at hz
    rw [(mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hr), mul_zero, mul_zero]

def poly (S : Finset ℤ) (a : ℤ → ℂ) (y : ℝ) : ℂ :=
  ∑ k ∈ S, a k * wave k y

/-- The surviving frequencies retain their original complex coefficients. -/
theorem avg_poly {d : ℕ} (hd : 0 < d) (S : Finset ℤ) (a : ℤ → ℂ) (y : ℝ) :
    avg d (poly S a) y =
      ∑ k ∈ S.filter (fun k => (d : ℤ) ∣ k), a k * wave (k / d) y := by
  unfold avg poly
  rw [sum_comm, Finset.mul_sum, sum_filter]
  refine sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum, mul_left_comm]
  change a k * avg d (wave k) y = _
  rw [avg_wave hd]
  split <;> simp

/-- Two successive averages sieve by the product, even for noncoprime degrees. -/
theorem nested_poly {d v : ℕ} (hd : 0 < d) (hv : 0 < v)
    (S : Finset ℤ) (a : ℤ → ℂ) (y : ℝ) :
    avg d (avg v (poly S a)) y =
      ∑ k ∈ S.filter (fun k => (v : ℤ) * d ∣ k), a k * wave (k / (v * (d : ℤ))) y := by
  rw [compose hd hv, avg_poly (Nat.mul_pos hv hd), Nat.cast_mul]

/-- In particular, apply the second average to the full parent polynomial. -/
theorem descendant {v h : ℕ} (hv : 0 < v) (hh : 0 < h) (dvd : v ∣ h)
    (S : Finset ℤ) (a : ℤ → ℂ) (y : ℝ) :
    avg (h / v) (avg v (poly S a)) y =
      ∑ k ∈ S.filter (fun k => (h : ℤ) ∣ k), a k * wave (k / h) y := by
  have hd : 0 < h / v := Nat.div_pos (Nat.le_of_dvd hh dvd) hv
  rw [compose hd hv, Nat.mul_div_cancel' dvd, avg_poly hh]


private theorem wave_add (p k : ℤ) (x : ℝ) :
    wave (p + k) x = wave p x * wave k x := by
  simp only [wave, Int.cast_add, add_mul, Complex.exp_add]

private theorem wave_norm (p : ℤ) (x : ℝ) : ‖wave p x‖ = 1 := by
  rw [wave, show (p : ℂ) * x * (2 * Real.pi * I) =
      I * ↑((p : ℝ) * x * (2 * Real.pi)) by push_cast; ring]
  exact Complex.norm_exp_I_mul_ofReal _

variable (μ : Measure ℝ) (G : Set ℝ)

def coeff (f : ℝ → ℂ) (k : ℤ) : ℂ :=
  ∫ x, f x * conj (wave k x) ∂μ

/-- Recover a Fourier coefficient of the restricted energy from translates of the
restricted polynomial. The measure need not be translation invariant. -/
theorem translated (P : Finset ℤ) (a : ℤ → ℂ) (k : ℤ)
    (hF : Integrable (G.indicator (poly P a)) μ) :
    (∑ p ∈ P, conj (a p) * coeff μ (G.indicator (poly P a)) (p + k)) =
      coeff μ (fun x => ↑(‖G.indicator (poly P a) x‖ ^ 2)) k := by
  let F := G.indicator (poly P a)
  have hi (p : ℤ) (_ : p ∈ P) :
      Integrable (fun x => conj (a p) * (F x * conj (wave (p + k) x))) μ := by
    apply Integrable.const_mul
    apply hF.mul_bdd (c := 1)
    · exact (show Continuous (fun x => conj (wave (p + k) x)) by
        unfold wave; fun_prop).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun x => by simp [wave_norm]
  unfold coeff
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum P hi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  have hg : F x * conj (poly P a x) = (↑(‖F x‖ ^ 2) : ℂ) := by
    by_cases h : x ∈ G <;> simp [F, h, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [← hg]
  simp only [wave_add, map_mul, poly, map_sum, mul_sum, sum_mul]
  exact sum_congr rfl fun _ _ => by ac_rfl

/-- Filter a finite window of energy coefficients by two successive fibre averages.
Only the surviving shifts require translated samples of the restricted polynomial. -/
theorem nested_energy [IsFiniteMeasure μ] (hG : MeasurableSet G)
    {d v : ℕ} (hd : 0 < d) (hv : 0 < v)
    (P S : Finset ℤ) (a : ℤ → ℂ) (y : ℝ) :
    avg d (avg v (poly S (coeff μ (fun x => ↑(‖G.indicator (poly P a) x‖ ^ 2))))) y =
      ∑ k ∈ S.filter (fun k => (v : ℤ) * d ∣ k),
        (∑ p ∈ P, conj (a p) * coeff μ (G.indicator (poly P a)) (p + k)) *
          wave (k / (v * (d : ℤ))) y := by
  rw [nested_poly hd hv]
  refine sum_congr rfl fun k _ => ?_
  rw [translated μ G P a k]
  apply Integrable.indicator _ hG
  unfold poly
  apply integrable_finsetSum
  intro p _
  apply Integrable.const_mul
  exact Integrable.of_bound
    (show Continuous (wave p) by unfold wave; fun_prop).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => (wave_norm p x).le)

end

end GoldbachCircleToolkit.WindowFourier
