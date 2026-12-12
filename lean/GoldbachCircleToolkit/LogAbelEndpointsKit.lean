/-
Copyright (c) 2026 hoot22. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from a public Apache-2.0 proof by Lzauony. The upstream source has no
file-specific copyright header. Its repository license is Apache License,
Version 2.0, January 2004, https://www.apache.org/licenses/.
-/
import Mathlib.NumberTheory.AbelSummation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith

/-!
# Logarithmic Abel summation with exact endpoint counts

Adapted from `ModThreeLogAbel.weighted` by Lzauony (Apache-2.0),
CGandGameEngineLearner/goldbach-proofs commit 1ccf154db1869e69e4ea0790628af084ff720bf6.
This variant keeps both counts exact, dropping the endpoint error and the sign
condition on the shifted logarithm. It also supports finite signed combinations.
-/
namespace GoldbachCircleToolkit.LogAbelEndpoints
open MeasureTheory Finset intervalIntegral
open scoped Interval
noncomputable section

/-- Closed cumulative sum of a real sequence, including index zero. -/
def count (c : ℕ → ℝ) (t : ℝ) := ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k

/-- Uniform cumulative discrepancy costs only `E * log (u / b)` on `(b, u]`
when both boundary values are available. The shift `L` is unrestricted. -/
theorem weighted (c : ℕ → ℝ) {b u ρ E L : ℝ} (hb : 0 < b) (hu : b ≤ u)
    (h : ∀ t ∈ Set.Icc b u, |count c t - ρ*t| ≤ E) :
    |(∑ k ∈ Finset.Ioc ⌊b⌋₊ ⌊u⌋₊, (L+Real.log k)*c k) -
      ((L+Real.log u)*count c u - (L+Real.log b)*count c b - ρ*(u-b))| ≤
      E*Real.log (u/b) := by
  have hup : 0 < u := hb.trans_le hu
  have hc : ContinuousOn (fun t : ℝ => t⁻¹) (Set.Icc b u) :=
    continuousOn_id.inv₀ fun t ht => (hb.trans_le ht.1).ne'
  have hi : IntegrableOn (fun t : ℝ => t⁻¹) (Set.Icc b u) volume := hc.integrableOn_Icc
  have hd : deriv (fun t : ℝ => L+Real.log t) = fun t => t⁻¹ := by
    ext t
    simp [Real.deriv_log]
  have abel := sum_mul_eq_sub_sub_integral_mul (f:=fun t : ℝ => L+Real.log t) c hb.le hu
    (fun t ht => ((Real.hasDerivAt_log (hb.trans_le ht.1).ne').const_add L).differentiableAt) (hd ▸ hi)
  rw [hd, ← intervalIntegral.integral_of_le hu] at abel
  change _ = (L+Real.log u)*count c u - (L+Real.log b)*count c b -
    ∫ t in b..u, t⁻¹ * count c t at abel
  have intR : IntervalIntegrable (fun t : ℝ => t⁻¹*count c t) volume b u :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hu).2 (integrableOn_mul_sum_Icc c hb.le hi)
  have intE : IntervalIntegrable (fun t : ℝ => E*t⁻¹) volume b u :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hu).2 hi).const_mul E
  have con : IntervalIntegrable (fun _ : ℝ => ρ) volume b u := intervalIntegrable_const
  have estimates (t : ℝ) (ht : t ∈ Set.Icc b u) :
      ρ-E*t⁻¹ ≤ t⁻¹*count c t ∧ t⁻¹*count c t ≤ ρ+E*t⁻¹ := by
    rcases abs_le.mp (h t ht) with ⟨low,high⟩
    have pos := hb.trans_le ht.1
    have hid : ρ*(t*t⁻¹)=ρ := by rw [mul_inv_cancel₀ pos.ne',mul_one]
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_right low (inv_nonneg.mpr pos.le), hid]
    · nlinarith only [mul_le_mul_of_nonneg_right high (inv_nonneg.mpr pos.le), hid]
  have ilo := integral_mono_on hu (con.sub intE) intR (fun t ht => (estimates t ht).1)
  have ihi := integral_mono_on hu intR (con.add intE) (fun t ht => (estimates t ht).2)
  have eval : (∫ t in b..u, E*t⁻¹) = E*Real.log (u/b) := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hb hup]
  simp only [intervalIntegral.integral_sub con intE, intervalIntegral.integral_add con intE,
    intervalIntegral.integral_const, smul_eq_mul, eval] at ilo ihi
  rw [abel]
  exact abs_le.mpr ⟨by linarith only [ihi], by linarith only [ilo]⟩

/-- Combine varying upper endpoints and shifts with signed weights. The
integral remainders are bounded while both boundary terms stay exact. -/
theorem signedRows {ι : Type*} (s : Finset ι) (w u L : ι → ℝ) (c : ι → ℕ → ℝ) {b ρ E : ℝ}
    (hb : 0 < b) (hu : ∀ d ∈ s, b ≤ u d)
    (h : ∀ d ∈ s, ∀ t ∈ Set.Icc b (u d), |count (c d) t - ρ*t| ≤ E) :
    |(∑ d ∈ s, w d * ∑ k ∈ Finset.Ioc ⌊b⌋₊ ⌊u d⌋₊, (L d+Real.log k)*c d k) -
     (∑ d ∈ s, w d * ((L d+Real.log (u d))*count (c d) (u d) -
       (L d+Real.log b)*count (c d) b - ρ*(u d-b)))| ≤
      ∑ d ∈ s, |w d| * (E * Real.log (u d/b)) := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro d hd
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (weighted (c d) hb (hu d hd) (h d hd)) (abs_nonneg _)

end
end GoldbachCircleToolkit.LogAbelEndpoints
