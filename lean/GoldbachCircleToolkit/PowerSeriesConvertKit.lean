/-
Copyright (c) 2026 SZULIN02. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Power series conversion kit

Two reusable facts about power series that hold independently of any particular
problem:

* `summable_everywhere` — if a real-coefficient series `∑ aₙ Rⁿ` converges for
  **every** real radius `R`, then the complex-coefficient series `∑ aₙ zⁿ`
  converges absolutely at **every** complex point `z`.
* `poly_hasFPowerSeries` — the coefficient sequence of a polynomial `p` is a
  formal multilinear series with convergence radius `⊤` whose sum is `p.eval`.

The first is the super-exponential decay corollary of `hsum`: convergence at
`R` forces `aₙ Rⁿ → 0`, and taking `R = 2‖z‖ + 1` bounds `|aₙ| ‖z‖ⁿ` by
`(1/2)ⁿ`.  The second reduces to the fact that `p.coeff n` vanishes beyond
`p.natDegree`, so every norm estimate has finite support.

Both proofs use only Mathlib and were developed while attacking
`L-erdos-p513` on the Goldbach research platform; no statement of that task is
reproduced here.

Main results:
* `GoldbachCircleToolkit.PowerSeriesConvert.summable_everywhere`
* `GoldbachCircleToolkit.PowerSeriesConvert.poly_hasFPowerSeries`
-/

open scoped Classical Topology
open Complex Filter

namespace GoldbachCircleToolkit.PowerSeriesConvert

/-- **Convergence at every real radius gives absolute convergence at every
complex point.**

If `∑ aₙ Rⁿ` converges for every real `R`, then for each complex `z` the series
`∑ (aₙ : ℂ) zⁿ` is absolutely convergent.

Proof: convergence at `R` gives `aₙ Rⁿ → 0`.  Choose `R = 2‖z‖ + 1`, so that
`‖z‖ / R < 1/2`; eventually `|aₙ| Rⁿ ≤ 1`, hence `|aₙ| ‖z‖ⁿ ≤ (1/2)ⁿ`. -/
theorem summable_everywhere (a : ℕ → ℝ)
    (hsum : ∀ R : ℝ, Summable (fun n : ℕ => a n * R ^ n)) :
    ∀ z : ℂ, Summable (fun n : ℕ => (a n : ℂ) * z ^ n) := by
  intro z
  set R : ℝ := 2 * ‖z‖ + 1 with hR
  have hRpos : 0 < R := by positivity
  have hRge : ‖z‖ / R < 1 / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    rw [hR]; nlinarith [norm_nonneg z]
  have h0 : Tendsto (fun n : ℕ => a n * R ^ n) atTop (nhds 0) :=
    (hsum R).tendsto_atTop_zero
  have hev : ∀ᶠ n : ℕ in atTop, |a n| * R ^ n ≤ 1 := by
    have h := (h0.norm).eventually_le_const one_pos
    filter_upwards [h] with n hn
    simpa [abs_mul, abs_of_pos hRpos, abs_of_pos (pow_pos hRpos n)] using hn
  have hgeom : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine Summable.of_norm_bounded_eventually_nat hgeom ?_
  filter_upwards [hev] with n hn
  have hsplit : |a n| * ‖z‖ ^ n = (|a n| * R ^ n) * (‖z‖ / R) ^ n := by
    rw [div_pow]
    field_simp
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, hsplit]
  calc (|a n| * R ^ n) * (‖z‖ / R) ^ n
      ≤ 1 * (‖z‖ / R) ^ n := by
        apply mul_le_mul_of_nonneg_right hn (by positivity)
    _ = (‖z‖ / R) ^ n := one_mul _
    _ ≤ (1 / 2 : ℝ) ^ n :=
        pow_le_pow_left₀ (by positivity) hRge.le n

/-- **A polynomial is the sum of its coefficient power series.**

The formal multilinear series attached to `fun n => p.coeff n` has convergence
radius `⊤`, and its sum function is `p.eval`.

The key point is that `p.coeff n = 0` for `n > p.natDegree`, so all norm
estimates reduce to a finite set. -/
theorem poly_hasFPowerSeries (p : Polynomial ℂ) :
    HasFPowerSeriesOnBall (fun z : ℂ => p.eval z)
      (FormalMultilinearSeries.ofScalars ℂ (fun n : ℕ => p.coeff n)) 0 ⊤ := by
  set c : ℕ → ℂ := fun n : ℕ => p.coeff n with hc
  set q : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ c with hq
  have hnorm_zero : ∀ n : ℕ, p.natDegree < n → ‖q n‖ = 0 := by
    intro n hn
    have h1 : ‖q n‖ = ‖c n‖ := by
      rw [hq]
      exact FormalMultilinearSeries.ofScalars_norm ℂ c n
    rw [h1]
    simp only [hc, Polynomial.coeff_eq_zero_of_natDegree_lt hn, norm_zero]
  have hfin : ∀ r : NNReal, Summable (fun n : ℕ => ‖q n‖ * (r : ℝ) ^ n) := by
    intro r
    refine summable_of_ne_finset_zero (s := Finset.range (p.natDegree + 1)) ?_
    intro n hn
    simp only [Finset.mem_range, not_lt] at hn
    rw [hnorm_zero n (by omega), zero_mul]
  have hrad : q.radius = ⊤ := by
    apply FormalMultilinearSeries.radius_eq_top_of_summable_norm
    intro r
    simpa using hfin r
  refine ⟨?_, ?_, ?_⟩
  · exact le_of_eq hrad.symm
  · exact ENNReal.zero_lt_top
  · intro y _
    have hcoe : (fun n : ℕ => q n (fun _ : Fin n => y)) =
        (fun n : ℕ => c n * y ^ n) := by
      funext n
      rw [hq]
      simpa [smul_eq_mul] using
        FormalMultilinearSeries.ofScalars_apply_eq c y n
    rw [hcoe]
    have hsum' : HasSum (fun n : ℕ => c n * y ^ n) (p.eval y) := by
      rw [Polynomial.eval_eq_sum, Polynomial.sum]
      exact hasSum_sum_of_ne_finset_zero (s := p.support) (fun n hn => by
        have h0 : p.coeff n = 0 := by
          simpa [Polynomial.mem_support_iff] using hn
        simp [hc, h0])
    simpa using hsum'

end GoldbachCircleToolkit.PowerSeriesConvert
