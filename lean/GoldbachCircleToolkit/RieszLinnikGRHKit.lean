/-
Copyright (c) 2026 Goldbach Proofs Third-Party Resources Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Pure-Mathlib Tier-1 toolkit: Riesz-weighted inverse Mellin contour shift, explicit
Borel–Carathéodory log-derivative bounds on the critical strip for `(s - 1) ζ(s)` and
Dirichlet `L`-functions, Riesz-weighted von Mangoldt estimates under GRH, and an explicit
proof of Linnik's theorem under GRH.

Built directly on top of `GoldbachCircleToolkit.RegularizedLSeriesMellinKit` and
`GoldbachCircleToolkit.VonMangoldtNoncoprimeAndLogSeriesKit` (zero duplication of tail
continuation, Riesz mean Mellin inversion, or non-coprime von Mangoldt bounds).

Main public declarations (namespace `GoldbachCircleToolkit.RieszLinnikGRH`):
* `LFunction_eq_regularizedLSeries`, `norm_LFunction_le_of_re_ge`
* `holoZeta`, `holoZeta_one`, `holoZeta_differentiableAt`, `holoZeta_eq`, `norm_holoZeta_le_of_re_ge`
* `norm_LSeries_re_two_ge`, `norm_LFunction_re_two_ge`, `norm_holoZeta_re_two_ge`
* `exists_holo_log_on_ball`, `norm_logDeriv_le_of_ball`
* `mellinInv_pole_term`, `norm_mellinInv_shift_le`
* `rieszMeanSum_vonMangoldt_bound`, `rieszMeanSum_twist_vonMangoldt_bound`
* `exists_prime_modEq_le_pow_six_of_grh`, `linnik_of_grh`
-/
import GoldbachCircleToolkit.RegularizedLSeriesMellinKit
import GoldbachCircleToolkit.VonMangoldtNoncoprimeAndLogSeriesKit

namespace GoldbachCircleToolkit.RieszLinnikGRH

open Complex MeasureTheory Set Filter Topology Finset
open scoped BigOperators
open GoldbachCircleToolkit.RegularizedLSeriesMellin
open GoldbachCircleToolkit.VonMangoldtLogSeries

/-! ### Section 1: Analytic continuation, strip growth, and `Re s = 2` lower bounds -/

/-- For a nonprincipal Dirichlet character `χ` mod `q`, `χ.LFunction` agrees with the
regularized continuation `regularizedLSeries (fun n => χ n) 0` throughout `Re s > 0`. -/
theorem LFunction_eq_regularizedLSeries {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    χ.LFunction s = regularizedLSeries (fun n => χ (n : ZMod q)) 0 s := by
  have hOpen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  have hConn : IsPreconnected {z : ℂ | 0 < z.re} :=
    (convex_halfSpace_re_gt 0).isPreconnected
  have hDiff1 : AnalyticOnNhd ℂ χ.LFunction {z : ℂ | 0 < z.re} :=
    DifferentiableOn.analyticOnNhd
      (fun z _ => (DirichletCharacter.differentiableAt_LFunction χ z (Or.inr hχ)).differentiableWithinAt)
      hOpen
  have hDiff2 : AnalyticOnNhd ℂ (regularizedLSeries (fun n => χ (n : ZMod q)) 0) {z : ℂ | 0 < z.re} :=
    DifferentiableOn.analyticOnNhd
      (fun z hz => (regularizedLSeries_differentiableAt
        (fun t _ => norm_summatoryDiscrepancy_dirichletCharacter_le hχ t) hz).differentiableWithinAt)
      hOpen
  have hEq : ∀ z : ℂ, 1 < z.re →
      χ.LFunction z = regularizedLSeries (fun n => χ (n : ZMod q)) 0 z := by
    intro z hz
    rw [DirichletCharacter.LFunction_eq_LSeries χ hz,
      regularizedLSeries_eq_LSeries_sub (C := 1) (D := (q : ℝ))
        (fun n => χ.norm_le_one _)
        (fun t _ => norm_summatoryDiscrepancy_dirichletCharacter_le hχ t) hz]
    simp
  have h2 : (2 : ℂ) ∈ {z : ℂ | 0 < z.re} := by simp
  have hfreq : ∃ᶠ z in 𝓝[≠] (2 : ℂ),
      χ.LFunction z = regularizedLSeries (fun n => χ (n : ZMod q)) 0 z := by
    have hnhds : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)
    exact Filter.Frequently.mono (Filter.Eventually.frequently (nhdsWithin_le_nhds hnhds)) hEq
  exact hDiff1.eqOn_of_preconnected_of_frequently_eq hDiff2 hConn h2 hfreq hs

/-- Linear growth bound `‖L(s, χ)‖ ≤ 2 q (1 + ‖s‖)` on `Re s ≥ 5/8` for nonprincipal `χ`. -/
theorem norm_LFunction_le_of_re_ge {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {s : ℂ} (hs : 5 / 8 ≤ s.re) :
    ‖χ.LFunction s‖ ≤ 2 * (q : ℝ) * (1 + ‖s‖) := by
  have hs0 : 0 < s.re := by linarith
  rw [LFunction_eq_regularizedLSeries hχ hs0, regularizedLSeries, zero_add, norm_mul]
  have ht := norm_cpowTailIntegral_le (A := summatoryDiscrepancy (fun n => χ (n : ZMod q)) 0)
    (u := 1) (D := (q : ℝ)) zero_lt_one
    (fun t _ => norm_summatoryDiscrepancy_dirichletCharacter_le hχ t) hs0
  simp only [Real.one_rpow, mul_one] at ht
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hdiv : (q : ℝ) / s.re ≤ 2 * (q : ℝ) := by
    rw [div_le_iff₀ hs0]; nlinarith
  calc
    ‖s‖ * ‖cpowTailIntegral (summatoryDiscrepancy (fun n => χ (n : ZMod q)) 0) 1 s‖
        ≤ ‖s‖ * ((q : ℝ) / s.re) := mul_le_mul_of_nonneg_left ht (norm_nonneg _)
    _ ≤ ‖s‖ * (2 * (q : ℝ)) := mul_le_mul_of_nonneg_left hdiv (norm_nonneg _)
    _ ≤ 2 * (q : ℝ) * (1 + ‖s‖) := by nlinarith [norm_nonneg s]

/-- Holomorphic continuation of `(s - 1) * riemannZeta s` on `Re s > 0`, with value `1` at `s = 1`. -/
noncomputable def holoZeta (s : ℂ) : ℂ :=
  1 + (s - 1) * regularizedLSeries (fun _ => 1) 1 s

@[simp]
theorem holoZeta_one : holoZeta 1 = 1 := by simp [holoZeta]

/-- `holoZeta` is holomorphic throughout the right half-plane `Re s > 0`. -/
theorem holoZeta_differentiableAt {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ holoZeta s := by
  unfold holoZeta
  have hreg := regularizedLSeries_differentiableAt (f := fun _ => (1 : ℂ)) (c := 1) (D := 1)
    (fun t ht => norm_summatoryDiscrepancy_one_le (zero_lt_one.trans ht).le) hs
  exact (differentiableAt_const 1).add ((differentiableAt_id.sub (differentiableAt_const 1)).mul hreg)

private lemma holoZeta_eq_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    holoZeta s = (s - 1) * riemannZeta s := by
  have hs0 : s - 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hreg := regularizedLSeries_eq_LSeries_sub (f := fun _ => (1 : ℂ)) (c := 1) (C := 1) (D := 1)
    (fun _ => by simp) (fun t ht => norm_summatoryDiscrepancy_one_le (zero_lt_one.trans ht).le) hs
  have h1 : (fun _ : ℕ => (1 : ℂ)) = (1 : ℕ → ℂ) := rfl
  rw [holoZeta, hreg, h1, LSeries_one_eq_riemannZeta hs]
  field_simp [hs0]
  ring

private lemma isPreconnected_halfPlane_diff_one :
    IsPreconnected ({z : ℂ | 0 < z.re} \ ({1} : Set ℂ)) := by
  let U : Set ℂ := {z : ℂ | 0 < z.re} \ {1}
  have h2 : (2 : ℂ) ∈ U := ⟨by simp, by norm_num⟩
  have hpc : IsPathConnected U := by
    refine ⟨2, h2, fun z hz => ?_⟩
    have hseg : ∀ a b : ℂ, a ∈ U → b ∈ U →
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ((1 - t : ℝ) : ℂ) * a + (t : ℂ) * b ≠ 1) →
        JoinedIn U a b := by
      intro a b ha hb hne
      refine ⟨{
        toFun := fun t => ((1 - (t : ℝ) : ℝ) : ℂ) * a + ((t : ℝ) : ℂ) * b
        continuous_toFun := by fun_prop
        source' := by simp
        target' := by simp
      }, fun t => ?_⟩
      have ht0 : 0 ≤ (t : ℝ) := t.2.1
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      refine ⟨?_, hne t t.2⟩
      show 0 < (((1 - (t : ℝ) : ℝ) : ℂ) * a + ((t : ℝ) : ℂ) * b).re
      simp only [add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
      have ha_pos : 0 < a.re := ha.1
      have hb_pos : 0 < b.re := hb.1
      rcases eq_or_lt_of_le ht0 with h0 | hpos
      · rw [← h0]; linarith
      · have h1 : 0 ≤ (1 - (t : ℝ)) * a.re := mul_nonneg (by linarith) ha_pos.le
        have h2' : 0 < (t : ℝ) * b.re := mul_pos hpos hb_pos
        linarith
    by_cases him : z.im ≠ 0
    · exact (hseg z 2 hz h2 fun t ht h => by
        have hi := congrArg Complex.im h
        simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, im_ofNat, mul_zero,
          one_im] at hi
        have ht1 : (t : ℝ) = 1 := by
          rcases mul_eq_zero.mp hi with h1 | h2'
          · linarith
          · exact absurd h2' him
        rw [ht1] at h; norm_num at h).symm
    · push Not at him
      by_cases hre : 1 < z.re
      · exact (hseg z 2 hz h2 fun t ht h => by
          have hr := congrArg Complex.re h
          simp only [add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, re_ofNat, one_re] at hr
          rcases eq_or_lt_of_le ht.2 with rfl | ht1
          · norm_num at hr
          · nlinarith [ht.1, hre]).symm
      · have hlt : z.re < 1 := lt_of_le_of_ne (not_lt.mp hre) (fun he => hz.2 (Complex.ext he him))
        have hw : z + I ∈ U := ⟨by simpa using hz.1, fun h => by
          have hi := congrArg Complex.im h; simp [him] at hi⟩
        have j1 : JoinedIn U z (z + I) := hseg z (z + I) hz hw fun t ht h => by
          have hr := congrArg Complex.re h
          simp only [add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, I_re, add_zero, one_re] at hr
          linarith
        have j2 : JoinedIn U (z + I) 2 := hseg (z + I) 2 hw h2 fun t ht h => by
          have hi := congrArg Complex.im h
          simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, I_im, him, zero_add,
            mul_one, im_ofNat, mul_zero, one_im] at hi
          have ht1 : (t : ℝ) = 1 := by linarith
          rw [ht1] at h; norm_num at h
        exact (j1.trans j2).symm
  exact hpc.isConnected.isPreconnected

/-- `holoZeta s = (s - 1) * riemannZeta s` for every `s` with `Re s > 0` and `s ≠ 1`. -/
theorem holoZeta_eq {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    holoZeta s = (s - 1) * riemannZeta s := by
  let U : Set ℂ := {z : ℂ | 0 < z.re} \ {1}
  have hOpen : IsOpen U := (isOpen_lt continuous_const continuous_re).sdiff isClosed_singleton
  have hA1 : AnalyticOnNhd ℂ holoZeta U :=
    DifferentiableOn.analyticOnNhd
      (fun z hz => (holoZeta_differentiableAt hz.1).differentiableWithinAt)
      hOpen
  have hA2 : AnalyticOnNhd ℂ (fun z => (z - 1) * riemannZeta z) U :=
    DifferentiableOn.analyticOnNhd
      (fun z hz => ((differentiableAt_id.sub (differentiableAt_const 1)).mul
        (differentiableAt_riemannZeta hz.2)).differentiableWithinAt)
      hOpen
  have h2 : (2 : ℂ) ∈ U := ⟨by simp, by norm_num⟩
  have hfreq : ∃ᶠ z in 𝓝[≠] (2 : ℂ), holoZeta z = (z - 1) * riemannZeta z := by
    have hnhds : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)
    exact Filter.Frequently.mono (Filter.Eventually.frequently (nhdsWithin_le_nhds hnhds))
      (fun z hz => holoZeta_eq_of_one_lt_re hz)
  exact hA1.eqOn_of_preconnected_of_frequently_eq hA2 isPreconnected_halfPlane_diff_one h2 hfreq
    ⟨hs, hs1⟩

/-- Quadratic growth bound `‖holoZeta s‖ ≤ 4 (1 + ‖s‖)^2` on `Re s ≥ 5/8`. -/
theorem norm_holoZeta_le_of_re_ge {s : ℂ} (hs : 5 / 8 ≤ s.re) :
    ‖holoZeta s‖ ≤ 4 * (1 + ‖s‖) ^ 2 := by
  have hs0 : 0 < s.re := by linarith
  have hexp : holoZeta s =
      s + s * (s - 1) * cpowTailIntegral (summatoryDiscrepancy (fun _ => 1) 1) 1 s := by
    unfold holoZeta regularizedLSeries
    ring
  rw [hexp]
  have ht := norm_cpowTailIntegral_le (A := summatoryDiscrepancy (fun _ => 1) 1) (u := 1) (D := 1)
    zero_lt_one (fun t ht => norm_summatoryDiscrepancy_one_le (zero_lt_one.trans ht).le) hs0
  simp only [Real.one_rpow, mul_one] at ht
  have hdiv : (1 : ℝ) / s.re ≤ 2 := by rw [div_le_iff₀ hs0]; linarith
  have hsm1 : ‖s - 1‖ ≤ 1 + ‖s‖ := by
    calc ‖s - 1‖ ≤ ‖s‖ + ‖(1 : ℂ)‖ := norm_sub_le s 1
      _ = 1 + ‖s‖ := by rw [norm_one, add_comm]
  calc
    ‖s + s * (s - 1) * cpowTailIntegral (summatoryDiscrepancy (fun _ => 1) 1) 1 s‖
        ≤ ‖s‖ + ‖s * (s - 1) * cpowTailIntegral (summatoryDiscrepancy (fun _ => 1) 1) 1 s‖ :=
      norm_add_le _ _
    _ = ‖s‖ + ‖s‖ * ‖s - 1‖ * ‖cpowTailIntegral (summatoryDiscrepancy (fun _ => 1) 1) 1 s‖ := by
      simp only [norm_mul]
    _ ≤ ‖s‖ + ‖s‖ * (1 + ‖s‖) * 2 := by
      gcongr
      exact ht.trans hdiv
    _ ≤ 4 * (1 + ‖s‖) ^ 2 := by nlinarith [norm_nonneg s]

private lemma tsum_inv_sq_ge_three_le :
    (∑' n : ℕ, if 2 ≤ n then (1 : ℝ) / (n : ℝ) ^ 2 else 0) ≤ 3 / 4 := by
  have hsum : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) := by
    simp [one_div]
  have htel : ∀ N : ℕ, 2 ≤ N →
      (∑ n ∈ Finset.range (N + 1), if 2 ≤ n then (1 : ℝ) / (n : ℝ) ^ 2 else 0) ≤ 3 / 4 := by
    intro N hN
    have hsplit : (∑ n ∈ Finset.range (N + 1), if 2 ≤ n then (1 : ℝ) / (n : ℝ) ^ 2 else 0) =
        1 / 4 + ∑ n ∈ Finset.Icc 3 N, (1 : ℝ) / (n : ℝ) ^ 2 := by
      have hsub : (∑ n ∈ Finset.range (N + 1), if 2 ≤ n then (1 : ℝ) / (n : ℝ) ^ 2 else 0) =
          ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / (n : ℝ) ^ 2 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext n; simp; omega
      rw [hsub]
      have h2 : Finset.Icc 2 N = insert 2 (Finset.Icc 3 N) := by
        ext n; simp; omega
      rw [h2, Finset.sum_insert (by simp)]
      norm_num
    rw [hsplit]
    have hle : ∑ n ∈ Finset.Icc 3 N, (1 : ℝ) / (n : ℝ) ^ 2 ≤
        ∑ n ∈ Finset.Icc 3 N, ((1 : ℝ) / ((n - 1 : ℕ) : ℝ) - (1 : ℝ) / (n : ℝ)) := by
      apply Finset.sum_le_sum
      intro n hn
      have hn3 : 3 ≤ n := (Finset.mem_Icc.mp hn).1
      have hn0 : (0 : ℝ) < n := by positivity
      have hn1 : (0 : ℝ) < (n - 1 : ℕ) := by
        have : 1 ≤ n - 1 := by omega
        exact_mod_cast this
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := Nat.cast_sub (by omega)
      rw [hcast] at hn1 ⊢
      rw [div_sub_div _ _ hn1.ne' hn0.ne', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have htel2 : ∑ n ∈ Finset.Icc 3 N, ((1 : ℝ) / ((n - 1 : ℕ) : ℝ) - (1 : ℝ) / (n : ℝ)) ≤ 1 / 2 := by
      by_cases hN3 : N < 3
      · have : Finset.Icc 3 N = ∅ := Finset.Icc_eq_empty (by omega)
        rw [this]; norm_num
      · push Not at hN3
        have hsum_eq : ∑ n ∈ Finset.Icc 3 N, ((1 : ℝ) / ((n - 1 : ℕ) : ℝ) - (1 : ℝ) / (n : ℝ)) =
            1 / 2 - 1 / (N : ℝ) := by
          clear hle hsplit hN
          induction N, hN3 using Nat.le_induction with
          | base => norm_num
          | succ k hk ih =>
            have hIcc : Finset.Icc 3 (k + 1) = insert (k + 1) (Finset.Icc 3 k) := by
              ext n; simp; omega
            rw [hIcc, Finset.sum_insert (by simp), ih]
            have hsubk : k + 1 - 1 = k := by omega
            rw [hsubk]
            ring
        rw [hsum_eq]
        have : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
        linarith
    linarith
  have hsum_ite : Summable (fun n : ℕ => if 2 ≤ n then (1 : ℝ) / (n : ℝ) ^ 2 else 0) :=
    hsum.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => by split_ifs <;> [exact le_rfl; positivity])
  refine le_of_tendsto (hsum_ite.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)) ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  exact htel N hN

/-- Elementary uniform lower bound `1/4 ≤ ‖LSeries f s‖` on the line `Re s = 2` whenever
`f 1 = 1` and `‖f n‖ ≤ 1` for all `n`. -/
theorem norm_LSeries_re_two_ge {f : ℕ → ℂ} (hf1 : f 1 = 1) (hfb : ∀ n, ‖f n‖ ≤ 1)
    {s : ℂ} (hs : s.re = 2) : (1 / 4 : ℝ) ≤ ‖LSeries f s‖ := by
  have hs1 : 1 < s.re := by linarith
  have hsumm : LSeriesSummable f s := by
    have h2 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ (2 : ℝ)) := by
      simp [one_div]
    refine h2.of_norm_bounded (fun n => ?_)
    by_cases hn : n = 0
    · simp [hn, LSeries.term]
    · simp only [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), hs]
      exact div_le_div_of_nonneg_right (hfb n) (by positivity)
  have hsplit : LSeries f s = 1 + ∑' n : ℕ, if 2 ≤ n then LSeries.term f s n else 0 := by
    have hite : Summable (fun n : ℕ => if 2 ≤ n then LSeries.term f s n else 0) := by
      refine hsumm.norm.of_norm_bounded (fun n => ?_)
      split_ifs
      · exact le_rfl
      · simp
    have hterm1 : LSeries.term f s 1 = 1 := by simp [LSeries.term, hf1]
    have hterm0 : LSeries.term f s 0 = 0 := by simp [LSeries.term]
    have hsum_eq : LSeries f s = (∑ n ∈ Finset.range 2, LSeries.term f s n) +
        ∑' n : ℕ, if 2 ≤ n then LSeries.term f s n else 0 := by
      have hdecomp : ∀ n, LSeries.term f s n =
          (if n < 2 then LSeries.term f s n else 0) + (if 2 ≤ n then LSeries.term f s n else 0) := by
        intro n
        by_cases h : n < 2
        · rw [ite_eq_left h, ite_eq_right (not_le.mpr h), add_zero]
        · rw [ite_eq_right h, ite_eq_left (not_lt.mp h), zero_add]
      unfold LSeries
      rw [tsum_congr hdecomp, Summable.tsum_add _ hite]
      · congr 1
        rw [tsum_eq_sum (s := Finset.range 2)]
        · apply Finset.sum_congr rfl; intro n hn; simp [Finset.mem_range.mp hn]
        · intro n hn; simp [Finset.mem_range.not.mp hn]
      · refine summable_of_ne_finset_zero (s := Finset.range 2) ?_
        intro n hn; simp [Finset.mem_range.not.mp hn]
    rw [hsum_eq, Finset.sum_range_succ, Finset.sum_range_one, hterm0, hterm1, zero_add]
  have htail : ‖∑' n : ℕ, if 2 ≤ n then LSeries.term f s n else 0‖ ≤ 3 / 4 := by
    have hsum2 : Summable (fun n : ℕ => if 2 ≤ n then (1 : ℝ) / (n : ℝ) ^ 2 else 0) := by
      have h2 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) := by
        simp [one_div]
      exact h2.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => by split_ifs <;> [exact le_rfl; positivity])
    calc
      ‖∑' n : ℕ, if 2 ≤ n then LSeries.term f s n else 0‖
          ≤ ∑' n : ℕ, ‖if 2 ≤ n then LSeries.term f s n else 0‖ :=
        norm_tsum_le_tsum_norm (by
          refine hsum2.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
          split_ifs with hn
          · have hn0 : n ≠ 0 := by omega
            simp only [LSeries.term_of_ne_zero hn0, norm_div,
              Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0), hs, Real.rpow_two]
            exact div_le_div_of_nonneg_right (hfb n) (by positivity)
          · simp)
      _ ≤ ∑' n : ℕ, if 2 ≤ n then (1 : ℝ) / (n : ℝ) ^ 2 else 0 := by
        refine Summable.tsum_le_tsum (fun n => ?_) ?_ hsum2
        · split_ifs with hn
          · have hn0 : n ≠ 0 := by omega
            simp only [LSeries.term_of_ne_zero hn0, norm_div,
              Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0), hs, Real.rpow_two]
            exact div_le_div_of_nonneg_right (hfb n) (by positivity)
          · simp
        · refine hsum2.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
          split_ifs with hn
          · have hn0 : n ≠ 0 := by omega
            simp only [LSeries.term_of_ne_zero hn0, norm_div,
              Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0), hs, Real.rpow_two]
            exact div_le_div_of_nonneg_right (hfb n) (by positivity)
          · simp
      _ ≤ 3 / 4 := tsum_inv_sq_ge_three_le
  rw [hsplit]
  have htri := norm_sub_norm_le (1 : ℂ) (-(∑' n : ℕ, if 2 ≤ n then LSeries.term f s n else 0))
  simp only [sub_neg_eq_add, norm_one, norm_neg] at htri
  linarith

/-- Uniform lower bound `1/4 ≤ ‖L(s, χ)‖` on `Re s = 2` for every Dirichlet character `χ`. -/
theorem norm_LFunction_re_two_ge {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : s.re = 2) : (1 / 4 : ℝ) ≤ ‖χ.LFunction s‖ := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ (by linarith)]
  exact norm_LSeries_re_two_ge (by simp) (fun n => χ.norm_le_one _) hs

/-- Uniform lower bound `1/4 ≤ ‖holoZeta s‖` on `Re s = 2`. -/
theorem norm_holoZeta_re_two_ge {s : ℂ} (hs : s.re = 2) : (1 / 4 : ℝ) ≤ ‖holoZeta s‖ := by
  rw [holoZeta_eq_of_one_lt_re (by linarith), norm_mul]
  have h1 : 1 ≤ ‖s - 1‖ := by
    have := Complex.re_le_norm (s - 1)
    simp [hs] at this
    linarith
  have h2 : (1 / 4 : ℝ) ≤ ‖riemannZeta s‖ := by
    rw [← LSeries_one_eq_riemannZeta (by linarith)]
    exact norm_LSeries_re_two_ge rfl (fun _ => by simp) hs
  nlinarith

/-! ### Section 2: Zero-free disk holomorphic logarithm and Borel–Carathéodory log-derivative bound -/

/-- If `F` is differentiable and nonvanishing on `ball c R`, then `F'/F` admits a holomorphic
primitive `g` on `ball c R'` (`0 < R' < R`) with `g c = 0` and `F z = F c * exp (g z)`. -/
theorem exists_holo_log_on_ball {F : ℂ → ℂ} {c : ℂ} {R R' : ℝ}
    (hR'0 : 0 < R') (hR' : R' < R)
    (hF : DifferentiableOn ℂ F (Metric.ball c R))
    (hFne : ∀ z ∈ Metric.ball c R, F z ≠ 0) :
    ∃ g : ℂ → ℂ, g c = 0 ∧
      (∀ z ∈ Metric.ball c R', HasDerivAt g (deriv F z / F z) z) ∧
      (∀ z ∈ Metric.ball c R', F z = F c * Complex.exp (g z)) := by
  have hOpen : IsOpen (Metric.ball c R) := Metric.isOpen_ball
  have hF_ana : AnalyticOnNhd ℂ F (Metric.ball c R) := hF.analyticOnNhd hOpen
  have hlogD_diff : DifferentiableOn ℂ (fun z => deriv F z / F z) (Metric.ball c R) := by
    intro z hz
    have hda : AnalyticAt ℂ F z := hF_ana z hz
    exact ((hda.deriv.differentiableAt).div hda.differentiableAt (hFne z hz)).differentiableWithinAt
  have hsub : closure (Metric.ball c R') ⊆ Metric.ball c R :=
    Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball hR')
  have hDCC : DiffContOnCl ℂ (fun z => deriv F z / F z) (Metric.ball c R') :=
    (hlogD_diff.mono hsub).diffContOnCl
  let R'nn : NNReal := ⟨R', hR'0.le⟩
  have hfps := hDCC.hasFPowerSeriesOnBall (R := R'nn) hR'0
  set a : ℕ → ℂ := fun n => cauchyPowerSeries (fun z => deriv F z / F z) c R'nn n (fun _ => 1)
  have hsum_h : ∀ z ∈ Metric.ball c R',
      HasSum (fun n : ℕ => a n * (z - c) ^ n) (deriv F z / F z) := by
    intro z hz
    have hz' : ‖z - c‖ < R' := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hmem : z - c ∈ Metric.eball 0 (R'nn : ENNReal) := by
      rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ENNReal.coe_lt_coe]
      exact_mod_cast hz'
    have hs := hfps.hasSum hmem
    rw [add_sub_cancel] at hs
    convert hs using 1
    ext n
    have h1 : (cauchyPowerSeries (fun z => deriv F z / F z) c R'nn n) (fun _ => z - c) =
        ((z - c) ^ n) • (cauchyPowerSeries (fun z => deriv F z / F z) c R'nn n) (fun _ => 1) := by
      have hm := (cauchyPowerSeries (fun z => deriv F z / F z) c R'nn n).map_smul_univ
        (fun _ => z - c) (fun _ => (1 : ℂ))
      simp
    rw [h1, smul_eq_mul, mul_comm]
  let g : ℂ → ℂ := fun z => ∑' n : ℕ, (a n / (n + 1 : ℂ)) * (z - c) ^ (n + 1)
  have hg_c : g c = 0 := by simp [g]
  have hg_deriv : ∀ z ∈ Metric.ball c R', HasDerivAt g (deriv F z / F z) z := by
    intro z hz
    have hdist : ‖z - c‖ < R' := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    obtain ⟨r, hzr, hrR'⟩ := exists_between hdist
    have hrr0 : 0 < r := (norm_nonneg _).trans_lt hzr
    let rnn : NNReal := ⟨r, hrr0.le⟩
    have hrad : (rnn : ENNReal) < (cauchyPowerSeries (fun z => deriv F z / F z) c R'nn).radius :=
      lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr (by exact_mod_cast hrR')) hfps.r_le
    have hsumm_a : Summable (fun n : ℕ => ‖a n‖ * r ^ n) := by
      have h1 := FormalMultilinearSeries.summable_norm_mul_pow _ hrad
      refine h1.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
      have hle : ‖a n‖ ≤ ‖cauchyPowerSeries (fun z => deriv F z / F z) c R'nn n‖ := by
        have := (cauchyPowerSeries (fun z => deriv F z / F z) c R'nn n).le_opNorm (fun _ => (1 : ℂ))
        simp [a]
      exact mul_le_mul_of_nonneg_right hle (pow_nonneg hrr0.le n)
    have hterm_deriv : ∀ n (w : ℂ),
        HasDerivAt (fun w => (a n / (n + 1 : ℂ)) * (w - c) ^ (n + 1)) (a n * (w - c) ^ n) w := by
      intro n w
      have h1 : HasDerivAt (fun w : ℂ => (w - c) ^ (n + 1)) (((n + 1 : ℕ) : ℂ) * (w - c) ^ n) w := by
        have hcomp := (hasDerivAt_pow (n + 1) (w - c)).comp w ((hasDerivAt_id w).sub_const c)
        simpa only [Function.comp_def, id_eq, Nat.add_sub_cancel, mul_one] using hcomp
      have h2 := h1.const_mul (a n / (n + 1 : ℂ))
      have hne : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      convert h2 using 1
      push_cast
      field_simp [hne]
    have hbound : ∀ n (w : ℂ), w ∈ Metric.ball c r → ‖a n * (w - c) ^ n‖ ≤ ‖a n‖ * r ^ n := by
      intro n w hw
      rw [norm_mul, norm_pow]
      have hwr : ‖w - c‖ ≤ r := le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hw)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hwr n) (norm_nonneg _)
    have hsumm_g0 : Summable (fun n : ℕ => (a n / (n + 1 : ℂ)) * (c - c) ^ (n + 1)) := by
      simp
    have hd := hasDerivAt_tsum_of_isPreconnected (g := fun n w => (a n / (n + 1 : ℂ)) * (w - c) ^ (n + 1))
      (g' := fun n w => a n * (w - c) ^ n) (u := fun n => ‖a n‖ * r ^ n)
      (t := Metric.ball c r) (y₀ := c) (y := z)
      hsumm_a Metric.isOpen_ball (convex_ball c r).isPreconnected
      (fun n w _ => hterm_deriv n w) hbound (Metric.mem_ball_self hrr0) hsumm_g0
      (by simpa [Metric.mem_ball, dist_eq_norm] using hzr)
    rw [(hsum_h z hz).tsum_eq] at hd
    exact hd
  have hF_eq : ∀ z ∈ Metric.ball c R', F z = F c * Complex.exp (g z) := by
    let q : ℂ → ℂ := fun z => F z * Complex.exp (-g z)
    have hq_deriv : ∀ z ∈ Metric.ball c R', HasDerivAt q 0 z := by
      intro z hz
      have hFz : HasDerivAt F (deriv F z) z :=
        ((hF_ana z (hsub (subset_closure hz))).differentiableAt).hasDerivAt
      have hgz : HasDerivAt g (deriv F z / F z) z := hg_deriv z hz
      have hexp : HasDerivAt (fun w => Complex.exp (-g w)) (Complex.exp (-g z) * -(deriv F z / F z)) z := by
        simpa using (hgz.neg).cexp
      have hmul := hFz.mul hexp
      have hne := hFne z (hsub (subset_closure hz))
      convert hmul using 1
      field_simp [hne]
      ring
    have hconst : ∀ z ∈ Metric.ball c R', q z = q c := by
      intro z hz
      exact (convex_ball c R').is_const_of_fderivWithin_eq_zero
        (fun w hw => (hq_deriv w hw).differentiableAt.differentiableWithinAt)
        (fun w hw => by
          rw [(hq_deriv w hw).hasFDerivAt.hasFDerivWithinAt.fderivWithin
            (Metric.isOpen_ball.uniqueDiffWithinAt hw)]
          ext; simp)
        hz (Metric.mem_ball_self hR'0)
    intro z hz
    have hqz := hconst z hz
    simp only [q, hg_c, neg_zero, Complex.exp_zero, mul_one] at hqz
    calc
      F z = F z * Complex.exp (-g z) * Complex.exp (g z) := by
        rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = F c * Complex.exp (g z) := by rw [hqz]
  exact ⟨g, hg_c, hg_deriv, hF_eq⟩

/-- **Borel–Carathéodory log-derivative bound** for a zero-free holomorphic function on
`ball c (11/8)` bounded by `M`, evaluated on `closedBall c (5/4)`:
`‖deriv F z / F z‖ ≤ 1344 * (Real.log (M / ‖F c‖) + 1)`. -/
theorem norm_logDeriv_le_of_ball {F : ℂ → ℂ} {c : ℂ} {M : ℝ}
    (hF : DifferentiableOn ℂ F (Metric.ball c (11 / 8)))
    (hFne : ∀ z ∈ Metric.ball c (11 / 8), F z ≠ 0)
    (hFM : ∀ z ∈ Metric.ball c (11 / 8), ‖F z‖ ≤ M)
    {z : ℂ} (hz : z ∈ Metric.closedBall c (5 / 4)) :
    ‖deriv F z / F z‖ ≤ 1344 * (Real.log (M / ‖F c‖) + 1) := by
  have hc_mem : c ∈ Metric.ball c (11 / 8) := Metric.mem_ball_self (by norm_num)
  have hFc_pos : 0 < ‖F c‖ := norm_pos_iff.mpr (hFne c hc_mem)
  have hFc_le : ‖F c‖ ≤ M := hFM c hc_mem
  have hA_pos : 0 < Real.log (M / ‖F c‖) + 1 := by
    have h1 : 1 ≤ M / ‖F c‖ := (one_le_div hFc_pos).mpr hFc_le
    linarith [Real.log_nonneg h1]
  set A : ℝ := Real.log (M / ‖F c‖) + 1
  obtain ⟨g, hgc, hg_deriv, hF_eq⟩ := exists_holo_log_on_ball (R := 11 / 8) (R' := 43 / 32)
    (by norm_num) (by norm_num) hF hFne
  have hg_re : ∀ w ∈ Metric.ball c (43 / 32), (g w).re ≤ A := by
    intro w hw
    have hnorm : ‖F w‖ = ‖F c‖ * Real.exp (g w).re := by
      rw [hF_eq w hw, norm_mul, Complex.norm_exp]
    have hle : Real.exp (g w).re ≤ M / ‖F c‖ := by
      rw [le_div_iff₀ hFc_pos, mul_comm, ← hnorm]
      exact hFM w (Metric.ball_subset_ball (by norm_num) hw)
    have hlog := Real.log_le_log (Real.exp_pos _) hle
    rw [Real.log_exp] at hlog
    linarith
  have hg_bound : ∀ w ∈ Metric.closedBall c (21 / 16), ‖g w‖ ≤ 84 * A := by
    intro w hw
    let f : ℂ → ℂ := fun u => g (c + u)
    have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 (43 / 32)) := by
      intro u hu
      have hcu : c + u ∈ Metric.ball c (43 / 32) := by
        simpa [Metric.mem_ball, dist_eq_norm] using hu
      exact ((hg_deriv (c + u) hcu).differentiableAt.comp u (differentiableAt_id.const_add c)).differentiableWithinAt
    have hf_maps : Set.MapsTo f (Metric.ball 0 (43 / 32)) {v | v.re ≤ A} := by
      intro u hu
      exact hg_re (c + u) (by simpa [Metric.mem_ball, dist_eq_norm] using hu)
    have hwc_norm : ‖w - c‖ ≤ 21 / 16 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
    have hwc_ball : w - c ∈ Metric.ball (0 : ℂ) (43 / 32) := by
      simp only [Metric.mem_ball, dist_zero_right]; linarith
    have hbc := Complex.borelCaratheodory_zero hA_pos hf_diff hf_maps (by norm_num) hwc_ball
      (by simp [f, hgc])
    have hfw : f (w - c) = g w := by simp [f]
    rw [hfw] at hbc
    have hden : (1 / 32 : ℝ) ≤ 43 / 32 - ‖w - c‖ := by linarith
    calc
      ‖g w‖ ≤ 2 * A * ‖w - c‖ / (43 / 32 - ‖w - c‖) := hbc
      _ ≤ 2 * A * (21 / 16) / (1 / 32) := by
        apply div_le_div₀ (by positivity)
        · exact mul_le_mul_of_nonneg_left hwc_norm (by positivity)
        · norm_num
        · exact hden
      _ = 84 * A := by ring
  have hz_ball_sub : Metric.closedBall z (1 / 16) ⊆ Metric.closedBall c (21 / 16) := by
    intro w hw
    have h1 : dist w z ≤ 1 / 16 := Metric.mem_closedBall.mp hw
    have h2 : dist z c ≤ 5 / 4 := Metric.mem_closedBall.mp hz
    exact Metric.mem_closedBall.mpr ((dist_triangle w z c).trans (by linarith))
  have hz_mem : z ∈ Metric.ball c (43 / 32) := Metric.closedBall_subset_ball (by norm_num) hz
  have hDCC : DiffContOnCl ℂ g (Metric.ball z (1 / 16)) := by
    refine DifferentiableOn.diffContOnCl (fun w hw => ?_)
    have hw' : w ∈ Metric.ball c (43 / 32) :=
      Metric.closedBall_subset_ball (by norm_num) (hz_ball_sub (Metric.closure_ball_subset_closedBall hw))
    exact (hg_deriv w hw').differentiableAt.differentiableWithinAt
  have hderiv := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := z) (R := 1 / 16)
    (C := 84 * A) (by norm_num) hDCC (fun w hw => hg_bound w (hz_ball_sub (Metric.sphere_subset_closedBall hw)))
  rw [(hg_deriv z hz_mem).deriv] at hderiv
  calc
    ‖deriv F z / F z‖ ≤ (84 * A) / (1 / 16) := hderiv
    _ = 1344 * A := by ring

/-! ### Section 3: Riesz inverse Mellin pole evaluation and vertical contour shift -/

private lemma norm_one_div_mul_add_one_le_three_quarters {s : ℂ} (hs : 3 / 4 ≤ s.re) :
    ‖1 / (s * (s + 1))‖ ≤ 2 / (1 + s.im ^ 2) := by
  have ha : 3 / 4 ≤ ‖s‖ := hs.trans (Complex.re_le_norm s)
  have hb : 7 / 4 ≤ ‖s + 1‖ := by
    have h := Complex.re_le_norm (s + 1); simp at h; linarith
  have hai : |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
  have hbi : |s.im| ≤ ‖s + 1‖ := by simpa using Complex.abs_im_le_norm (s + 1)
  have hp : 1 ≤ ‖s‖ * ‖s + 1‖ := by nlinarith
  have hpi : s.im ^ 2 ≤ ‖s‖ * ‖s + 1‖ := by
    simpa only [← sq, sq_abs] using mul_le_mul hai hbi (abs_nonneg _) (norm_nonneg _)
  rw [norm_div, norm_one, norm_mul]
  apply (div_le_div_iff₀ (by positivity : 0 < ‖s‖ * ‖s + 1‖) (by positivity : 0 < 1 + s.im ^ 2)).mpr
  nlinarith

/-- Residue-free evaluation of the `s = 1` pole contribution in the Riesz inverse Mellin
transform via partial fractions `1 / ((s - 1) s (s + 1)) = (1/2) (1/((s-1) s) - 1/(s (s+1)))`. -/
theorem mellinInv_pole_term {x : ℝ} (hx : 1 ≤ x) :
    mellinInv 2 (fun s : ℂ => (1 / (s - 1)) / (s * (s + 1))) (1 / x) =
      ((x / 2 - 1 + 1 / (2 * x) : ℝ) : ℂ) := by
  have hx0 : 0 < x := by linarith
  have hy : 0 < 1 / x := one_div_pos.mpr hx0
  have hint2 : Integrable (fun t : ℝ =>
      ((1 / x : ℝ) : ℂ) ^ (-((2 : ℂ) + t * I)) * (1 / (((2 : ℂ) + t * I) * ((2 : ℂ) + t * I + 1)))) := by
    have hline2 : Continuous (fun t : ℝ => (2 : ℂ) + (t : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hcont : Continuous (fun t : ℝ =>
        ((1 / x : ℝ) : ℂ) ^ (-((2 : ℂ) + t * I)) * (1 / (((2 : ℂ) + t * I) * ((2 : ℂ) + t * I + 1)))) := by
      have hz (t : ℝ) : (2 : ℂ) + t * I ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this
      have hz1 (t : ℝ) : (2 : ℂ) + t * I + 1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
      have hc1 : Continuous (fun t : ℝ => ((1 / x : ℝ) : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * I))) :=
        Continuous.const_cpow hline2.neg (.inl (Complex.ofReal_ne_zero.mpr hy.ne'))
      have hc2 : Continuous (fun t : ℝ => (1 : ℂ) / (((2 : ℂ) + (t : ℂ) * I) * ((2 : ℂ) + (t : ℂ) * I + 1))) := by
        simp_rw [one_div]
        exact (hline2.mul (hline2.add continuous_const)).inv₀ (fun t => mul_ne_zero (hz t) (hz1 t))
      exact hc1.mul hc2
    refine (integrable_norm_iff hcont.aestronglyMeasurable).mp ?_
    have heq : (fun t : ℝ => ‖((1 / x : ℝ) : ℂ) ^ (-((2 : ℂ) + t * I)) *
        (1 / (((2 : ℂ) + t * I) * ((2 : ℂ) + t * I + 1)))‖) =
        fun t : ℝ => (1 / x) ^ (-(2 : ℝ)) * ‖1 / (((2 : ℂ) + t * I) * ((2 : ℂ) + t * I + 1))‖ := by
      ext t; rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy]; simp
    rw [heq]
    exact (verticalIntegrable_one_div_mul_add_one (σ := 2) (by norm_num)).norm.const_mul _
  have hint1 : Integrable (fun t : ℝ =>
      ((1 / x : ℝ) : ℂ) ^ (-((2 : ℂ) + t * I)) * (1 / ((((2 : ℂ) + t * I) - 1) * ((2 : ℂ) + t * I)))) := by
    have hshift : (fun t : ℝ =>
        ((1 / x : ℝ) : ℂ) ^ (-((2 : ℂ) + t * I)) * (1 / ((((2 : ℂ) + t * I) - 1) * ((2 : ℂ) + t * I)))) =
        fun t : ℝ => (x : ℂ) * (((1 / x : ℝ) : ℂ) ^ (-((1 : ℂ) + t * I)) *
          (1 / (((1 : ℂ) + t * I) * ((1 : ℂ) + t * I + 1)))) := by
      ext t
      have hcp : ((1 / x : ℝ) : ℂ) ^ (-((2 : ℂ) + t * I)) =
          (x : ℂ) * ((1 / x : ℝ) : ℂ) ^ (-((1 : ℂ) + t * I)) := by
        have hne : ((1 / x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
        have h1 : (-((2 : ℂ) + t * I)) = (-1 : ℂ) + (-((1 : ℂ) + t * I)) := by ring
        rw [h1, Complex.cpow_add _ _ hne, Complex.cpow_neg_one]
        simp
      rw [hcp]
      have h21 : (2 : ℂ) + t * I - 1 = (1 : ℂ) + t * I := by ring
      have h22 : (2 : ℂ) + t * I = (1 : ℂ) + t * I + 1 := by ring
      rw [h21, h22]
      ring
    rw [hshift]
    have hline1 : Continuous (fun t : ℝ => (1 : ℂ) + (t : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hcont : Continuous (fun t : ℝ =>
        ((1 / x : ℝ) : ℂ) ^ (-((1 : ℂ) + t * I)) * (1 / (((1 : ℂ) + t * I) * ((1 : ℂ) + t * I + 1)))) := by
      have hz (t : ℝ) : (1 : ℂ) + t * I ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this
      have hz1 (t : ℝ) : (1 : ℂ) + t * I + 1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this
      have hc1 : Continuous (fun t : ℝ => ((1 / x : ℝ) : ℂ) ^ (-((1 : ℂ) + (t : ℂ) * I))) :=
        Continuous.const_cpow hline1.neg (.inl (Complex.ofReal_ne_zero.mpr hy.ne'))
      have hc2 : Continuous (fun t : ℝ => (1 : ℂ) / (((1 : ℂ) + (t : ℂ) * I) * ((1 : ℂ) + (t : ℂ) * I + 1))) := by
        simp_rw [one_div]
        exact (hline1.mul (hline1.add continuous_const)).inv₀ (fun t => mul_ne_zero (hz t) (hz1 t))
      exact hc1.mul hc2
    refine Integrable.const_mul ((integrable_norm_iff hcont.aestronglyMeasurable).mp ?_) _
    have heq : (fun t : ℝ => ‖((1 / x : ℝ) : ℂ) ^ (-((1 : ℂ) + t * I)) *
        (1 / (((1 : ℂ) + t * I) * ((1 : ℂ) + t * I + 1)))‖) =
        fun t : ℝ => (1 / x) ^ (-(1 : ℝ)) * ‖1 / (((1 : ℂ) + t * I) * ((1 : ℂ) + t * I + 1))‖ := by
      ext t; rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy]; simp
    rw [heq]
    exact (verticalIntegrable_one_div_mul_add_one (σ := 1) (by norm_num)).norm.const_mul _
  have hpf : ∀ t : ℝ,
      ((1 / x : ℝ) : ℂ) ^ (-((2 : ℂ) + t * I)) * ((1 / (((2 : ℂ) + t * I) - 1)) / (((2 : ℂ) + t * I) * ((2 : ℂ) + t * I + 1))) =
      (1 / 2 : ℂ) * (((1 / x : ℝ) : ℂ) ^ (-((2 : ℂ) + t * I)) * (1 / ((((2 : ℂ) + t * I) - 1) * ((2 : ℂ) + t * I))) -
        ((1 / x : ℝ) : ℂ) ^ (-((2 : ℂ) + t * I)) * (1 / (((2 : ℂ) + t * I) * ((2 : ℂ) + t * I + 1)))) := by
    intro t
    set s : ℂ := (2 : ℂ) + t * I
    have hs1 : s - 1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp [s] at this; norm_num at this
    have hs0 : s ≠ 0 := by intro h; have := congrArg Complex.re h; simp [s] at this
    have hs2 : s + 1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp [s] at this; linarith
    have halg : (1 / (s - 1)) / (s * (s + 1)) = (1 / 2) * (1 / ((s - 1) * s) - 1 / (s * (s + 1))) := by
      field_simp [hs1, hs0, hs2]; ring
    rw [halg]; ring
  have hmi1 : mellinInv 2 (fun s : ℂ => 1 / ((s - 1) * s)) (1 / x) = (x : ℂ) * (1 - 1 / (x : ℂ)) := by
    have hm1 := mellinInv_rieszMeanKernel (σ := 1) (x := 1 / x) le_rfl hy
    have hrk : rieszMeanKernel (1 / x) = 1 - 1 / (x : ℂ) := by
      rw [rieszMeanKernel, Set.indicator_of_mem (show 1 / x ∈ Set.Ioc (0 : ℝ) 1 from ⟨hy, (div_le_one hx0).mpr hx⟩)]
      simp
    rw [hrk] at hm1
    rw [← hm1]
    simp only [mellinInv, smul_eq_mul, Complex.real_smul, Complex.ofReal_ofNat, Complex.ofReal_one]
    rw [mul_left_comm (x : ℂ) ((1 / (2 * Real.pi) : ℝ) : ℂ)]
    congr 1
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with t
    have hcp : ((1 / x : ℝ) : ℂ) ^ (-((2 : ℂ) + t * I)) =
        (x : ℂ) * ((1 / x : ℝ) : ℂ) ^ (-((1 : ℂ) + t * I)) := by
      have hne : ((1 / x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
      have h1 : (-((2 : ℂ) + t * I)) = (-1 : ℂ) + (-((1 : ℂ) + t * I)) := by ring
      rw [h1, Complex.cpow_add _ _ hne, Complex.cpow_neg_one]
      simp
    rw [hcp]
    have h21 : (2 : ℂ) + t * I - 1 = (1 : ℂ) + t * I := by ring
    have h22 : (2 : ℂ) + t * I = (1 : ℂ) + t * I + 1 := by ring
    rw [h21, h22]
    ring
  have hmi2 : mellinInv 2 (fun s : ℂ => 1 / (s * (s + 1))) (1 / x) = 1 - 1 / (x : ℂ) := by
    rw [mellinInv_rieszMeanKernel (σ := 2) (x := 1 / x) (by norm_num) hy, rieszMeanKernel,
      Set.indicator_of_mem (show 1 / x ∈ Set.Ioc (0 : ℝ) 1 from ⟨hy, (div_le_one hx0).mpr hx⟩)]
    simp
  have hsplit : mellinInv 2 (fun s : ℂ => (1 / (s - 1)) / (s * (s + 1))) (1 / x) =
      (1 / 2 : ℂ) * (mellinInv 2 (fun s : ℂ => 1 / ((s - 1) * s)) (1 / x) -
        mellinInv 2 (fun s : ℂ => 1 / (s * (s + 1))) (1 / x)) := by
    simp only [mellinInv, smul_eq_mul, Complex.real_smul, Complex.ofReal_ofNat]
    simp_rw [hpf]
    rw [integral_const_mul, integral_sub hint1 hint2]
    ring
  rw [hsplit, hmi1, hmi2]
  push_cast
  have hxne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
  field_simp [hxne]
  ring

private lemma log_one_add_le_two_sqrt (u : ℝ) (hu : 0 ≤ u) :
    Real.log (1 + u) ≤ 2 * (1 + Real.sqrt u) := by
  have h1 : Real.log (1 + u) = 2 * Real.log (Real.sqrt (1 + u)) := by
    rw [Real.log_sqrt (by linarith)]; ring
  have h2 : Real.log (Real.sqrt (1 + u)) ≤ Real.sqrt (1 + u) :=
    (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith))).trans (by linarith)
  have h3 : Real.sqrt (1 + u) ≤ 1 + Real.sqrt u := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt hu, Real.sqrt_nonneg u]
  linarith

private lemma integrable_log_div_one_add_sq :
    Integrable (fun t : ℝ => (1 + Real.log (1 + |t|)) / (1 + t ^ 2)) ∧
    ∫ t : ℝ, (1 + Real.log (1 + |t|)) / (1 + t ^ 2) ≤ 25 := by
  have hdom : ∀ t : ℝ, (1 + Real.log (1 + |t|)) / (1 + t ^ 2) ≤
      3 / (1 + t ^ 2) + 2 * (if |t| ≤ 1 then (1 : ℝ) else |t| ^ (-(3 / 2 : ℝ))) := by
    intro t
    have hlog := log_one_add_le_two_sqrt |t| (abs_nonneg t)
    have hden : 0 < 1 + t ^ 2 := by positivity
    have hsqrt : Real.sqrt |t| / (1 + t ^ 2) ≤ if |t| ≤ 1 then (1 : ℝ) else |t| ^ (-(3 / 2 : ℝ)) := by
      split_ifs with ht
      · rw [div_le_one hden]
        have hs1 : Real.sqrt |t| ≤ 1 := by
          rw [Real.sqrt_le_one]; exact ht
        nlinarith [sq_nonneg t]
      · push Not at ht
        have ht0 : 0 < |t| := by linarith
        calc
          Real.sqrt |t| / (1 + t ^ 2) ≤ Real.sqrt |t| / (|t| ^ 2) := by
            apply div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity)
            rw [sq_abs]; linarith
          _ = |t| ^ (1 / 2 : ℝ) / |t| ^ (2 : ℝ) := by
            rw [Real.sqrt_eq_rpow, Real.rpow_two]
          _ = |t| ^ (-(3 / 2 : ℝ)) := by
            rw [← Real.rpow_sub ht0]; norm_num
    have hsplit : (1 + Real.log (1 + |t|)) / (1 + t ^ 2) ≤
        3 / (1 + t ^ 2) + 2 * (Real.sqrt |t| / (1 + t ^ 2)) := by
      rw [← mul_div_assoc, ← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hden.le
    linarith
  have hint_tail : Integrable (fun t : ℝ => if |t| ≤ 1 then (1 : ℝ) else |t| ^ (-(3 / 2 : ℝ))) := by
    have h1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Icc (-1) 1) := integrableOn_const (by simp)
    have h2 : IntegrableOn (fun t : ℝ => t ^ (-(3 / 2 : ℝ))) (Set.Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
    have h3 : IntegrableOn (fun t : ℝ => (-t) ^ (-(3 / 2 : ℝ))) (Set.Iio (-1)) := by
      rw [← integrable_indicator_iff measurableSet_Iio]
      have h2' : Integrable ((Set.Ioi (1 : ℝ)).indicator (fun t : ℝ => t ^ (-(3 / 2 : ℝ)))) :=
        (integrable_indicator_iff measurableSet_Ioi).mpr h2
      have hneg := h2'.comp_neg
      convert hneg using 1
      ext t
      by_cases ht : t < -1
      · simp [Set.indicator, ht, (by linarith : 1 < -t)]
      · simp [Set.indicator, ht, (by linarith : ¬(1 < -t))]
    have hcov : (Set.univ : Set ℝ) = Set.Icc (-1) 1 ∪ (Set.Ioi 1 ∪ Set.Iio (-1)) := by
      ext t; simp only [Set.mem_univ, Set.mem_union, Set.mem_Icc, Set.mem_Ioi, Set.mem_Iio, true_iff]
      by_cases h1' : t ≤ 1
      · by_cases h2' : -1 ≤ t
        · exact Or.inl ⟨h2', h1'⟩
        · exact Or.inr (Or.inr (lt_of_not_ge h2'))
      · exact Or.inr (Or.inl (lt_of_not_ge h1'))
    rw [← integrableOn_univ, hcov]
    refine IntegrableOn.union ?_ (IntegrableOn.union ?_ ?_)
    · refine h1.congr_fun (fun t ht => ?_) measurableSet_Icc
      simp [abs_le.mpr ht]
    · refine h2.congr_fun (fun t ht => ?_) measurableSet_Ioi
      have ht' : 1 < t := Set.mem_Ioi.mp ht
      dsimp only
      rw [ite_eq_right (by rw [abs_of_pos (by linarith)]; linarith), abs_of_pos (by linarith)]
    · refine h3.congr_fun (fun t ht => ?_) measurableSet_Iio
      have ht' : t < -1 := Set.mem_Iio.mp ht
      dsimp only
      rw [ite_eq_right (by rw [abs_of_neg (by linarith)]; linarith), abs_of_neg (by linarith)]
  have hint_three : Integrable (fun t : ℝ => (3 : ℝ) / (1 + t ^ 2)) := by
    simpa [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul (3 : ℝ)
  have hint_dom : Integrable (fun t : ℝ =>
      3 / (1 + t ^ 2) + 2 * (if |t| ≤ 1 then (1 : ℝ) else |t| ^ (-(3 / 2 : ℝ)))) :=
    hint_three.add (hint_tail.const_mul 2)
  have hcont : Continuous (fun t : ℝ => (1 + Real.log (1 + |t|)) / (1 + t ^ 2)) := by
    apply Continuous.div _ (continuous_const.add (continuous_pow 2))
      (fun t => ne_of_gt (show (0 : ℝ) < 1 + t ^ 2 by positivity))
    exact continuous_const.add (Continuous.log (continuous_const.add continuous_abs)
      (fun t => ne_of_gt (by linarith [abs_nonneg t])))
  have hint : Integrable (fun t : ℝ => (1 + Real.log (1 + |t|)) / (1 + t ^ 2)) := by
    refine hint_dom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg
      (by linarith [Real.log_nonneg (by linarith [abs_nonneg t] : (1 : ℝ) ≤ 1 + |t|)]) (by positivity))]
    exact hdom t
  refine ⟨hint, ?_⟩
  have hle_int := integral_mono hint hint_dom hdom
  have hint_sq : ∫ t : ℝ, 3 / (1 + t ^ 2) = 3 * Real.pi := by
    simp_rw [div_eq_mul_inv]
    rw [integral_const_mul, integral_univ_inv_one_add_sq]
  have hint_tail_val : ∫ t : ℝ, (if |t| ≤ 1 then (1 : ℝ) else |t| ^ (-(3 / 2 : ℝ))) ≤ 6 := by
    have hsplit_u : ∫ t : ℝ, (if |t| ≤ 1 then (1 : ℝ) else |t| ^ (-(3 / 2 : ℝ))) =
        (∫ t in Set.Icc (-1 : ℝ) 1, (1 : ℝ)) +
        ((∫ t in Set.Ioi (1 : ℝ), t ^ (-(3 / 2 : ℝ))) +
          ∫ t in Set.Iio (-1 : ℝ), (-t) ^ (-(3 / 2 : ℝ))) := by
      have hcov : (Set.univ : Set ℝ) = Set.Icc (-1) 1 ∪ (Set.Ioi 1 ∪ Set.Iio (-1)) := by
        ext t; simp only [Set.mem_univ, Set.mem_union, Set.mem_Icc, Set.mem_Ioi, Set.mem_Iio, true_iff]
        by_cases h1' : t ≤ 1
        · by_cases h2' : -1 ≤ t
          · exact Or.inl ⟨h2', h1'⟩
          · exact Or.inr (Or.inr (lt_of_not_ge h2'))
        · exact Or.inr (Or.inl (lt_of_not_ge h1'))
      rw [← setIntegral_univ, hcov]
      have hd1 : Disjoint (Set.Icc (-1 : ℝ) 1) (Set.Ioi 1 ∪ Set.Iio (-1)) := by
        rw [Set.disjoint_left]; intro t ht h; rcases h with h | h <;> linarith [ht.1, ht.2, Set.mem_Ioi.mp h, Set.mem_Iio.mp h]
      have hd2 : Disjoint (Set.Ioi (1 : ℝ)) (Set.Iio (-1)) := by
        rw [Set.disjoint_left]; intro t h1 h2; linarith [Set.mem_Ioi.mp h1, Set.mem_Iio.mp h2]
      rw [setIntegral_union hd1 (measurableSet_Ioi.union measurableSet_Iio)
          (hint_tail.integrableOn) (hint_tail.integrableOn),
        setIntegral_union hd2 measurableSet_Iio (hint_tail.integrableOn) (hint_tail.integrableOn)]
      congr 1
      · apply setIntegral_congr_fun measurableSet_Icc; intro t ht; simp [abs_le.mpr ht]
      · congr 1
        · apply setIntegral_congr_fun measurableSet_Ioi; intro t ht
          have ht' : 1 < t := Set.mem_Ioi.mp ht
          dsimp only
          rw [ite_eq_right (by rw [abs_of_pos (by linarith)]; linarith), abs_of_pos (by linarith)]
        · apply setIntegral_congr_fun measurableSet_Iio; intro t ht
          have ht' : t < -1 := Set.mem_Iio.mp ht
          dsimp only
          rw [ite_eq_right (by rw [abs_of_neg (by linarith)]; linarith), abs_of_neg (by linarith)]
    rw [hsplit_u]
    have hv1 : ∫ t in Set.Icc (-1 : ℝ) 1, (1 : ℝ) = 2 := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Icc]
      norm_num
    have hv2 : ∫ t in Set.Ioi (1 : ℝ), t ^ (-(3 / 2 : ℝ)) = 2 := by
      rw [integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
      norm_num
    have hv3 : ∫ t in Set.Iio (-1 : ℝ), (-t) ^ (-(3 / 2 : ℝ)) = 2 := by
      have hneg : ∫ t in Set.Iio (-1 : ℝ), (-t) ^ (-(3 / 2 : ℝ)) =
          ∫ t in Set.Ioi (1 : ℝ), t ^ (-(3 / 2 : ℝ)) := by
        rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
          ← MeasureTheory.integral_neg_eq_self]
        congr 1; ext t
        by_cases ht : 1 < t
        · simp [Set.indicator, ht, (by linarith : -t < -1)]
        · simp [Set.indicator, ht, (by linarith : ¬(-t < -1))]
      rw [hneg, hv2]
    linarith
  have hpi : Real.pi < 4 := Real.pi_lt_four
  rw [integral_add (by simpa [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul (3 : ℝ))
    (hint_tail.const_mul 2), integral_const_mul, hint_sq] at hle_int
  linarith

/-- **Vertical contour shift** from `Re s = 2` to `Re s = 3/4` for any function `G` holomorphic
on `Re s > 1/2` with logarithmic growth `‖G s‖ ≤ K (1 + log (1 + |Im s|))` in `3/4 ≤ Re s ≤ 2`:
`‖mellinInv 2 (fun s => G s / (s * (s + 1))) (1 / x)‖ ≤ 10 * K * x ^ (3 / 4)`. -/
theorem norm_mellinInv_shift_le {G : ℂ → ℂ} {K x : ℝ}
    (hK : 0 ≤ K) (hx : 1 ≤ x)
    (hG_diff : DifferentiableOn ℂ G {s : ℂ | 1 / 2 < s.re})
    (hG_bound : ∀ s : ℂ, 3 / 4 ≤ s.re → s.re ≤ 2 → ‖G s‖ ≤ K * (1 + Real.log (1 + |s.im|))) :
    ‖mellinInv 2 (fun s => G s / (s * (s + 1))) (1 / x)‖ ≤ 10 * K * x ^ (3 / 4 : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hy : 0 < 1 / x := one_div_pos.mpr hx0
  let Φ : ℂ → ℂ := fun s => ((1 / x : ℝ) : ℂ) ^ (-s) * (G s / (s * (s + 1)))
  have hΦ_diff : DifferentiableOn ℂ Φ {s : ℂ | 1 / 2 < s.re} := by
    intro s hs
    have hsre : 1 / 2 < s.re := hs
    have hs0 : s ≠ 0 := by intro h; simp [h] at hsre; linarith
    have hs1 : s + 1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
    have h1 : DifferentiableAt ℂ (fun z : ℂ => ((1 / x : ℝ) : ℂ) ^ (-z)) s :=
      (differentiableAt_id.neg).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hy.ne'))
    have h2 : DifferentiableWithinAt ℂ G {z : ℂ | 1 / 2 < z.re} s := hG_diff s hs
    have h3 : DifferentiableAt ℂ (fun z : ℂ => z * (z + 1)) s :=
      differentiableAt_id.mul (differentiableAt_id.add (differentiableAt_const 1))
    exact h1.differentiableWithinAt.mul (h2.div h3.differentiableWithinAt (mul_ne_zero hs0 hs1))
  have hΦ_bound : ∀ s : ℂ, 3 / 4 ≤ s.re → s.re ≤ 2 →
      ‖Φ s‖ ≤ x ^ s.re * (2 * K * ((1 + Real.log (1 + |s.im|)) / (1 + s.im ^ 2))) := by
    intro s hs1 hs2
    have hcp : ‖((1 / x : ℝ) : ℂ) ^ (-s)‖ = x ^ s.re := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy, Complex.neg_re, one_div, Real.inv_rpow hx0.le,
        Real.rpow_neg hx0.le, inv_inv]
    have hnorm : ‖Φ s‖ = x ^ s.re * (‖G s‖ * ‖1 / (s * (s + 1))‖) := by
      simp only [Φ, norm_mul, norm_div, norm_one, hcp]
      ring
    rw [hnorm]
    have hG := hG_bound s hs1 hs2
    have hd := norm_one_div_mul_add_one_le_three_quarters hs1
    have hmul : ‖G s‖ * ‖1 / (s * (s + 1))‖ ≤
        (K * (1 + Real.log (1 + |s.im|))) * (2 / (1 + s.im ^ 2)) :=
      mul_le_mul hG hd (norm_nonneg _)
        (mul_nonneg hK (by linarith [Real.log_nonneg (by linarith [abs_nonneg s.im] : (1 : ℝ) ≤ 1 + |s.im|)]))
    calc
      x ^ s.re * (‖G s‖ * ‖1 / (s * (s + 1))‖)
          ≤ x ^ s.re * ((K * (1 + Real.log (1 + |s.im|))) * (2 / (1 + s.im ^ 2))) :=
        mul_le_mul_of_nonneg_left hmul (Real.rpow_nonneg hx0.le _)
      _ = x ^ s.re * (2 * K * ((1 + Real.log (1 + |s.im|)) / (1 + s.im ^ 2))) := by ring
  have hΦ_int : ∀ σ : ℝ, 3 / 4 ≤ σ → σ ≤ 2 → Integrable (fun t : ℝ => Φ (σ + t * I)) := by
    intro σ hσ1 hσ2
    have hmap : Continuous (fun t : ℝ => (σ : ℂ) + (t : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hcont : Continuous (fun t : ℝ => Φ (σ + t * I)) :=
      hΦ_diff.continuousOn.comp_continuous hmap (fun t => by simp; linarith)
    refine (integrable_log_div_one_add_sq.1.const_mul (x ^ σ * (2 * K))).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    have hb := hΦ_bound ((σ : ℂ) + t * I) (by simpa using hσ1) (by simpa using hσ2)
    simpa [mul_assoc] using hb
  have hrect : ∀ T : ℝ, 1 ≤ T →
      ((∫ t in (-T)..T, Φ ((2 : ℂ) + (t : ℂ) * I)) - (∫ t in (-T)..T, Φ ((3 / 4 : ℂ) + (t : ℂ) * I))) =
      I * ((∫ u in (3 / 4 : ℝ)..2, Φ ((u : ℂ) + (-((T : ℂ)) * I))) - (∫ u in (3 / 4 : ℝ)..2, Φ ((u : ℂ) + (T : ℂ) * I))) := by
    intro T hT
    have hopen : IsOpen {s : ℂ | 1 / 2 < s.re} := isOpen_lt continuous_const continuous_re
    let z : ℂ := (3 / 4 : ℝ) + (-T : ℝ) * I
    let w : ℂ := (2 : ℝ) + (T : ℝ) * I
    have hsub : Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im ⊆ {s : ℂ | 1 / 2 < s.re} := by
      intro s hs
      have hre : s.re ∈ Set.uIcc (3 / 4 : ℝ) 2 := by simpa [z, w, Complex.reProdIm] using hs.1
      rw [Set.uIcc_of_le (by norm_num : (3 / 4 : ℝ) ≤ 2)] at hre
      show 1 / 2 < s.re; linarith [hre.1]
    have hcont : ContinuousOn Φ (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im) :=
      hΦ_diff.continuousOn.mono hsub
    have hdiff : ∀ s ∈ Set.Ioo (min z.re w.re) (max z.re w.re) ×ℂ Set.Ioo (min z.im w.im) (max z.im w.im) \ ∅,
        DifferentiableAt ℂ Φ s := by
      intro s hs
      have hmem : s ∈ {s : ℂ | 1 / 2 < s.re} := by
        have hre := hs.1.1
        simp only [z, w, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_zero, add_zero, min_eq_left (by norm_num : (3 / 4 : ℝ) ≤ 2),
          max_eq_right (by norm_num : (3 / 4 : ℝ) ≤ 2)] at hre
        show 1 / 2 < s.re; linarith [hre.1]
      exact (hΦ_diff s hmem).differentiableAt (hopen.mem_nhds hmem)
    have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
      Φ z w ∅ Set.countable_empty hcont hdiff
    simp only [z, w, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_zero, add_zero, add_im, mul_im, zero_add, smul_eq_mul] at hcauchy
    push_cast at hcauchy
    have hI_eq : ∀ a b c d : ℂ, ((a - b) + I * c) - I * d = 0 → c - d = I * (a - b) := by
      intro a b c d h
      have h' : (-I) * (((a - b) + I * c) - I * d) = 0 := by rw [h, mul_zero]
      have hI1 : I * I + 1 = 0 := by rw [Complex.I_mul_I]; ring
      linear_combination h' + (c - d) * hI1
    exact hI_eq _ _ _ _ hcauchy
  have hhoriz_le : ∀ (sgn T : ℝ), |sgn| = 1 → 1 ≤ T →
      ‖∫ u in (3 / 4 : ℝ)..2, Φ (u + (sgn * T) * I)‖ ≤
      (5 / 4 : ℝ) * (x ^ (2 : ℝ) * (2 * K * ((3 + 2 * Real.sqrt T) / (1 + T ^ 2)))) := by
    intro sgn T hsgn hT
    have hT0 : 0 < T := by linarith
    have habs : |sgn * T| = T := by rw [abs_mul, hsgn, one_mul, abs_of_pos hT0]
    have hconst : ∀ u ∈ Set.uIoc (3 / 4 : ℝ) 2,
        ‖Φ ((u : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖ ≤
        x ^ (2 : ℝ) * (2 * K * ((3 + 2 * Real.sqrt T) / (1 + T ^ 2))) := by
      intro u hu
      rw [Set.uIoc_of_le (by norm_num : (3 / 4 : ℝ) ≤ 2)] at hu
      have hb := hΦ_bound ((u : ℂ) + ((sgn * T : ℝ) : ℂ) * I) (by simp; linarith [hu.1]) (by simp; linarith [hu.2])
      have hxle : x ^ u ≤ x ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx hu.2
      have hlog := log_one_add_le_two_sqrt T hT0.le
      have him : ((u : ℂ) + ((sgn * T : ℝ) : ℂ) * I).im = sgn * T := by simp
      have hre : ((u : ℂ) + ((sgn * T : ℝ) : ℂ) * I).re = u := by simp
      rw [him, hre, habs] at hb
      have hsq : (sgn * T) ^ 2 = T ^ 2 := by rw [← sq_abs, habs]
      rw [hsq] at hb
      refine hb.trans ?_
      have hfrac : (1 + Real.log (1 + T)) / (1 + T ^ 2) ≤ (3 + 2 * Real.sqrt T) / (1 + T ^ 2) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      have h2K : 2 * K * ((1 + Real.log (1 + T)) / (1 + T ^ 2)) ≤
          2 * K * ((3 + 2 * Real.sqrt T) / (1 + T ^ 2)) :=
        mul_le_mul_of_nonneg_left hfrac (by positivity)
      have hlog_nn : 0 ≤ Real.log (1 + T) := Real.log_nonneg (by linarith)
      exact mul_le_mul hxle h2K (mul_nonneg (by positivity) (div_nonneg (by linarith) (by positivity)))
        (Real.rpow_nonneg hx0.le 2)
    calc
      ‖∫ u in (3 / 4 : ℝ)..2, Φ (u + (sgn * T) * I)‖
          ≤ (x ^ (2 : ℝ) * (2 * K * ((3 + 2 * Real.sqrt T) / (1 + T ^ 2)))) * |2 - (3 / 4 : ℝ)| :=
        intervalIntegral.norm_integral_le_of_norm_le_const (fun u hu => by simpa using hconst u hu)
      _ = (5 / 4 : ℝ) * (x ^ (2 : ℝ) * (2 * K * ((3 + 2 * Real.sqrt T) / (1 + T ^ 2)))) := by
        norm_num; ring
  have hhoriz : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto (fun T : ℝ => ∫ u in (3 / 4 : ℝ)..2, Φ (u + (sgn * T) * I)) atTop (𝓝 0) := by
    intro sgn hsgn
    refine squeeze_zero_norm'
      (a := fun T : ℝ => (5 / 4 : ℝ) * (x ^ (2 : ℝ) * (2 * K * ((3 + 2 * Real.sqrt T) / (1 + T ^ 2))))) ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
      exact hhoriz_le sgn T hsgn hT
    · have h1 : Tendsto (fun T : ℝ => (3 : ℝ) / (1 + T ^ 2)) atTop (𝓝 0) := by
        refine tendsto_const_nhds.div_atTop ?_
        exact tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop (by norm_num))
      have h2 : Tendsto (fun T : ℝ => 2 * Real.sqrt T / (1 + T ^ 2)) atTop (𝓝 0) := by
        refine squeeze_zero_norm' (a := fun T : ℝ => 2 / T) ?_ (tendsto_const_nhds.div_atTop tendsto_id)
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hsqrt : Real.sqrt T ≤ T := by
          rw [Real.sqrt_le_iff]; exact ⟨by linarith, by nlinarith⟩
        rw [div_le_div_iff₀ (by positivity) (by linarith)]
        nlinarith
      have h3 : Tendsto (fun T : ℝ => (3 + 2 * Real.sqrt T) / (1 + T ^ 2)) atTop (𝓝 0) := by
        simpa [add_div] using h1.add h2
      simpa using (h3.const_mul (2 * K)).const_mul (x ^ (2 : ℝ)) |>.const_mul (5 / 4 : ℝ)
  have hshift_eq : (∫ t : ℝ, Φ ((2 : ℂ) + (t : ℂ) * I)) = ∫ t : ℝ, Φ ((3 / 4 : ℂ) + (t : ℂ) * I) := by
    have hΦ_int_2 : Integrable (fun t : ℝ => Φ ((2 : ℂ) + (t : ℂ) * I)) := by
      simpa using hΦ_int 2 (by norm_num) le_rfl
    have hΦ_int_34 : Integrable (fun t : ℝ => Φ ((3 / 4 : ℂ) + (t : ℂ) * I)) := by
      have hcast : ((3 / 4 : ℝ) : ℂ) = (3 / 4 : ℂ) := by push_cast; rfl
      simpa [hcast] using hΦ_int (3 / 4) le_rfl (by norm_num)
    have hL : Tendsto (fun T : ℝ => (∫ t in (-T)..T, Φ ((2 : ℂ) + (t : ℂ) * I)) - (∫ t in (-T)..T, Φ ((3 / 4 : ℂ) + (t : ℂ) * I)))
        atTop (𝓝 ((∫ t : ℝ, Φ ((2 : ℂ) + (t : ℂ) * I)) - (∫ t : ℝ, Φ ((3 / 4 : ℂ) + (t : ℂ) * I)))) :=
      (intervalIntegral_tendsto_integral hΦ_int_2 tendsto_neg_atTop_atBot tendsto_id).sub
        (intervalIntegral_tendsto_integral hΦ_int_34 tendsto_neg_atTop_atBot tendsto_id)
    have hR : Tendsto (fun T : ℝ => I * ((∫ u in (3 / 4 : ℝ)..2, Φ ((u : ℂ) + (-((T : ℂ)) * I))) -
        (∫ u in (3 / 4 : ℝ)..2, Φ ((u : ℂ) + (T : ℂ) * I)))) atTop (𝓝 0) := by
      have hbot := hhoriz (-1) (by norm_num)
      have htop := hhoriz 1 (by norm_num)
      have he1 : (fun T : ℝ => ∫ u in (3 / 4 : ℝ)..2, Φ ((u : ℂ) + ((-1 : ℝ) : ℂ) * (T : ℂ) * I)) =
          fun T : ℝ => ∫ u in (3 / 4 : ℝ)..2, Φ ((u : ℂ) + (-((T : ℂ)) * I)) := by ext T; simp
      have he2 : (fun T : ℝ => ∫ u in (3 / 4 : ℝ)..2, Φ ((u : ℂ) + ((1 : ℝ) : ℂ) * (T : ℂ) * I)) =
          fun T : ℝ => ∫ u in (3 / 4 : ℝ)..2, Φ ((u : ℂ) + (T : ℂ) * I) := by ext T; simp
      rw [he1] at hbot; rw [he2] at htop
      simpa using (hbot.sub htop).const_mul I
    have hev : (fun T : ℝ => (∫ t in (-T)..T, Φ ((2 : ℂ) + (t : ℂ) * I)) - (∫ t in (-T)..T, Φ ((3 / 4 : ℂ) + (t : ℂ) * I))) =ᶠ[atTop]
        (fun T : ℝ => I * ((∫ u in (3 / 4 : ℝ)..2, Φ ((u : ℂ) + (-((T : ℂ)) * I))) -
          (∫ u in (3 / 4 : ℝ)..2, Φ ((u : ℂ) + (T : ℂ) * I)))) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
      exact hrect T hT
    exact sub_eq_zero.mp (tendsto_nhds_unique hL (hR.congr' hev.symm))
  have hm_eq : mellinInv 2 (fun s => G s / (s * (s + 1))) (1 / x) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, Φ (3 / 4 + t * I) := by
    simp only [mellinInv, smul_eq_mul, Complex.real_smul, Complex.ofReal_ofNat, ← hshift_eq, Φ]
  rw [hm_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hint_bound : ‖∫ t : ℝ, Φ (3 / 4 + t * I)‖ ≤ x ^ (3 / 4 : ℝ) * (2 * K) * 25 := by
    calc
      ‖∫ t : ℝ, Φ (3 / 4 + t * I)‖
          ≤ ∫ t : ℝ, x ^ (3 / 4 : ℝ) * (2 * K * ((1 + Real.log (1 + |t|)) / (1 + t ^ 2))) := by
        apply norm_integral_le_of_norm_le
        · simpa [mul_assoc] using integrable_log_div_one_add_sq.1.const_mul (x ^ (3 / 4 : ℝ) * (2 * K))
        · filter_upwards [] with t
          have hb := hΦ_bound ((3 / 4 : ℝ) + t * I) (by simp) (by simp; norm_num)
          simpa using hb
      _ = x ^ (3 / 4 : ℝ) * (2 * K) * ∫ t : ℝ, (1 + Real.log (1 + |t|)) / (1 + t ^ 2) := by
        simp_rw [← mul_assoc]; rw [integral_const_mul]
      _ ≤ x ^ (3 / 4 : ℝ) * (2 * K) * 25 := by
        exact mul_le_mul_of_nonneg_left integrable_log_div_one_add_sq.2 (by positivity)
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hinv_pi : 1 / (2 * Real.pi) ≤ 1 / 6 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  calc
    1 / (2 * Real.pi) * ‖∫ t : ℝ, Φ (3 / 4 + t * I)‖
        ≤ (1 / 6) * (x ^ (3 / 4 : ℝ) * (2 * K) * 25) :=
      mul_le_mul hinv_pi hint_bound (norm_nonneg _) (by positivity)
    _ ≤ 10 * K * x ^ (3 / 4 : ℝ) := by nlinarith [Real.rpow_nonneg hx0.le (3 / 4 : ℝ)]

/-! ### Section 4: Riesz-weighted von Mangoldt bounds and Linnik's theorem under GRH -/

/-- Explicit Riesz-weighted von Mangoldt asymptotic under RH/GRH:
`‖∑_{n ≤ x} Λ(n) (1 - n/x) - (x/2 - 1 + 1/(2x))‖ ≤ 107520 * x ^ (3 / 4)` for `x ≥ 1`. -/
theorem rieszMeanSum_vonMangoldt_bound
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      1 / 2 < s.re → χ ≠ 1 ∨ s ≠ 1 → χ.LFunction s ≠ 0)
    {x : ℝ} (hx : 1 ≤ x) :
    ‖rieszMeanSum (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) x -
      ((x / 2 - 1 + 1 / (2 * x) : ℝ) : ℂ)‖ ≤ 107520 * x ^ (3 / 4 : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hZne : ∀ s : ℂ, 1 / 2 < s.re → holoZeta s ≠ 0 := by
    intro s hs
    by_cases hs1 : s = 1
    · rw [hs1, holoZeta_one]; exact one_ne_zero
    · rw [holoZeta_eq (by linarith) hs1]
      have hχ1 := hGRH 1 (1 : DirichletCharacter ℂ 1) s hs (Or.inr hs1)
      rw [DirichletCharacter.LFunction_modOne_eq] at hχ1
      exact mul_ne_zero (sub_ne_zero.mpr hs1) hχ1
  have hG_diff : DifferentiableOn ℂ (fun s => -deriv holoZeta s / holoZeta s) {s : ℂ | 1 / 2 < s.re} := by
    have hOpen : IsOpen {s : ℂ | 1 / 2 < s.re} := isOpen_lt continuous_const continuous_re
    have hAna : AnalyticOnNhd ℂ holoZeta {s : ℂ | 1 / 2 < s.re} :=
      DifferentiableOn.analyticOnNhd
        (fun s hs => (holoZeta_differentiableAt (by linarith [show 1 / 2 < s.re from hs])).differentiableWithinAt)
        hOpen
    intro s hs
    exact (((hAna s hs).deriv.differentiableAt).neg.div (hAna s hs).differentiableAt (hZne s hs)).differentiableWithinAt
  have hG_bound : ∀ s : ℂ, 3 / 4 ≤ s.re → s.re ≤ 2 →
      ‖-deriv holoZeta s / holoZeta s‖ ≤ 10752 * (1 + Real.log (1 + |s.im|)) := by
    intro s hs1 hs2
    let c : ℂ := (2 : ℝ) + (s.im : ℝ) * I
    have hF_diff : DifferentiableOn ℂ holoZeta (Metric.ball c (11 / 8)) := by
      intro z hz
      have hzre : 5 / 8 < z.re := by
        have hd : ‖z - c‖ < 11 / 8 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        have hre := abs_lt.mp ((Complex.abs_re_le_norm (z - c)).trans_lt hd)
        simp only [c, sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
          mul_one, sub_zero, add_zero] at hre
        linarith
      exact (holoZeta_differentiableAt (by linarith)).differentiableWithinAt
    have hF_ne : ∀ z ∈ Metric.ball c (11 / 8), holoZeta z ≠ 0 := by
      intro z hz
      have hd : ‖z - c‖ < 11 / 8 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have hre := abs_le.mp ((Complex.abs_re_le_norm (z - c)).trans hd.le)
      simp only [c, sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_zero, add_zero] at hre
      exact hZne z (by linarith)
    have hFM : ∀ z ∈ Metric.ball c (11 / 8), ‖holoZeta z‖ ≤ 4 * (5 + |s.im|) ^ 2 := by
      intro z hz
      have hd : ‖z - c‖ < 11 / 8 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have hre := abs_le.mp ((Complex.abs_re_le_norm (z - c)).trans hd.le)
      simp only [c, sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_zero, add_zero] at hre
      have hnorm_c : ‖c‖ ≤ 2 + |s.im| := by
        calc ‖c‖ ≤ ‖(2 : ℂ)‖ + ‖(s.im : ℂ) * I‖ := norm_add_le _ _
          _ = 2 + |s.im| := by simp
      have hnorm_z : ‖z‖ ≤ 4 + |s.im| := by
        calc ‖z‖ ≤ ‖z - c‖ + ‖c‖ := norm_le_norm_sub_add z c
          _ ≤ 11 / 8 + (2 + |s.im|) := by linarith
          _ ≤ 4 + |s.im| := by linarith
      calc
        ‖holoZeta z‖ ≤ 4 * (1 + ‖z‖) ^ 2 := norm_holoZeta_le_of_re_ge (by linarith)
        _ ≤ 4 * (5 + |s.im|) ^ 2 := by
          have h1 : 1 + ‖z‖ ≤ 5 + |s.im| := by linarith
          nlinarith [norm_nonneg z, abs_nonneg s.im]
    have hs_mem : s ∈ Metric.closedBall c (5 / 4) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hsub : s - c = ((s.re - 2 : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [c]
      rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      linarith
    have hbc := norm_logDeriv_le_of_ball hF_diff hF_ne hFM hs_mem
    have hFc : (1 / 4 : ℝ) ≤ ‖holoZeta c‖ := norm_holoZeta_re_two_ge (by simp [c])
    have hratio : 4 * (5 + |s.im|) ^ 2 / ‖holoZeta c‖ ≤ (20 * (1 + |s.im|)) ^ 2 := by
      calc
        4 * (5 + |s.im|) ^ 2 / ‖holoZeta c‖ ≤ 4 * (5 + |s.im|) ^ 2 / (1 / 4) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hFc
        _ = 16 * (5 + |s.im|) ^ 2 := by ring
        _ ≤ (20 * (1 + |s.im|)) ^ 2 := by nlinarith [abs_nonneg s.im]
    have hlog : Real.log (4 * (5 + |s.im|) ^ 2 / ‖holoZeta c‖) + 1 ≤ 8 * (1 + Real.log (1 + |s.im|)) := by
      have h1 : Real.log (4 * (5 + |s.im|) ^ 2 / ‖holoZeta c‖) ≤ Real.log ((20 * (1 + |s.im|)) ^ 2) :=
        Real.log_le_log (by positivity) hratio
      rw [Real.log_pow, Nat.cast_ofNat, Real.log_mul (by norm_num) (by positivity)] at h1
      have hlog20 : Real.log 20 ≤ 7 / 2 := by
        have h20 : (20 : ℝ) ≤ Real.exp (7 / 2) := by
          have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 2) 5
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
          norm_num at hsum
          linarith
        exact (Real.log_le_iff_le_exp (by norm_num)).mpr h20
      have hlog0 : 0 ≤ Real.log (1 + |s.im|) := Real.log_nonneg (by linarith [abs_nonneg s.im])
      linarith
    rw [neg_div, norm_neg]
    exact hbc.trans (by linarith)
  have hshift := norm_mellinInv_shift_le (K := 10752) (by norm_num) hx hG_diff hG_bound
  have hsumm : LSeriesSummable (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (2 : ℂ) := by
    have h := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (2 : ℂ)) (by simp)
    simpa using h
  have hmi := mellinInv_LSeries_eq_rieszMeanSum (σ := 2) (by norm_num) hx0
    (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) hsumm
  have hL_eq : ∀ t : ℝ,
      LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((2 : ℂ) + t * I) =
      1 / (((2 : ℂ) + t * I) - 1) + (-deriv holoZeta ((2 : ℂ) + t * I) / holoZeta ((2 : ℂ) + t * I)) := by
    intro t
    set s : ℂ := (2 : ℂ) + t * I
    have hs : 1 < s.re := by simp [s]
    have hs1 : s ≠ 1 := by intro h; simp [h] at hs
    have hvm := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
    have hzd : deriv holoZeta s = riemannZeta s + (s - 1) * deriv riemannZeta s := by
      have hev : holoZeta =ᶠ[𝓝 s] (fun z => (z - 1) * riemannZeta z) := by
        filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds (show s ∈ {z : ℂ | 1 < z.re} from hs)] with z hz
        exact holoZeta_eq_of_one_lt_re hz
      rw [hev.deriv_eq]
      have hd1 : HasDerivAt (fun z : ℂ => z - 1) 1 s := by simpa using (hasDerivAt_id s).sub_const 1
      have hd2 : HasDerivAt riemannZeta (deriv riemannZeta s) s := (differentiableAt_riemannZeta hs1).hasDerivAt
      have hmul : HasDerivAt (fun z : ℂ => (z - 1) * riemannZeta z) (1 * riemannZeta s + (s - 1) * deriv riemannZeta s) s :=
        hd1.mul hd2
      simpa using hmul.deriv
    have hzeq : holoZeta s = (s - 1) * riemannZeta s := holoZeta_eq_of_one_lt_re hs
    have hz_ne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs
    have hs1_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    rw [hvm, hzd, hzeq]
    field_simp [hz_ne, hs1_ne]
    ring
  have hsplit : rieszMeanSum (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) x =
      ((x / 2 - 1 + 1 / (2 * x) : ℝ) : ℂ) +
        mellinInv 2 (fun s => (-deriv holoZeta s / holoZeta s) / (s * (s + 1))) (1 / x) := by
    rw [← hmi, ← mellinInv_pole_term hx]
    simp only [mellinInv, smul_eq_mul, Complex.real_smul, Complex.ofReal_ofNat]
    rw [← mul_add]
    congr 1
    have hi1 : Integrable (fun t : ℝ =>
        ((1 / x : ℝ) : ℂ) ^ (-((2 : ℂ) + t * I)) *
          ((1 / (((2 : ℂ) + t * I) - 1)) / (((2 : ℂ) + t * I) * ((2 : ℂ) + t * I + 1)))) := by
      have hy : 0 < 1 / x := one_div_pos.mpr hx0
      have hline2 : Continuous (fun t : ℝ => (2 : ℂ) + (t : ℂ) * I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      have hz0 (t : ℝ) : (2 : ℂ) + t * I ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this
      have hz1 (t : ℝ) : (2 : ℂ) + t * I + 1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
      have hzm1 (t : ℝ) : (2 : ℂ) + t * I - 1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; norm_num at this
      have hcont : Continuous (fun t : ℝ =>
          ((1 / x : ℝ) : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * I)) *
            ((1 / (((2 : ℂ) + (t : ℂ) * I) - 1)) / (((2 : ℂ) + (t : ℂ) * I) * ((2 : ℂ) + (t : ℂ) * I + 1)))) := by
        have hc1 : Continuous (fun t : ℝ => ((1 / x : ℝ) : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * I))) :=
          Continuous.const_cpow hline2.neg (.inl (Complex.ofReal_ne_zero.mpr hy.ne'))
        have hc2 : Continuous (fun t : ℝ => ((1 : ℂ) / (((2 : ℂ) + (t : ℂ) * I) - 1))) := by
          simp_rw [one_div]; exact (hline2.sub continuous_const).inv₀ hzm1
        have hc3 : Continuous (fun t : ℝ => (1 : ℂ) / (((2 : ℂ) + (t : ℂ) * I) * ((2 : ℂ) + (t : ℂ) * I + 1))) := by
          simp_rw [one_div]; exact (hline2.mul (hline2.add continuous_const)).inv₀ (fun t => mul_ne_zero (hz0 t) (hz1 t))
        have hmul := hc1.mul (hc2.mul hc3)
        convert hmul using 1; ext t; dsimp only [Pi.mul_apply]; ring
      refine (integrable_inv_one_add_sq.const_mul (2 * x ^ (2 : ℝ))).mono' hcont.aestronglyMeasurable
        (Eventually.of_forall fun t => ?_)
      have hcp : ‖((1 / x : ℝ) : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * I))‖ = x ^ (2 : ℝ) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]; simp [one_div, Real.inv_rpow hx0.le, Real.rpow_neg hx0.le]
      have hsm1 : 1 ≤ ‖((2 : ℂ) + (t : ℂ) * I) - 1‖ := by
        have := Complex.re_le_norm (((2 : ℂ) + (t : ℂ) * I) - 1); simp at this; linarith
      have hd := norm_one_div_mul_add_one_le_three_quarters (s := (2 : ℂ) + (t : ℂ) * I) (by simp; norm_num)
      simp only [norm_mul, norm_div, norm_one, hcp]
      have hle1 : 1 / ‖((2 : ℂ) + (t : ℂ) * I) - 1‖ ≤ 1 := div_le_one_of_le₀ hsm1 (norm_nonneg _)
      have hle2 : 1 / (‖(2 : ℂ) + (t : ℂ) * I‖ * ‖(2 : ℂ) + (t : ℂ) * I + 1‖) ≤ 2 * (1 + t ^ 2)⁻¹ := by
        simpa [norm_div, norm_one, norm_mul, div_eq_mul_inv] using hd
      calc
        x ^ (2 : ℝ) * (1 / ‖(2 : ℂ) + (t : ℂ) * I - 1‖ / (‖(2 : ℂ) + (t : ℂ) * I‖ * ‖(2 : ℂ) + (t : ℂ) * I + 1‖))
            = x ^ (2 : ℝ) * ((1 / ‖(2 : ℂ) + (t : ℂ) * I - 1‖) * (1 / (‖(2 : ℂ) + (t : ℂ) * I‖ * ‖(2 : ℂ) + (t : ℂ) * I + 1‖))) := by ring
        _ ≤ x ^ (2 : ℝ) * (1 * (2 * (1 + t ^ 2)⁻¹)) := by gcongr
        _ = 2 * x ^ (2 : ℝ) * (1 + t ^ 2)⁻¹ := by ring
    have hi2 : Integrable (fun t : ℝ =>
        ((1 / x : ℝ) : ℂ) ^ (-((2 : ℂ) + t * I)) *
          ((-deriv holoZeta ((2 : ℂ) + t * I) / holoZeta ((2 : ℂ) + t * I)) / (((2 : ℂ) + t * I) * ((2 : ℂ) + t * I + 1)))) := by
      have hy : 0 < 1 / x := one_div_pos.mpr hx0
      have hline2 : Continuous (fun t : ℝ => (2 : ℂ) + (t : ℂ) * I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      have hz0 (t : ℝ) : (2 : ℂ) + t * I ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this
      have hz1 (t : ℝ) : (2 : ℂ) + t * I + 1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
      have hc1 : Continuous (fun t : ℝ => ((1 / x : ℝ) : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * I))) :=
        Continuous.const_cpow hline2.neg (.inl (Complex.ofReal_ne_zero.mpr hy.ne'))
      have hc2 : Continuous (fun t : ℝ => -deriv holoZeta ((2 : ℂ) + (t : ℂ) * I) / holoZeta ((2 : ℂ) + (t : ℂ) * I)) :=
        hG_diff.continuousOn.comp_continuous hline2 (fun t => by simp; norm_num)
      have hc3 : Continuous (fun t : ℝ => (1 : ℂ) / (((2 : ℂ) + (t : ℂ) * I) * ((2 : ℂ) + (t : ℂ) * I + 1))) := by
        simp_rw [one_div]; exact (hline2.mul (hline2.add continuous_const)).inv₀ (fun t => mul_ne_zero (hz0 t) (hz1 t))
      have hcont : Continuous (fun t : ℝ =>
          ((1 / x : ℝ) : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * I)) *
            ((-deriv holoZeta ((2 : ℂ) + (t : ℂ) * I) / holoZeta ((2 : ℂ) + (t : ℂ) * I)) /
              (((2 : ℂ) + (t : ℂ) * I) * ((2 : ℂ) + (t : ℂ) * I + 1)))) := by
        have hmul := hc1.mul (hc2.mul hc3)
        convert hmul using 1; ext t; dsimp only [Pi.mul_apply]; ring
      refine (integrable_log_div_one_add_sq.1.const_mul (x ^ (2 : ℝ) * (2 * 10752))).mono'
        hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
      have hcp : ‖((1 / x : ℝ) : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * I))‖ = x ^ (2 : ℝ) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]; simp [one_div, Real.inv_rpow hx0.le, Real.rpow_neg hx0.le]
      have hGb := hG_bound ((2 : ℂ) + (t : ℂ) * I) (by simp; norm_num) (by simp)
      have hd := norm_one_div_mul_add_one_le_three_quarters (s := (2 : ℂ) + (t : ℂ) * I) (by simp; norm_num)
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, mul_zero,
        Complex.ofReal_re, Complex.I_im, mul_one, add_zero, zero_add, Complex.im_ofNat] at hGb hd
      have hnorm : ‖((1 / x : ℝ) : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * I)) *
          ((-deriv holoZeta ((2 : ℂ) + (t : ℂ) * I) / holoZeta ((2 : ℂ) + (t : ℂ) * I)) /
            (((2 : ℂ) + (t : ℂ) * I) * ((2 : ℂ) + (t : ℂ) * I + 1)))‖ =
          x ^ (2 : ℝ) * (‖-deriv holoZeta ((2 : ℂ) + (t : ℂ) * I) / holoZeta ((2 : ℂ) + (t : ℂ) * I)‖ *
            ‖1 / (((2 : ℂ) + (t : ℂ) * I) * ((2 : ℂ) + (t : ℂ) * I + 1))‖) := by
        simp only [norm_mul, norm_div, norm_one, hcp]; ring
      rw [hnorm]
      have hlog_nn : 0 ≤ 10752 * (1 + Real.log (1 + |t|)) :=
        mul_nonneg (by norm_num) (by linarith [Real.log_nonneg (by linarith [abs_nonneg t] : (1 : ℝ) ≤ 1 + |t|)])
      have hmul : ‖-deriv holoZeta ((2 : ℂ) + (t : ℂ) * I) / holoZeta ((2 : ℂ) + (t : ℂ) * I)‖ *
          ‖1 / (((2 : ℂ) + (t : ℂ) * I) * ((2 : ℂ) + (t : ℂ) * I + 1))‖ ≤
          (10752 * (1 + Real.log (1 + |t|))) * (2 / (1 + t ^ 2)) :=
        mul_le_mul hGb hd (norm_nonneg _) hlog_nn
      calc
        x ^ (2 : ℝ) * (‖-deriv holoZeta ((2 : ℂ) + (t : ℂ) * I) / holoZeta ((2 : ℂ) + (t : ℂ) * I)‖ *
            ‖1 / (((2 : ℂ) + (t : ℂ) * I) * ((2 : ℂ) + (t : ℂ) * I + 1))‖)
            ≤ x ^ (2 : ℝ) * ((10752 * (1 + Real.log (1 + |t|))) * (2 / (1 + t ^ 2))) :=
          mul_le_mul_of_nonneg_left hmul (Real.rpow_nonneg hx0.le 2)
        _ = x ^ (2 : ℝ) * (2 * 10752) * ((1 + Real.log (1 + |t|)) / (1 + t ^ 2)) := by ring
    rw [← integral_add hi1 hi2]
    apply integral_congr_ae
    filter_upwards [] with t
    rw [hL_eq t]; ring
  rw [hsplit, add_sub_cancel_left]
  linarith [hshift]

/-- Explicit Riesz-weighted twisted von Mangoldt bound under GRH: for nonprincipal `χ` mod `m`
and `x ≥ 1`, `‖∑_{n ≤ x} χ(n) Λ(n) (1 - n/x)‖ ≤ 13440 (1 + log (40 m)) x ^ (3 / 4)`. -/
theorem rieszMeanSum_twist_vonMangoldt_bound
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      1 / 2 < s.re → χ ≠ 1 ∨ s ≠ 1 → χ.LFunction s ≠ 0)
    {m : ℕ} [NeZero m] {χ : DirichletCharacter ℂ m} (hχ : χ ≠ 1) {x : ℝ} (hx : 1 ≤ x) :
    ‖rieszMeanSum (fun n => χ (n : ZMod m) * (ArithmeticFunction.vonMangoldt n : ℂ)) x‖ ≤
      13440 * (1 + Real.log (40 * (m : ℝ))) * x ^ (3 / 4 : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (NeZero.pos m)
  have hG_diff : DifferentiableOn ℂ (fun s => -deriv χ.LFunction s / χ.LFunction s) {s : ℂ | 1 / 2 < s.re} := by
    have hOpen : IsOpen {s : ℂ | 1 / 2 < s.re} := isOpen_lt continuous_const continuous_re
    have hAna : AnalyticOnNhd ℂ χ.LFunction {s : ℂ | 1 / 2 < s.re} :=
      DifferentiableOn.analyticOnNhd
        (fun s _ => (DirichletCharacter.differentiableAt_LFunction χ s (Or.inr hχ)).differentiableWithinAt)
        hOpen
    intro s hs
    exact (((hAna s hs).deriv.differentiableAt).neg.div (hAna s hs).differentiableAt
      (hGRH m χ s hs (Or.inl hχ))).differentiableWithinAt
  have hK0 : 0 ≤ 1344 * (1 + Real.log (40 * (m : ℝ))) := by
    have h40 : 1 ≤ 40 * (m : ℝ) := by linarith
    have := Real.log_nonneg h40
    positivity
  have hG_bound : ∀ s : ℂ, 3 / 4 ≤ s.re → s.re ≤ 2 →
      ‖-deriv χ.LFunction s / χ.LFunction s‖ ≤
        (1344 * (1 + Real.log (40 * (m : ℝ)))) * (1 + Real.log (1 + |s.im|)) := by
    intro s hs1 hs2
    let c : ℂ := (2 : ℝ) + (s.im : ℝ) * I
    have hF_diff : DifferentiableOn ℂ χ.LFunction (Metric.ball c (11 / 8)) :=
      fun z _ => (DirichletCharacter.differentiableAt_LFunction χ z (Or.inr hχ)).differentiableWithinAt
    have hF_ne : ∀ z ∈ Metric.ball c (11 / 8), χ.LFunction z ≠ 0 := by
      intro z hz
      have hd : ‖z - c‖ < 11 / 8 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have hre := abs_le.mp ((Complex.abs_re_le_norm (z - c)).trans hd.le)
      simp only [c, sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_zero, add_zero] at hre
      exact hGRH m χ z (by linarith) (Or.inl hχ)
    have hFM : ∀ z ∈ Metric.ball c (11 / 8), ‖χ.LFunction z‖ ≤ 10 * (m : ℝ) * (1 + |s.im|) := by
      intro z hz
      have hd : ‖z - c‖ < 11 / 8 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have hre := abs_le.mp ((Complex.abs_re_le_norm (z - c)).trans hd.le)
      simp only [c, sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_zero, add_zero] at hre
      have hnorm_c : ‖c‖ ≤ 2 + |s.im| := by
        calc ‖c‖ ≤ ‖(2 : ℂ)‖ + ‖(s.im : ℂ) * I‖ := norm_add_le _ _
          _ = 2 + |s.im| := by simp
      have hnorm_z : ‖z‖ ≤ 4 + |s.im| := by
        calc ‖z‖ ≤ ‖z - c‖ + ‖c‖ := norm_le_norm_sub_add z c
          _ ≤ 11 / 8 + (2 + |s.im|) := by linarith
          _ ≤ 4 + |s.im| := by linarith
      calc
        ‖χ.LFunction z‖ ≤ 2 * (m : ℝ) * (1 + ‖z‖) := norm_LFunction_le_of_re_ge hχ (by linarith)
        _ ≤ 2 * (m : ℝ) * (5 + |s.im|) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ 10 * (m : ℝ) * (1 + |s.im|) := by nlinarith [abs_nonneg s.im]
    have hs_mem : s ∈ Metric.closedBall c (5 / 4) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hsub : s - c = ((s.re - 2 : ℝ) : ℂ) := by apply Complex.ext <;> simp [c]
      rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      linarith
    have hbc := norm_logDeriv_le_of_ball hF_diff hF_ne hFM hs_mem
    have hFc : (1 / 4 : ℝ) ≤ ‖χ.LFunction c‖ := norm_LFunction_re_two_ge χ (by simp [c])
    have hratio : 10 * (m : ℝ) * (1 + |s.im|) / ‖χ.LFunction c‖ ≤ 40 * (m : ℝ) * (1 + |s.im|) := by
      calc
        10 * (m : ℝ) * (1 + |s.im|) / ‖χ.LFunction c‖ ≤ 10 * (m : ℝ) * (1 + |s.im|) / (1 / 4) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hFc
        _ = 40 * (m : ℝ) * (1 + |s.im|) := by ring
    have hlog : Real.log (10 * (m : ℝ) * (1 + |s.im|) / ‖χ.LFunction c‖) + 1 ≤
        (1 + Real.log (40 * (m : ℝ))) * (1 + Real.log (1 + |s.im|)) := by
      have h1 : Real.log (10 * (m : ℝ) * (1 + |s.im|) / ‖χ.LFunction c‖) ≤
          Real.log (40 * (m : ℝ) * (1 + |s.im|)) :=
        Real.log_le_log (by positivity) hratio
      rw [Real.log_mul (by positivity) (by positivity)] at h1
      have hlm : 0 ≤ Real.log (40 * (m : ℝ)) := Real.log_nonneg (by linarith)
      have hlt : 0 ≤ Real.log (1 + |s.im|) := Real.log_nonneg (by linarith [abs_nonneg s.im])
      nlinarith
    rw [neg_div, norm_neg]
    exact hbc.trans (by nlinarith)
  have hshift := norm_mellinInv_shift_le hK0 hx hG_diff hG_bound
  have hsumm : LSeriesSummable (fun n => χ (n : ZMod m) * (ArithmeticFunction.vonMangoldt n : ℂ)) (2 : ℂ) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ (s := (2 : ℂ)) (by simp)
  have hmi := mellinInv_LSeries_eq_rieszMeanSum (σ := 2) (by norm_num) hx0
    (fun n => χ (n : ZMod m) * (ArithmeticFunction.vonMangoldt n : ℂ)) hsumm
  have hL_eq : ∀ t : ℝ,
      LSeries (fun n => χ (n : ZMod m) * (ArithmeticFunction.vonMangoldt n : ℂ)) ((2 : ℂ) + t * I) =
      -deriv χ.LFunction ((2 : ℂ) + t * I) / χ.LFunction ((2 : ℂ) + t * I) := by
    intro t
    have hs : 1 < ((2 : ℂ) + t * I).re := by simp
    have h1 := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs
    have h2 := DirichletCharacter.LFunction_eq_LSeries χ hs
    have h3 := DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs
    rw [h2, h3]
    exact h1
  have hEq : rieszMeanSum (fun n => χ (n : ZMod m) * (ArithmeticFunction.vonMangoldt n : ℂ)) x =
      mellinInv 2 (fun s => (-deriv χ.LFunction s / χ.LFunction s) / (s * (s + 1))) (1 / x) := by
    rw [← hmi]
    simp only [mellinInv, Complex.ofReal_ofNat]
    congr 1
    apply integral_congr_ae
    filter_upwards [] with t
    rw [hL_eq t]
  rw [hEq]
  calc
    ‖mellinInv 2 (fun s => (-deriv χ.LFunction s / χ.LFunction s) / (s * (s + 1))) (1 / x)‖
        ≤ 10 * (1344 * (1 + Real.log (40 * (m : ℝ)))) * x ^ (3 / 4 : ℝ) := hshift
    _ = 13440 * (1 + Real.log (40 * (m : ℝ))) * x ^ (3 / 4 : ℝ) := by ring

private lemma noncoprime_vonMangoldt_riesz_le {m : ℕ} (hm : 2 ≤ m) {x : ℝ} (hx : 2 ≤ x) :
    (∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬ Nat.Coprime n m),
      ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / x)) ≤
      (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log (m : ℝ) := by
  have hx0 : 0 < x := by linarith
  have h1 : (∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬ Nat.Coprime n m),
      ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / x)) ≤
      ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬ Nat.Coprime n m),
        ArithmeticFunction.vonMangoldt n := by
    apply Finset.sum_le_sum
    intro n hn
    have hnn : 0 ≤ (n : ℝ) / x := by positivity
    nlinarith [ArithmeticFunction.vonMangoldt_nonneg (n := n)]
  have hIoc : Finset.Ioc 0 ⌊x⌋₊ = Finset.Icc 1 ⌊x⌋₊ := by ext n; simp; omega
  rw [hIoc] at h1
  exact h1.trans (vonMangoldt_noncoprime_sum_le_nat ⌊x⌋₊ m (by omega))

private lemma nonprime_vonMangoldt_sum_le {x : ℝ} (hx : 2 ≤ x) :
    (∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬ n.Prime),
      ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / x)) ≤
      Real.sqrt x * (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log x := by
  have hx0 : 0 < x := by linarith
  have h1 : (∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬ n.Prime),
      ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / x)) ≤
      ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬ n.Prime ∧ ArithmeticFunction.vonMangoldt n ≠ 0),
        ArithmeticFunction.vonMangoldt n := by
    have heq : (∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬ n.Prime),
        ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / x)) =
        ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬ n.Prime ∧ ArithmeticFunction.vonMangoldt n ≠ 0),
          ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / x) := by
      symm
      apply Finset.sum_subset
      · intro n hn; simp only [Finset.mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.1⟩
      · intro n hn hnot
        simp only [Finset.mem_filter] at hn hnot
        have hvm0 : ArithmeticFunction.vonMangoldt n = 0 := by
          by_contra hne; exact hnot ⟨hn.1, hn.2, hne⟩
        simp [hvm0]
    rw [heq]
    apply Finset.sum_le_sum
    intro n _
    have hnn : 0 ≤ (n : ℝ) / x := by positivity
    nlinarith [ArithmeticFunction.vonMangoldt_nonneg (n := n)]
  refine h1.trans ?_
  let S := Finset.Icc 1 (Nat.sqrt ⌊x⌋₊) ×ˢ Finset.Icc 1 (Nat.log 2 ⌊x⌋₊)
  have hsub : ((Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬ n.Prime ∧ ArithmeticFunction.vonMangoldt n ≠ 0)) ⊆
      S.image (fun pk => pk.1 ^ pk.2) := by
    intro n hn
    obtain ⟨hIoc, hnp, hvm⟩ := Finset.mem_filter.mp hn
    obtain ⟨_, hnx⟩ := Finset.mem_Ioc.mp hIoc
    obtain ⟨p, k, hp, hk, rfl⟩ := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hvm
    have hp' : p.Prime := hp.nat_prime
    have hk2 : 2 ≤ k := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with rfl | hk1
      · simp at hnp; exact absurd hp' hnp
      · omega
    have hp_le : p ≤ Nat.sqrt ⌊x⌋₊ := by
      rw [Nat.le_sqrt]
      calc p * p = p ^ 2 := (sq p).symm
        _ ≤ p ^ k := Nat.pow_le_pow_right hp'.pos hk2
        _ ≤ ⌊x⌋₊ := hnx
    have hk_le : k ≤ Nat.log 2 ⌊x⌋₊ :=
      Nat.le_log_of_pow_le (by norm_num) ((Nat.pow_le_pow_left hp'.two_le k).trans hnx)
    exact Finset.mem_image.mpr ⟨(p, k), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hp'.pos, hp_le⟩,
      Finset.mem_Icc.mpr ⟨hk, hk_le⟩⟩, rfl⟩
  calc
    ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬ n.Prime ∧ ArithmeticFunction.vonMangoldt n ≠ 0),
        ArithmeticFunction.vonMangoldt n
        ≤ ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬ n.Prime ∧ ArithmeticFunction.vonMangoldt n ≠ 0),
            Real.log x := by
      apply Finset.sum_le_sum; intro n hn
      have hIoc := (Finset.mem_filter.mp hn).1
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Ioc.mp hIoc).1
      have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff hx0.le).mp (Finset.mem_Ioc.mp hIoc).2
      exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log hn0 hnx)
    _ = (((Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬ n.Prime ∧ ArithmeticFunction.vonMangoldt n ≠ 0)).card : ℝ) * Real.log x := by
      simp
    _ ≤ ((S.image (fun pk => pk.1 ^ pk.2)).card : ℝ) * Real.log x := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (Real.log_nonneg (by linarith))
    _ ≤ (S.card : ℝ) * Real.log x := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_image_le) (Real.log_nonneg (by linarith))
    _ = (Nat.sqrt ⌊x⌋₊ : ℝ) * (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log x := by
      simp [S, Finset.card_product, Nat.card_Icc]
    _ ≤ Real.sqrt x * (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log x := by
      have hsq : (Nat.sqrt ⌊x⌋₊ : ℝ) ≤ Real.sqrt x := by
        rw [Real.le_sqrt (Nat.cast_nonneg _) hx0.le]
        have h1 : (Nat.sqrt ⌊x⌋₊) ^ 2 ≤ ⌊x⌋₊ := by simpa [sq] using Nat.sqrt_le ⌊x⌋₊
        exact (by exact_mod_cast h1 : ((Nat.sqrt ⌊x⌋₊ : ℝ) ^ 2) ≤ (⌊x⌋₊ : ℝ)).trans (Nat.floor_le hx0.le)
      have hlog0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
      gcongr

private lemma log_le_four_rpow_quarter {u : ℝ} (hu : 0 < u) :
    Real.log u ≤ 4 * u ^ (1 / 4 : ℝ) := by
  have h1 : Real.log u = 4 * Real.log (u ^ (1 / 4 : ℝ)) := by
    rw [Real.log_rpow hu]; ring
  have h2 : Real.log (u ^ (1 / 4 : ℝ)) ≤ u ^ (1 / 4 : ℝ) :=
    (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu _)).trans (by linarith)
  linarith

private lemma natLog2_le_two_log {x : ℝ} (hx : 2 ≤ x) :
    (Nat.log 2 ⌊x⌋₊ : ℝ) ≤ 2 * Real.log x := by
  have hx0 : 0 < x := by linarith
  have hfl : 1 ≤ ⌊x⌋₊ := (Nat.one_le_floor_iff x).mpr (by linarith)
  have hpow : (2 : ℝ) ^ Nat.log 2 ⌊x⌋₊ ≤ x := by
    have h1 : 2 ^ Nat.log 2 ⌊x⌋₊ ≤ ⌊x⌋₊ := Nat.pow_log_le_self 2 (by omega)
    exact (by exact_mod_cast h1 : (2 : ℝ) ^ Nat.log 2 ⌊x⌋₊ ≤ (⌊x⌋₊ : ℝ)).trans (Nat.floor_le hx0.le)
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith
  nlinarith

private lemma linnik_numeric_margin {m : ℕ} (hm : (1200000 : ℕ) ^ 4 ≤ m) :
    let x : ℝ := (m : ℝ) ^ 6
    Real.sqrt x * (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log x <
      x / (2 * (m : ℝ)) - 1 - 107520 * x ^ (3 / 4 : ℝ) -
        (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log (m : ℝ) -
        13440 * (1 + Real.log (40 * (m : ℝ))) * x ^ (3 / 4 : ℝ) := by
  intro x
  have hm2 : 2 ≤ m := le_trans (by norm_num) hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm_ge2 : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hx2 : 2 ≤ x := by
    have : (2 : ℝ) ^ 6 ≤ (m : ℝ) ^ 6 := pow_le_pow_left₀ (by norm_num) hm_ge2 6
    linarith
  have hx0 : 0 < x := by linarith
  have hm_q : (1200000 : ℝ) ≤ (m : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : ((1200000 : ℝ) ^ 4) ≤ (m : ℝ) := by exact_mod_cast hm
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast (1200000 : ℝ) 4, ← Real.rpow_mul (by positivity)] at h2
    norm_num at h2
    exact h2
  have hx_34 : x ^ (3 / 4 : ℝ) = (m : ℝ) ^ (9 / 2 : ℝ) := by
    show ((m : ℝ) ^ 6) ^ (3 / 4 : ℝ) = (m : ℝ) ^ (9 / 2 : ℝ)
    rw [← Real.rpow_natCast (m : ℝ) 6, ← Real.rpow_mul hm_pos.le]
    norm_num
  have hx_sqrt : Real.sqrt x = (m : ℝ) ^ 3 := by
    rw [Real.sqrt_eq_iff_eq_sq hx0.le (by positivity)]
    simp only [x]; ring
  have hlogx : Real.log x = 6 * Real.log (m : ℝ) := by
    simp only [x, Real.log_pow]; ring
  have hlogm : Real.log (m : ℝ) ≤ 4 * (m : ℝ) ^ (1 / 4 : ℝ) := log_le_four_rpow_quarter hm_pos
  have hlog40m : Real.log (40 * (m : ℝ)) ≤ 12 * (m : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 := log_le_four_rpow_quarter (by positivity : 0 < 40 * (m : ℝ))
    rw [Real.mul_rpow (by norm_num) hm_pos.le] at h1
    have h40 : (40 : ℝ) ^ (1 / 4 : ℝ) ≤ 3 := by
      have h3 : (40 : ℝ) ≤ 3 ^ 4 := by norm_num
      have h4 := Real.rpow_le_rpow (by norm_num) h3 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast (3 : ℝ) 4, ← Real.rpow_mul (by norm_num)] at h4
      norm_num at h4; exact h4
    nlinarith [Real.rpow_nonneg hm_pos.le (1 / 4 : ℝ)]
  have hm_194 : (m : ℝ) ^ (9 / 2 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ) = (m : ℝ) ^ (19 / 4 : ℝ) := by
    rw [← Real.rpow_add hm_pos]; norm_num
  have hm_5 : (m : ℝ) ^ (19 / 4 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ) = (m : ℝ) ^ 5 := by
    rw [← Real.rpow_add hm_pos]; norm_num
  have hm194_pos : 0 < (m : ℝ) ^ (19 / 4 : ℝ) := Real.rpow_pos_of_pos hm_pos _
  have hm92_le : (m : ℝ) ^ (9 / 2 : ℝ) ≤ (m : ℝ) ^ (19 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hm4_le : (m : ℝ) ^ 4 ≤ (m : ℝ) ^ (19 / 4 : ℝ) := by
    have h : (m : ℝ) ^ (4 : ℝ) ≤ (m : ℝ) ^ (19 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    simpa using h
  have hm1_le : (1 : ℝ) ≤ (m : ℝ) ^ (19 / 4 : ℝ) := by
    have h : (m : ℝ) ^ (0 : ℝ) ≤ (m : ℝ) ^ (19 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    simpa using h
  have hnl2 : (Nat.log 2 ⌊x⌋₊ : ℝ) ≤ 12 * Real.log (m : ℝ) := by
    have h := natLog2_le_two_log hx2; rw [hlogx] at h; linarith
  have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by linarith)
  have hlogm_sq : (Real.log (m : ℝ)) ^ 2 ≤ 16 * (m : ℝ) ^ (1 / 2 : ℝ) := by
    have hsq : (Real.log (m : ℝ)) ^ 2 ≤ (4 * (m : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by nlinarith
    have h42 : ((m : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = (m : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hm_pos.le]; norm_num
    linarith
  have hm12_le_m : (m : ℝ) ^ (1 / 2 : ℝ) ≤ (m : ℝ) := by
    have h := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ m) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    simpa using h
  have hm12_le_194 : (m : ℝ) ^ (1 / 2 : ℝ) ≤ (m : ℝ) ^ (19 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hm3_log : Real.sqrt x * (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log x ≤ 2000 * (m : ℝ) ^ (19 / 4 : ℝ) := by
    rw [hx_sqrt, hlogx]
    have hstep1 : (m : ℝ) ^ 3 * (Nat.log 2 ⌊x⌋₊ : ℝ) * (6 * Real.log (m : ℝ)) ≤
        (m : ℝ) ^ 3 * (12 * Real.log (m : ℝ)) * (6 * Real.log (m : ℝ)) := by
      have h0 : 0 ≤ (m : ℝ) ^ 3 := pow_nonneg hm_pos.le 3
      have h1 : (m : ℝ) ^ 3 * (Nat.log 2 ⌊x⌋₊ : ℝ) ≤ (m : ℝ) ^ 3 * (12 * Real.log (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hnl2 h0
      exact mul_le_mul_of_nonneg_right h1 (by linarith)
    have hstep2 : (m : ℝ) ^ 3 * (12 * Real.log (m : ℝ)) * (6 * Real.log (m : ℝ)) =
        72 * (m : ℝ) ^ 3 * (Real.log (m : ℝ)) ^ 2 := by ring
    have hstep3 : 72 * (m : ℝ) ^ 3 * (Real.log (m : ℝ)) ^ 2 ≤ 72 * (m : ℝ) ^ 3 * (16 * (m : ℝ) ^ (1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left hlogm_sq (by positivity)
    have hstep4 : 72 * (m : ℝ) ^ 3 * (16 * (m : ℝ) ^ (1 / 2 : ℝ)) ≤ 1152 * (m : ℝ) ^ 4 := by
      nlinarith [pow_nonneg hm_pos.le 3]
    linarith
  have hnc_le : (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log (m : ℝ) ≤ 200 * (m : ℝ) ^ (19 / 4 : ℝ) := by
    have h1 : (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log (m : ℝ) ≤ (12 * Real.log (m : ℝ)) * Real.log (m : ℝ) :=
      mul_le_mul_of_nonneg_right hnl2 hlogm_nn
    have h2 : (12 * Real.log (m : ℝ)) * Real.log (m : ℝ) = 12 * (Real.log (m : ℝ)) ^ 2 := by ring
    linarith
  have htw_le : 13440 * (1 + Real.log (40 * (m : ℝ))) * x ^ (3 / 4 : ℝ) ≤ 180000 * (m : ℝ) ^ (19 / 4 : ℝ) := by
    rw [hx_34]
    have h1 : 1 + Real.log (40 * (m : ℝ)) ≤ 13 * (m : ℝ) ^ (1 / 4 : ℝ) := by linarith
    have h2 : 13440 * (1 + Real.log (40 * (m : ℝ))) * (m : ℝ) ^ (9 / 2 : ℝ) ≤
        13440 * (13 * (m : ℝ) ^ (1 / 4 : ℝ)) * (m : ℝ) ^ (9 / 2 : ℝ) := by
      have h1' : 13440 * (1 + Real.log (40 * (m : ℝ))) ≤ 13440 * (13 * (m : ℝ) ^ (1 / 4 : ℝ)) := by linarith
      exact mul_le_mul_of_nonneg_right h1' (Real.rpow_nonneg hm_pos.le _)
    have h3 : 13440 * (13 * (m : ℝ) ^ (1 / 4 : ℝ)) * (m : ℝ) ^ (9 / 2 : ℝ) =
        174720 * ((m : ℝ) ^ (9 / 2 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ)) := by ring
    rw [h3, hm_194] at h2
    linarith
  have hmain_eq : x / (2 * (m : ℝ)) = (m : ℝ) ^ 5 / 2 := by
    simp only [x]; field_simp [hm_pos.ne']
  have hmain_big : 600000 * (m : ℝ) ^ (19 / 4 : ℝ) ≤ (m : ℝ) ^ 5 / 2 := by
    rw [← hm_5]; nlinarith
  rw [hx_34] at htw_le
  rw [hmain_eq, hx_34]
  linarith

/-- **Explicit large-modulus Linnik bound under GRH**: for every `m ≥ 1200000 ^ 4` and every `c`
coprime to `m`, there is a prime `p ≡ c [MOD m]` with `p ≤ m ^ 6`. -/
theorem exists_prime_modEq_le_pow_six_of_grh
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      1 / 2 < s.re → χ ≠ 1 ∨ s ≠ 1 → χ.LFunction s ≠ 0)
    {m c : ℕ} (hm : (1200000 : ℕ) ^ 4 ≤ m) (hcop : c.Coprime m) :
    ∃ p : ℕ, p.Prime ∧ p ≡ c [MOD m] ∧ p ≤ m ^ 6 := by
  have hm2 : 2 ≤ m := le_trans (by norm_num) hm
  have : NeZero m := ⟨by omega⟩
  set x : ℝ := (m : ℝ) ^ 6
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm_ge2 : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hx2 : 2 ≤ x := by
    have : (2 : ℝ) ^ 6 ≤ (m : ℝ) ^ 6 := pow_le_pow_left₀ (by norm_num) hm_ge2 6
    linarith
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hfl_eq : ⌊x⌋₊ = m ^ 6 := by
    have : x = ((m ^ 6 : ℕ) : ℝ) := by simp [x]
    rw [this, Nat.floor_natCast]
  have hu : IsUnit (c : ZMod m) := (ZMod.isUnit_iff_coprime c m).mpr hcop
  have hu_inv : IsUnit ((c : ZMod m)⁻¹) :=
    isUnit_iff_exists_inv.mpr ⟨(c : ZMod m), by rw [ZMod.inv_mul_eq_one_of_isUnit hu]⟩
  have hortho : ((m.totient : ℂ)) *
      ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => n ≡ c [MOD m]),
        (ArithmeticFunction.vonMangoldt n : ℂ) * (1 - (n : ℂ) / (x : ℂ)) =
      ∑ χ : DirichletCharacter ℂ m, χ ((c : ZMod m)⁻¹) *
        rieszMeanSum (fun n => χ (n : ZMod m) * (ArithmeticFunction.vonMangoldt n : ℂ)) x := by
    simp only [rieszMeanSum, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hrewrite : (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ∑ χ : DirichletCharacter ℂ m,
        χ ((c : ZMod m)⁻¹) * (χ (n : ZMod m) * (ArithmeticFunction.vonMangoldt n : ℂ) * (1 - (n : ℂ) / (x : ℂ)))) =
        ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
          (∑ χ : DirichletCharacter ℂ m, χ ((c : ZMod m)⁻¹) * χ (n : ZMod m)) *
            ((ArithmeticFunction.vonMangoldt n : ℂ) * (1 - (n : ℂ) / (x : ℂ))) := by
      apply Finset.sum_congr rfl; intro n _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro χ _
      ring
    rw [hrewrite]
    simp_rw [DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) hu, ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext n
    simp only [Finset.mem_filter, ZMod.natCast_eq_natCast_iff]
    exact and_congr_right fun _ => ⟨Nat.ModEq.symm, Nat.ModEq.symm⟩
  have hsplit_char : (∑ χ : DirichletCharacter ℂ m, χ ((c : ZMod m)⁻¹) *
      rieszMeanSum (fun n => χ (n : ZMod m) * (ArithmeticFunction.vonMangoldt n : ℂ)) x) =
      rieszMeanSum (fun n => (1 : DirichletCharacter ℂ m) (n : ZMod m) * (ArithmeticFunction.vonMangoldt n : ℂ)) x +
      ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ m), χ ((c : ZMod m)⁻¹) *
        rieszMeanSum (fun n => χ (n : ZMod m) * (ArithmeticFunction.vonMangoldt n : ℂ)) x := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : DirichletCharacter ℂ m))]
    have h1u : (1 : DirichletCharacter ℂ m) ((c : ZMod m)⁻¹) = 1 :=
      MulChar.one_apply hu_inv
    rw [h1u, one_mul]
  have hprinc : rieszMeanSum (fun n => (1 : DirichletCharacter ℂ m) (n : ZMod m) * (ArithmeticFunction.vonMangoldt n : ℂ)) x =
      rieszMeanSum (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) x -
      ((∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬ Nat.Coprime n m),
        ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / x) : ℝ) : ℂ) := by
    simp only [rieszMeanSum]
    have hcp : ∀ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => Nat.Coprime n m),
        (1 : DirichletCharacter ℂ m) (n : ZMod m) * (ArithmeticFunction.vonMangoldt n : ℂ) * (1 - (n : ℂ) / (x : ℂ)) =
        (ArithmeticFunction.vonMangoldt n : ℂ) * (1 - (n : ℂ) / (x : ℂ)) := by
      intro n hn
      have h1 : (1 : DirichletCharacter ℂ m) (n : ZMod m) = 1 :=
        MulChar.one_apply ((ZMod.isUnit_iff_coprime n m).mpr (Finset.mem_filter.mp hn).2)
      rw [h1, one_mul]
    have hncp : ∀ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬ Nat.Coprime n m),
        (1 : DirichletCharacter ℂ m) (n : ZMod m) * (ArithmeticFunction.vonMangoldt n : ℂ) * (1 - (n : ℂ) / (x : ℂ)) = 0 := by
      intro n hn
      have h0 : (1 : DirichletCharacter ℂ m) (n : ZMod m) = 0 :=
        MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime n m).mp (Finset.mem_filter.mp hn).2)
      rw [h0, zero_mul, zero_mul]
    have hL : (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
        (1 : DirichletCharacter ℂ m) (n : ZMod m) * (ArithmeticFunction.vonMangoldt n : ℂ) * (1 - (n : ℂ) / (x : ℂ))) =
        ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => Nat.Coprime n m),
          (ArithmeticFunction.vonMangoldt n : ℂ) * (1 - (n : ℂ) / (x : ℂ)) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ioc 0 ⌊x⌋₊) (fun n => Nat.Coprime n m)]
      rw [Finset.sum_congr rfl hcp, Finset.sum_eq_zero hncp, add_zero]
    rw [hL, Complex.ofReal_sum,
      ← Finset.sum_filter_add_sum_filter_not (Finset.Ioc 0 ⌊x⌋₊) (fun n => Nat.Coprime n m)]
    push_cast
    ring
  have hnonprinc : ‖∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ m), χ ((c : ZMod m)⁻¹) *
      rieszMeanSum (fun n => χ (n : ZMod m) * (ArithmeticFunction.vonMangoldt n : ℂ)) x‖ ≤
      (m.totient : ℝ) * (13440 * (1 + Real.log (40 * (m : ℝ))) * x ^ (3 / 4 : ℝ)) := by
    calc
      ‖∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ m), χ ((c : ZMod m)⁻¹) *
          rieszMeanSum (fun n => χ (n : ZMod m) * (ArithmeticFunction.vonMangoldt n : ℂ)) x‖
          ≤ ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ m),
              ‖χ ((c : ZMod m)⁻¹) * rieszMeanSum (fun n => χ (n : ZMod m) * (ArithmeticFunction.vonMangoldt n : ℂ)) x‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ m),
            (13440 * (1 + Real.log (40 * (m : ℝ))) * x ^ (3 / 4 : ℝ)) := by
        apply Finset.sum_le_sum; intro χ hχ
        rw [norm_mul]
        have h1 : ‖χ ((c : ZMod m)⁻¹)‖ ≤ 1 := χ.norm_le_one _
        have h2 := rieszMeanSum_twist_vonMangoldt_bound hGRH (Finset.ne_of_mem_erase hχ) hx1
        exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans (by simpa using h2)
      _ = ((Finset.univ.erase (1 : DirichletCharacter ℂ m)).card : ℝ) *
            (13440 * (1 + Real.log (40 * (m : ℝ))) * x ^ (3 / 4 : ℝ)) := by simp
      _ ≤ (m.totient : ℝ) * (13440 * (1 + Real.log (40 * (m : ℝ))) * x ^ (3 / 4 : ℝ)) := by
        have hcard : (Finset.univ.erase (1 : DirichletCharacter ℂ m)).card ≤ m.totient := by
          calc
            (Finset.univ.erase (1 : DirichletCharacter ℂ m)).card
                ≤ (Finset.univ : Finset (DirichletCharacter ℂ m)).card := Finset.card_erase_le
            _ = Nat.card (DirichletCharacter ℂ m) := by rw [Finset.card_univ, Nat.card_eq_fintype_card]
            _ = m.totient := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ m
        have h40 : 0 ≤ Real.log (40 * (m : ℝ)) := Real.log_nonneg (by linarith)
        have hfac : 0 ≤ 13440 * (1 + Real.log (40 * (m : ℝ))) * x ^ (3 / 4 : ℝ) := by positivity
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hfac
  set S_AP : ℝ := ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => n ≡ c [MOD m]),
    ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / x)
  have hphi_pos : (0 : ℝ) < m.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  have hphi_le : (m.totient : ℝ) ≤ m := by exact_mod_cast Nat.totient_le m
  have hRe : (m.totient : ℝ) * S_AP =
      (rieszMeanSum (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) x).re -
      (∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬ Nat.Coprime n m),
        ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / x)) +
      (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ m), χ ((c : ZMod m)⁻¹) *
        rieszMeanSum (fun n => χ (n : ZMod m) * (ArithmeticFunction.vonMangoldt n : ℂ)) x).re := by
    have h := congrArg Complex.re hortho
    rw [hsplit_char, hprinc] at h
    have hL : (((m.totient : ℂ)) * ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => n ≡ c [MOD m]),
        (ArithmeticFunction.vonMangoldt n : ℂ) * (1 - (n : ℂ) / (x : ℂ))).re = (m.totient : ℝ) * S_AP := by
      have heq : (∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => n ≡ c [MOD m]),
          (ArithmeticFunction.vonMangoldt n : ℂ) * (1 - (n : ℂ) / (x : ℂ))) = (S_AP : ℂ) := by
        simp [S_AP]
      rw [heq, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hL] at h
    simpa only [Complex.add_re, Complex.sub_re, Complex.ofReal_re] using h
  have hMain_re : x / 2 - 1 - 107520 * x ^ (3 / 4 : ℝ) ≤
      (rieszMeanSum (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) x).re := by
    have hb := rieszMeanSum_vonMangoldt_bound hGRH hx1
    have hre_abs := (Complex.abs_re_le_norm _).trans hb
    rw [Complex.sub_re, Complex.ofReal_re, abs_le] at hre_abs
    have : 0 ≤ 1 / (2 * x) := by positivity
    linarith [hre_abs.1]
  have hNP_re : -((m.totient : ℝ) * (13440 * (1 + Real.log (40 * (m : ℝ))) * x ^ (3 / 4 : ℝ))) ≤
      (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ m), χ ((c : ZMod m)⁻¹) *
        rieszMeanSum (fun n => χ (n : ZMod m) * (ArithmeticFunction.vonMangoldt n : ℂ)) x).re := by
    have hre_abs := (Complex.abs_re_le_norm _).trans hnonprinc
    exact (abs_le.mp hre_abs).1
  have hnc_bound := noncoprime_vonMangoldt_riesz_le hm2 hx2
  have hS_AP_lower : x / (2 * m) - 1 - 107520 * x ^ (3 / 4 : ℝ) -
      (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log (m : ℝ) -
      13440 * (1 + Real.log (40 * (m : ℝ))) * x ^ (3 / 4 : ℝ) ≤ S_AP := by
    have hphi1 : (1 : ℝ) ≤ m.totient := by exact_mod_cast (Nat.totient_pos.mpr (by omega))
    have h1 : x / 2 - 1 - 107520 * x ^ (3 / 4 : ℝ) - (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log (m : ℝ) -
        (m.totient : ℝ) * (13440 * (1 + Real.log (40 * (m : ℝ))) * x ^ (3 / 4 : ℝ)) ≤
        (m.totient : ℝ) * S_AP := by linarith
    have hdiv : (x / 2 - 1 - 107520 * x ^ (3 / 4 : ℝ) - (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log (m : ℝ) -
        (m.totient : ℝ) * (13440 * (1 + Real.log (40 * (m : ℝ))) * x ^ (3 / 4 : ℝ))) / (m.totient : ℝ) ≤ S_AP :=
      (div_le_iff₀ hphi_pos).mpr (by linarith)
    have hsplit_div : (x / 2 - 1 - 107520 * x ^ (3 / 4 : ℝ) - (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log (m : ℝ) -
        (m.totient : ℝ) * (13440 * (1 + Real.log (40 * (m : ℝ))) * x ^ (3 / 4 : ℝ))) / (m.totient : ℝ) =
        x / (2 * m.totient) - 1 / m.totient - 107520 * x ^ (3 / 4 : ℝ) / m.totient -
        (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log (m : ℝ) / m.totient -
        13440 * (1 + Real.log (40 * (m : ℝ))) * x ^ (3 / 4 : ℝ) := by
      field_simp [hphi_pos.ne']
    rw [hsplit_div] at hdiv
    have ha : x / (2 * m) ≤ x / (2 * m.totient) :=
      div_le_div_of_nonneg_left hx0.le (by positivity) (by linarith)
    have hb : 1 / (m.totient : ℝ) ≤ 1 := div_le_one_of_le₀ hphi1 hphi_pos.le
    have hc : 107520 * x ^ (3 / 4 : ℝ) / (m.totient : ℝ) ≤ 107520 * x ^ (3 / 4 : ℝ) :=
      div_le_self (by positivity) hphi1
    have hd : (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log (m : ℝ) / (m.totient : ℝ) ≤
        (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log (m : ℝ) :=
      div_le_self (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith))) hphi1
    linarith
  have hprime_sum_pos : 0 < ∑ n ∈ ((Finset.Ioc 0 ⌊x⌋₊).filter (fun n => n ≡ c [MOD m])).filter Nat.Prime,
      ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / x) := by
    have hsplit_p : S_AP =
        (∑ n ∈ ((Finset.Ioc 0 ⌊x⌋₊).filter (fun n => n ≡ c [MOD m])).filter Nat.Prime,
          ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / x)) +
        (∑ n ∈ ((Finset.Ioc 0 ⌊x⌋₊).filter (fun n => n ≡ c [MOD m])).filter (fun n => ¬ n.Prime),
          ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / x)) :=
      (Finset.sum_filter_add_sum_filter_not _ Nat.Prime _).symm
    have hcomp_le : (∑ n ∈ ((Finset.Ioc 0 ⌊x⌋₊).filter (fun n => n ≡ c [MOD m])).filter (fun n => ¬ n.Prime),
        ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / x)) ≤
        Real.sqrt x * (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log x := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_).trans (nonprime_vonMangoldt_sum_le hx2)
      · intro n hn
        simp only [Finset.mem_filter] at hn ⊢
        exact ⟨hn.1.1, hn.2⟩
      · intro n hn _
        have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff hx0.le).mp (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).2
        have h1 : 0 ≤ 1 - (n : ℝ) / x := by
          have : (n : ℝ) / x ≤ 1 := (div_le_one hx0).mpr hnx
          linarith
        exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg h1
    have hmargin := linnik_numeric_margin hm
    linarith
  obtain ⟨p, hp_mem, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hprime_sum_pos.ne'
  simp only [Finset.mem_filter, Finset.mem_Ioc, hfl_eq] at hp_mem
  exact ⟨p, hp_mem.2, hp_mem.1.2, hp_mem.1.1.2⟩

private lemma linnik_of_large_bound {M₀ : ℕ}
    (hLarge : ∀ m c : ℕ, M₀ ≤ m → c.Coprime m →
      ∃ p : ℕ, p.Prime ∧ p ≡ c [MOD m] ∧ p ≤ m ^ 6) :
    ∃ L : ℕ, ∀ m c : ℕ, 2 ≤ m → c.Coprime m →
      ∃ p : ℕ, p.Prime ∧ p ≡ c [MOD m] ∧ p ≤ m ^ L := by
  let pairs : Finset (ℕ × ℕ) :=
    ((Finset.Ico 2 M₀) ×ˢ (Finset.range M₀)).filter (fun q => q.2 < q.1 ∧ q.2.Coprime q.1)
  have hex : ∀ q : ℕ × ℕ, ∃ p : ℕ, (q ∈ pairs → p.Prime ∧ p ≡ q.2 [MOD q.1]) := by
    intro q
    by_cases hq : q ∈ pairs
    · obtain ⟨hprod, _, hcop⟩ := Finset.mem_filter.mp hq
      have hm2 : 2 ≤ q.1 := (Finset.mem_Ico.mp (Finset.mem_product.mp hprod).1).1
      obtain ⟨p, _, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq 0 (by omega) hcop
      exact ⟨p, fun _ => ⟨hp, hmod⟩⟩
    · exact ⟨2, fun h => absurd h hq⟩
  choose pf hpf using hex
  let Pmax : ℕ := pairs.sup pf
  refine ⟨max 6 Pmax, fun m c hm2 hcop => ?_⟩
  by_cases hm : M₀ ≤ m
  · obtain ⟨p, hp, hmod, hle⟩ := hLarge m c hm hcop
    refine ⟨p, hp, hmod, hle.trans (Nat.pow_le_pow_right (by omega) (le_max_left 6 Pmax))⟩
  · push Not at hm
    have hc_lt : c % m < m := Nat.mod_lt c (by omega)
    have hq_mem : (m, c % m) ∈ pairs := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨hm2, hm⟩,
        Finset.mem_range.mpr (hc_lt.trans hm)⟩, hc_lt, ?_⟩
      rw [Nat.Coprime, ← Nat.gcd_rec]
      exact hcop.symm.gcd_eq_one
    obtain ⟨hp, hmod⟩ := hpf (m, c % m) hq_mem
    have hmod' : pf (m, c % m) ≡ c [MOD m] := hmod.trans (Nat.mod_modEq c m)
    have hle_Pmax : pf (m, c % m) ≤ Pmax := Finset.le_sup (f := pf) hq_mem
    have hle_pow : Pmax ≤ m ^ max 6 Pmax := by
      calc
        Pmax ≤ 2 ^ Pmax := le_of_lt (Nat.lt_two_pow_self)
        _ ≤ m ^ Pmax := Nat.pow_le_pow_left hm2 Pmax
        _ ≤ m ^ max 6 Pmax := Nat.pow_le_pow_right (by omega) (le_max_right 6 Pmax)
    exact ⟨pf (m, c % m), hp, hmod', hle_Pmax.trans hle_pow⟩

/-- **Linnik's theorem under GRH**: assuming GRH for all Dirichlet `L`-functions, there exists
a uniform exponent `L : ℕ` such that every coprime residue class `c mod m` (`m ≥ 2`) contains
a prime `p ≤ m ^ L`. -/
theorem linnik_of_grh
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      1 / 2 < s.re → χ ≠ 1 ∨ s ≠ 1 → χ.LFunction s ≠ 0) :
    ∃ L : ℕ, ∀ m c : ℕ, 2 ≤ m → c.Coprime m →
      ∃ p : ℕ, p.Prime ∧ p ≡ c [MOD m] ∧ p ≤ m ^ L :=
  linnik_of_large_bound (fun _ _ hm hcop => exists_prime_modEq_le_pow_six_of_grh hGRH hm hcop)

end GoldbachCircleToolkit.RieszLinnikGRH
