/-
Copyright (c) 2026 the goldbach-grh-circle-toolkit contributors.
Released under Apache 2.0 license as described in the file LICENSE.

Portions adapted from proof files of CGAndGameEngineLearner/goldbach-proofs at commit 1e0dc60e,
both Apache-2.0: lean/Conjectures/EmberEdisonNumberTheory/OaiLargePrimeGapDensity/PrimeGaps/MellinSmoothing.lean
(lines 391-475) and lean/Conjectures/EmberEdisonNumberTheory/OaiDickmanMertensInputs/PrimeNumberTheoremAnd/Erdos970/MertensClassical.lean
(line 1193). The first file carries the notice: SPDX-License-Identifier: Apache-2.0; adapted
from openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, https://github.com/openai/math,
source OAI.NumberTheory.PrimeGaps.MellinSmoothing. The second file carries the notice: adapted
from AlexKontorovich/PrimeNumberTheoremAnd at c39a751132c88b6e8080b74c74023fd95b3d8be0,
Apache License 2.0. This file is a modified version: selected declarations, renamed, placed in
a new namespace, with one statement generalized to complex exponents; the list of changes is in
docs/attribution.d/MellinInverseBasicKit.md.

# The pole Riesz kernel as an inverse Mellin transform, and integrability on a half-line

Mathlib defines the inverse Mellin transform on the vertical line Re s = sigma
(Mathlib/Analysis/MellinTransform.lean) by mellinInv sigma f x = (1 / (2 pi)) times the
integral over y of x ^ (-(sigma + y i)) * f (sigma + y i), and Complex.VerticalIntegrable f
sigma as the convergence predicate. The proof files of goldbach-proofs use those two
definitions directly and re-prove, in dozens of files each, a layer of basic facts about
them. This module holds the part of that layer that was not yet in this toolkit:

* poleRieszKernel: the Riesz mean kernel with one extra pole, so that its Mellin transform
  is 1 / ((s - 1) s (s + 1)) instead of 1 / (s (s + 1));
* hasMellin_poleRieszKernel: that Mellin transform, for Re s > 1;
* poleRiesz_verticalIntegrable: 1 / ((s - 1) s (s + 1)) is vertically integrable when sigma > 1;
* poleRiesz_mellinInv: the inverse Mellin transform of 1 / ((s - 1) s (s + 1)) on the line
  Re s = sigma > 1 is poleRieszKernel, at every y > 0;
* poleRieszKernel_continuousAt and poleRieszKernel_inv: regularity, and the closed form at 1 / x;
* integrableOn_Ioi_mul_cpow_of_norm_le and integrableOn_Ioi_mul_rpow_neg_of_abs_le: an
  integrability criterion on Ioi c for x ^ (-s) against a function of power growth.

Additivity and scalar multiplicativity of mellinInv, integrability of its integrand, the
two-factor denominator 1 / (s (s + 1)), the Riesz mean kernel and the bounded-remainder tail
integral are already in MellinInvVerticalKit and RegularizedLSeriesMellinKit and are not
repeated here; the docstrings name the corresponding results.

Main theorems (namespace GoldbachCircleToolkit.MellinInverseBasic):
hasMellin_poleRieszKernel, poleRiesz_verticalIntegrable, poleRiesz_mellinInv,
poleRieszKernel_continuousAt, poleRieszKernel_inv, integrableOn_Ioi_mul_cpow_of_norm_le,
integrableOn_Ioi_mul_rpow_neg_of_abs_le.
-/
import GoldbachCircleToolkit.RegularizedLSeriesMellinKit

open Complex hiding exp log
open MeasureTheory Set Filter
open GoldbachCircleToolkit.RegularizedLSeriesMellin

namespace GoldbachCircleToolkit.MellinInverseBasic

/-! ### The pole Riesz kernel -/

/-- The pole Riesz kernel: the Riesz mean kernel `rieszMeanKernel` of
`RegularizedLSeriesMellinKit` multiplied by `(1 / 2) * (y ^ (-1) - 1)`, so that its Mellin
transform acquires the pole `1 / (s - 1)`. -/
noncomputable def poleRieszKernel (y : ℝ) : ℂ :=
  (1 / 2 : ℂ) * ((y : ℂ) ^ (-1 : ℂ) * rieszMeanKernel y - rieszMeanKernel y)

/-- Mellin transform of the pole Riesz kernel: `1 / ((s - 1) s (s + 1))` for `Re s > 1`.
This is `GoldbachCircleToolkit.RegularizedLSeriesMellin.hasMellin_rieszMeanKernel` shifted by
one: the factor `t ^ (-1)` moves `s` to `s - 1`, where the two-factor formula applies, and
the two Riesz means are combined by splitting the difference of the two reciprocals. -/
theorem hasMellin_poleRieszKernel {s : ℂ} (hs : 1 < s.re) :
    HasMellin poleRieszKernel s (1 / ((s - 1) * s * (s + 1))) := by
  have h₀ := hasMellin_rieszMeanKernel (s := s) (by linarith)
  have h₁ := hasMellin_rieszMeanKernel (s := s + -1) (by simp; linarith)
  have hshift : MellinConvergent (fun t : ℝ => (t : ℂ) ^ (-1 : ℂ) • rieszMeanKernel t) s :=
    MellinConvergent.cpow_smul.mpr h₁.1
  have hm := mellin_cpow_smul rieszMeanKernel s (-1)
  have hh := hasMellin_sub hshift h₀.1
  rw [hm, h₁.2, h₀.2] at hh
  have hhalf := hasMellin_const_smul hh.1 (1 / 2 : ℂ)
  rw [hh.2] at hhalf
  have he : (1 / 2 : ℂ) • (1 / ((s + -1) * (s + -1 + 1)) - 1 / (s * (s + 1))) =
      1 / ((s - 1) * s * (s + 1)) := by
    have hs0 : s ≠ 0 := by
      intro h; simp [h] at hs; linarith
    have hs1 : s - 1 ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hs2 : s + 1 ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    rw [show s + -1 + 1 = s by ring, ← sub_eq_add_neg]
    simp only [smul_eq_mul]
    field_simp
    ring
  rw [he] at hhalf
  have hhalf' : HasMellin
      (fun t : ℝ => (1 / 2 : ℂ) * ((t : ℂ) ^ (-1 : ℂ) * rieszMeanKernel t - rieszMeanKernel t)) s
      (1 / ((s - 1) * s * (s + 1))) := by
    simpa only [smul_eq_mul] using hhalf
  exact hhalf'

/-- The pole Riesz kernel is continuous at every `y > 0`. -/
theorem poleRieszKernel_continuousAt {y : ℝ} (hy : 0 < y) : ContinuousAt poleRieszKernel y := by
  have hr : ContinuousAt (fun t : ℝ => (t : ℂ)) y := Complex.continuous_ofReal.continuousAt
  have heq : (fun t : ℝ => (t : ℂ) ^ (-1 : ℂ)) = (fun t : ℝ => (t : ℂ)⁻¹) :=
    funext (fun t => Complex.cpow_neg_one _)
  have hinv : ContinuousAt (fun t : ℝ => (t : ℂ) ^ (-1 : ℂ)) y := by
    rw [heq]
    exact hr.inv₀ (Complex.ofReal_ne_zero.mpr hy.ne')
  have hk := rieszMeanKernel_continuousAt hy
  exact continuousAt_const.mul ((hinv.mul hk).sub hk)

/-- `s ↦ 1 / ((s - 1) s (s + 1))` is integrable on every vertical line `Re s = σ` with `σ > 1`.
On such a line the extra factor `1 / (s - 1)` has modulus at most `1 / (σ - 1)`, so this is
`GoldbachCircleToolkit.RegularizedLSeriesMellin.verticalIntegrable_one_div_mul_add_one` (the
two-factor statement, valid for `σ ≥ 1`) multiplied by a bounded continuous function. -/
theorem poleRiesz_verticalIntegrable {σ : ℝ} (hσ : 1 < σ) :
    VerticalIntegrable (fun s : ℂ => 1 / ((s - 1) * s * (s + 1))) σ := by
  have hline : Continuous (fun t : ℝ => (σ : ℂ) + (t : ℂ) * I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hA0 : Continuous (fun t : ℝ => (σ : ℂ) + (t : ℂ) * I - 1) :=
    hline.sub continuous_const
  have hA : Continuous (fun t : ℝ => 1 / ((σ : ℂ) + (t : ℂ) * I - 1)) := by
    apply Continuous.div continuous_const hA0
    intro t h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hAbound (t : ℝ) : ‖1 / ((σ : ℂ) + (t : ℂ) * I - 1)‖ ≤ 1 / (σ - 1) := by
    rw [norm_div, norm_one]
    exact one_div_le_one_div_of_le (by linarith)
      (by simpa using Complex.re_le_norm ((σ : ℂ) + (t : ℂ) * I - 1))
  have hI : Integrable (fun t : ℝ => 1 / (((σ : ℂ) + (t : ℂ) * I) * ((σ : ℂ) + (t : ℂ) * I + 1))) :=
    verticalIntegrable_one_div_mul_add_one hσ.le
  have hbnd : ∀ᵐ t : ℝ, ‖1 / ((σ : ℂ) + (t : ℂ) * I - 1)‖ ≤ 1 / (σ - 1) := by
    filter_upwards [] with t
    exact hAbound t
  have hprod : Integrable (fun t : ℝ =>
      (1 / ((σ : ℂ) + (t : ℂ) * I - 1)) *
        (1 / (((σ : ℂ) + (t : ℂ) * I) * ((σ : ℂ) + (t : ℂ) * I + 1)))) :=
    hI.bdd_mul hA.aestronglyMeasurable hbnd
  unfold VerticalIntegrable
  refine hprod.congr ?_
  filter_upwards [] with t
  rw [one_div_mul_one_div, mul_assoc]

/-- Inverse Mellin transform of `1 / ((s - 1) s (s + 1))` on the line `Re s = σ > 1` is the
pole Riesz kernel, at every `y > 0`. This generalizes
`GoldbachCircleToolkit.RieszLinnikGRH.mellinInv_pole_term`, which is the single case
`σ = 2`, `y = 1 / x` with the closed form `poleRieszKernel_inv` already evaluated. -/
theorem poleRiesz_mellinInv {σ y : ℝ} (hσ : 1 < σ) (hy : 0 < y) :
    mellinInv σ (fun s : ℂ => 1 / ((s - 1) * s * (s + 1))) y = poleRieszKernel y := by
  have hm (t : ℝ) : mellin poleRieszKernel (σ + t * I) =
      1 / ((σ + t * I - 1) * (σ + t * I) * (σ + t * I + 1)) :=
    (hasMellin_poleRieszKernel (by simpa using hσ)).2
  have hf : VerticalIntegrable (mellin poleRieszKernel) σ := by
    unfold VerticalIntegrable
    simp_rw [hm]
    exact poleRiesz_verticalIntegrable hσ
  rw [← mellinInv_mellin_eq σ poleRieszKernel hy (hasMellin_poleRieszKernel (by simpa using hσ)).1
    hf (poleRieszKernel_continuousAt hy)]
  simp only [mellinInv, hm]

/-- Closed form of the pole Riesz kernel at `1 / x` for `x ≥ 1`. -/
theorem poleRieszKernel_inv {x : ℝ} (hx : 1 ≤ x) :
    poleRieszKernel (1 / x) = ((x / 2 - 1 + 1 / (2 * x) : ℝ) : ℂ) := by
  have hx0 : 0 < x := by linarith
  have hy : 0 < 1 / x := one_div_pos.mpr hx0
  have hy1 : 1 / x ≤ 1 := (div_le_one hx0).mpr hx
  rw [poleRieszKernel, rieszMeanKernel_eq_max hy, max_eq_left (by linarith : 0 ≤ 1 - 1 / x)]
  simp only [Complex.cpow_neg_one, Complex.ofReal_div, Complex.ofReal_one, inv_div, div_one,
    Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hn : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
  field_simp
  ring

/-! ### Integrability on a half-line -/

/-- Integrability criterion on a half-line, complex exponents: if `f` is measurable and
`‖f x‖ ≤ B x ^ a` on `Ioi c`, then `x ↦ f x * x ^ (-s)` is integrable on `Ioi c` whenever
`a + 1 < Re s`. The criterion is clear for the dominating function `B x ^ (a - Re s)` and
transfers by the triangle inequality. This statement with a complex exponent and a power-growth
bound is new here; the real-exponent form
`integrableOn_Ioi_mul_rpow_neg_of_abs_le` below is the one the proof files carry.
`GoldbachCircleToolkit.RegularizedLSeriesMellin.cpowTailIntegral_integrableOn` is the case of
a bounded `f` (bound `D`, so `a = 0`) and exponent `s + 1` on `Ioi u`, with `u > 0` and
`Re s > 0`. -/
theorem integrableOn_Ioi_mul_cpow_of_norm_le {c B a : ℝ} {s : ℂ} (hc : 0 < c)
    (has : a + 1 < s.re) {f : ℝ → ℂ} (hf : Measurable f)
    (hbound : ∀ x ∈ Set.Ioi c, ‖f x‖ ≤ B * x ^ a) :
    IntegrableOn (fun x => f x * (x : ℂ) ^ (-s)) (Set.Ioi c) := by
  have hg : IntegrableOn (fun x => B * x ^ (a - s.re)) (Set.Ioi c) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : a - s.re < -1) hc).const_mul B
  have hcpow : AEStronglyMeasurable (fun x : ℝ => (x : ℂ) ^ (-s)) (volume.restrict (Set.Ioi c)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro x hx
    have hxpos : 0 < x := hc.trans hx
    exact (Complex.continuousAt_ofReal_cpow_const x (-s)
      (Or.inr (by simpa using hxpos.ne'))).continuousWithinAt
  refine hg.mono' ((hf.aestronglyMeasurable.restrict).mul hcpow) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hxpos : 0 < x := hc.trans hx
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hxpos, neg_re]
  calc ‖f x‖ * x ^ (-s.re) ≤ (B * x ^ a) * x ^ (-s.re) :=
        mul_le_mul_of_nonneg_right (hbound x hx) (Real.rpow_pos_of_pos hxpos _).le
    _ = B * x ^ (a - s.re) := by rw [mul_assoc, ← Real.rpow_add hxpos, sub_eq_add_neg]

/-- Integrability criterion on a half-line, real exponents: if `f` is measurable and
`|f x| ≤ B x ^ a` on `Ioi c`, then `x ↦ f x * x ^ (-s)` is integrable on `Ioi c` whenever
`a + 1 < s`. This is the real-exponent form of
`integrableOn_Ioi_mul_cpow_of_norm_le`, of which it is the real part. -/
theorem integrableOn_Ioi_mul_rpow_neg_of_abs_le {c B a s : ℝ} (hc : 0 < c) (has : a + 1 < s)
    {f : ℝ → ℝ} (hf : Measurable f) (hbound : ∀ x ∈ Set.Ioi c, |f x| ≤ B * x ^ a) :
    IntegrableOn (fun x => f x * x ^ (-s)) (Set.Ioi c) := by
  have h := (integrableOn_Ioi_mul_cpow_of_norm_le (c := c) (B := B) (a := a) (s := (s : ℂ)) hc
    (by simpa using has) (f := fun x => (f x : ℂ)) (Complex.measurable_ofReal.comp hf)
    (fun x hx => by simpa [Real.norm_eq_abs] using hbound x hx)).re
  refine h.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hxpos : 0 < x := hc.trans hx
  have e : ((x ^ (-s) : ℝ) : ℂ) = (x : ℂ) ^ (-(s : ℂ)) := by
    rw [Complex.ofReal_cpow hxpos.le]
    simp
  rw [← e, ← Complex.ofReal_mul]
  simp

end GoldbachCircleToolkit.MellinInverseBasic
