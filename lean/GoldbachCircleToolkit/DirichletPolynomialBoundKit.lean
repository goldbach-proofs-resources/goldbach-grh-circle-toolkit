/-
Copyright (c) 2026 the goldbach-grh-circle-toolkit contributors.
Released under Apache 2.0 license as described in the file LICENSE.

Elementary polynomial growth bounds and real-axis sign facts for Dirichlet `L`-functions.

Everything here rests only on the cancellation of initial segments of a nonprincipal
character together with Abel summation; no zero-free region and no hypothesis on zeros is
used.  The module restates, in terms of `DirichletCharacter.LFunction` and `riemannZeta`,
the shapes that recur across the community proof corpus:

* small-power growth of `χ.LFunction` and of its derivative on `Re s ≥ 1 - ε`
  (`LFunction_norm_small_power`, `LFunction_deriv_norm_small_power`);
* a uniform quadratic bound for the `L`-function with the principal pole multiplied away
  (`norm_regularizedLFunction_le`);
* the pole-removed zeta function is bounded by `17` on the disc of radius `7/4` about `2`,
  and `ζ` has negative real part to the left of `1`
  (`riemannZeta_sub_pole_norm_le_seventeen`, `riemannZeta_re_le_of_lt_one`,
  `zeta_re_neg_near_one`, `riemannZeta_re_neg_of_two_third_le`);
* a real quadratic character whose `L`-function has no real zero on `[β, 1]` has positive
  real part at `β` (`quadratic_LFunction_re_pos_of_no_root`).

Attribution. Adapted from `lean/Conjectures/**` of `CGandGameEngineLearner/goldbach-proofs`
at commit `1e0dc60e` (Apache-2.0): the statements of
`LFunction_norm_small_power`
(`lean/Conjectures/EmberEdisonNumberTheory/OaiDickmanSquarefreeCharacterEstimate/PrimeGaps/DirichletGrowth.lean`,
line 516), `LFunction_deriv_norm_small_power` (`PrimeGaps/ZeroFreeBounds.lean`, line 96),
`zetaRegular_norm_le_seventeen` (`PrimeGaps/TaylorBounds.lean`, line 368), `zeta_re_neg_near_one`
and `quadratic_LFunction_re_pos_of_no_root` (`PrimeGaps/SiegelBounds.lean`, lines 238 and 109) and
`norm_regularizedLFunction_le`
(`lean/Conjectures/Goldbach/DeepThreeQuartersExceptionalZeroCriterion.lean`, line 416), in the
namespaces `OAI.LargePrimeGaps` and `GoldbachGrhGrowth`; the same declarations recur in further
files of that repository, some under a different header.  The four `PrimeGaps` files named each
carry, verbatim, the two-line notice

Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/PrimeGaps/SiegelBounds.lean
Apache License 2.0.

(with the last path component replaced by the file's own name in each file).  The file
`Goldbach/DeepThreeQuartersExceptionalZeroCriterion.lean` carries no copyright line; its
docstring credits, for the growth estimates,

DNZJSJ, goldbach-proofs PR #2486, commit f3613cf846dfb3e7fe7d04fe6ce51c6ee25e7d4f (Apache-2.0).

Statements are upstream's (two new: `riemannZeta_re_le_of_lt_one`, `riemannZeta_re_neg_of_two_third_le`;
one with a redundant hypothesis dropped, one written with `riemannZeta s - (s - 1)⁻¹` for
upstream's `zetaRegular s`); proofs are derived here from Mathlib and from
`GoldbachCircleToolkit.RegularizedLSeriesMellinKit`.  The module imports
only `RegularizedLSeriesMellinKit`, `LFunctionConjKit` and `DirichletCharacterArithmeticKit`
on top of Mathlib; a few bridges that exist on `main` in kits whose delivery fragment
cannot currently be exported are redone here as private lemmas, each credited in its
docstring.  Zero external axioms.  See `docs/attribution.d/DirichletPolynomialBoundKit.md`.
-/
import Mathlib
import GoldbachCircleToolkit.RegularizedLSeriesMellinKit
import GoldbachCircleToolkit.LFunctionConjKit
import GoldbachCircleToolkit.DirichletCharacterArithmeticKit

open Complex Set Metric Topology Filter
open scoped BigOperators
open GoldbachCircleToolkit.RegularizedLSeriesMellin

namespace GoldbachCircleToolkit.DirichletPolynomialBound

/-! ### The disc about `2` and a plain growth bound for a regularized series -/

/-- The closed disc of radius `7/4` about `2` lies in `1/4 ≤ Re s` and `‖s‖ ≤ 4`. -/
private theorem closedBall_two_re_norm {s : ℂ} (hs : s ∈ Metric.closedBall 2 (7/4:ℝ)) :
    (1/4:ℝ) ≤ s.re ∧ ‖s‖ ≤ 4 := by
  have hd := Metric.mem_closedBall.mp hs
  have hr := Complex.re_le_norm ((2:ℂ)-s)
  rw [Complex.sub_re,←dist_eq_norm,dist_comm] at hr
  have hn : ‖s‖ ≤ dist s 2+‖(2:ℂ)‖ := by simpa [dist_eq_norm] using norm_add_le (s-2) (2:ℂ)
  norm_num at hr hn
  constructor <;> linarith

/-- Plain growth bound for a regularized Dirichlet series whose discrepancy is bounded by
`D`: `‖regularizedLSeries f c s‖ ≤ ‖c‖ + ‖s‖ D / Re s` on `Re s > 0`. -/
private theorem norm_regularizedLSeries_le {f : ℕ → ℂ} {c : ℂ} {D : ℝ}
    (hb : ∀ t, 1 < t → ‖summatoryDiscrepancy f c t‖ ≤ D) {s : ℂ} (hs : 0 < s.re) :
    ‖regularizedLSeries f c s‖ ≤ ‖c‖+‖s‖*D/s.re := by
  have h := norm_cpowTailIntegral_le (A := summatoryDiscrepancy f c) (u := 1) (D := D)
    zero_lt_one hb hs
  simp only [Real.one_rpow, mul_one] at h
  change ‖c + s * cpowTailIntegral (summatoryDiscrepancy f c) 1 s‖ ≤ _
  calc
    _ ≤ ‖c‖+‖s * cpowTailIntegral (summatoryDiscrepancy f c) 1 s‖ := norm_add_le _ _
    _ ≤ ‖c‖+‖s‖*(D/s.re) := by rw [norm_mul]; gcongr
    _ = _ := by ring

/-! ### Small-power growth of `χ.LFunction` and its derivative -/

/-- Bridge from `χ.LFunction` to the regularized series on `Re s > 0`.  This is
`GoldbachCircleToolkit.RieszLinnikGRH.LFunction_eq_regularizedLSeries` of
`GoldbachCircleToolkit.RieszLinnikGRHKit`, with the same proof.  It is redone here because
the delivery fragment of that kit cannot currently be exported (the desk guard rejects a word
in one of its docstrings), not because the theorem is missing on `main`. -/
private theorem LFunction_eq_regularizedLSeries {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    χ.LFunction s = regularizedLSeries (fun n => χ (n : ZMod q)) 0 s := by
  have hOpen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  have hDiff1 : AnalyticOnNhd ℂ χ.LFunction {z : ℂ | 0 < z.re} :=
    DifferentiableOn.analyticOnNhd
      (fun z _ => (DirichletCharacter.differentiableAt_LFunction χ z (Or.inr hχ)).differentiableWithinAt)
      hOpen
  have hDiff2 : AnalyticOnNhd ℂ (regularizedLSeries (fun n => χ (n : ZMod q)) 0) {z : ℂ | 0 < z.re} :=
    DifferentiableOn.analyticOnNhd
      (fun z hz => (regularizedLSeries_differentiableAt
        (fun t _ => norm_summatoryDiscrepancy_dirichletCharacter_le hχ t) hz).differentiableWithinAt)
      hOpen
  have hev : χ.LFunction =ᶠ[𝓝 (2 : ℂ)] (regularizedLSeries (fun n => χ (n : ZMod q)) 0) := by
    filter_upwards [(continuous_re.isOpen_preimage (Ioi (1:ℝ)) isOpen_Ioi).mem_nhds
      (show (2 : ℂ).re ∈ Ioi (1:ℝ) by simp)] with z hz
    rw [DirichletCharacter.LFunction_eq_LSeries χ hz,
      regularizedLSeries_eq_LSeries_sub (C := 1) (D := (q : ℝ))
        (fun n => χ.norm_le_one _)
        (fun t _ => norm_summatoryDiscrepancy_dirichletCharacter_le hχ t) hz]
    simp
  exact hDiff1.eqOn_of_preconnected_of_eventuallyEq hDiff2 (convex_halfSpace_re_gt 0).isPreconnected
    (show (2 : ℂ) ∈ {z : ℂ | 0 < z.re} by simp) hev hs

/-- Growth of a nonprincipal `L`-function on `Re s > 0`: this is
`GoldbachCircleToolkit.DirichletLRealNonvanishing.nonprincipal_LFunction_norm_le_of_re_pos`
of `GoldbachCircleToolkit.DirichletLRealNonvanishingKit`, obtained here from the bridge above
and `norm_regularizedLSeries_le` instead of from the integral representation.  It is redone
here because the delivery fragment of that kit cannot currently be exported (the desk guard
rejects a word in its docstrings), not because the theorem is missing on `main`. -/
private theorem nonprincipal_LFunction_norm_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (s : ℂ) (hs : 0 < s.re) : ‖χ.LFunction s‖ ≤ ‖s‖ * (q : ℝ) / s.re := by
  rw [LFunction_eq_regularizedLSeries hχ hs]
  have hb := norm_regularizedLSeries_le (f := fun n => χ (n : ZMod q)) (c := 0) (D := (q : ℝ))
    (fun t _ => norm_summatoryDiscrepancy_dirichletCharacter_le hχ t) hs
  simpa using hb

/-- **Small-power growth of a nonprincipal `L`-function.** For `0 < ε ≤ 1/2` there is `K > 0`
such that, uniformly over all moduli and all nonprincipal characters, `‖L(s, χ)‖` is at most
`K ((q + 2)(‖s‖ + 2))^{2ε}` whenever `1 - ε ≤ Re s`.  This is the `LFunction` form of
`GoldbachCircleToolkit.RegularizedLSeriesMellin.norm_regularizedLSeries_le_small_power`, read
through the bridge `LFunction_eq_regularizedLSeries` (on `main`:
`GoldbachCircleToolkit.RieszLinnikGRH.LFunction_eq_regularizedLSeries`). -/
theorem LFunction_norm_small_power {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/2) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ s : ℂ, 1-ε ≤ s.re →
      ‖χ.LFunction s‖ ≤ K*((q+2)*(‖s‖+2))^(2*ε) := by
  obtain ⟨K, hK, h⟩ := norm_regularizedLSeries_le_small_power hε hε1
  refine ⟨K, hK, fun q _ χ hχ s hs => ?_⟩
  have hs0 : 0 < s.re := by linarith
  rw [LFunction_eq_regularizedLSeries hχ hs0]
  have hb := h (fun n => χ (n : ZMod q)) 0 (q : ℝ) (fun n => χ.norm_le_one _) (by simp)
    (fun t _ => norm_summatoryDiscrepancy_dirichletCharacter_le hχ t) s hs
  refine le_trans hb ?_
  have hrpow := Real.rpow_le_rpow (x := ((q:ℝ)+1) * (‖s‖+2)) (y := ((q:ℝ)+2) * (‖s‖+2))
    (by positivity)
    (mul_le_mul_of_nonneg_right (show ((q:ℝ)+1) ≤ ((q:ℝ)+2) by linarith) (by positivity))
    (z := 2*ε) (by positivity)
  exact mul_le_mul_of_nonneg_left hrpow hK.le

/-- **Small-power growth of the derivative.** The same shape for `deriv (χ.LFunction)`, now
on `1 - ε/2 ≤ Re s`: the Cauchy estimate on a disc of radius `ε/2` is applied to the
regularized series (`norm_deriv_regularizedLSeries_le_small_power`) and transferred to
`χ.LFunction` on a neighbourhood through the bridge `LFunction_eq_regularizedLSeries`. -/
theorem LFunction_deriv_norm_small_power {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/2) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ s : ℂ, 1-ε/2 ≤ s.re →
      ‖deriv χ.LFunction s‖ ≤ K*((q+2)*(‖s‖+2))^(2*ε) := by
  obtain ⟨K, hK, h⟩ := norm_deriv_regularizedLSeries_le_small_power hε hε1
  refine ⟨K, hK, fun q _ χ hχ s hs => ?_⟩
  have hs0 : 0 < s.re := by linarith
  have heq : χ.LFunction =ᶠ[𝓝 s] (fun z => regularizedLSeries (fun n => χ (n : ZMod q)) 0 z) := by
    filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds hs0)] with z hz
    exact LFunction_eq_regularizedLSeries hχ hz
  rw [heq.deriv_eq]
  have hb := h (fun n => χ (n : ZMod q)) 0 (q : ℝ) (fun n => χ.norm_le_one _) (by simp)
    (fun t _ => norm_summatoryDiscrepancy_dirichletCharacter_le hχ t) s hs
  refine le_trans hb ?_
  have hrpow := Real.rpow_le_rpow (x := ((q:ℝ)+1) * (‖s‖+2)) (y := ((q:ℝ)+2) * (‖s‖+2))
    (by positivity)
    (mul_le_mul_of_nonneg_right (show ((q:ℝ)+1) ≤ ((q:ℝ)+2) by linarith) (by positivity))
    (z := 2*ε) (by positivity)
  exact mul_le_mul_of_nonneg_left hrpow hK.le

/-! ### A uniform quadratic bound with the principal pole multiplied away -/

/-- The Euler factors of the principal character have product norm at most `q` whenever
`Re s ≥ 0`: each factor has norm at most `2`, and `2 ^ ω(q) ≤ ∏_{p ∣ q} p ≤ q`. -/
private theorem norm_prod_one_sub_cpow_le {q : ℕ} [NeZero q] {s : ℂ} (hs : 0 ≤ s.re) :
    ‖∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))‖ ≤ (q : ℝ) := by
  have hfactor : ∀ p ∈ q.primeFactors, ‖(1 : ℂ) - (p : ℂ) ^ (-s)‖ ≤ 2 := by
    intro p hp
    have hp1 : (1 : ℝ) ≤ p := by
      exact_mod_cast (Nat.Prime.one_le (Nat.prime_of_mem_primeFactors hp))
    have hpz : ((p : ℝ) : ℂ) ^ (-s) = (p : ℂ) ^ (-s) := by rw [Complex.ofReal_natCast]
    have hnorm : ‖((p : ℝ) : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-(s.re)) :=
      Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr (Nat.pos_of_mem_primeFactors hp)) _
    rw [← hpz]
    calc ‖(1 : ℂ) - ((p : ℝ) : ℂ) ^ (-s)‖ ≤ ‖(1 : ℂ)‖ + ‖((p : ℝ) : ℂ) ^ (-s)‖ := norm_sub_le _ _
      _ = 1 + (p : ℝ) ^ (-(s.re)) := by rw [hnorm, norm_one]
      _ ≤ 1 + (p : ℝ) ^ ((0 : ℝ)) := by
        refine add_le_add le_rfl (Real.rpow_le_rpow_of_exponent_le hp1 (neg_nonpos.mpr hs))
      _ = 2 := by norm_num
  have key : ∏ p ∈ q.primeFactors, ‖(1 : ℂ) - (p : ℂ) ^ (-s)‖ ≤ (2 : ℝ) ^ q.primeFactors.card := by
    have h : ∏ p ∈ q.primeFactors, nnNorm ((1 : ℂ) - (p : ℂ) ^ (-s)) ≤
        ((2 : NNReal) ^ q.primeFactors.card) := by
      rw [← Finset.prod_const]
      refine Finset.prod_le_prod fun p hp => ?_
      exact_mod_cast hfactor p hp
    have h' := NNReal.coe_le_coe.mpr h
    rw [NNReal.coe_prod, NNReal.coe_pow] at h'
    simpa using h'
  calc ‖∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))‖
      ≤ ∏ p ∈ q.primeFactors, ‖(1 : ℂ) - (p : ℂ) ^ (-s)‖ := Finset.norm_prod_le _ _
    _ ≤ (2 : ℝ) ^ q.primeFactors.card := key
    _ ≤ ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) := by
      exact_mod_cast Finset.pow_card_le_prod q.primeFactors (fun p => p) 2
        fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ (q : ℝ) := by exact_mod_cast Nat.le_of_dvd (NeZero.pos q) (Nat.prod_primeFactors_dvd q)

/-- The pole-removed zeta function `riemannZeta₀` of Mathlib agrees with the regularized
series of the constant sequence on `Re s > 0`.  On `main` the same fact is
`GoldbachCircleToolkit.RieszLinnikGRH.holoZeta_eq` of
`GoldbachCircleToolkit.RieszLinnikGRHKit` (read through the definition of `holoZeta`); it is
redone here because the delivery fragment of that kit cannot currently be exported (the desk
guard rejects a word in one of its docstrings), not because the theorem is missing on `main`. -/
private theorem riemannZeta₀_eq_regularizedLSeries {s : ℂ} (hs : 0 < s.re) :
    riemannZeta₀ s = regularizedLSeries (fun _ => (1:ℂ)) 1 s := by
  have hOpen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  have hb : ∀ t, 1 < t → ‖summatoryDiscrepancy (fun _ => (1:ℂ)) 1 t‖ ≤ 1 :=
    fun t ht => norm_summatoryDiscrepancy_one_le (zero_lt_one.trans ht).le
  have hDiff1 : AnalyticOnNhd ℂ riemannZeta₀ {z : ℂ | 0 < z.re} :=
    DifferentiableOn.analyticOnNhd
      (fun z _ => (differentiable_riemannZeta₀ z).differentiableWithinAt) hOpen
  have hDiff2 : AnalyticOnNhd ℂ (regularizedLSeries (fun _ => (1:ℂ)) 1) {z : ℂ | 0 < z.re} :=
    DifferentiableOn.analyticOnNhd
      (fun z hz => (regularizedLSeries_differentiableAt hb hz).differentiableWithinAt) hOpen
  have hev : riemannZeta₀ =ᶠ[𝓝 (2 : ℂ)] (regularizedLSeries (fun _ => (1:ℂ)) 1) := by
    filter_upwards [(continuous_re.isOpen_preimage (Ioi (1:ℝ)) isOpen_Ioi).mem_nhds
      (show (2 : ℂ).re ∈ Ioi (1:ℝ) by simp)] with z hz
    have hz1 : z ≠ 1 := by intro h; rw [h] at hz; simp at hz
    have h1 : (fun _ : ℕ => (1 : ℂ)) = (1 : ℕ → ℂ) := rfl
    rw [regularizedLSeries_eq_LSeries_sub (C := 1) (D := 1) (fun _ => by simp) hb hz, h1,
      LSeries_one_eq_riemannZeta hz]
    simp only [riemannZeta₀, hz1, one_div, ↓reduceIte]
  exact hDiff1.eqOn_of_preconnected_of_eventuallyEq hDiff2 (convex_halfSpace_re_gt 0).isPreconnected
    (show (2 : ℂ) ∈ {z : ℂ | 0 < z.re} by simp) hev hs

/-- The pole-removed zeta function `ζ(s) - (s - 1)⁻¹` equals the regularized series of the
constant sequence on `Re s > 0`, `s ≠ 1`. -/
private theorem riemannZeta_sub_inv_eq {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s - (s-1)⁻¹ = regularizedLSeries (fun _ => (1:ℂ)) 1 s := by
  rw [← riemannZeta₀_eq_regularizedLSeries hs]
  simp only [riemannZeta₀, hs1, ↓reduceIte]

/-- `‖holoZeta s‖ ≤ 9 (1 + ‖s‖)^2` on `Re s ≥ 1/8`, written out with the regularized
series; on `main`, `GoldbachCircleToolkit.RieszLinnikGRH.norm_holoZeta_le_of_re_ge` gives
the constant `4` on `Re s ≥ 5/8`. -/
private theorem norm_holoZeta_le_of_re_ge_eighth {s : ℂ} (hs : 1 / 8 ≤ s.re) :
    ‖(1 : ℂ) + (s - 1) * regularizedLSeries (fun _ => (1:ℂ)) 1 s‖ ≤ 9 * (1 + ‖s‖) ^ 2 := by
  have hs0 : 0 < s.re := (by norm_num : (0 : ℝ) < 1 / 8).trans_le hs
  have hb := norm_regularizedLSeries_le (f := fun _ => (1:ℂ)) (c := (1:ℂ)) (D := 1)
    (fun t ht => norm_summatoryDiscrepancy_one_le (zero_lt_one.trans ht).le) hs0
  simp only [norm_one, mul_one] at hb
  have hsub : ‖s - 1‖ ≤ 1 + ‖s‖ := by
    calc ‖s - 1‖ ≤ ‖s‖ + ‖(1:ℂ)‖ := norm_sub_le s 1
      _ = 1 + ‖s‖ := by rw [norm_one, add_comm]
  have hdiv : ‖s‖ / s.re ≤ 8 * ‖s‖ := by
    rw [div_le_iff₀ hs0]; nlinarith [norm_nonneg s]
  have h1 : 1 + (1 + ‖s‖) * (1 + 8 * ‖s‖) = 2 + 9 * ‖s‖ + 8 * ‖s‖ ^ 2 := by ring
  have h2 : 9 * (1 + ‖s‖) ^ 2 = 9 + 18 * ‖s‖ + 9 * ‖s‖ ^ 2 := by ring
  calc ‖(1 : ℂ) + (s - 1) * regularizedLSeries (fun _ => (1:ℂ)) 1 s‖
      ≤ 1 + ‖(s - 1) * regularizedLSeries (fun _ => (1:ℂ)) 1 s‖ := by
         simpa using norm_add_le (1 : ℂ) ((s - 1) * regularizedLSeries (fun _ => (1:ℂ)) 1 s)
     _ = 1 + ‖s - 1‖ * ‖regularizedLSeries (fun _ => (1:ℂ)) 1 s‖ := by rw [norm_mul]
     _ ≤ 1 + (1 + ‖s‖) * (1 + ‖s‖ / s.re) := by gcongr
     _ ≤ 1 + (1 + ‖s‖) * (1 + 8 * ‖s‖) := by gcongr
     _ ≤ 9 * (1 + ‖s‖) ^ 2 := by
       rw [h1, h2]
       nlinarith [sq_nonneg ‖s‖, norm_nonneg s]

open scoped Classical in
/-- **A uniform quadratic bound with the principal pole multiplied away.** For every
character `χ` mod `q` and every `s` with `Re s ≥ 1/8`, the `L`-function of the principal
character with its pole multiplied away, or the `L`-function of a nonprincipal character, is
at most `25 q (1 + ‖s‖)^2`.  The nonprincipal branch is the growth bound
`GoldbachCircleToolkit.DirichletLRealNonvanishing.nonprincipal_LFunction_norm_le_of_re_pos`
(redone above as a private lemma); the principal branch is
`GoldbachCircleToolkit.RieszLinnikGRH.holoZeta_eq` together with
`DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta` and the Euler factor estimate. -/
theorem norm_regularizedLFunction_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 / 8 ≤ s.re) :
    ‖(if χ = 1 then DirichletCharacter.LFunctionTrivChar₁ q s
      else DirichletCharacter.LFunction χ s)‖ ≤ 25 * (q : ℝ) * (1 + ‖s‖) ^ 2 := by
  have hs0 : 0 < s.re := (by norm_num : (0 : ℝ) < 1 / 8).trans_le hs
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hns : 0 ≤ ‖s‖ := norm_nonneg s
  by_cases hχ : χ = 1
  · subst hχ
    rw [ite_eq_left rfl]
    by_cases hs1 : s = 1
    · subst hs1
      simp only [DirichletCharacter.LFunctionTrivChar₁, Function.update_self]
      have h := norm_prod_one_sub_cpow_le (q := q) (s := (1 : ℂ)) (by norm_num)
      simp only [Complex.cpow_neg_one] at h
      have h1 : (1 + ‖(1 : ℂ)‖) ^ 2 = 4 := by norm_num
      rw [h1]
      calc ‖∏ p ∈ q.primeFactors, (1 - (p : ℂ)⁻¹)‖ ≤ (q : ℝ) := h
        _ ≤ 25 * (q : ℝ) * 4 := by nlinarith
    · rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs1,
        DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hs1]
      have hz := riemannZeta_sub_inv_eq hs0 hs1
      have hz' : (s - 1) * riemannZeta s = 1 + (s - 1) * regularizedLSeries (fun _ => (1:ℂ)) 1 s := by
        have h1 : riemannZeta s = (s-1)⁻¹ + regularizedLSeries (fun _ => (1:ℂ)) 1 s := by
          rw [← hz]; ring
        rw [h1, mul_add, mul_inv_cancel₀ (sub_ne_zero.mpr hs1)]
      have hrewrite : (s - 1) * ((∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))) * riemannZeta s) =
          (∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))) *
            ((1 : ℂ) + (s - 1) * regularizedLSeries (fun _ => (1:ℂ)) 1 s) := by
        rw [show (s - 1) * ((∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))) * riemannZeta s) =
          (∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))) * ((s - 1) * riemannZeta s) from by ring, hz']
      rw [hrewrite, norm_mul]
      calc ‖∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))‖ *
            ‖(1 : ℂ) + (s - 1) * regularizedLSeries (fun _ => (1:ℂ)) 1 s‖
          ≤ (q : ℝ) * (9 * (1 + ‖s‖) ^ 2) :=
            mul_le_mul (norm_prod_one_sub_cpow_le hs0.le) (norm_holoZeta_le_of_re_ge_eighth hs)
              (norm_nonneg _) hq
        _ ≤ 25 * (q : ℝ) * (1 + ‖s‖) ^ 2 := by nlinarith [sq_nonneg (1 + ‖s‖)]
  · rw [ite_eq_right hχ]
    have hb := nonprincipal_LFunction_norm_le hχ s hs0
    have hdiv : ‖s‖ / s.re ≤ 8 * ‖s‖ := by
      rw [div_le_iff₀ hs0]; nlinarith [hns]
    calc ‖χ.LFunction s‖ ≤ ‖s‖ * (q : ℝ) / s.re := hb
      _ = (q : ℝ) * (‖s‖ / s.re) := by ring
      _ ≤ (q : ℝ) * (8 * ‖s‖) := mul_le_mul_of_nonneg_left hdiv hq
      _ ≤ 25 * (q : ℝ) * (1 + ‖s‖) ^ 2 := by
          have h2 : ‖s‖ ≤ (1 + ‖s‖) ^ 2 := by nlinarith [sq_nonneg ‖s‖]
          nlinarith [mul_nonneg hq (sq_nonneg ‖s‖)]

/-! ### The pole-removed zeta function and the sign of `ζ` to the left of `1` -/

/-- **The pole-removed zeta function is bounded by `17` on the disc of radius `7/4` about
`2`.** For `s` in that disc with `s ≠ 1`, `‖ζ(s) - (s - 1)⁻¹‖ ≤ 17`. -/
theorem riemannZeta_sub_pole_norm_le_seventeen {s : ℂ} (hs : s ∈ Metric.closedBall 2 (7/4:ℝ))
    (hs1 : s ≠ 1) : ‖riemannZeta s - (s-1)⁻¹‖ ≤ 17 := by
  obtain ⟨hre, hnorm⟩ := closedBall_two_re_norm hs
  have hp : 0 < s.re := by linarith
  rw [riemannZeta_sub_inv_eq hp hs1]
  have hb := norm_regularizedLSeries_le (f := fun _ => (1:ℂ)) (c := (1:ℂ)) (D := 1)
    (fun t ht => norm_summatoryDiscrepancy_one_le (zero_lt_one.trans ht).le) hp
  simp only [norm_one, mul_one] at hb
  have hq : ‖s‖ / s.re ≤ 16 := (div_le_iff₀ hp).mpr (by linarith)
  linarith

/-- **Real part of `ζ` to the left of `1`.** For `0 < β < 1`,
`Re ζ(β) ≤ 1/(β - 1) + 1 + 1/β`: the pole term is `1/(β - 1)`, and the pole-removed part
is a regularized series of norm at most `1 + β / β`. -/
theorem riemannZeta_re_le_of_lt_one {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) :
    (riemannZeta β).re ≤ 1/(β-1) + 1 + 1/β := by
  have hβc : (β : ℂ) ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hre : (0:ℝ) < ((β:ℂ)).re := by simpa using hβ
  have hz := riemannZeta_sub_inv_eq hre hβc
  have hz' : riemannZeta (β : ℂ) =
      ((β : ℂ) - 1)⁻¹ + regularizedLSeries (fun _ => (1:ℂ)) 1 (β : ℂ) := by rw [← hz]; ring
  rw [hz', Complex.add_re]
  rw [show (((β:ℂ)-1)⁻¹).re = 1/(β-1) by
    rw [show ((β:ℂ)-1) = ((β-1:ℝ):ℂ) from by simp,
      ← Complex.ofReal_inv, Complex.ofReal_re, one_div]]
  have hb := norm_regularizedLSeries_le (f := fun _ => (1:ℂ)) (c := (1:ℂ)) (D := 1)
    (fun t ht => norm_summatoryDiscrepancy_one_le (zero_lt_one.trans ht).le) hre
  simp only [norm_one, mul_one] at hb
  rw [show ‖(β:ℂ)‖ = β by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ],
    show ((β:ℂ)).re = β from rfl, div_self hβ.ne'] at hb
  have hre2 := Complex.re_le_norm (regularizedLSeries (fun _ => (1:ℂ)) 1 (β : ℂ))
  have hinv : 1 ≤ 1/β := (le_div_iff₀ hβ).mpr (by linarith)
  linarith

/-- **Negative real part near `1`.** For `99/100 ≤ β < 1`, `Re ζ(β) < 0`. -/
theorem zeta_re_neg_near_one {β : ℝ} (hβ : 99/100 ≤ β) (hβ1 : β < 1) :
    (riemannZeta β).re < 0 := by
  have h := riemannZeta_re_le_of_lt_one ((by norm_num : (0:ℝ) < 99/100).trans_le hβ) hβ1
  have h1 : 1/(β-1) ≤ -100 := (div_le_iff_of_neg (by linarith : β-1 < 0)).mpr (by linarith)
  have h2 : 1/β ≤ 100/99 := (div_le_iff₀ (by linarith : 0 < β)).mpr (by linarith)
  linarith

/-- **Negative real part on `2/3 ≤ β < 1`.** The same estimate gives `Re ζ(β) < 0` from
`2/3` to `1`, which contains the range of `zeta_re_neg_near_one`. -/
theorem riemannZeta_re_neg_of_two_third_le {β : ℝ} (hβ : 2/3 ≤ β) (hβ1 : β < 1) :
    (riemannZeta β).re < 0 := by
  have h := riemannZeta_re_le_of_lt_one ((by norm_num : (0:ℝ) < 2/3).trans_le hβ) hβ1
  have h1 : 1/(β-1) ≤ -3 := (div_le_iff_of_neg (by linarith : β-1 < 0)).mpr (by linarith)
  have h2 : 1/β ≤ 3/2 := (div_le_iff₀ (by linarith : 0 < β)).mpr (by linarith)
  linarith

/-! ### A real quadratic character with no real zero on `[β, 1]` -/

/-- `LSeries (ζ * χ) s = ζ(s) L(s, χ)` for `Re s > 1`. -/
private theorem LSeries_zetaMul_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) : LSeries χ.zetaMul s = riemannZeta s * χ.LFunction s := by
  have hz : LSeriesSummable (fun n => (ArithmeticFunction.zeta : ArithmeticFunction ℂ) n) s := by
    apply LSeriesSummable_of_bounded_of_one_lt_re (m := 1) _ hs
    intro n hn
    simp [hn]
  have hc : LSeriesSummable (toArithmeticFunction (fun n => χ (n : ZMod q))) s :=
    (LSeriesSummable_congr s (fun {n} hn =>
      (DirichletCharacter.apply_eq_toArithmeticFunction_apply χ hn).symm)).mpr
      (DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs)
  rw [DirichletCharacter.zetaMul, ArithmeticFunction.LSeries_mul' hz hc,
    LSeries_congr (fun {n} hn => (DirichletCharacter.apply_eq_toArithmeticFunction_apply χ hn).symm),
    DirichletCharacter.LFunction_eq_LSeries χ hs,
    LSeries_congr (s := s) (f := fun n => (ArithmeticFunction.zeta : ArithmeticFunction ℂ) n)
      (g := (1 : ℕ → ℂ)) (fun {n} hn => by simp [hn]),
    LSeries_one_eq_riemannZeta hs]

open scoped ComplexOrder in
/-- A real quadratic character has positive real part on `1 < x`.  On `main` this is
covered by `GoldbachCircleToolkit.DirichletLRightHalfPlane.real_character_LFunction_pos_of_one_le`
of `GoldbachCircleToolkit.DirichletLRightHalfPlaneKit`; the proof here is upstream's.  It is
redone here because the delivery fragment of that kit cannot currently be exported (the desk
guard rejects a word in a section title), not because the theorem is missing on `main`. -/
private theorem quadratic_LFunction_re_pos_of_one_lt {q : ℕ} [NeZero q]    {χ : DirichletCharacter ℂ q} (hχ2 : χ ^ 2 = 1) {x : ℝ} (hx : 1 < x) :
    0 < (χ.LFunction (x : ℂ)).re := by
  have hp := LSeries.positive (DirichletCharacter.zetaMul_nonneg hχ2)
    (χ.isMultiplicative_zetaMul.map_one ▸ zero_lt_one)
    (lt_of_le_of_lt (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
      (fun y hy => χ.LSeriesSummable_zetaMul (by exact_mod_cast hy)))
      (show (1:EReal) < x by exact_mod_cast hx))
  rw [LSeries_zetaMul_eq χ (by exact_mod_cast hx)] at hp
  have hr := (Complex.pos_iff.mp hp).1
  rw [Complex.mul_re, riemannZeta_im_eq_zero_of_one_lt hx, zero_mul, sub_zero] at hr
  exact (mul_pos_iff.mp hr).resolve_right (fun h => (riemannZeta_re_pos_of_one_lt hx).not_ge h.1.le) |>.2

/-- A real quadratic character has positive real part at `1`.  On `main` this is covered by
`GoldbachCircleToolkit.DirichletLRightHalfPlane.real_character_LFunction_pos_of_one_le`;
the proof here is upstream's.  It is redone here because the delivery fragment of that kit
cannot currently be exported (the desk guard rejects a word in a section title), not because
the theorem is missing on `main`. -/
private theorem quadratic_LFunction_re_pos_one {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hχ2 : χ ^ 2 = 1) : 0 < (χ.LFunction ((1:ℝ) : ℂ)).re := by
  have hreal : ∀ a : ZMod q, (χ a).im = 0 :=
    GoldbachCircleToolkit.DirichletCharacterArithmetic.quadratic_character_im hχ2
  have hc : Continuous (fun x : ℝ => (χ.LFunction (x : ℂ)).re) :=
    Complex.continuous_re.comp ((DirichletCharacter.differentiable_LFunction hχ).continuous.comp
      Complex.continuous_ofReal)
  have hn : 0 ≤ (χ.LFunction ((1:ℝ) : ℂ)).re := by
    apply ge_of_tendsto (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
      Tendsto (fun x : ℝ => (χ.LFunction (x : ℂ)).re) (𝓝[>] (1:ℝ)) (𝓝 ((χ.LFunction ((1:ℝ):ℂ)).re)))
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (quadratic_LFunction_re_pos_of_one_lt hχ2 hx).le
  refine lt_of_le_of_ne hn ?_
  intro he
  apply DirichletCharacter.LFunction_apply_one_ne_zero hχ
  apply Complex.ext
  · simpa using he.symm
  · simpa using GoldbachCircleToolkit.LFunctionConj.im_LFunction_ofReal_eq_zero χ hχ hreal 1

/-- **No real zero on `[β, 1]` forces positive real part at `β`.** Let `χ` be a real
nonprincipal character (`χ ≠ 1`, `χ ^ 2 = 1`) and `β ≤ 1`. If `L(x, χ) ≠ 0` for every real
`x ∈ [β, 1]`, then `Re L(β, χ) > 0`.  Since `L(x, χ)` is real for real `x`
(`GoldbachCircleToolkit.LFunctionConj.im_LFunction_ofReal_eq_zero`) and positive at `1`, a
nonpositive real part at `β` would give a zero in between by the intermediate value theorem.
Compare `GoldbachCircleToolkit.DirichletLRealNonvanishing.LFunction_re_pos_of_nonneg_partial_sums`,
which concludes positivity from nonnegative initial segments of `χ`; the hypothesis here is
the absence of zeros instead, so neither statement implies the other. -/
theorem quadratic_LFunction_re_pos_of_no_root {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (hχ2 : χ ^ 2 = 1)
    {β : ℝ} (hβ1 : β ≤ 1)
    (hz : ∀ x ∈ Set.Icc β 1, χ.LFunction x ≠ 0) : 0 < (χ.LFunction β).re := by
  have hreal : ∀ a : ZMod q, (χ a).im = 0 :=
    GoldbachCircleToolkit.DirichletCharacterArithmetic.quadratic_character_im hχ2
  have him : ∀ x : ℝ, (χ.LFunction (x : ℂ)).im = 0 :=
    fun x => GoldbachCircleToolkit.LFunctionConj.im_LFunction_ofReal_eq_zero χ hχ hreal x
  have hpos1 := quadratic_LFunction_re_pos_one hχ hχ2
  have hc : Continuous (fun x : ℝ => (χ.LFunction (x : ℂ)).re) :=
    Complex.continuous_re.comp ((DirichletCharacter.differentiable_LFunction hχ).continuous.comp
      Complex.continuous_ofReal)
  by_contra hcon
  push Not at hcon
  obtain ⟨x, hx, hxe⟩ := intermediate_value_Icc hβ1 hc.continuousOn
    (show (0:ℂ).re ∈ Set.Icc ((χ.LFunction (β:ℂ)).re) ((χ.LFunction ((1:ℝ):ℂ)).re) from
      ⟨hcon, hpos1.le⟩)
  apply hz x hx
  apply Complex.ext
  · simpa using hxe
  · simpa using him x

end GoldbachCircleToolkit.DirichletPolynomialBound
