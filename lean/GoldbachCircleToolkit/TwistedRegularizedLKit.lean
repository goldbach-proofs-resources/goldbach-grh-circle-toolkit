/-
Copyright (c) 2026 the goldbach-grh-circle-toolkit contributors.
Released under Apache 2.0 license as described in the file LICENSE.

Regularized L-functions of Dirichlet characters and their basic analytic properties.

For a Dirichlet character χ modulo q, `regularizedL χ` is the L-function `LFunction χ` when χ
is nonprincipal, and the function `LFunctionTrivChar₁ q` (in Mathlib: the L-function of the
principal character with its pole at `s = 1` multiplied away) when χ is principal. The result is
an entire function that is nonzero at `s = 1`, nonzero on the closed right half-plane `Re s ≥ 1`,
bounded below by `1/4` on the line `Re s = 2`, of finite analytic order everywhere, with divisor
given by that order, and with only finitely many zeros on each compact rectangle.

Main declarations (namespace `GoldbachCircleToolkit.TwistedRegularizedL`):
* definitions `regularizedL`, `principalFlag`, `twistedCoefficient`;
* `analytic_regularizedL`, `regularizedL_ne_zero_at_one`, `norm_regularizedL_anchor`;
* `logDeriv_regularizedL_eq`, `LSeries_twistedCoefficient_eq_neg_logDeriv_regularizedL`;
* `analyticOrderNatAt_pos_iff_of_analyticAt_ne_top`, `regularizedL_analyticOrder_ne_top`,
  `regularizedL_analyticOrderNatAt_pos_iff`, `regularizedL_divisor_apply`;
* `regularizedL_ne_zero_ge_one`, `finite_box_zeros`.

Adapted from `lean/Conjectures/Goldbach/ChenCoprimeShiftProducts.lean` in the repository
`CGandGameEngineLearner/goldbach-proofs` at commit `1e0dc60e` (Apache-2.0): the definitions and
the statements and proofs of the theorems carrying the same names. That file carries no
copyright or licence notice; the licence is the one of the repository. The private lower bound
of the L-function on the line `Re s = 2` is adapted from `FrontierNoSiegelZero.lean` in the same
repository, whose header says, verbatim:

Absolute real zero gap for quadratic Dirichlet characters.
The arithmetic and determinant argument adapts OpenAI's openai/math,
revision 3344da59991ed94f9ba711217b29c1d760badfae, under the Apache License 2.0.
The interpolation proof and bridge are by Joseph M. Reilly, copyright 2026,
from jmreilly1113/siegel-zeros-audit, revision 24bcdd89ad7bc09b228cf8437831520632686de9,
under the Apache License 2.0. The Mertens estimates adapt PrimeNumberTheoremAnd,
IEANTN/Mertens.lean, revision c39a751132c88b6e8080b74c74023fd95b3d8be0, under the same license.
This version adapts the selected declarations to the project's library, proves the
analytic estimate using a local disk expansion, and transfers the primitive gap
to arbitrary quadratic characters. The local analytic sources are credited below.

New are the general order lemma and the series form of the logarithmic derivative. See
`docs/attribution.d/TwistedRegularizedLKit.md`.
-/
import Mathlib

open Complex DirichletCharacter Set MeromorphicOn
open scoped Topology

namespace GoldbachCircleToolkit.TwistedRegularizedL

/-! ### The regularized L-function and the twisted coefficients -/

/-- The regularized L-function of a Dirichlet character χ modulo q: the L-function of χ when χ is
nonprincipal, and the L-function of the principal character with its pole at `s = 1` multiplied
away (`LFunctionTrivChar₁`) when χ is principal. -/
noncomputable def regularizedL {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : ℂ → ℂ := by
  classical
  exact if χ = 1 then LFunctionTrivChar₁ q else LFunction χ

/-- The principal-character flag: `1` when χ is principal and `0` otherwise. -/
noncomputable def principalFlag {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ := by
  classical
  exact if χ = 1 then 1 else 0

/-- The von Mangoldt function twisted by the Dirichlet character χ. -/
noncomputable def twistedCoefficient {q : ℕ} (χ : DirichletCharacter ℂ q) : ℕ → ℂ :=
  (fun n : ℕ => χ (n : ZMod q)) * (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))

/-! ### Entirety, the value at one, and the anchor on the line `Re s = 2` -/

/-- The regularized L-function is entire. -/
theorem analytic_regularizedL {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    AnalyticOnNhd ℂ (regularizedL χ) univ := by
  intro s _
  by_cases hχ : χ = 1
  · simpa only [regularizedL, hχ, ite_true] using (differentiable_LFunctionTrivChar₁ q).analyticAt s
  · simpa only [regularizedL, hχ, ite_false] using (differentiable_LFunction hχ).analyticAt s

/-- The regularized L-function does not vanish at `s = 1`. -/
theorem regularizedL_ne_zero_at_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    regularizedL χ 1 ≠ 0 := by
  by_cases hχ : χ = 1
  · simpa only [regularizedL, hχ, ite_true] using LFunctionTrivChar₁_apply_one_ne_zero q
  · simpa only [regularizedL, hχ, ite_false] using LFunction_apply_one_ne_zero hχ

/-- Summability of the inverse squares shifted by `k`. -/
private theorem summable_inv_sq_shift (k : ℕ) :
    Summable (fun n : ℕ ↦ (((n + k : ℕ) : ℝ) ^ 2)⁻¹) :=
  (summable_nat_add_iff (f := fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) k).mpr
    (Real.summable_nat_pow_inv.mpr (by decide))

/-- The tail of the inverse squares from `2` on is at most `3/4`. -/
private theorem inv_sq_tail_le_three_fourths :
    (∑' n : ℕ, (((n + 2 : ℕ) : ℝ) ^ 2)⁻¹) ≤ (3 / 4 : ℝ) := by
  let u : ℕ → ℝ := fun n ↦ ((n + 2 : ℕ) : ℝ)⁻¹
  have hTail : (∑' n : ℕ, (((n + 3 : ℕ) : ℝ) ^ 2)⁻¹) ≤ (1 / 2 : ℝ) := by
    apply le_of_tendsto' (summable_inv_sq_shift 3).hasSum.tendsto_sum_nat
    intro n
    calc
      _ ≤ ∑ m ∈ Finset.range n, (u m - u (m + 1)) := by
        apply Finset.sum_le_sum
        intro m _
        have hm₂ : 0 < (m : ℝ) + 2 := by positivity
        have hm₃ : 0 < (m : ℝ) + 3 := by positivity
        calc
          _ ≤ (((m : ℝ) + 2) * ((m : ℝ) + 3))⁻¹ := by
            rw [Nat.cast_add, Nat.cast_ofNat]
            apply inv_anti₀ (mul_pos hm₂ hm₃)
            rw [pow_two]
            exact mul_le_mul_of_nonneg_right (by linarith) hm₃.le
          _ = _ := by
            simp only [u, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
            rw [show (m : ℝ) + 1 + 2 = (m : ℝ) + 3 by ring]
            field_simp [hm₂.ne', hm₃.ne']
            ring
      _ = u 0 - u n := Finset.sum_range_sub' u n
      _ ≤ _ := (sub_le_self _ (by dsimp [u]; positivity)).trans_eq (by norm_num [u])
  have hSplit := (summable_inv_sq_shift 2).sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, Nat.zero_add, Nat.add_assoc,
    show (1 + 2 : ℕ) = 3 by decide, Nat.cast_ofNat] at hSplit
  rw [← hSplit, show ((2 : ℝ) ^ 2)⁻¹ = 1 / 4 by norm_num]
  linarith only [hTail]

/-- A uniform positive lower bound for the L-function on the line `Re s = 2`. -/
private theorem one_fourth_le_norm_LFunction_anchor {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (t : ℝ) :
    (1 / 4 : ℝ) ≤ ‖χ.LFunction (⟨2, t⟩ : ℂ)‖ := by
  let s : ℂ := ⟨2, t⟩
  let term : ℕ → ℂ := LSeries.term (fun n : ℕ ↦ χ (n : ZMod q)) s
  have hs : 1 < s.re := by norm_num [s]
  have hTerm : Summable term := χ.LSeriesSummable_of_one_lt_re hs
  have hLFunction : χ.LFunction s = ∑' n : ℕ, term n := χ.LFunction_eq_LSeries hs
  have hTerm01 : (∑ n ∈ Finset.range 2, term n) = 1 := by
    rw [show (2 : ℕ) = 1 + 1 by decide, Finset.sum_range_succ, Finset.sum_range_one]
    simp [term]
  have hSplit := hTerm.sum_add_tsum_nat_add 2
  rw [hTerm01] at hSplit
  have hTermTail : Summable (fun n : ℕ ↦ term (n + 2)) :=
    (summable_nat_add_iff (f := term) 2).mpr hTerm
  have hTermNorm (n : ℕ) : ‖term (n + 2)‖ ≤ (((n + 2 : ℕ) : ℝ) ^ 2)⁻¹ := by
    dsimp [term]
    rw [LSeries.norm_term_eq, ite_eq_right (by omega : n + 2 ≠ 0), show s.re = 2 from rfl,
      show (((n + 2 : ℕ) : ℝ) ^ (2 : ℝ)) = (((n + 2 : ℕ) : ℝ) ^ (2 : ℕ)) by
        exact Real.rpow_natCast _ 2, ← one_div]
    exact div_le_div_of_nonneg_right (χ.norm_le_one _) (by positivity)
  have hNormTail : ‖∑' n : ℕ, term (n + 2)‖ ≤ (3 / 4 : ℝ) :=
    (norm_tsum_le_tsum_norm hTermTail.norm).trans
      ((hTermTail.norm.tsum_le_tsum hTermNorm (summable_inv_sq_shift 2)).trans
        inv_sq_tail_le_three_fourths)
  have hSumNorm : (1 : ℝ) ≤ ‖χ.LFunction s‖ + ‖∑' n : ℕ, term (n + 2)‖ := calc
    _ = ‖(1 : ℂ)‖ := norm_one.symm
    _ = ‖χ.LFunction s - ∑' n : ℕ, term (n + 2)‖ := by
      rw [hLFunction, ← hSplit, add_sub_cancel_right]
    _ ≤ _ := norm_sub_le _ _
  change (1 / 4 : ℝ) ≤ ‖χ.LFunction s‖
  linarith only [hNormTail, hSumNorm]

/-- The regularized L-function is bounded below by `1/4` on the line `Re s = 2`, uniformly in
the character. For a nonprincipal character this is
`GoldbachCircleToolkit.RieszLinnikGRH.norm_LFunction_re_two_ge`, and for the principal character
modulo `1` it is `GoldbachCircleToolkit.RieszLinnikGRH.norm_holoZeta_re_two_ge`; neither is
imported here. The general principal case follows from the first bound and the factor `s - 1`,
whose norm is at least `1` on the line. -/
theorem norm_regularizedL_anchor {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) :
    (1 / 4 : ℝ) ≤ ‖regularizedL χ (⟨2, t⟩ : ℂ)‖ := by
  by_cases hχ : χ = 1
  · subst χ
    have hs : (⟨2, t⟩ : ℂ) ≠ 1 := by
      intro h
      have he := congrArg Complex.re h
      norm_num at he
    simp only [regularizedL, eq_self, ite_true]
    rw [LFunctionTrivChar₁, Function.update_of_ne hs]
    have hFactor : (1 : ℝ) ≤ ‖(⟨2, t⟩ : ℂ) - 1‖ := by
      have h := Complex.re_le_norm ((⟨2, t⟩ : ℂ) - 1)
      change (2 : ℝ) - 1 ≤ _ at h
      linarith only [h]
    rw [norm_mul]
    exact (one_fourth_le_norm_LFunction_anchor (1 : DirichletCharacter ℂ q) t).trans
      (le_mul_of_one_le_left (norm_nonneg _) hFactor)
  · simpa only [regularizedL, hχ, ite_false] using one_fourth_le_norm_LFunction_anchor χ t

/-! ### Logarithmic derivative and the twisted series -/

/-- Away from `s = 1` and from the zeros of the L-function, the logarithmic derivative of the
regularized L-function is that of the L-function, plus the pole term `1 / (s - 1)` when χ is
principal. `GoldbachCircleToolkit.DirichletLogDerivAveraging.sum_re_logDeriv_LFunction_le_zero`
bounds the average over the characters of the real part of `logDeriv (LFunction χ)`, a
different statement. -/
theorem logDeriv_regularizedL_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : s ≠ 1) (hL : LFunction χ s ≠ 0) :
    logDeriv (regularizedL χ) s = logDeriv (LFunction χ) s + principalFlag χ / (s - 1) := by
  by_cases hχ : χ = 1
  · subst χ
    simp only [regularizedL, principalFlag, eq_self, ite_true, logDeriv, Pi.div_apply]
    rw [deriv_LFunctionTrivChar₁_apply_of_ne_one q hs, LFunctionTrivChar₁, Function.update_of_ne hs]
    field_simp [sub_ne_zero.mpr hs, hL]
  · simp [regularizedL, principalFlag, hχ]

/-- For `Re s > 1` the L-series of the twisted coefficients is minus the logarithmic derivative
of the regularized L-function, up to the pole term. For the L-function itself, without the pole
term, this is `DirichletCharacter.LSeries_twist_vonMangoldt_eq` in Mathlib; for the zeta
function, `MontgomeryPairCorrelation.zeta_logDeriv_eq_neg_LSeries_vonMangoldt` is the case of
the character modulo `1` without the pole term. -/
theorem LSeries_twistedCoefficient_eq_neg_logDeriv_regularizedL {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    LSeries (twistedCoefficient χ) s =
      -logDeriv (regularizedL χ) s + principalFlag χ / (s - 1) := by
  have hs1 : s ≠ 1 := by
    intro h
    have he := congrArg Complex.re h
    simp only [Complex.one_re] at he
    linarith
  have hL : LFunction χ s ≠ 0 := χ.LFunction_ne_zero_of_one_le_re (Or.inr hs1) hs.le
  rw [logDeriv_regularizedL_eq χ hs1 hL, twistedCoefficient, χ.LSeries_twist_vonMangoldt_eq hs,
    ← χ.deriv_LFunction_eq_deriv_LSeries hs, ← χ.LFunction_eq_LSeries hs]
  simp only [logDeriv_apply, neg_div, neg_add_eq_sub]
  ring

/-! ### Analytic order and divisor -/

/-- For a function analytic at `z` whose analytic order at `z` is finite, the natural analytic
order at `z` is positive exactly at a zero. -/
theorem analyticOrderNatAt_pos_iff_of_analyticAt_ne_top {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (htop : analyticOrderAt f z ≠ ⊤) :
    0 < analyticOrderNatAt f z ↔ f z = 0 := by
  constructor
  · intro h
    exact apply_eq_zero_of_analyticOrderNatAt_ne_zero h.ne'
  · intro hzero
    apply Nat.pos_of_ne_zero
    intro h0
    have hcast : ((analyticOrderNatAt f z : ℕ) : ℕ∞) = analyticOrderAt f z :=
      Nat.cast_analyticOrderNatAt htop
    rw [h0, Nat.cast_zero] at hcast
    exact (hf.analyticOrderAt_ne_zero.mpr hzero) hcast.symm

/-- The anchor gives finite order of the regularized L-function at every complex point. -/
theorem regularizedL_analyticOrder_ne_top {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (z : ℂ) : analyticOrderAt (regularizedL χ) z ≠ ⊤ := by
  let c : ℂ := ⟨2, 0⟩
  have hC : regularizedL χ c ≠ 0 := norm_pos_iff.mp
    ((by norm_num : (0 : ℝ) < 1 / 4).trans_le (norm_regularizedL_anchor χ 0))
  have hOrderC : analyticOrderAt (regularizedL χ) c ≠ ⊤ := by
    rw [((analytic_regularizedL χ) c (mem_univ c)).analyticOrderAt_eq_zero.mpr hC]
    exact ENat.zero_ne_top
  exact (analytic_regularizedL χ).analyticOrderAt_ne_top_of_isPreconnected
    isPreconnected_univ (mem_univ c) (mem_univ z) hOrderC

/-- A point is a zero of the regularized L-function exactly when its analytic order there is
positive. -/
theorem regularizedL_analyticOrderNatAt_pos_iff {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (z : ℂ) :
    0 < analyticOrderNatAt (regularizedL χ) z ↔ regularizedL χ z = 0 :=
  analyticOrderNatAt_pos_iff_of_analyticAt_ne_top ((analytic_regularizedL χ) z (mem_univ z))
    (regularizedL_analyticOrder_ne_top χ z)

/-- The divisor of the regularized L-function on any set evaluates to the analytic order. -/
theorem regularizedL_divisor_apply {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {U : Set ℂ} {z : ℂ} (hz : z ∈ U) :
    divisor (regularizedL χ) U z = (analyticOrderNatAt (regularizedL χ) z : ℤ) := by
  rw [((analytic_regularizedL χ).mono (subset_univ U)).divisor_apply hz,
    ← Nat.cast_analyticOrderNatAt (regularizedL_analyticOrder_ne_top χ z),
    ENat.map_natCast, WithTop.untop₀_coe]

/-! ### Zeros -/

/-- The regularized L-function has no zero on the closed right half-plane `Re s ≥ 1`.
Mathlib's `DirichletCharacter.LFunction_ne_zero_of_one_le_re` needs `χ ≠ 1 ∨ s ≠ 1`;
regularizing removes that side condition. -/
theorem regularizedL_ne_zero_ge_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 ≤ s.re) : regularizedL χ s ≠ 0 := by
  by_cases hs1 : s = 1
  · subst s
    exact regularizedL_ne_zero_at_one χ
  have hL := χ.LFunction_ne_zero_of_one_le_re (Or.inr hs1) hs
  by_cases hχ : χ = 1
  · subst χ
    simpa only [regularizedL, ite_true, LFunctionTrivChar₁, Function.update_of_ne hs1] using
      mul_ne_zero (sub_ne_zero.mpr hs1) hL
  · simpa only [regularizedL, hχ, ite_false] using hL

/-- Every zero of the regularized L-function on a compact rectangle has finite multiplicity and
the set of these zeros is finite. -/
theorem finite_box_zeros {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (a b c d : ℝ) :
    {z : ℂ | z ∈ Icc a b ×ℂ Icc c d ∧ regularizedL χ z = 0}.Finite := by
  let U : Set ℂ := Icc a b ×ℂ Icc c d
  have hcompact : IsCompact U := isCompact_Icc.reProdIm isCompact_Icc
  apply ((divisor (regularizedL χ) U).finiteSupport hcompact).subset
  intro z hz
  change divisor (regularizedL χ) U z ≠ 0
  rw [regularizedL_divisor_apply χ hz.1]
  exact_mod_cast ((regularizedL_analyticOrderNatAt_pos_iff χ z).mpr hz.2).ne'

end GoldbachCircleToolkit.TwistedRegularizedL
