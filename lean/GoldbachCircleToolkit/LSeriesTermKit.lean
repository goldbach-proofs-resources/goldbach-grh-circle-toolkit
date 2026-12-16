import Mathlib

/-!
# Elementary facts about `LSeries.term` and `LSeries` on vertical lines

Upstream proofs that integrate a Dirichlet series along a vertical line keep re-proving the same
four elementary facts about the `n`th term `LSeries.term a s n` of a Dirichlet series and about
the series `LSeries a s` itself.  A read-only text scan of `lean/Conjectures` in
`CGandGameEngineLearner/goldbach-proofs` finds each of them proved independently in 17 to 39
files outside `Cuts/`.

* `term_norm_vertical`: the norm of the `n`th term is the same at every point of a vertical
  line (31 files);
* `term_continuous_vertical`: each term is continuous along a vertical line (30 files);
* `continuous_LSeries_vertical`: a Dirichlet series converging absolutely at a real point `c`
  is continuous along the vertical line through `c` (17 files);
* `LSeries_two_re_ge_one`: a Dirichlet series with nonnegative coefficients, at least `1` at
  `n = 1`, and absolutely convergent strictly before `2`, has real part at least `1` at `2`
  (39 files).

A fifth fact that upstream re-proves in 39 files, the absolute convergence of the `LSeries` of
`ArithmeticFunction.zeta` for `1 < s.re`, is already in Mathlib as
`ArithmeticFunction.LSeriesSummable_zeta_iff` and is deliberately not restated here.

The statements are those of upstream, so that other proofs can rewrite with them unchanged.  The
relation of each theorem to Mathlib and to existing toolkit results is recorded in its
docstring.  `docs/attribution.d/LSeriesTermKit.md` has the declaration-by-declaration account.

## Attribution

**Adapted.**  The repository is `CGandGameEngineLearner/goldbach-proofs` (Apache-2.0) at commit
`1e0dc60e`.  The notices at the head of the upstream files that statements or proofs are taken
from are, verbatim:

`lean/Conjectures/Goldbach/BlueLinnikSubpowerTripleVariance/ArcMellinBase.lean`:
Portions of GrhProgressionError by subfish-zhou, commit
bda6b09d27a8fb11511be83d7b648d1b9a91e6c5. The common contour results
and the GRH definition come from DeepThreeQuartersExceptionalZeroCriterion,
avoiding duplicate declarations when this is combined with LinnikTripleCenteredEnergy.

`lean/Conjectures/EmberEdisonNumberTheory/HalfIntegerPerron/AnalyticNumberTheory/DirichletSeries/Perron.lean`:
SPDX-License-Identifier: Apache-2.0
Copyright lixiang90 and contributors.
Upstream repository AnalyticNumberTheory (lixiang90).
Source AnalyticNumberTheory.DirichletSeries.Perron (ee0c5f6412e1e6b564f60fda355415ff90173ee3).
Adapted for Goldbach Proofs.

`lean/Conjectures/EmberEdisonNumberTheory/OaiDickmanSquarefreeCharacterEstimate/PrimeGaps/TaylorBounds.lean`:
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/PrimeGaps/TaylorBounds.lean
Apache License 2.0.
-/

namespace GoldbachCircleToolkit.LSeriesTerm

open Complex

/-- The norm of the `n`th term of a Dirichlet series is the same at every point of a vertical
line: it depends on the real part only.  Upstream statement and proof (31 files, for instance
`lean/Conjectures/Goldbach/BlueLinnikSubpowerTripleVariance/ArcMellinBase.lean`, line 308, and
`lean/Conjectures/Goldbach/ChenCoprimeShiftProducts.lean`, line 10226).  Mathlib's
`LSeries.norm_term_eq` is the underlying fact.  The toolkit result
`GoldbachCircleToolkit.RegularizedLSeriesMellin.norm_rieszInverseIntegrand` inlines the same
computation for one specific integrand; this is the reusable factor. -/
theorem term_norm_vertical (a : ℕ → ℂ) (σ t : ℝ) (n : ℕ) :
    ‖LSeries.term a ((σ : ℂ) + (t : ℂ) * I) n‖ = ‖LSeries.term a (σ : ℂ) n‖ := by
  by_cases hn : n = 0
  · subst n
    simp
  · simp only [LSeries.term_of_ne_zero hn, norm_div,
      norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), add_re, ofReal_re, mul_I_re, ofReal_im,
      neg_zero, add_zero]

/-- Each term of a Dirichlet series is continuous along a vertical line.  Upstream statement and
proof (30 files, for instance
`lean/Conjectures/Goldbach/BlueLinnikSubpowerTripleVariance/ArcMellinBase.lean`, line 317, and
`lean/Conjectures/Goldbach/ChenCoprimeShiftProducts.lean`, line 10235).  Mathlib has no lemma
about continuity of `LSeries.term`. -/
theorem term_continuous_vertical (a : ℕ → ℂ) (σ : ℝ) (n : ℕ) :
    Continuous (fun t : ℝ => LSeries.term a ((σ : ℂ) + (t : ℂ) * I) n) := by
  by_cases hn : n = 0
  · subst n
    simpa only [LSeries.term_zero] using (continuous_const : Continuous fun _ : ℝ => (0 : ℂ))
  · have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    have hline : Continuous (fun t : ℝ => (σ : ℂ) + (t : ℂ) * I) :=
      continuous_const.add (continuous_ofReal.mul continuous_const)
    simp_rw [LSeries.term_of_ne_zero hn, cpow_def_of_ne_zero hnC]
    exact continuous_const.div (continuous_exp.comp (continuous_const.mul hline))
      (fun _ => exp_ne_zero _)

/-- A Dirichlet series that converges absolutely at the real point `c` is continuous along the
vertical line through `c`.  The statement is upstream's (17 files, for instance
`lean/Conjectures/EmberEdisonNumberTheory/HalfIntegerPerron/AnalyticNumberTheory/DirichletSeries/Perron.lean`,
line 1248).  The proof below is not the proof of those files: upstream argues with
`UniformCauchySeqOn` on a half-plane there, and with `TendstoUniformly` in the `VerticalOrder`
files.  It is the three-line argument that upstream's `ArcMellinBase.lean` inlines at line 335
of `integrable_LSeries_mul_kernel`: Mathlib's `continuous_tsum` fed with `term_continuous_vertical`
and `term_norm_vertical`. -/
theorem continuous_LSeries_vertical {a : ℕ → ℂ} {c : ℝ}
    (ha : LSeriesSummable a (c : ℂ)) :
    Continuous fun t : ℝ ↦ LSeries a ((c : ℂ) + (t : ℂ) * I) :=
  continuous_tsum (term_continuous_vertical a c) ha.norm
    (fun n t => le_of_eq (term_norm_vertical a c t n))

open scoped ComplexOrder in
/-- A Dirichlet series with nonnegative coefficients whose value at `1` is at least `1`,
absolutely convergent strictly before `2`, has real part at least `1` at `2`: the summand at
`n = 1` is `a 1` and every other summand is nonnegative.  Nonnegativity is in the `ComplexOrder`
sense (real and of nonnegative real part), which is what upstream's `open scoped ComplexOrder`
means by it.  Upstream statement and proof (39 files, for instance
`lean/Conjectures/EmberEdisonNumberTheory/OaiDickmanSquarefreeCharacterEstimate/PrimeGaps/TaylorBounds.lean`,
line 195).  `GoldbachCircleToolkit.RieszLinnikGRH.norm_LSeries_re_two_ge` bounds the norm from
below on the line of real part `2` under a bound on the coefficients; neither statement implies
the other. -/
theorem LSeries_two_re_ge_one {a : ℕ → ℂ} (ha : ∀ n, 0 ≤ a n)
    (ha1 : 1 ≤ a 1) (hc : LSeries.abscissaOfAbsConv a < (2:ℝ)) :
    1 ≤ (LSeries a 2).re := by
  have hs : LSeriesSummable a 2 := LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using hc)
  have hl := hs.le_tsum 1 (fun n _ => LSeries.term_nonneg (ha n) 2)
  have hterm : LSeries.term a 2 1 = a 1 := by simp
  rw [hterm] at hl
  exact (Complex.le_def.mp (ha1.trans hl)).1

end GoldbachCircleToolkit.LSeriesTerm
