# LSeriesTermKit — attribution

## Nature of the contribution

**Adapted.**  All four public theorems carry upstream statements.  Three of them
(`term_norm_vertical`, `term_continuous_vertical`, `LSeries_two_re_ge_one`) also carry the upstream
proof.  The proof of the fourth (`continuous_LSeries_vertical`) is not the proof of the upstream
files that state it; it is the three-line argument that another upstream file inlines.  No
statement is new.

Source: `lean/Conjectures` in `CGAndGameEngineLearner/goldbach-proofs` at commit `1e0dc60e`,
Apache-2.0, the same licence as this repository.  I read only the `goldbach-proofs` files named
below; I did not open `openai/math` or the `AnalyticNumberTheory` repository, so I cannot say
whether either carries a copyright line of its own, and I reproduce the notices that
`goldbach-proofs` carries.

The file heads, verbatim:

`lean/Conjectures/Goldbach/BlueLinnikSubpowerTripleVariance/ArcMellinBase.lean` carries the
file-head note below (the two term lemmas are `private` there).  The identical public copy in
`lean/Conjectures/Goldbach/ChenCoprimeShiftProducts.lean` sits in a section whose only note is
`-- The Dirichlet-series interchange follows the smoothing proof of PR #2486.` (an internal pull
request of the same repository); neither file has a licence line of its own.  The file-head note,
verbatim:

> Portions of GrhProgressionError by subfish-zhou, commit
> bda6b09d27a8fb11511be83d7b648d1b9a91e6c5. The common contour results
> and the GRH definition come from DeepThreeQuartersExceptionalZeroCriterion,
> avoiding duplicate declarations when this is combined with LinnikTripleCenteredEnergy.

`lean/Conjectures/EmberEdisonNumberTheory/HalfIntegerPerron/AnalyticNumberTheory/DirichletSeries/Perron.lean`:

> SPDX-License-Identifier: Apache-2.0
> Copyright lixiang90 and contributors.
> Upstream repository AnalyticNumberTheory (lixiang90).
> Source AnalyticNumberTheory.DirichletSeries.Perron (ee0c5f6412e1e6b564f60fda355415ff90173ee3).
> Adapted for Goldbach Proofs.

`lean/Conjectures/EmberEdisonNumberTheory/OaiDickmanSquarefreeCharacterEstimate/PrimeGaps/TaylorBounds.lean`:

> Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/PrimeGaps/TaylorBounds.lean
> Apache License 2.0.

| Upstream declaration | Upstream location | What was taken | Here |
| --- | --- | --- | --- |
| `term_norm_vertical` (private there) | `Goldbach/BlueLinnikSubpowerTripleVariance/ArcMellinBase.lean` line 308; identical public copy in `Goldbach/ChenCoprimeShiftProducts.lean` line 10226 | statement and proof | `term_norm_vertical` |
| `term_continuous_vertical` (private there) | `Goldbach/BlueLinnikSubpowerTripleVariance/ArcMellinBase.lean` line 317; identical public copy in `Goldbach/ChenCoprimeShiftProducts.lean` line 10235 | statement and proof | `term_continuous_vertical` |
| `continuous_LSeries_vertical` (private there) | `EmberEdisonNumberTheory/HalfIntegerPerron/AnalyticNumberTheory/DirichletSeries/Perron.lean` line 1248 | statement only | `continuous_LSeries_vertical` |
| `LSeries_two_re_ge_one` | `EmberEdisonNumberTheory/OaiDickmanSquarefreeCharacterEstimate/PrimeGaps/TaylorBounds.lean` line 195 | statement and proof | `LSeries_two_re_ge_one` |

How the proofs differ from upstream's:

* `term_norm_vertical`, `term_continuous_vertical`, `LSeries_two_re_ge_one`: the proofs are
  upstream's line for line.  The upstream files have `open Complex` throughout; here it is also
  at file level, so the short names (`add_re`, `mul_I_re`, `continuous_ofReal`, `I`) mean the same
  things.  The two first ones are `private theorem` in `ArcMellinBase.lean` and are public here.
* `continuous_LSeries_vertical`: upstream proves it in two ways, neither of which is used here.
  Eight files (the `Perron.lean` of `HalfIntegerPerron` and `LixiangBombieriVinogradov`, the
  `DirichletSeriesPerron.lean` files, `KcShiftCor82ManyShiftsIntervals/P069.lean`) state it with
  `c` and build a `UniformCauchySeqOn` on the half plane `{z | c ≤ z.re}` (some seventy lines in
  the one I read, `HalfIntegerPerron/…/Perron.lean`); nine `VerticalOrder`-type files state it
  with `σ` and go through `TendstoUniformly` of the Dirichlet polynomials with a tail estimate
  (read in `HalfIntegerPerron/…/VerticalOrder.lean` only; the rest by their first lines).  The
  proof here is the argument that `ArcMellinBase.lean` inlines, without a name, at lines 335–337
  of the proof of `integrable_LSeries_mul_kernel`: Mathlib's `continuous_tsum` applied to
  `term_continuous_vertical`, the summability of the norms, and `term_norm_vertical` as the
  dominating bound.  Extracting it into a named theorem and ordering it after the two term lemmas
  is the one editorial act of this module.

Two upstream declarations that recur alongside these are not restated, because Mathlib already
has them in the same shape:

* `LSeries_zeta_complex_summable` (39 upstream files, for instance
  `…/PrimeGaps/SiegelBounds.lean` line 256, whose head says, verbatim:
  `Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/PrimeGaps/SiegelBounds.lean`,
  `Apache License 2.0.`).  `ArithmeticFunction.LSeriesSummable_zeta_iff` states
  `LSeriesSummable (ζ ·) s ↔ 1 < s.re`; its `mpr` direction type-checks as a proof of the upstream
  statement `LSeriesSummable (ArithmeticFunction.zeta : ArithmeticFunction ℂ) s` without any
  conversion (I compiled that as an example before deciding).  The demo shows it being used.
* `norm_LSeries_term_le_of_re_le_re` (8 upstream files, the helper of the `Perron.lean` proof of
  `continuous_LSeries_vertical`, line 1235 there).  This is `LSeries.norm_term_le_of_re_le_re`.

## How this module relates to what was already on main

`scripts/lemma_index.py dupcheck` against `main` at `55e977b`: of the four public theorems,
three have a theorem on `main` scoring 0.45 or more outside their module; the highest score is
0.63; none reaches 0.80.  Every hit at or above 0.45 was read.  The ones that share content are
named in the docstrings:

* `GoldbachCircleToolkit.RegularizedLSeriesMellin.norm_rieszInverseIntegrand` (0.43 on the
  dupcheck run, 0.54 on the statement search; the closest by content).  It computes the norm of
  one specific inverse-Mellin integrand and inlines the same `re`-arithmetic as
  `term_norm_vertical`; it needs `y > 0` and says nothing about a bare term.  `term_norm_vertical`
  is the reusable factor, not a restatement.  Nothing in that module states continuity of a term
  or of the series on a vertical line.
* `GoldbachCircleToolkit.RieszLinnikGRH.norm_LSeries_re_two_ge` (0.57 against
  `LSeries_two_re_ge_one`).  It bounds `‖LSeries f s‖` below by `1 / 4` on the line of real part
  `2` from `f 1 = 1` and `‖f n‖ ≤ 1`, with no sign condition.  `LSeries_two_re_ge_one` assumes
  nonnegative coefficients (in the `ComplexOrder` sense) and absolute convergence before `2`, and
  concludes `(LSeries a 2).re ≥ 1`.  Neither implies the other.
* `GoldbachCircleToolkit.DirichletCharacterArithmetic.LSeries_zeta_complex_eq` (0.49 against the
  upstream `LSeries_zeta_complex_summable`, 0.33 against `LSeries_two_re_ge_one`).  It identifies
  the series with `riemannZeta`; it says nothing about summability.  (Mathlib has that identity
  too, as `LSeries_zeta_eq_riemannZeta`.)

The remaining hits at or above 0.45 share only the shape `‖ _ ‖ = ‖ _ ‖` or
`Continuous (fun _ : ℝ => _)` and no content: `ReflectionLargeValue.norm_weightedExpSum_residue_reflect`
(0.63), `DICuspKloosterman.norm_twistCuspCoefficient` (0.60), `continuous_phase_mul` (0.53),
`DIHybridLargeSieve.continuous_logarithmicResiduePolynomial` (0.49),
`DIHybridLargeSieve.continuous_fareyHybridPhase` (0.48).

The text search of the index for `LSeriesSummable` and `abscissaOfAbsConv` finds no statement
on `main` about the abscissa of absolute convergence, and nothing about `LSeries.term` outside
`RegularizedLSeriesMellinKit`.

## How often upstream re-proves these

A read-only scan of `lean/Conjectures` at `1e0dc60e` for declaration lines `theorem NAME` at
the start of a line (indentation allowed), outside `Cuts/` and the `Refuted*` files:
`LSeries_two_re_ge_one` 39,
`LSeries_zeta_complex_summable` 39, `term_norm_vertical` 31, `term_continuous_vertical` 30,
`continuous_LSeries_vertical` 17, `norm_LSeries_term_le_of_re_le_re` 8.  The scan matches names;
it is a guide to what recurs, not evidence of correctness.  I compared the proofs in the copies
named in the first table and they are identical; one further copy of `term_norm_vertical`, in
`EmberEdisonNumberTheory/OaiElliottFiniteDefect/OrdinaryCorrelations/AbsoluteDefect/Vertical.lean`
line 38, is stated through that file's `vertical` abbreviation and proved from
`LSeries.norm_term_eq` instead.

## Key declarations

| Declaration | Content |
| --- | --- |
| `term_norm_vertical` | `‖LSeries.term a (σ + t i) n‖ = ‖LSeries.term a σ n‖` |
| `term_continuous_vertical` | `t ↦ LSeries.term a (σ + t i) n` is continuous |
| `continuous_LSeries_vertical` | `LSeries a` absolutely convergent at the real point `c` is continuous on `c + i ℝ` |
| `LSeries_two_re_ge_one` | nonnegative coefficients, `a 1 ≥ 1`, abscissa below `2`: `(LSeries a 2).re ≥ 1` |

## Axioms

Zero external axioms.  All four public theorems depend on `propext`, `Classical.choice` and
`Quot.sound` only.  No `sorry`, `admit`, `axiom`, `unsafe`, `native_decide` or `implemented_by`
appears in the module or the demo, and the module sets no option.

## Numerical evidence, and what it is not

None is offered and none is needed: every statement is proved.  The demo evaluates the norm of
the fifth term of the zeta series at `2 + 3 i` to `1 / 25` by way of `term_norm_vertical`, and
instantiates the other three theorems on the sequence `1`.

## Generation and review

Generated with GLM-5.4 inside DeepSeek Harness.  Review level: I compared every row of the first
table with the upstream files, compiled the module and the demo with every warning removed rather
than filtered, read the `#print axioms` line of each of the four declarations, and compiled the
claim that Mathlib's `ArithmeticFunction.LSeriesSummable_zeta_iff.mpr` proves the upstream
fifth statement before leaving it out.
