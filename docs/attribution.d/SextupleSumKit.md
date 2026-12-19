# SextupleSumKit — attribution

## Nature of the contribution

**Adapted, in part.**  Nine of the ten public statements are taken from the upstream
repository together with their proofs; four of those nine are private lemmas upstream.  The
tenth, `norm_bilinear_sq_le_energy`, is upstream's but is proved here from a result
already on main.  Four further upstream lemmas are kept private here as auxiliary steps
(`sum6_sub` among them, see below).
No statement is new.

Source: `CGandGameEngineLearner/goldbach-proofs` at commit
`1e0dc60e5bc64dbdfb38f1774c72b0ea4f41ada8`, read only in files under `lean/Conjectures/`
outside `Cuts/` and the `Refuted*` files.  Four files carry the declarations used here.  Their
headers say, verbatim:

`lean/Conjectures/Goldbach/KcShiftCor82ManyShiftsIntervals/P108.lean`:

> /- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Red.Excise.
> Source SHA256 20f0e3c59e590e57ac9ad8698e86db9886150b29febe29017c807ce85d13aeae; Git blob 4f6fb8e4fdeecf83f0288800b6656dce60620815.
> Original notices remain below; full upstream license accompanies provenance. -/

(the block that follows describes the block structure of that file and carries no licence line
of its own).

`lean/Conjectures/Goldbach/BeaumontCentralGapDensity.lean`:

> /-!
> The short blocks use a central prime interval that moves with the target block. Its Fourier
> sum is the difference of two prime sums. At each rational arc its model Dirichlet kernel
> has a translated phase, and its two interval endpoints obey common major and minor estimates.
> The on-block correlation estimate follows from finite Fourier orthogonality and Bessel.
> The analytic background below incorporates the credited major-arc and Vaughan developments. -/
> section
>
> /-!
> # Major-arc estimates for the prime logarithmic sum
>
> The general finite estimates below are from DFQDZZ, goldbach-proofs PR #316,
> revision e4ab24712555ae8c2c926adf19d368a9fb392c35 (Apache-2.0).
>
> The analytic material in the namespaces OAI.LargePrimeGaps is selected and adapted
> from OpenAI's openai/math, lean/OAI/NumberTheory/PrimeGaps, at revision
> f5702854040e97fa7675c21ba37a9608f5f92dd3, licensed under Apache 2.0 (see LICENSE).
> It is specialized to the declarations required for the small-modulus estimate and
> ported from toolchain 4.34.1 to the version locked by this repository.
> -/

Inside that file, the declarations used here sit under the section comments
`-- Upstream module OAI.NumberTheory.EgyptianFractions.HyperbolaCorrelation` (line 6574),
`-- Upstream module OAI.NumberTheory.EgyptianFractions.VaughanBilinear` (line 6649) and
`-- Upstream module OAI.NumberTheory.EgyptianFractions.VaughanDyadicEstimate` (line 7532).

`lean/Conjectures/Goldbach/CentralPositiveDensity.lean`:

> /-!
> The finite Goldbach Selberg sieve and smooth-number Euler product bounds below are adapted
> from OpenAI, openai/math (Apache License 2.0), revision 3344da59991ed94f9ba711217b29c1d760badfa6.
> https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/NumberTheory/EgyptianFractions
> The modules are combined for verification with the pinned toolchain. The cutoff and denominator estimates are derived here.
> -/

`lean/Conjectures/HashCollisionLab/Cert1011.lean` has no header beyond `import Mathlib` and
`open scoped BigOperators`; nothing is quoted from it beyond the statement and proof of one
private lemma, under the repository licence.

The upstream repository is Apache-2.0, the same licence as this one.  I did not open
`openai/math` or pull request #316, so I cannot say whether they carry copyright lines of
their own; I reproduce the notices that `goldbach-proofs` carries.

## What was taken

| Upstream declaration | File:line | Taken | Here |
| --- | --- | --- | --- |
| `sum3_mul_sum3` (private) | `KcShiftCor82ManyShiftsIntervals/P108.lean:104` | statement and proof | `sum3_mul_sum3` |
| `sum_comm7` (private) | `KcShiftCor82ManyShiftsIntervals/P108.lean:119` | statement and proof | `sum_comm7` |
| `sum6_sub` (private) | `KcShiftCor82ManyShiftsIntervals/P108.lean:135` | statement and proof | private `sum6_sub` (a six-fold instance of `Finset.sum_sub_distrib`, proved by unfolding that lemma alone; the gate's confirmation step reports it as a restatement of `GoldbachCircleToolkit.TwistedFiberShiftsKit.BilinearGridError.sum_sub_eq`, so it is not published a second time) |
| `norm_sum6_le` (private) | `KcShiftCor82ManyShiftsIntervals/P108.lean:143` | statement and proof | `norm_sum6_le` |
| `product_support_iff` | `BeaumontCentralGapDensity.lean:6584` | statement and proof | private `product_support_iff` |
| `filter_common_support` | `BeaumontCentralGapDensity.lean:6590` | statement and proof | `filter_common_support` |
| `cutoff_correlation` | `BeaumontCentralGapDensity.lean:6599` | statement and proof | `cutoff_correlation` |
| `correlation_norm_symm` | `BeaumontCentralGapDensity.lean:6808` | statement and proof | private `correlation_norm_symm` |
| `symmetric_weighted_sum_le` | `BeaumontCentralGapDensity.lean:6776` | statement and proof | private `symmetric_weighted_sum_le` |
| `norm_bilinear_sq_le_energy` | `BeaumontCentralGapDensity.lean:6823` | statement; different proof | `norm_bilinear_sq_le_energy` |
| `mangoldt_column_energy_le` | `BeaumontCentralGapDensity.lean:7574` | statement and proof | `mangoldt_column_energy_le` |
| `powerset_moment` | `CentralPositiveDensity.lean:2013` | statement and proof | `powerset_moment` |
| `choose_key_pointwise` (private) | `HashCollisionLab/Cert1011.lean:5` | statement and proof | `choose_key_pointwise` |
| `indicator_integral_split` | `BeaumontCentralGapDensity.lean:10036` | statement and proof | `indicator_integral_split` |

How one proof differs from upstream's:

* `norm_bilinear_sq_le_energy`.  Upstream derives it from its own `norm_bilinear_sq_le` (a
  finite Type-II Cauchy–Schwarz with the full correlation sum explicit).  That expansion is on
  main as `LargeValuesRankinSieve.halasz_montgomery_duality_sq`, read with the two index sets
  exchanged, so the proof here is: exchange the index sets with `Finset.sum_comm`, apply that
  theorem, then bound the correlation double sum by `C ∑ ‖b n‖²` through the private
  `symmetric_weighted_sum_le` and `correlation_norm_symm` (both upstream's).  The last two
  steps are upstream's `hweight` and `hbound`, unchanged.

Everything else, `choose_key_pointwise` included, is a verbatim copy of the upstream statement
and proof, with names qualified (`Finset.*`) and `lemma` changed to `theorem`.  The hypothesis
`A ≤ B` of `choose_key_pointwise` is kept for faithfulness to the statement and is not used,
as upstream (`_hAB`).

## How this module relates to what was already on main

I ran `scripts/lemma_index.py related` on every candidate statement against the index of
`main` at `4f2fd13` before writing anything, and `scripts/lemma_index.py dupcheck` on the
finished module against `main` at `cf8654a`.  Of the ten public theorems, seven have a theorem on
`main` scoring 0.45 or more outside their module and the highest score is 0.87 (against
`GoldbachCircleToolkit.LargeSieveDispersion.bilinear_dispersion_bound`, named in the
docstring); three (`filter_common_support` 0.27, `cutoff_correlation` 0.28,
`mangoldt_column_energy_le` 0.41) stay below 0.45.  The scores
quoted below are the `dupcheck` scores; the `related` scores I saw when screening candidates
ran higher on the same pairs (up to 1.00 for `choose_key_pointwise` and
`norm_bilinear_sq_le_energy`), so I treated every pair at 0.80 or more under either score as
one to read side by side.  Candidates dropped because main already has them:

* `norm_log_bilinear_sum_le`, `norm_bilinear_sum_le_log` and their ingredient
  `log_weighted_sum_norm_le` are `GoldbachCircleToolkit.VaughanWeightedBound.norm_log_bilinear_sum_le`,
  `…norm_bilinear_sum_le_log` and `…log_weighted_sum_norm_le` (score 1.00 each).  Not restated.
* `symmetric_weighted_sum_le` scores 1.00 under `related` against
  `GoldbachCircleToolkit.CrossSchurKit.cross_nonneg` (with `f = g`), 1.00 against
  `TwistedFiberShiftsKit.CrossLeafDivisorCharge.sum_mul_le_of_common_cap` and
  `sum_mul_le_of_row_col_caps`, 0.84 against `DIHybridLargeSieve.sum_symmetric_weight_le_of_rows`.
  It is used only as a private step.
* `energy_identity`, `energy_le_correlations`, `norm_bilinear_sq_le` (the Cauchy–Schwarz
  expansion) are on main as `GoldbachCircleToolkit.LargeValuesRankinSieve.halasz_montgomery_duality_sq`
  and `GoldbachCircleToolkit.uncentered_crossModulus_cauchy_schwarz` (over `ℕ`, with the real
  part taken); the expansion itself has the same shape.  Not restated; the first is imported.
* `norm_bilinear_sq_le` and its relatives are, I was told, also being prepared in a kit named
  `EnergyCorrelationKit` that is not on `main` at `4f2fd13`; I did not see that kit and cannot
  say whether it will duplicate `halasz_montgomery_duality_sq`.  Nothing here depends on it.

Pairs worth reading side by side, all named in the docstrings:

* `GoldbachCircleToolkit.uncentered_crossModulus_cauchy_schwarz` (0.81 against
  `norm_bilinear_sq_le_energy`): the exact Cauchy–Schwarz expansion
  `‖∑ q, η q ∑ n, β n v q n‖² ≤ (∑‖β n‖²) · (∑ q₁ q₂, η q₁ conj (η q₂) ∑ n, v q₁ n conj (v q₂ n)).re`
  over `ℕ`.  `norm_bilinear_sq_le_energy` is the corollary that replaces the double sum by a
  constant row cap, for arbitrary index types.
* `GoldbachCircleToolkit.CrossSchurKit.cross_pairing` (0.75 under `dupcheck`, 1.00 under
  `related`).  It bounds `‖∑ i, f i * g i * ∑ h, a h * B h i‖²` by `∑‖a‖² · ∑‖f i‖² · ∑_j C i j ‖g j‖²`
  with an entrywise symmetric cap `C i j`: both weights sit on the same index set.
  `norm_bilinear_sq_le_energy` has the two weights on the two index sets and one constant for
  every row; with `g = 1` it would give the weaker `|s| · C`.  Neither implies the other.
* `GoldbachCircleToolkit.LargeValuesRankinSieve.halasz_montgomery_duality_sq`: the
  expansion `norm_bilinear_sq_le_energy` is derived from; see above.
* `GoldbachCircleToolkit.BinomialDescFactorialRatio.mul_choose_pred_pred` (0.84 against
  `choose_key_pointwise`): the identity `a * C(a - 1, b - 1) = b * C(a, b)`.  It rearranges the
  slope of the chord; it does not bound it.
* `GoldbachCircleToolkit.OccupancyBinom.choose_tangent_lower` and `choose_tangent_upper` (0.83
  each against `choose_key_pointwise`): the same two bounds with the factor `B - n` or `n - B`
  written out.  `choose_key_pointwise` is their union without a case split, in the form
  upstream uses.  I first proved it from those two theorems; that needed to import
  `OccupancyBinomKit`, whose own headless fragment export is refused by the delivery guard
  (two docstring lines of that kit on `main` contain a `#` word), so I kept upstream's
  self-contained induction instead.  Nothing here imports that kit.
* `MajorArcGRH.norm_shift_combo` (0.75 against `norm_sum6_le`, in the GRH tier): a triangle
  inequality for `∑ s, w s * (A s - B s)` over `Finset ℤ` with a pointwise error `E + T s`.
  Same idea, different statement; `norm_sum6_le` is the plain six-fold triangle inequality.
* `DivisorHyperbola.finite_hyperbola_comm` (0.69 against `sum_comm7`),
  `GoldbachCircleToolkit.CoveringSystem.sum_range_mul_bij` (0.60), `VaughanSumRegroupKit.SumFactor.sum4_factor`
  (0.54 against `sum3_mul_sum3`), `MajorArcGRH.alg_sum` (0.60, 0.61): these reindex or swap two
  specific sums or expand one sum; `sum_comm7` moves one sum past six others over arbitrary
  index sets and `sum3_mul_sum3` expands a product of two three-fold sums.
* `TwistedFiberShiftsKit.BilinearGridError.sum_sub_eq` (0.69 against `sum6_sub`): the
  polarization expansion of `∑ U conj V - ∑ M conj N` into three sums; not the termwise
  difference.
* `GoldbachCircleToolkit.TwoRootSelbergLocal.powerset_prod_eq_prod_one_add` (0.59 against
  `powerset_moment`) is the zeroth moment `∑_S ∏ g = ∏ (1 + g)`; `powerset_moment` is the first
  logarithmic moment, with the inner sum `∑_{i ∈ S} l i`.  `powerset_rankin_moment_eq_prod`
  (0.53) is the Rankin moment.  `powerset_moment` does not follow from either.
* `MajorArcGRH.intervalIntegrable_indicator` (0.57 against `indicator_integral_split`): only the
  integrability of an indicator, in the GRH tier.  The split itself is not on main and I did
  not find it in Mathlib (searched `integral_add_indicator`, `indicator_add_indicator_compl`,
  `indicator_split`; Mathlib has `Set.indicator_compl` pointwise, which the upstream proof does
  not use).

## How often upstream re-proves these

A read-only text scan of `lean/Conjectures` in `goldbach-proofs` at `1e0dc60e`, outside
`Cuts/` and the `Refuted*` files, counting the files that have a declaration line
`theorem NAME` or `lemma NAME` at the start of a line (indentation allowed), the name followed by
a separator or the end of the line: `choose_key_pointwise` 21, `norm_mangoldtSum_diff_sub_sharp_le`
16, `powerset_moment` 16, `indicator_integral_split` 13, `norm_bilinear_sq_le_energy` 13,
`cutoff_correlation` 13, `filter_common_support` 13, `mangoldt_column_energy_le` 13,
`norm_log_bilinear_sum_le` 13, `norm_bilinear_sum_le_log` 13,
`near_rational_hyperbolic_bilinear_sq_le` 13, `sum_comm7` 5, `sum3_mul_sum3` 5,
`norm_sum6_le` 5, `sum6_sub` 5.  I cross-checked these counts with a second text search of
my own and they agree.  The scan matches names; it is a guide to what recurs, not evidence of
correctness.

Three upstream declarations were examined and are not restated:

* `near_rational_hyperbolic_bilinear_sq_le` (`BeaumontCentralGapDensity.lean:7489`): the full
  Type-II estimate on the hyperbolic region `m n ≤ X` near a reduced rational `a / q`.  Its
  statement names upstream definitions (`HyperbolaCorrelation.column`, `geometricBound`) and
  its proof needs `sum_geometricBound_difference_le`, `column_correlation_le` and the harmonic
  spacing lemma; porting it would mean porting that chain.  `norm_bilinear_sq_le_energy` is the
  abstract ingredient it shares with other Type-II estimates.
* `norm_mangoldtSum_diff_sub_sharp_le` (`KcDeviationExceptionSqrtLog/Support/SelbergExplicitCore.lean:330`):
  compares a smoothed von Mangoldt sum with a sharp one through upstream's `mangoldtSum` and
  `difference`; tied to those definitions.
* `norm_log_bilinear_sum_le`, `norm_bilinear_sum_le_log`: on main, see above.

## Key declarations

| Declaration | Content |
| --- | --- |
| `sum_comm7`, `sum3_mul_sum3`, `norm_sum6_le` | rearrangement, product expansion and triangle inequality for six- and seven-fold sums (`sum6_sub`, the termwise difference, is private) |
| `filter_common_support`, `cutoff_correlation` | two hyperbolic columns meet in an interval; the exact cutoff correlation on it |
| `norm_bilinear_sq_le_energy` | Type-II energy bound with a constant row cap |
| `mangoldt_column_energy_le` | `∑_{V < n ≤ T} ‖Λ n‖² ≤ T (log T)²` |
| `powerset_moment` | first logarithmic moment of a finite Euler product over the powerset |
| `choose_key_pointwise` | two-sided binomial tangent bound, no case split |
| `indicator_integral_split` | interval integral of a function is the sum over a measurable set and its complement |

## Axioms

Zero external axioms.  All ten public theorems and the private lemmas depend on `propext`, `Classical.choice` and
`Quot.sound`, and on nothing else.  No `sorry`, `admit`, `axiom`, `unsafe`, `native_decide` or
`implemented_by` appears in the module or the demo, and the module sets no option.

## Numerical evidence, and what it is not

The demo reads every public statement on a concrete instance: the seven-fold rearrangement
evaluates to `1296` on both sides (`decide`), the product expansion to `16`, the six-fold
difference to `4`, the triangle inequality as `0 ≤ 8`; the cutoff correlation on
`2 m ≤ 6`, `3 m ≤ 6` over `[1, 6]` gives the common support `{1, 2}` and both sides `5`; the
energy bound on the all-ones `2 × 2` matrix is `16 ≤ 16` (attained); the von Mangoldt values
on `(0, 5]` are read off and the second moment bounded by `5 (log 5)²`; the powerset moment on
`{1, 2}` gives `7 = 7`; the binomial bound reads `25 ≤ 28` at `n = 3` and `45 ≤ 46` at
`n = 7`; the indicator split is read on the constant `1` over `[0, 2]` and `[0, 1)`.  None of
this is evidence for the general statements; every statement is proved.

## Verification

All checks were run on the final files against the pinned toolchain and Mathlib; the commands
and exit codes are in the pull request.

## Generation and review

Generated with GLM-5.4 inside DeepSeek Harness.  Review level: I compared every row of the
table with the upstream files at the line numbers given, ran the duplicate check on every
candidate before writing and on the finished module, compiled the module and the demo with
every warning removed rather than filtered, and read the `#print axioms` line of each public
declaration.
