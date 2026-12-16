# RealProdSumBasicKit — attribution

## Nature of the contribution

**Adapted.**  Six statements and their proofs are taken from the upstream repository; three
more statements are upstream's, with proofs that go through library lemmas instead of
upstream's induction on the set.  Nothing in the module is new mathematics.

Source: files under `lean/Conjectures/` in `CGandGameEngineLearner/goldbach-proofs` at commit
`1e0dc60e5bc64dbdfb38f1774c72b0ea4f41ada8`.  The upstream repository is Apache-2.0, the same
licence as this one.  I read only these files; I did not open any of the third-party
repositories that some of their headers name.

Most of the source files carry no licence header of their own and begin with their imports.
The headers that do carry a notice say, verbatim:

* `EmberEdisonNumberTheory/LixiangBombieriVinogradov/AnalyticNumberTheory/DirichletLFunctions/FunctionalEquation.lean`:
  > SPDX-License-Identifier: Apache-2.0
  > Copyright lixiang90 and contributors.
  > Upstream project AnalyticNumberTheory by lixiang90 (GitHub).
  > Source AnalyticNumberTheory.DirichletLFunctions.FunctionalEquation (ee0c5f6412e1e6b564f60fda355415ff90173ee3).
  > Adapted for Goldbach Proofs.
* `Goldbach/AgfRealQrealTwentyoneMitsuiTpTernaryTheorem/Q21SingularSeries.lean`:
  > Apache-2.0. Adapted for the totally positive ternary theorem in discriminant 21.
* `Goldbach/F2tAllSignPatternsEquidist/Part24b2CFibreFactorization.lean`:
  > Copyright (c) 2026 CappuChira. MIT License.
  >
  > Copyright (c) 2026. All rights reserved.
  > Released under Apache 2.0 license as described in the file LICENSE.
* `EmberEdisonNumberTheory/BuchstabK2CoarseAnalyticError/BuchstabSwitchingK2/FiniteSlabs/OddStoppingTree.lean`:
  > Adapted from Visio-Vanitas/buchstab-switching.
  > https://github.com/Visio-Vanitas/buchstab-switching
  > Source BuchstabSwitchingK2.FiniteSlabs.OddStoppingTree (9cd39507d69a9b9029674950f834f6fdfc7be926).
  >
  > Adapted for Goldbach Proofs.
* `Goldbach/ArcMajorFloor.lean`, about the part of that file which it takes from elsewhere:
  > The analytic material in the namespaces OAI.LargePrimeGaps is selected and adapted
  > from OpenAI's openai/math, lean/OAI/NumberTheory/PrimeGaps, at revision
  > f5702854040e97fa7675c21ba37a9608f5f92dd3, licensed under Apache 2.0 (see LICENSE).

The lemmas taken below are short helpers of those files, private in upstream except `ev_rpow`,
not part of the material those notices describe; I reproduce the notices because the lemmas
live in the files that carry them.

| Upstream declaration | Upstream location (`lean/Conjectures/…`) | What was taken | Here |
| --- | --- | --- | --- |
| `prod_le_prod_nonneg` | `EmberEdisonNumberTheory/VisioPrimeRoughChowlaEndToEndGrh/TypicalSplit.lean:609` | statement; the proof is the library's `Finset.prod_le_prod₀` | `prod_le_prod_nonneg` |
| `real_prod_le_prod` | `EmberEdisonNumberTheory/BuchstabK2CoarseAnalyticError/BuchstabSwitchingK2/FiniteSlabs/OddStoppingTree.lean:552` | the same statement under upstream's other name | `prod_le_prod_nonneg` |
| `real_prod_le_one` | `Erdos/E66PoissonBinomialMass.lean:12` | statement; the proof is the library's `Finset.prod_le_one₀` | `real_prod_le_one` |
| `finset_prod_rpow` | `EmberEdisonNumberTheory/LixiangBombieriVinogradov/AnalyticNumberTheory/DirichletLFunctions/FunctionalEquation.lean:68` (index type `ℕ`); `Goldbach/AlpogeAquilaSourceVaughanRamanujanCutoffGap/Helpers.lean:19` and the other twelve files (any index type) | statement and proof | `finset_prod_rpow` |
| `prod_one_sub_ge_one_sub_sum` | `Goldbach/AgfRealQrealTwentyoneMitsuiTpTernaryTheorem/Q21SingularSeries.lean:1091` | statement and proof | `prod_one_sub_ge_one_sub_sum` |
| `abs_finset_prod_le_one_int` | `Goldbach/F2tAllSignPatternsEquidist/Part24b2CFibreFactorization.lean:554` | statement; different proof | `abs_finset_prod_le_one_int` |
| `log_power_over_power` | `Goldbach/ArcMajorFloor.lean:4417` | statement and proof | `log_power_over_power` |
| `ev_rpow` | `Goldbach/KcOmegaShift2ExpJ60/Sharp/Transfer.lean:26` | statement and proof | `ev_rpow` |
| `rpow_eq_sqrt_rpow_mul_two` | `Goldbach/BlueLinnikSubpowerTripleVariance/ArcMellinBase.lean:1316` | statement and proof | `rpow_eq_sqrt_rpow_mul_two` |
| `nat_log_two_le` | `Goldbach/ArcMajorFloor.lean:4283` | statement and proof | `nat_log_two_le` |

How the three different proofs differ from upstream's:

* `prod_le_prod_nonneg` and `real_prod_le_one`.  Upstream proves both by induction on the
  set with `mul_le_mul`.  The library has both as `Finset.prod_le_prod₀` and
  `Finset.prod_le_one₀` in `Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset`; they are
  kept as named restatements because the names carry a circle and are hard to find, and
  because the circle-free `Finset.prod_le_prod` and `Finset.prod_le_one` need a `MulLeftMono`
  instance that the real numbers do not have.
* `abs_finset_prod_le_one_int`.  Upstream proves it by induction with `nlinarith`.  Here
  `Finset.abs_prod` moves the absolute value onto the factors and `Finset.prod_le_one₀`
  finishes; upstream's statement is kept.

The six proofs taken from upstream are copied as they stand, with one change: `finset_prod_rpow`
and `prod_one_sub_ge_one_sub_sum` add `classical` so that the index type carries no decidability
instance, as in upstream's statements.

## Upstream declarations that are not restated

Six further names, in four groups, recur upstream and are already available, so they are not
repeated here.  The text scan below counts them; the module's docstrings do not name them,
since none of its theorems implies or is implied by them, and this card is where they are
recorded.

* `sum_biUnion_le_of_nonneg` and `sum_biUnion_le_nonneg`: `∑ x ∈ s.biUnion t, f x ≤
  ∑ i ∈ s, ∑ x ∈ t i, f x` for a nonnegative `f`.  This is `FiniteCoveringPigeonhole.sum_biUnion_le`
  in `FiniteCoveringPigeonholeKit`, with the same statement and the same proof.
* `harmonic_le_one_add_log`: `(harmonic N : ℝ) ≤ 1 + Real.log N`.  The library has this under
  the same name, `harmonic_le_one_add_log`, without the hypothesis `1 ≤ N`.
* `harmonic_sum_le_log_add_one`: `∑ n ∈ Icc 1 Y, 1 / n ≤ Real.log Y + 1`.  This is
  `GoldbachCircleToolkit.harmonic_sum_le_one_add_log` in `WeylDifferencingHuaKit`; from the
  library it is `harmonic_eq_sum_Icc` followed by `harmonic_le_one_add_log`.
* `sum_inv_sq_Ioc_le` and `sum_inv_sq_tail`: `∑ d ∈ Icc (K + 1) M, 1 / d ^ 2 ≤ 1 / K` and
  its `Ioc` form.  This is `Red2Tools.inv_sq_sum_Icc_le_inv_pred` in
  `Red2SwitchingAndAnalyticToolsKit`: `∑ q ∈ Icc a b, 1 / q ^ 2 ≤ 1 / (a - 1)` for `2 ≤ a`.

## How this module relates to what was already on main

I ran `scripts/lemma_index.py dupcheck` against `main` at `4f2fd13`.  Of the nine public
theorems, eight have a theorem on `main` scoring 0.45 or more outside their module, and three
score 0.80 or more.  I read each of those three next to its neighbour:

* `prod_one_sub_ge_one_sub_sum` (1.00 against `FiniteProductBounds.one_sub_sum_le_prod_one_sub`).
  The theorem on `main` has the extra hypothesis `∑ a i ≤ 1`; upstream's statement, kept here,
  has none.  The hypothesis is not needed: once the sum exceeds one the left side is negative.
  So this is a strict strengthening, and the docstring says so.
* `prod_le_prod_nonneg` (0.88 against `MajorArcGRH.prod_le_prod_subset`, in the conditional
  tier).  That is the subset-monotonicity form, `∏ x ∈ U, F x ≤ ∏ x ∈ T, F x` for `T ⊆ U` and
  `0 ≤ F ≤ 1`; its proof already uses `Finset.prod_le_one₀`.  It is a different statement; the
  docstring names it.
* `nat_log_two_le` (0.82 against `ChebyshevKernelSieve.log_le_tangent`).  That theorem is the
  tangent bound `log n ≤ log mid + (n - mid) / mid` for the logarithm; it has no `Nat.log` in
  it.  The score is a false positive of the text comparison, and the two have nothing in common.

Below 0.80, the pair worth reading side by side is named in the docstring: `ev_rpow` (0.75
against `EpsilonPowerBounds.eventually_mul_rpow_le`, the same eventual bound along the natural
numbers).  The other scores of 0.45 or more pair `real_prod_le_one`, `finset_prod_rpow`,
`rpow_eq_sqrt_rpow_mul_two` and `log_power_over_power` with theorems about ratios `p / (p - 1)`
over primes, `totient` of a product, `x * sqrt x = x ^ (3 / 2)` and a reciprocal tending to
zero; none of them states the same inequality.

## How often upstream re-proves these

A read-only text scan of `lean/Conjectures` in `goldbach-proofs` at `1e0dc60e`, outside
`Cuts/` and the `Refuted*` files, counting the files that have a declaration line `theorem NAME`
or `lemma NAME` at the start of a line (indentation and a `private` allowed; the name followed
by a separator or the end of the line); the script matches exact names only:
`prod_le_prod_nonneg` 41, `real_prod_le_prod` 27, `harmonic_le_one_add_log` 28,
`sum_biUnion_le_nonneg` 29, `rpow_eq_sqrt_rpow_mul_two` 25, `sum_inv_sq_Ioc_le` 24,
`sum_biUnion_le_of_nonneg` 24, `nat_log_two_le` 20, `log_power_over_power` 18, `real_prod_le_one` 17,
`prod_one_sub_ge_one_sub_sum` 16, `ev_rpow` 16, `finset_prod_rpow` 14, `harmonic_sum_le_log_add_one` 13,
`sum_inv_sq_tail` 9, `abs_finset_prod_le_one_int` 7.  A second pass that also counts
repetitions inside one file gives 44 for `prod_le_prod_nonneg`, 22 for `log_power_over_power`
and 24 for `nat_log_two_le`.  The scan matches names; it is a guide to what recurs, not
evidence of correctness.

## Key declarations

| Declaration | Content |
| --- | --- |
| `prod_le_prod_nonneg`, `real_prod_le_one` | pointwise comparison of nonnegative factors; a product of factors in `[0, 1]` is at most one |
| `finset_prod_rpow` | a real power of a product of nonnegative factors is the product of the powers |
| `prod_one_sub_ge_one_sub_sum` | `1 - ∑ a i ≤ ∏ (1 - a i)` for `0 ≤ a i ≤ 1`, no condition on the sum |
| `abs_finset_prod_le_one_int` | a product of integers of absolute value at most one |
| `log_power_over_power` | `(log n) ^ k / n ^ s → 0` along the naturals |
| `ev_rpow` | `a * u ^ p ≤ u ^ q` eventually when `p < q` |
| `rpow_eq_sqrt_rpow_mul_two` | `x ^ r = (sqrt x) ^ (2 * r)` |
| `nat_log_two_le` | `Nat.log 2 u ≤ 2 * log u` |

## Axioms

Zero external axioms.  All nine public theorems depend on `propext`, `Classical.choice` and
`Quot.sound`, and on nothing else.  No `sorry`, `admit`, `axiom`, `unsafe`, `native_decide` or
`implemented_by` appears in the module or the demo, and the module sets no option.

## Numerical evidence, and what it is not

None is offered and none is needed: every statement is proved.  The demo reads five of the
nine theorems on cases that `norm_num` checks outright: the Weierstrass form on the two factors
`1/2` and `1/3` (the two sides are `1/6` and `1/3`), the pointwise comparison on three factors,
a product of three signs, `Nat.log 2 8 = 3 ≤ 2 log 8`, and `4 ^ 3 = (sqrt 4) ^ 6`.  It does not
enumerate anything larger.

## Verification

All checks were run on the final files; the commands and exit codes are in the pull request.

## Generation and review

Generated with GLM-5.4 inside DeepSeek Harness.  Review level: I compared every row of the
first table with the upstream file, read each of the three `main`-side neighbours scoring 0.80
or more, checked by `#check` every library name cited in a docstring, compiled the module and
the demo with every warning removed rather than filtered, and read the `#print axioms` line of
each of the nine declarations.
