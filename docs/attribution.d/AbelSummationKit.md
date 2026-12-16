# AbelSummationKit — attribution

## Nature of the contribution

**Adapted, in part.**  Six statements and most of their proofs are taken from the upstream
repository; the proof of one of them is reorganised, the proof of the block estimate is new,
and the form for a sequence in a real normed space is new.

Source: `lean/Conjectures/` in `CGAndGameEngineLearner/goldbach-proofs` at commit `1e0dc60e`,
four files.

* `EmberEdisonNumberTheory/HalfIntegerPerron/AnalyticNumberTheory/AnalyticTools/Summation/Abel.lean`,
  lines 25–85, namespace `AnalyticNumberTheory.AnalyticTools.Summation`.  The file header says,
  verbatim:

  > SPDX-License-Identifier: Apache-2.0
  > Copyright lixiang90 and contributors.
  > Upstream repository AnalyticNumberTheory (lixiang90).
  > Source AnalyticNumberTheory.AnalyticTools.Summation.Abel (ee0c5f6412e1e6b564f60fda355415ff90173ee3).
  > Adapted for Goldbach Proofs.

  The header names a second repository, `AnalyticNumberTheory` of lixiang90, which I did not
  open; I reproduce the notice that `goldbach-proofs` carries.

* `Goldbach/KcTargetLem109AllCharactersV2.lean`, lines 60–105, namespace `KcLem109V2`, as
  `abel_aux` (line 60) and `abel_bound` (line 90).  The file header says, verbatim:

  > Adapted from the public accepted proof of KcTargetLem25SmallCharacters by
  > @socralee, Goldbach CI commit 96bc6bf4ea1ea395a6c5d1894aef5dd088c2cfb1,
  > CI-Job job_1ad85d463f996eee7dead83a. The unchanged finite Abel and Rankin-tail
  > arguments are retained with attribution. This extension permits q <= N log^A0 N,
  > by replacing the polynomial budget 3+C0 with 4+C0 and choosing smaller epsilon.
  > Public source: https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/96bc6bf4ea1ea395a6c5d1894aef5dd088c2cfb1/lean/Conjectures/Goldbach/KcTargetLem25SmallCharacters.lean

  The file it names, `Goldbach/KcTargetLem25SmallCharacters.lean`, carries the same two
  lemmas at lines 51 and 82 with no licence or author line; I read them there to confirm that
  the statements are the same, and I reproduce the notice of the first file.

* `EmberEdisonNumberTheory/FrontierDs4ModelGap/Goldbach/DoubleSieve4GapAuxModel.lean`, line 57
  (`abel_bound`), with the identity `abel_identity` it uses at line 47.  The file header says,
  verbatim:

  > SPDX-License-Identifier: Apache-2.0
  > Copyright 2026 the Goldbach Frontier authors.
  > https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/tree/v0.2.0
  > Adapted for Goldbach Proofs.

* `Goldbach/BulkDensityOne.lean`, line 7290 (`sum_int_Ico_le_blocks`), in the namespace
  `OAI.Problem337.RationalPhaseSpacing`, under the comment `Upstream module
  OAI.NumberTheory.EgyptianFractions.RationalPhaseSpacing` at line 6993.  The file carries no
  licence line of its own; its header says, verbatim:

  > The general finite estimates below are from DFQDZZ, goldbach-proofs PR #316,
  > revision e4ab24712555ae8c2c926adf19d368a9fb392c35 (Apache-2.0).
  >
  > The analytic material in the namespaces OAI.LargePrimeGaps is selected and adapted
  > from OpenAI's openai/math, lean/OAI/NumberTheory/PrimeGaps, at revision
  > f5702854040e97fa7675c21ba37a9608f5f92dd3, licensed under Apache 2.0 (see LICENSE).
  > It is specialized to the declarations required for the small-modulus estimate and
  > ported from toolchain 4.34.1 to the version locked by this repository.

The upstream repository is Apache-2.0: its `LICENSE` file is the Apache License, Version 2.0,
the same licence as this one.  I did not open `openai/math`, `goldbach-frontier` or
`AnalyticNumberTheory`; the notices above are the ones `goldbach-proofs` carries.

| Upstream declaration | What was taken | Here |
| --- | --- | --- |
| `abel_discrete_by_parts` (`Abel.lean`, lines 25–35) | statement and proof, verbatim | `abel_discrete_by_parts` |
| `abel_discrete_Ioc_from` (`Abel.lean`, lines 51–60) | statement and proof, verbatim | `abel_discrete_Ioc_from` |
| `abel_discrete_Icc` (`Abel.lean`, lines 76–85) | statement and proof, verbatim | `abel_discrete_Icc` |
| `abel_aux` (`KcTargetLem109AllCharactersV2.lean`, lines 60–87) | statement and proof, verbatim; other name | `abel_bound_Icc_remainder` |
| `abel_bound` (`KcTargetLem109AllCharactersV2.lean`, lines 90–105) | statement and proof, verbatim; other name | `abel_bound_Icc` |
| `abel_bound` (`DoubleSieve4GapAuxModel.lean`, lines 57–72) | statement, with the hypothesis `hlh` named `hlo`; proof: the same two norm estimates, written as a `calc` and read off `abel_discrete_Ioc_from` | `abel_variation_bound_Ioc` |
| `sum_int_Ico_le_blocks` (`BulkDensityOne.lean`, lines 7290–7307) | statement, verbatim | `sum_int_Ico_le_blocks` |

How the proofs differ from upstream's:

* `abel_variation_bound_Ioc`.  Upstream writes `hi` as `lo + d` with `Nat.exists_eq_add_of_le`
  and rewrites with `abel_identity a (fun k => (f k : ℂ)) lo d`.  Here the identity is
  `abel_discrete_Ioc_from a (fun k => (f k : ℂ)) hlo`, with the bound `hi` as it is, and the
  two norm estimates are upstream's: the triangle inequality, `norm_mul`, `Complex.norm_real`,
  then `mul_le_mul_of_nonneg_right` with the hypothesis at `y := hi` and at `y := k`.
* `sum_int_Ico_le_blocks`.  Upstream proves and uses its own `sum_int_Ico_add`, the sum over
  two adjacent intervals.  Here the same step is `Finset.Ico_union_Ico_eq_Ico` followed by
  `Finset.sum_union`, with the disjointness of the two intervals proved by `omega`; the
  induction over the number of blocks is upstream's.

Statements that are new, with proofs that are not upstream's:

| Declaration | Statement | Proof |
| --- | --- | --- |
| `abel_variation_bound_Ioc_smul` | the bound of `abel_variation_bound_Ioc` for a sequence `a : ℕ → E` in a real normed space `E`, the weight acting by scalar multiplication | a private identity with the scalar action in place of the product (the induction of `abel_discrete_Ioc_from`, with `smul_add`, `sub_smul` and `abel` in the step), then `norm_smul` in place of `norm_mul` |

Upstream declarations of the same files that are not restated:

* `abel_discrete_Ioc` (`Abel.lean`, line 37) is `Finset.sum_Ioc_by_parts` of Mathlib with the
  sums taken from `1` instead of `0`; `abel_discrete_Icc_one` (line 62) is `abel_discrete_Icc`
  with `a = 1`, which on `main` is `MontgomeryPairCorrelation.abel_summation_Icc` for real
  sequences.
* `abel_summation_Ioc`, `abel_summation_Ioc_one`, `abel_summation_Icc_one`,
  `abel_summation_Icc_one_hasDerivAt`, `abel_summation_Icc_nat` and `abel_summation_Ioc_nat`
  (`Abel.lean`, lines 106–194) are integral forms: `sum_mul_eq_sub_sub_integral_mul` and
  `sum_mul_eq_sub_sub_integral_mul'` of Mathlib with the two factors exchanged, the sums taken
  from `1`, and `deriv f` replaced by a given `f'`.
* `abel_identity` (`DoubleSieve4GapAuxModel.lean`, line 47) is `abel_discrete_Ioc_from` with
  the interval `Ioc lo (lo + d)`.
* `sum_int_Ico_add` (`BulkDensityOne.lean`, line 7273) is `Finset.Ico_union_Ico_eq_Ico`
  followed by `Finset.sum_union`.
* `abel_sum_Ioc` (16 files) is the real-valued form
  `∑ (S n - S (n - 1)) * f n = S B * f B - S A * f A + ∑ S n * (f n - f (n + 1))`, which is
  `abel_discrete_by_parts` with `c k = S k - S (k - 1)` and the factors exchanged.

## How this module relates to what was already on main

Before writing I ran `scripts/lemma_index.py related` on every upstream statement I considered.
Four families of the same kind are already on `main` and are not restated here:

* `GoldbachCircleToolkit.VaughanWeightedBound.weighted_difference_sum`,
  `weighted_sum_norm_le_partial_sum_bound`, `log_weighted_sum_norm_le` and
  `weightedPrefix_tail_bound` (`VaughanWeightedBoundKit`): summation by parts on
  `range (n + 1)` and the bounds it gives, with the sums taken from `0`.
* `GoldbachCircleToolkit.DirichletAbelTail.weighted_sum_abel` and
  `GoldbachCircleToolkit.RegularizedLSeriesMellin.weighted_cpow_sum_abel`: the integral form of
  summation by parts for the weight `n ^ (-s)`.
* `GoldbachCircleToolkit.RegularizedLSeriesMellin.norm_weighted_cpow_sum_le`: the bound of
  `∑ f n * n ^ (-s)` by `C * (∑' n, n ^ (-1 - ε)) * N ^ (2 * ε)`; the upstream `sum_cpow_norm_le`
  is its case `C = 1`.  `GoldbachCircleToolkit.DirichletAbelTail.sum_cpow_norm_le` bounds the
  same sum by `N ^ ε / ε`.
* `GoldbachCircleToolkit.VaughanWeightedBound.sum_Ioc_zero_eq_sum_range_succ` and
  `GoldbachCircleToolkit.PartialSummationKit`: reindexing `Ioc 0 N`, and summation by parts
  for a finite set against the primes.

Before delivery I ran `scripts/lemma_index.py dupcheck` against `main` at `4f2fd13`.  Of the
eight public theorems, five have a theorem on `main` scoring 0.45 or more outside their
module, and the highest score is 0.82.  I read the statement of every theorem that was paired
with one of mine at 0.45 or more:

* `abel_discrete_Icc` (0.82 against `MontgomeryPairCorrelation.abel_summation_Icc`, 0.65
  against `ZetaZeroDensityFoundation.abel_summation_Icc`, 0.53 against
  `GoldbachCircleToolkit.DivisorHyperbola.sum_Icc_convolution_hyperbola`).  The first two are
  the real-valued case `a = 1` of this identity, in `MontgomeryCoreKit` and
  `HardyLittlewoodPairCorrelationKit`; this version allows any commutative ring and any left
  end point.  They are named in the docstring.  I did not import them: the case `a = 1` over
  `ℝ` is an instance of this statement, so there is no bridge to write.
* `abel_bound_Icc` (0.75 against `TwistedGRH.abel_antitone`, 0.61 against
  `GoldbachCircleToolkit.RegularizedLSeriesMellin.norm_dirichletCharacter_sum_Icc_le`, 0.58
  against `TwistedGRHResidue.abel_bound`).  `TwistedGRH.abel_antitone` is Tier 2 and states
  the same inequality on `range n` with the bound `w 0 * B`;
  `TwistedGRHResidue.abel_bound` (Tier 2) is for one exponential weight;
  `norm_dirichletCharacter_sum_Icc_le` bounds a Dirichlet character sum under the GRH
  hypothesis of its module.  The first is named in the docstring.
* `abel_discrete_Ioc_from` (0.71 against `MontgomeryPairCorrelation.abel_summation_Icc`, 0.46
  against `GoldbachCircleToolkit.VaughanWeightedBound.sum_Ioc_zero_eq_sum_range_succ`).  The
  first takes the segments `Icc 1 k`; the second reindexes `Ioc 0 N` as `range N` and has no
  identity in it.  The first is named in the docstring.
* `sum_int_Ico_le_blocks` (0.65 against
  `GoldbachCircleToolkit.IntervalMultiplicativeEnergy.sum_inv_Ico_le_log`, 0.48 against
  `GoldbachCircleToolkit.sum_Ico_inv_mul_succ`, 0.48 against
  `GoldbachCircleToolkit.FiniteLayerCake.sum_le_mul_of_forall_card_filter_le`).  The first two
  bound specific sums, `∑ k ∈ Ico 1 q, 1 / k` and a telescoping reciprocal sum; the third is
  the cardinality bound `∑ x ∈ s, f x ≤ n * B` for `f : α → ℕ`.  None aggregates an estimate
  over consecutive blocks.
* `abel_bound_Icc_remainder` (0.63 against `TwistedGRH.abel_antitone`, 0.54 against
  `GoldbachCircleToolkit.RegularizedLSeriesMellin.norm_dirichletCharacter_sum_Icc_le`, 0.48
  against `GoldbachCircleToolkit.DirichletLRightHalfPlane.dirichletChar_partial_sum_norm_le`).
  The first has no remainder; the last two bound character sums under the GRH hypothesis of
  their modules.  `GoldbachCircleToolkit.OneSidedAbel.weighted_le_with_remainder`, which the
  dupcheck scores below the cutoff, is the real-valued one-sided form of this bound on
  `Ioc m n`; it is named in the docstring.

Below the cutoff: `abel_discrete_by_parts` (0.28), `abel_variation_bound_Ioc` (0.44 against
`TwistedGRH.abel_antitone`; `GoldbachCircleToolkit.VaughanWeightedBound.weighted_sum_norm_le_partial_sum_bound`
is at 0.34) and `abel_variation_bound_Ioc_smul` (0.27).  The Vaughan bound is named in the
docstring of `abel_variation_bound_Ioc`: it is the same kind of bound for the sums
`∑ j ∈ range k` that start at `0`, on `range (n + 1)`, with a complex weight.

Mathlib has `Finset.sum_Ioc_by_parts`, `Finset.sum_Ico_by_parts` and
`Finset.sum_range_by_parts`, which write the identity with the sums `∑ i ∈ range (k + 1), c i`
from `0`.  `abel_discrete_by_parts` is not a case of them: it allows any sequence `S` with
`S (k + 1) - S k = c (k + 1)`, so the sums may start anywhere and carry any constant; the three
Mathlib lemmas are its cases `S k = ∑ i ∈ range (k + 1), c i`.  The dupcheck does not compare
with Mathlib; this paragraph is from reading the statements.

## How often upstream re-proves these

A read-only text scan of `lean/Conjectures` in `goldbach-proofs` at `1e0dc60e`, outside
`Cuts/` and the `Refuted*` files, counting the files with a declaration line `theorem NAME` or
`lemma NAME` at the start of a line (indentation and `private` allowed), and for the exact
statement where one name carries several:

| Declaration | Files |
| --- | --- |
| `abel_discrete_by_parts`, `abel_discrete_Ioc`, `abel_discrete_Ioc_from`, `abel_discrete_Icc`, `abel_discrete_Icc_one` | 9 each (nine copies of `Abel.lean`) |
| `abel_aux` | 7 |
| `abel_bound`, the form taken here (sums over `Icc a i`, nonincreasing weight) | 7 |
| `abel_bound`, the form `Ioc lo y` with the total change, and `abel_identity` | 2 each (the same two files) |
| `abel_sum_Ioc` | 16 |
| `abel_summation_Icc_one_hasDerivAt`, `abel_summation_Icc_nat`, `abel_summation_Ioc_nat` | 11, 9, 9 |
| `sum_int_Ico_le_blocks`, `sum_int_Ico_add` | 18 each |

The name `abel_bound` appears in 35 files in some seventeen different statements; the two
above are the general ones, the others fix the weight or the coefficients.  The scan matches
text; it is a guide to what recurs, not evidence of correctness.

## Key declarations

| Declaration | Content |
| --- | --- |
| `abel_discrete_by_parts` | `∑ k ∈ Ioc a b, f k • c k = f b • S b - f a • S a - ∑ k ∈ Ico a b, (f (k + 1) - f k) • S k` for any `S` with `S (k + 1) - S k = c (k + 1)`, over any ring and module |
| `abel_discrete_Ioc_from`, `abel_discrete_Icc` | the same identity with the sums over `Ioc a k` and over `Icc a k`, with the product |
| `abel_bound_Icc_remainder` | `‖∑ c f - f j • ∑ c‖ ≤ B * (f a - f j)` on `Icc a j`, for a weight nonincreasing from `a` |
| `abel_bound_Icc` | Abel's inequality `‖∑ c f‖ ≤ B` on `Icc a b`, for a weight nonnegative and nonincreasing from `a`, with `f a ≤ 1` |
| `abel_variation_bound_Ioc`, `abel_variation_bound_Ioc_smul` | `‖∑ a f‖ ≤ B * (|f hi| + ∑ |f (k + 1) - f k|)` on `Ioc lo hi`, for any real weight; complex coefficients, and a sequence in a real normed space |
| `sum_int_Ico_le_blocks` | `∑ n ∈ Ico L (L + k * B), f n ≤ k * C` when every block `Ico L' (L' + B)` has sum at most `C` |

## Axioms

Zero external axioms.  All eight public theorems depend on `propext`, `Classical.choice` and
`Quot.sound`, and on nothing else.  No `sorry`, `admit`, `axiom`, `unsafe`, `native_decide` or
`implemented_by` appears in the module or the demo, and neither file sets an option.

## Numerical evidence, and what it is not

Every statement is proved, so no numerical evidence is needed for the kit.  The demo checks the
identity of `abel_discrete_Icc` on `Icc 2 5` over `ℤ` with `decide`, both sides evaluating to
`224`; uses it as a rewrite; and reads Abel's inequality, the variation bound and the block
estimate where the hypotheses are counts, so that the bounds read `6 ≤ 6`, `15 ≤ 5 * (5 + 5)`
and `12 ≤ 4 * 3`.  It does not evaluate anything larger.

## Verification

All checks were run on `main` at `4f2fd13` with the four files of this kit added, against the
pinned toolchain and Mathlib of `goldbach-proofs`.  The module and the demo compile with exit
code 0 and no compiler warning; `to_delivery_fragment.py` gives `[PASS] AbelSummationKit.lean`;
through the delivery pipeline (`plan_fragments`, `to_delivery_fragment`, `assemble_module`) the
self-contained file with one `#print axioms` line per declaration compiles once with
`8/8 axiom lines, 0 non-standard, 0 missing, sorryAx absent`, and the repository's
`verify_full_mathlib.py` on the first declaration ends
`PASS! Axioms verified for GoldbachCircleToolkit.AbelSummation.abel_discrete_by_parts`.
The commands and exit codes of the repository checks (guard, catalog, links, unit tests, and the
pull-request gate run locally) are in the pull request.

## Generation and review

Generated with GLM-5.4 inside DeepSeek Harness.  Review level: I compared every row of the
first table with the upstream files at `1e0dc60e` (five statements and proofs verbatim, one
statement with its proof reorganised as described, one statement with a new proof), compiled
the module and the demo with every warning removed rather than filtered, read the
`#print axioms` line of each of the eight public theorems, read the statement of every theorem
on `main` that the dupcheck paired with one of mine at 0.45 or more, read the statements of the
three summation-by-parts lemmas of Mathlib, and scanned both files with the research desk's
guard.
