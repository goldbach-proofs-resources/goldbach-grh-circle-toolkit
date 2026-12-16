# LogWeightedTailKit — attribution

## Nature of the contribution

**Adapted.**  Three statements and their proofs are taken from the upstream repository.  The
variants at a free scale, over an arbitrary finite index set and over the half-open intervals
`Ico` and `Ioc`, and the nonnegativity lemma, are new and are proved from the adapted ones.

Source: `lean/Conjectures/Goldbach/GrhProgressionError.lean` in
`CGandGameEngineLearner/goldbach-proofs`, lines 2490–2588 at commit `1e0dc60e`, in the namespace
`Goldbach` (opened at line 2488).  I read the same three lemmas a second time in
`lean/Conjectures/Goldbach/BlueLinnikSubpowerTripleVariance/ArcMellinBase.lean`, lines 824–922.

The upstream repository is Apache-2.0: its `LICENSE` file is the Apache License, Version 2.0,
the same licence as this one.

What the upstream files say about these lemmas, checked line by line:

* `GrhProgressionError.lean` carries no licence line, no copyright line and no author line for
  them.  They sit in the last `namespace Goldbach` block of the file, under the module comment
  of lines 46–54, which reads verbatim:

  > The averaged cutoff of width sqrt(X) has a Mellin transform with quadratic decay.
  > We shift its integral for the twisted von Mangoldt sum to real part 9/20. Uniform
  > Jensen estimates and local bounds for the logarithmic derivative control the sums
  > over zeros and the contour edges. The only additional residue comes from the
  > principal character at one. The estimates apply to every positive modulus and
  > every character. Removing the averaging and applying character orthogonality
  > gives the stated progression error.

  The only licence notice in that file, at lines 2915–2917, belongs to a later part of the file
  on contour integrals over rectangles and not to these lemmas; it reads verbatim:

  > For a reference statement, see PrimeNumberTheoremAnd's ResidueCalcOnRectangles.lean at
  > 2c476fa6441c607096d93c8fc7ac0a227a655dae, licensed under Apache 2.0.
  > The argument below uses the complex logarithm on each side of the rectangle.

* `ArcMellinBase.lean` repeats the three lemmas with the same text under this comment
  (lines 6–9, verbatim):

  > Portions of GrhProgressionError by subfish-zhou, commit
  > bda6b09d27a8fb11511be83d7b648d1b9a91e6c5. The common contour results
  > and the GRH definition come from DeepThreeQuartersExceptionalZeroCriterion,
  > avoiding duplicate declarations when this is combined with LinnikTripleCenteredEnergy.

* `GrhSmallModSaving.lean` carries them at lines 2512–2601, after the line
  `-- SPDX-License-Identifier: Apache-2.0` (line 48) and this comment (lines 49–53, verbatim):

  > The progression bound and its auxiliary proofs were contributed by
  > dingpengcheng323-droid in CGandGameEngineLearner/goldbach-proofs PR 43.
  > The statement of the progression bound is unchanged and its name is private
  > here. The final section proves the uniform small-modulus corollary.

  I did not determine whether the phrase the progression bound and its auxiliary proofs is
  meant to cover these lemmas; I only report that they follow the comment in the same file.

None of the files says that these lemmas are adapted from `openai/math`.  The notice about
`OpenAI, openai/math (Apache License 2.0), revision 3344da59991ed94f9ba711217b29c1d760badfa6`
that other upstream files carry does not appear in connection with them, so I do not reproduce
it as a notice for this kit.  I opened only the `goldbach-proofs` files named above; I did not
open `openai/math` or any other third-party repository.

The local clone of the upstream repository has a shallow history (its root commit
`909c90c7a`, a merge by the CI account on 2026-12-12, contains the whole tree), so `git blame`
attributes these lines to that merge and I cannot name the author of the proofs from it.

| Upstream declaration | What was taken | Here |
| --- | --- | --- |
| `one_le_log_four_for_tail` (private, lines 2490–2497) | statement and proof, verbatim | `one_le_log_four` (private) |
| `log_tail_step` (private, lines 2499–2535) | statement, as the case `x := 2 * q`; proof with `2 * q` replaced by a free `x` | `log_tail_step_of_one_le`; `log_tail_step` is its case `x := 2 * q` |
| `log_tail_Icc_le` (lines 2537–2572) | statement, as the case `x := 2 * q`; proof with `2 * q` replaced by a free `x` | `log_tail_Icc_le_of_two_le`; `log_tail_Icc_le` is its case `x := 2 * q` |
| `weighted_log_tail_Icc_le` (lines 2574–2588) | statement, as the case `x := 2 * q`; proof with `2 * q` replaced by a free `x` | `weighted_log_tail_Icc_le_of_two_le`; `weighted_log_tail_Icc_le` is its case `x := 2 * q` |

How the proofs differ from upstream's:

* Upstream states the three theorems at the scale `2 * q` with `1 ≤ q`.  Here the proofs are
  written once at a free scale `x`, with the same steps and the same auxiliary names (`L`,
  `Lnext`, `hJump`, `F`, `hTel`, …), and the three upstream statements are derived by taking
  `x := 2 * q`.  The statements of `log_tail_step`, `log_tail_Icc_le` and
  `weighted_log_tail_Icc_le` are the upstream ones word for word.
* The step needs only `1 ≤ x` (upstream's `1 ≤ q` gives `2 * q ≥ 2`, more than its proof uses),
  so `log_tail_step_of_one_le` assumes `1 ≤ x`; the tail bound needs `log (x * (N + 1)) ≥ 1`,
  for which `2 ≤ x` is assumed, exactly what upstream's `1 ≤ q` gives for `2 * q`.
* Upstream keeps `log_tail_step` private; here it is public, so that a proof can rewrite with
  it directly.

Statements that are new, with proofs that are not upstream's:

| Declaration | Statement | Proof |
| --- | --- | --- |
| `log_tail_summand_nonneg` | `log (x * (k + 2)) / (k + 1) ^ 2 ≥ 0` for `x ≥ 1`, `k ≥ 1` | `Real.log_nonneg`, `div_nonneg` |
| `log_tail_le_of_subset_of_two_le` | the same bound for the sum over any finite set `s` of indices, all at least `N`; `s` may be empty | `s ⊆ Icc N (max (s.sup id) N)`, terms nonnegative, then `log_tail_Icc_le_of_two_le` |
| `weighted_log_tail_le_of_subset_of_two_le` | the weighted form of the previous | termwise bound, factor `K` out, then the previous |
| `log_tail_Ico_le`, `weighted_log_tail_Ico_le` | the sums over `Ico N M`, with no ordering of `N` and `M` | the subset theorem with `s := Ico N M` |
| `log_tail_Ioc_le`, `weighted_log_tail_Ioc_le` | the sums over `Ioc N M`, bounded at `N + 2`, with no hypotheses on `N`, `M` | the subset theorem with `N := N + 1`, `s := Ioc N M`, then the casts are normalised |

## How this module relates to what was already on main

Before writing, I ran `scripts/lemma_index.py related` on each of the three upstream statements.
The highest scores were 0.85 for `log_tail_Icc_le` and `weighted_log_tail_Icc_le`, both against
`GoldbachCircleToolkit.Red2Tools.inv_sq_sum_Icc_le_inv_pred`, and 0.69 for `log_tail_step`,
against `GoldbachCircleToolkit.ExplicitApThetaTailBudgetKit.polynomial_budget`.

Before delivery I ran `scripts/lemma_index.py dupcheck` against `main` at `55e977b`.  All thirteen
public theorems have a theorem on `main` scoring 0.45 or more outside their module; the highest
score is 0.72 and none reaches 0.80.  I read the statement of every theorem that was paired with
one of mine at 0.45 or more.  None of them covers a statement of this module:

* `GoldbachCircleToolkit.Red2Tools.inv_sq_sum_Icc_le_inv_pred` (0.72, 0.71 for the `Icc`
  theorems) bounds the unweighted sum `∑ q ∈ Icc a b, 1 / q ^ 2` by `1 / (a - 1)`.  It is named in
  the module header and in the docstrings of `log_tail_Icc_le` and `weighted_log_tail_Icc_le`.
  It has no logarithmic weight and does not imply the bounds here (the logarithm is unbounded in
  `q`); for the unweighted sum it is sharper than `6 * log (2 * q * (N + 1)) / (N + 1)`.  I did
  not import it: there is no bridge worth a dependency on `Red2SwitchingAndAnalyticToolsKit`.
* `GoldbachCircleToolkit.EulerProductSecondOrder.sum_one_div_sq_le_one` (0.61 against the subset
  theorems) bounds `∑ n ∈ s, (1 / n) ^ 2` by `1` over the same kind of index set (all elements
  at least `2`), without the logarithmic weight.  It is named in the docstring of
  `log_tail_le_of_subset_of_two_le`.
* The others are different sums: `GoldbachCircleToolkit.DIProposition3Oscillatory.sum_range_shift_inv_sq_le_two`
  (the unweighted `∑ j ∈ range n, 1 / (j + 1) ^ 2 ≤ 2`, 0.52), `GoldbachCircleToolkit.IntervalMultiplicativeEnergy.sum_inv_Ico_le_log`
  (the harmonic `∑ k ∈ Ico 1 q, 1 / k ≤ 1 + log q`, 0.56), `GoldbachCircleToolkit.TotientReciprocalTail.sum_inv_totient_sq_tail`
  (`∑ d ∈ Ioc y Y, 1 / φ (d ^ 2) ≤ 8 / y`, 0.61), `GoldbachCircleToolkit.gcd_div_sq_tail_sum_le`
  (`∑ r ∈ Ioc P R, gcd (r, ℓ) / r ^ 2 ≤ 2 * τ (ℓ) / P`, 0.51), `MontgomeryPairCorrelation.vonMangoldt_sq_weighted_sum_le_psi`
  (0.60), three Bessel bounds of `GoldbachCircleToolkit.TwistedFiberShiftsKit` (0.56–0.61), the
  logarithm growth bounds `TwistedGRHResidue.log_ge_18`, `TwistedGRHResidue.log_sq_absorb`,
  `TwistedGRHResidue.log_sq_absorb_gen`, `TwistedGRH.log_ge_one_of_16`, `TwistedGRH.log_le_of_le_pow`
  (0.45–0.54) and `GoldbachCircleToolkit.ExplicitApThetaTailBudgetKit.polynomial_budget` (0.52).
  A name search of the index for `log_tail`, `weighted_log`, `inv_sq` and `le_inv_pred` finds
  nothing on `main`.

## How often upstream re-proves these

A read-only scan for the declaration lines `theorem NAME` at the start of a line (indentation
allowed), outside `Cuts/` and the `Refuted*` files, reports 25 files for each of the three names,
for example
`Goldbach/BlueLinnikSubpowerTripleVariance/ArcMellinBase.lean:834`,
`Goldbach/FrontierGrhMediumZones.lean:3909`, `Goldbach/GrhProgressionError.lean:2500`,
`Goldbach/GrhSmallModSaving.lean:2512` for `log_tail_step`.  My own scan of the same files
(outside `Cuts/` and the `Refuted*` files) finds the same 25 files, with 26 occurrences of the
block (one file has it twice), and reports that the 90 lines from `log_tail_step` to the end of
`weighted_log_tail_Icc_le` are identical, modulo trailing whitespace and docstrings, in all of
them.  The scan matches text; it is a guide to what recurs, not evidence of correctness.

## Key declarations

| Declaration | Content |
| --- | --- |
| `log_tail_summand_nonneg` | the summand is nonnegative |
| `log_tail_step_of_one_le`, `log_tail_step` | one step: the summand is at most twice the drop of `t ↦ (log (x * t) + 2) / t` |
| `log_tail_Icc_le_of_two_le`, `log_tail_Icc_le` | the tail over `Icc N M` is at most `6 * log (x * (N + 1)) / (N + 1)` |
| `weighted_log_tail_Icc_le_of_two_le`, `weighted_log_tail_Icc_le` | the same with weights at most `K` times the logarithm |
| `log_tail_le_of_subset_of_two_le`, `weighted_log_tail_le_of_subset_of_two_le` | the same over any finite set of indices at least `N` |
| `log_tail_Ico_le`, `weighted_log_tail_Ico_le` | the same over `Ico N M`, no ordering of `N` and `M` |
| `log_tail_Ioc_le`, `weighted_log_tail_Ioc_le` | the same over `Ioc N M`, bound at `N + 2` |

## Axioms

Zero external axioms.  All thirteen public theorems depend on `propext`, `Classical.choice` and
`Quot.sound`, and on nothing else.  No `sorry`, `admit`, `axiom`, `unsafe`, `native_decide` or
`implemented_by` appears in the module or the demo, and neither file sets an option.

## Numerical evidence, and what it is not

Every statement is proved, so no numerical evidence is needed for the kit.  The demo uses the
bounds at small parameters.  Its first example ends at a rational number: the tail from `N = 1`
to `M = 4` at `q = 1` is at most `9 / 2`, which combines the kit's bound `3 * log 4` with the
ten-digit enclosure `Real.log_two_lt_d9` of Mathlib.  The other examples keep the logarithm and
check the shape of the bound that a caller receives.

## Verification

All checks were run on `main` at `55e977b` with the four files of this kit added, against the
pinned toolchain and Mathlib of `goldbach-proofs`.  The module and the demo compile with exit code
0 and no compiler warning; `to_delivery_fragment.py` gives `[PASS] LogWeightedTailKit.lean`;
through the delivery pipeline (`plan_fragments`, `to_delivery_fragment`, `assemble_module`) the
self-contained file with one `#print axioms` line per declaration compiles once with
`13/13 axiom lines, 0 non-standard, 0 missing, sorryAx absent`, and the repository's
`verify_full_mathlib.py` on the first declaration ends
`PASS! Axioms verified for GoldbachCircleToolkit.LogWeightedTail.log_tail_summand_nonneg`.
The commands and exit codes of the repository checks (guard, catalog, links, unit tests, and the
pull-request gate run locally) are in the pull request.  The whole-tree `verify.py` was not run
locally.

## Generation and review

Generated with GLM-5.4 inside DeepSeek Harness.  Review level: I compared every row of the first
table with the upstream files at `1e0dc60e` (the three statements of the kit are the upstream
statements word for word; the proofs at the free scale follow the upstream proofs line by line),
compiled the module and the demo with every warning removed rather than filtered, read the
`#print axioms` line of each of the thirteen public theorems, read the statement of every
theorem on `main` that the dupcheck paired with one of mine at 0.45 or more, and scanned both
files with the research desk's guard.
