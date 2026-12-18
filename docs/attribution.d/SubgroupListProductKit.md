# SubgroupListProductKit — attribution

## Nature of the contribution

**Adapted.**  Eleven of the thirteen public theorems carry an upstream statement (one of them in
a generalised form), and their proofs follow the upstream proofs with the changes listed
below; two are new.

Source: the block of definitions and lemmas at the top of two files of
`CGandGameEngineLearner/goldbach-proofs` at commit `1e0dc60e`, in the namespaces
`C2C25b.Part24b1A` and `C2C25b.Part24b1`, both under
`lean/Conjectures/Goldbach/F2tPart25bAnfSarnakMu/`:

* file A, `Part24b1ACauchySchwarzAndCongr.lean`, lines 14–359 (`subgroupCard` through
  `weightedIteratedSubgroupCS`);
* file B, `Part24b1MultiFibreVdC.lean`, lines 459–474 (`listProd_weight_mul_card`) and lines
  760–795 (`listProd_union_prob_le`).

Both file headers say, verbatim:

> Adapted from CappuChira/fq-char2-full-chowla-collapse, work by nap and CappuChira
> (MIT License, Copyright (c) 2026 CappuChira).

The upstream repository is Apache-2.0, the same licence as this one; the two lines above are
the notice those files carry for the MIT-licensed repository the block was adapted from, and I
reproduce them in full.  I compared against the two `goldbach-proofs` files named above and did
not open `CappuChira/fq-char2-full-chowla-collapse`, so I cannot say what notice that
repository carries beyond these two lines.

A further copy of the same block in `goldbach-proofs`,
`lean/Conjectures/Goldbach/F2tPart25aShortIntervalMu/C/Part10StickelbergerResultantBridge.lean`
(lines 22–44), reproduces the root licence of that repository; since the block is MIT-licensed,
it is reproduced here and in the module header as well, verbatim:

> MIT License
>
> Copyright (c) 2026 CappuChira
>
> Permission is hereby granted, free of charge, to any person obtaining a copy
> of this software and associated documentation files (the ’Software’), to deal
> in the Software without restriction, including without limitation the rights
> to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
> copies of the Software, and to permit persons to whom the Software is
> furnished to do so, subject to the following conditions:
>
> The above copyright notice and this permission notice shall be included in all
> copies or substantial portions of the Software.
>
> THE SOFTWARE IS PROVIDED ’AS IS’, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
> IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
> FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
> AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
> LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
> OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
> SOFTWARE.

The same block is copied, with identical statements, into further `goldbach-proofs` files whose
headers differ.  For completeness, verbatim: the copies under `F2tAllSignPatternsEquidist`,
`F2tPart26LiouvilleCrownJewels` and `F2tPart28CompleteLiouvilleChowla` say
`Copyright (c) 2026 CappuChira. MIT License.`, and the first of these also
`Copyright (c) 2026. All rights reserved. Released under Apache 2.0 license as described in the
file LICENSE.`; the copies under `F2tExp2CorrChar2Chowla` and
`F2tUnconditionalKpointChowlaNorm` say `Copyright (c) 2026 CappuChira. MIT License.` and
`Copyright (c) 2026 nap. All rights reserved. Released under Apache 2.0 license as described in
the file LICENSE. Author: nap`; the copies under `F2tPart25aShortIntervalMu/C`,
`F2tPart25cApBdhMu` and `F2tPart25dGowersUsMu` say
`来源：https://github.com/CappuChira/fq-char2-full-chowla-collapse`,
`作者：HY Wang / CappuChira。`, `Copyright (c) 2026. All rights reserved.`,
`Released under Apache 2.0 license as described in the file LICENSE.` and reproduce the full
text of the MIT licence with `Copyright (c) 2026 CappuChira`; the copies under
`F2tExp2QuadAnfSarnak/Upstream` carry no header notice at all.

| Upstream declaration (file, lines) | What was taken | Here |
| --- | --- | --- |
| `subgroupCard` (A, 14–16) | definition | `subgroupCard` |
| `subgroupCard_pos` (A, 18–20) | statement and proof | `subgroupCard_pos` |
| `subgroupCard_eq_fintype_card` (A, 22–24) | statement and proof; it is `Fintype.card_subtype` under the definition, so it is kept private | `subgroupCard_eq_fintype_card` (private) |
| `deltaOneR`, `deltaListR` (A, 26–31) | definitions | `deltaOneR`, `deltaListR` |
| `listProd` (A, 43–46) | definition | `listProd` |
| `sum_listProd_cons` (A, 48–62) | statement, generalised from real-valued `F` to any commutative additive monoid; same proof | `sum_listProd_cons` |
| `card_listProd` (A, 64–73) | statement; the proof is now the new `card_listProd_nat` followed by a cast | `card_listProd` |
| `mem_listProd_length` (A, 75–84) | statement and proof | `mem_listProd_length` |
| `mem_listProd_getElem` (A, 86–98) | statement and proof | `mem_listProd_getElem` |
| `listProd_weight_mul_card` (B, 459–474) | statement and proof | `listProd_weight_mul_card` |
| `listProd_prefix_prob_le` (A, 100–195) | statement; the proof is the same, except that the normalisation identity it proved inline is now the public `listProd_weight_mul_card` | `listProd_prefix_prob_le` |
| `listProd_union_prob_le` (B, 760–795) | statement and proof | `listProd_union_prob_le` |
| `avg_pow_two_pow_le` (A, 197–221) | not taken as a theorem: it is the case `n + 1 = 2 ^ k` of Mathlib's `pow_sum_le_card_mul_sum_pow`; the private bridge of the same name is proved from that Mathlib lemma | `avg_pow_two_pow_le` (private) |
| `weightedSubgroupCS_step` (A, 223–294) | statement and proof | `weightedSubgroupCS_step` |
| `iteratedSubgroupCS` (A, 296–331) | statement and proof | `iteratedSubgroupCS` |
| `weightedIteratedSubgroupCS` (A, 333–359) | statement and proof | `weightedIteratedSubgroupCS` |
| `deltaListR_intCast` (A, 33–41) | not taken: it relates `deltaListR` to an integer-valued `deltaList` that is not part of this module | — |

Statements that are new, with proofs that are not upstream's:

| Declaration | Statement | Proof |
| --- | --- | --- |
| `card_listProd_nat` | `#(listProd Ys)` equals the product of the orders over the naturals; upstream states the real-cast form only | the proof upstream gives for `card_listProd`, read in `ℕ` |
| `mem_listProd_of_mem` | a list of the right length whose entries lie in their subgroups lies in `listProd Ys`; upstream proves the two converse directions only | induction, splitting off the first entry |

## How this module relates to what was already on main

I ran `scripts/lemma_index.py dupcheck` against `main` at `cf8654a` before opening the pull
request.  None of the thirteen public theorems has a theorem on `main` scoring 0.45 or more,
and the highest score is 0.35.  The closest pairs in that report, which I read side by side:

* `sum_listProd_cons` (0.35 against `GoldbachCircleToolkit.MonicPolynomialParam.sum_MDle`,
  0.34 against `GoldbachCircleToolkit.CoveringSystem.sum_range_mul_bij`): the same shape, a sum
  split into a double sum, over other index sets.
* `weightedSubgroupCS_step` (0.35 against
  `GoldbachCircleToolkit.TwistedFiberShiftsKit.TripleBoxCorrelation.sum_abs_sq_le_weighted_energy`,
  0.32 against `GoldbachCircleToolkit.DiscreteMomentAndCarryDecoherence.block_weighted_cs_lower`):
  those are the energy form of weighted Cauchy-Schwarz and a lower bound for a block-weighted
  sum; the subgroup difference inequality here is a different statement.
* `card_listProd_nat` (0.30 against
  `GoldbachCircleToolkit.RecentGoldbachSieveMoments.card_kFoldSumset_filter_le_prod`), see
  below.

Results on `main` that this module deliberately does not repeat:

* `GoldbachCircleToolkit.ShiftSmoothing.sum_sq_eq_correlations_left_difference`
  (`SignedFoldedLagsKit`) expands the square of a sum of translates over an arbitrary shift set
  in a possibly noncommutative group.  The expansion inside the proof of
  `weightedSubgroupCS_step` is its case for a subgroup, where the relative shift of two elements
  of the subgroup lies in the subgroup.  This module imports Mathlib only, so those few lines
  are redone privately inside the proof instead of importing that module.
* `GoldbachCircleToolkit.RecentGoldbachSieveMoments.kFoldSumset` is a list-indexed product of
  finite sets of naturals projected by addition, with the bound `card_kFoldSumset_filter_le_prod`.
  `listProd` keeps the tuples, and `card_listProd_nat` is an equality.
* In Mathlib, `Finset.pi` and `List.pi` are products indexed by a type (a dependent function
  space) and `Finset.card_product`, `Finset.sum_product` are the binary cases; there is no
  list-indexed product of finite sets valued in `Finset (List α)`.  `pow_sum_le_card_mul_sum_pow`
  covers upstream's `avg_pow_two_pow_le`.

## How often upstream re-proves these

A read-only text scan of `lean/Conjectures` in `goldbach-proofs` at `1e0dc60e`, outside `Cuts/`
and the `Refuted*` files, counting the files with a declaration line `theorem NAME` at the start
of a line (indentation allowed, the name followed by a separator or the end of the line):
`subgroupCard_pos`, `subgroupCard_eq_fintype_card`, `sum_listProd_cons`, `card_listProd`,
`mem_listProd_length`, `mem_listProd_getElem`, `listProd_prefix_prob_le`, `avg_pow_two_pow_le`,
`weightedSubgroupCS_step`, `iteratedSubgroupCS` and `weightedIteratedSubgroupCS` 8 each;
`listProd_weight_mul_card` and `listProd_union_prob_le` 5 each under that exact name.  With the
suffixed variants, which the scan does not match, `listProd_weight_mul_card` is stated in 18
files (`_K`, `_Q`, `_loc`, `_tdual_K`, `_30`, `_aux`) and `listProd_union_prob_le` in 13
(`_K`, `_Q`, `_tdual_K`, `_30`); the statements are identical in all of them.  The scan matches
names; it is a guide to what recurs, not evidence of correctness.

## Key declarations

| Declaration | Content |
| --- | --- |
| `subgroupCard`, `listProd`, `deltaOneR`, `deltaListR` | order of a subgroup; product of a list of subgroups; one and iterated multiplicative shifts |
| `subgroupCard_pos` | the order of a subgroup is positive |
| `mem_listProd_length`, `mem_listProd_getElem`, `mem_listProd_of_mem` | membership in `listProd`: length, entries, converse |
| `sum_listProd_cons` | the sum over the product splits over the first factor |
| `card_listProd_nat`, `card_listProd` | cardinality of the product, over `ℕ` and over `ℝ` |
| `listProd_weight_mul_card` | `(∏ 1 / |Y|) * |listProd Ys| = 1` |
| `listProd_prefix_prob_le` | one step of the union bound under the uniform measure |
| `listProd_union_prob_le` | the full union bound |
| `weightedSubgroupCS_step` | one subgroup step of the difference Cauchy-Schwarz inequality |
| `iteratedSubgroupCS`, `weightedIteratedSubgroupCS` | iterated along a list of subgroups, without and with a bounded invariant weight |

## Axioms

Zero external axioms.  All thirteen public theorems depend on `propext`, `Classical.choice` and
`Quot.sound`, and on nothing else.  No `sorry`, `admit`, `axiom`, `unsafe`, `native_decide` or
`implemented_by` appears in the module or the demo, and neither file sets any option.

## Numerical evidence, and what it is not

The demo works the kit's formulas on `ZMod 6` with the list formed of the trivial subgroup and
the whole group: the two orders, the cardinality `6` of the product through `card_listProd`, the
normalisation `listProd_weight_mul_card`, membership of `[0, 3]` and non-membership of `[3, 0]`
through `mem_listProd_of_mem` and `mem_listProd_getElem`, and one instance of
`weightedSubgroupCS_step`.  It proves nothing about other groups and enumerates nothing large.

## Verification

All checks were run on the final files against the pinned Lean 4.36.0 and Mathlib `fc4f59e5…`;
the commands and exit codes are in the pull request.  Every public theorem was compiled with
zero warnings and its `#print axioms` line was read.

## Generation and review

Generated with GLM-5.4 inside DeepSeek Harness.  Review level: I compared every row of the
first table with the two upstream files named above, compiled the module and the demo with every
warning removed rather than filtered, and read the `#print axioms` line of each of the thirteen
public theorems.
