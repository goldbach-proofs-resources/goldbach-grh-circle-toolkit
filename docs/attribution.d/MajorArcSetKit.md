# MajorArcSetKit — attribution

## Nature of the contribution

**Adapted, in part.**  Two statements and their proofs are taken from the upstream repository;
the named sets, the statements written out in full, the measure bound for the block arcs and the
general closed-ball lemmas are new.

Source repository: `CGAndGameEngineLearner/goldbach-proofs`, commit
`1e0dc60e5bc64dbdfb38f1774c72b0ea4f41ada8` (2026-12-14), Apache-2.0, the licence of this
repository too.  I read only the files named below, outside `Cuts/` and the `Refuted*` files, at
that commit, which is the checked-out `HEAD` of the local clone.

### `major_arc_measurable_and_vol`

Upstream declaration: `major_arc_measurable_and_vol (Q : ℕ) (δ : ℝ) (hδ : 0 ≤ δ)`, a `let`-bound
set followed by the conjunction of three claims: the set is measurable, it lies in `[0, 1]`, and
its Lebesgue measure is at most `(Q : ℝ) * (3 * (Q : ℝ) + 1) * (2 * δ)`.

* `lean/Conjectures/Goldbach/ChowlaMinorArcDeterminantForm.lean` line 1594, `private lemma`,
  namespace `GoldbachChowlaMinorSplit`, section 3 of the file.
* `lean/Conjectures/Goldbach/KcShiftCor82ManyShiftsIntervals/P014.lean` line 757, `lemma`,
  namespace `KcThm26.MinRed`.

Notices.

* The first file begins with `import Mathlib`, four imports of other `Conjectures.Goldbach.*`
  modules, `noncomputable section`, `open scoped BigOperators` and `open Finset`.  It carries no
  `SPDX` line, no copyright line and no licence statement, and nowhere in the file is there an
  "Adapted from …" or "Upstream module …" comment (I searched it, case-insensitively, for
  `apache`, `adapted from`, `spdx`, `copyright`, `upstream module`, `licensed`).  The licence is
  the repository's `LICENSE`, Apache-2.0.  I found no copyright holder named for this file.
* The second file opens with this comment, verbatim:

  > /- Original component Conjectures.Goldbach.KcTargetThm26BilinearV2.Minor.Red.Common.
  > Source SHA256 392d038986ed2500e83d96143df0d7da2cd8098baf2261c0a034f664dae9f339; Git blob 94a177c16e990b134f5ef66eb60378a807025cd8.
  > Original notices remain below; full upstream license accompanies provenance. -/

  and, after `section SourcePart001`, with this one, verbatim:

  > /-! Mark-independent helpers for the reduction of Proposition 3.4 (owner MN).
  > Forked verbatim (only `private` removed and the namespace renamed) from
  > Conjectures.Goldbach.ChowlaMinorArcDeterminantForm (origin/main 94ecfa98c), sections 2 to 4:
  > elementary real and divisor bounds, Chebyshev-Mertens bounds on prime intervals,
  > Fourier orthogonality and the minor-arc identity, coprime excision counts, and
  > the spectral Hoelder inequality with the fiber box count. -/

Both texts are reproduced in the module header.  They belong to `major_arc_measurable_and_vol`
only.

What was taken.

| Upstream item | Here |
| --- | --- |
| the `let`-bound set `M_arc` | the definition `arcs`, with `mem_arcs_iff`; the upstream `let` statement is kept as `major_arc_measurable_and_vol` |
| the `let`-bound `cell q j = Set.Icc (j / q - δ) (j / q + δ)` | the definition `arcInterval` |
| the inline `(Finset.Icc (-(q : ℤ)) (2 * (q : ℤ))).filter (fun j => Int.gcd j q = 1)` | the definition `reducedNumerators` |
| `hsub : M_arc ⊆ Set.Icc 0 1` | `arcs_subset_Icc` |
| `hEq : M_arc = Set.Icc 0 1 ∩ ⋃ q ∈ …, ⋃ j ∈ …, cell q j`, with its proof | `arcs_eq_inter_biUnion` |
| `hmeas` | `measurableSet_arcs` |
| `hcard` | `card_reducedNumerators_le`, stated as `3 * q + 1` for the denominator `q`; the step to `3 * Q + 1` is in the proof of `volume_arcs_le` |
| the first four steps of the `calc` in `hvol` | `volume_arcs_le_sum` |
| the last two steps of that `calc` | `volume_arcs_le` |
| `exact ⟨hmeas, hsub, hvol⟩` | `major_arc_measurable_and_vol` |

The statement of `major_arc_measurable_and_vol` is upstream's, character for character.  The
proof scripts are upstream's with these changes: the `let` names are replaced by the
definitions; the filter is unfolded with `simp only [reducedNumerators]` where upstream had it
inline; `MeasureTheory.measure_mono` and `MeasureTheory.measure_biUnion_finset_le` are written
without the `MeasureTheory` prefix because the module has `open MeasureTheory`; the equality
between the measure of a cell and `ENNReal.ofReal (2 * δ)`, which upstream proved inline, is
`volume_arcInterval`.  No mathematical step was added or removed.

New around it, with proofs that are not upstream's: `mem_arcs_iff`, `arcs_eq_empty_of_lt_zero`,
`volume_arcInterval`, `measurableSet_arcs_setOf`, `arcs_setOf_subset_Icc`,
`volume_arcs_setOf_le`.  The last three are the three parts of the upstream statement for the
set written out in full; each follows from its named-set version by unfolding the definition.

### `measurable_block_arcs`

Upstream declaration: `measurable_block_arcs (Q n : ℕ)`, `theorem`, namespace
`GoldbachEstermann`, `lean/Conjectures/Goldbach/BulkDensityOne.lean` line 9316.

Notices.  The header comment of that file says, verbatim:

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

and the comment above the block-geometry definitions that precede the lemma, at line 9058,
says, verbatim:

> /- The arc separation and clipping arguments follow DFQDZZ's goldbach-proofs PR 316
> and wzhxzkk's PR 153, licensed under Apache-2.0. Here the denominator cutoff,
> the integrated function, and the centered model are independent parameters. -/

Neither names `measurable_block_arcs`: the first speaks of the namespaces `OAI.LargePrimeGaps`,
which the lemma does not belong to, the second of arc separation and clipping.  I reproduce both
because they are the notices the file carries, and I cannot say whether their authors meant them
to cover this lemma.  The file has no `SPDX` or copyright line.  Both texts are in the module
header.

What was taken: the statement, verbatim, and the proof, verbatim but for one name:
`Set.mem_setOf_eq` is written `Set.mem_ofPred_eq`, the name it was given in the pinned Mathlib,
where the old one is deprecated and would emit a warning.

New around it, with proofs that are not upstream's: `blockArcs`, `mem_blockArcs_iff`,
`measurableSet_blockArcs`, `blockArcs_eq_biUnion`, `volume_blockArcs_le`,
`volume_blockArcs_le_of_le`, `measurableSet_coprimeArcs`.  Upstream has no measure bound for
these arcs; the two here use subadditivity only.

### General lemmas (new)

`measurableSet_biUnion_closedBall`, `measure_biUnion_closedBall_le`, `closedBall_eq_setOf`,
`measurableSet_pred_closedBall`, `measurableSet_exists_closedBall`.  The last two have the shape
of upstream's proof of `measurable_block_arcs` (`Set.ofPred_exists`, `MeasurableSet.iUnion`, a
case split on the guard, then a closed ball or the empty set), with arbitrary countable index
types, centres, radii and guards.

## Key declarations

| Declaration | Content |
| --- | --- |
| `major_arc_measurable_and_vol` | upstream statement: `arcs Q δ` is measurable, lies in `[0, 1]`, and has measure at most `Q (3Q + 1) (2δ)` |
| `measurableSet_arcs_setOf`, `arcs_setOf_subset_Icc`, `volume_arcs_setOf_le` | the same three claims for the set written out in full |
| `measurableSet_arcs`, `arcs_subset_Icc`, `volume_arcs_le`, `volume_arcs_le_sum` | the same three claims for the named set `arcs`; the last bound is the sum of `2δ` over denominators and reduced numerators |
| `arcs_eq_inter_biUnion`, `arcs_eq_empty_of_lt_zero`, `card_reducedNumerators_le`, `volume_arcInterval` | the pieces of the proof |
| `measurable_block_arcs` | upstream statement: the block arcs are measurable |
| `measurableSet_blockArcs`, `blockArcs_eq_biUnion`, `volume_blockArcs_le`, `volume_blockArcs_le_of_le` | the named set `blockArcs`: measurable, a finite union of intervals, measure at most `Q (Q + 1) (2Q / n)` |
| `measurableSet_coprimeArcs`, `measurableSet_exists_closedBall`, `measurableSet_pred_closedBall`, `measurableSet_biUnion_closedBall`, `measure_biUnion_closedBall_le`, `closedBall_eq_setOf` | general measurability and subadditivity lemmas for unions of closed balls |

## How this module relates to what is already on main

I ran `scripts/lemma_index.py dupcheck` against `main` at `55e977b`.  Of the twenty-three public
theorems, six have a theorem on `main` scoring 0.45 or more outside their module, and the
highest score is 0.70.  None reaches 0.80.  A first query with `related --statement` on the two
upstream statements before writing gave 0.43 for `major_arc_measurable_and_vol` (nothing
relevant) and 0.82 for the raw text of `measurable_block_arcs`, the pair below.

| New theorem | Score | Existing theorem | Relation |
| --- | --- | --- | --- |
| `measurableSet_coprimeArcs`, `measurable_block_arcs` | 0.61, 0.61 (0.82 for the raw text) | `GoldbachCircleToolkit.not_exists_reduced_arc_near_zero` (module `GoldbachCircleToolkit.ReducedRationalArcGap`) | same arc predicate, other kind of statement: that an interval `[1/D, 2/D]` meets none of the arcs with its bounds.  Not a restatement; named in the docstrings. |
| `measurableSet_blockArcs` | 0.70 | `MajorArcGRH.measurableSet_deskArcs` (`TwistedPrimeSumGRH.MajorArcDesk`, conditional tier) | `deskArcs n Q` is the set `blockArcs Q n`; that module is Tier 2 and cannot be imported by a Tier 1 module, so the measurability is proved again here, from upstream's pure-Mathlib proof.  Named in the docstrings of `blockArcs` and `measurable_block_arcs`. |
| `measurableSet_arcs` | 0.54 | `MajorArcGRH.measurableSet_deskArcs` | different set (`arcs` allows numerators in `[-q, 2q]` and is cut to `[0, 1]`).  Named in the docstring. |
| `blockArcs_eq_biUnion` | 0.52 | `MajorArcGRH.deskArcs_eq` | same decomposition of the same set into intervals, in the conditional tier.  Named in the docstring of `blockArcs`. |
| `measurableSet_pred_closedBall` | 0.46 | `GoldbachCircleToolkit.SelbergSieve.rem_abs_le_one` | none. |

Two membership lemmas, `mem_arcs_iff` and `mem_blockArcs_iff`, are the defining property of the
two sets and are `Iff.rfl`.  They were public in a first draft.  Run locally, the gate's Lean
confirmation step then reported each of them as following by unfolding from whatever theorem it
had been paired with (`MontgomeryPairCorrelation.mem_criticalLineZeros` for one, a statement about
zeros of zeta): a statement that a simplifier closes on its own is "confirmed" against any
neighbour.  So that no reader has to work that out, they are private here; the sets are
definitions, and `simp only [arcs, Set.mem_ofPred_eq]` gives the same unfolding, as the demo does.

`ArithProgCircleKit`, `FareySobolevKit` and `FareyKernelPackingKit` contain no measurability or
measure statement about arcs (I searched `lean/` for `MeasurableSet`, `measurableSet_`,
`measure_biUnion`, `volume_Icc`, `volume_ball`).

## How often upstream re-proves these

A read-only scan of `lean/Conjectures` in `goldbach-proofs` at `1e0dc60e`, outside `Cuts/` and
the `Refuted*` files.  Counting rule: a
line counts when it matches `(private )?(theorem|lemma) NAME` at the start of a line
(indentation allowed) and the name is followed by a separator or the end of the line, so that
suffixed variants are not counted; files under `Cuts/` and files named `Refuted*` are excluded.
It reports `major_arc_measurable_and_vol` 14 non-cut files and `measurable_block_arcs` 8.  The
full lists:

* `major_arc_measurable_and_vol` (declared `lemma`, or `private lemma` in four of them):
  `ChowlaHadicBadStateRemoval.lean` 864, `ChowlaMinorArcDeterminantForm.lean` 1594,
  `ChowlaRelativeMomentContraction.lean` 751, `KcShiftCor82ManyShiftsIntervals/P014.lean` 757,
  `KcShiftCor82ManyShiftsIntervals/P020.lean` 868, `KcShiftCor82ManyShiftsIntervals/RMCGeneric.lean` 756,
  `KcTargetThm113Powers/PowersSharp/BadBase.lean` 867,
  `KcTargetThm113Powers/Sources/KcTargetThm26BilinearV2MinorRedCommon.lean` 756,
  `KcTargetThm12Existence/V26MinorBadBase.lean` 863, `KcTargetThm12Existence/V26MinorRedCommon.lean` 752,
  `KcTargetThm16Interval/Minor/Bad/Base.lean` 864, `KcTargetThm16Interval/Minor/Red/Common.lean` 399,
  `KcTargetThm26BilinearV2/Minor/Bad/Base.lean` 863, `KcTargetThm26BilinearV2/Minor/Red/Common.lean` 752,
  all under `Goldbach/`.  A search for `theorem NAME` alone finds none of them, because every
  copy is a `lemma`.
* `measurable_block_arcs` (declared `theorem`): `BeaumontAlternateNormalShift.lean` 9322,
  `BeaumontCentralGapDensity.lean` 9318, `BeaumontCentralImbalanceBudget.lean` 9321,
  `BulkDensityOne.lean` 9316, `BulkSignedExceptionDensity.lean` 9315,
  `EstermannAlmostAllPolylog.lean` 9317, `ThinPrimeReservoir.lean` 2673,
  `VinogradovThreePrimes.lean` 9316, all under `Goldbach/`.

No declaration with a suffixed name (`NAME_K`, `NAME_29d`) exists outside `Cuts/` and
`Refuted*`.  The fourteen copies of `major_arc_measurable_and_vol` are identical over their 76
lines once the `private` keyword is dropped (whitespace stripped); the eight copies of
`measurable_block_arcs` are identical over their 22 lines.  The scan matches names; it is a
guide to what recurs, not evidence of correctness.

## Axioms

Zero external axioms.  All twenty-three public theorems depend on `propext`,
`Classical.choice` and `Quot.sound`, and on nothing else: `23/23 axiom lines, 0 non-standard,
0 missing, sorryAx absent` on the module and again on the self-contained file that the delivery
pipeline assembles, with one `#print axioms` line per theorem and no compiler warning.
`scripts/verify_full_mathlib.py` on that file ends
`PASS! Axioms verified for GoldbachCircleToolkit.MajorArcSet.major_arc_measurable_and_vol`.
The commands and exit codes of the repository checks are in the pull request.
No `sorry`, `admit`, `axiom`, `unsafe`, `native_decide` or `implemented_by` appears in the
module or the demo, and the module sets no option.  The four definitions `blockArcs`, `arcs`,
`reducedNumerators` and `arcInterval` carry no proof.

## Numerical evidence, and what it is not

The demo instantiates the statements at `Q = 3`, `δ = 1 / 100` and `n = 100`: the measure of the
arcs is at most `3 / 5`, that of the block arcs at most `18 / 25`; `0`, `1 / 2` and `1` are
exhibited as points of the arcs by `norm_num` and `decide`.  It checks no bound from below and
enumerates nothing.

## Generation and review

Generated with GLM-5.4 inside DeepSeek Harness.  Review level: I compared each row of the first
table with the upstream blocks (`P014.lean` 757–832 and `ChowlaMinorArcDeterminantForm.lean`
1594–1669, which differ only by the `private` keyword; `BulkDensityOne.lean` 9316–9336) and every
other copy by a whitespace-stripped text comparison; I read the two file headers and the section
comment quoted above; I compiled the module and the demo with zero warnings; I read the
`#print axioms` line of each of the twenty-three declarations; I ran the research-desk guard
(`total violations: 0` for both files), the fragment export (`PASS`), the statement audit, the
tool-catalog check, the link check and `main_guard.py` on the worktree.
