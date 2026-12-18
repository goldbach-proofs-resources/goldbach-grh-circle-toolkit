# SeparatedInverseSquareKit — attribution

## Nature of the contribution

**Adapted, in part.**  Three headline statements and two auxiliary lemmas are taken from the
upstream repository, together with the core of their proofs.  The constant-pluggable forms, the
elementary-constant forms, the weighted forms and the order-embedding lemmas are new; some of
the new ones are extractions of steps that were inline in the upstream proofs, and the card says
which.

Source: `lean/Conjectures/Goldbach/CosetBlockModelL1.lean` in
`CGandGameEngineLearner/goldbach-proofs`, lines 4757–4885 at commit `1e0dc60e`, in the
namespace `OAI.Ostmann`.  I read that file only.  Nine other non-Cut files carry the same two
blocks, `SeparatedInverseSquares` and `SeparatedSetSquares`, text for text (see the count
below).

### Notices in the upstream file

Lines 4757–4885 carry no `SPDX` line, no copyright line, and no `Adapted from …` or
`Portions of … by …` notice of their own.  The only comments near the lemmas are the two
markers `-- Upstream module SeparatedInverseSquares` (line 4757, opening the block that holds
`ordered_separated_lower`, `finite_positive_inverse_squares` and
`ordered_separated_inverse_squares`) and `-- Upstream module SeparatedSetSquares` (line 4818,
opening the block that holds `positive_set_inverse_squares` and
`separated_set_inverse_squares`); neither marker names an author or a licence.

The section of the file that contains both blocks opens at line 4598 with this notice, which
therefore covers all five lemmas, reproduced verbatim:

> The sharp separated additive large sieve and its auxiliary proofs are adapted from
> OpenAI, openai/math, revision 3344da59991ed94f9ba711217b29c1d760badfa6,
> lean/OAI/NumberTheory/Ostmann/Preliminaries (Apache License 2.0).

The file header (lines 12–13) says, reproduced verbatim:

> The general finite estimates below are from DFQDZZ, goldbach-proofs PR #316,
> revision e4ab24712555ae8c2c926adf19d368a9fb392c35 (Apache-2.0).

The upstream repository is Apache-2.0 (file `LICENSE`, Apache License Version 2.0), the same
licence as this one.  I did not open `openai/math`, so I cannot say whether that repository
carries a copyright line of its own, and I reproduce the notice that `goldbach-proofs` carries.
The two notices are quoted in the module header as well.

### What was taken, statement by statement

Line numbers refer to `CosetBlockModelL1.lean` at `1e0dc60e`.

| Upstream declaration | Lines | What was taken | Here |
| --- | --- | --- | --- |
| `ordered_separated_lower` | 4766–4781 | statement and proof, unchanged | `ordered_separated_lower` |
| `finite_positive_inverse_squares` | 4783–4791 | statement; the proof, with its reindexing identity `he` extracted | `finite_positive_inverse_squares`, `finite_positive_inverse_squares_eq` |
| `ordered_separated_inverse_squares` | 4793–4812 | statement; the proof, with its per-term bound `hb` extracted and the constant `π² / 6` made a parameter | `ordered_separated_inverse_squares`, `one_div_sq_le_of_ordered_separated`, `ordered_separated_inverse_squares_of_bound` |
| `positive_set_inverse_squares` | 4827–4844 | statement; the proof reorganised, see below | `positive_set_inverse_squares`, `sum_orderEmbOfFin`, `orderEmbOfFin_first`, `orderEmbOfFin_gap`, `positive_set_inverse_squares_of_bound` |
| `separated_set_inverse_squares` | 4846–4880 | statement; the proof, with the one-sided bound called through its constant-pluggable form | `separated_set_inverse_squares`, `separated_set_inverse_squares_of_bound` |

The three headline statements are reproduced verbatim, in the shapes
`Real.pi ^ 2 / (6 * δ ^ 2)` and `Real.pi ^ 2 / (3 * δ ^ 2)` that upstream uses.

How the proofs differ from upstream's:

* `finite_positive_inverse_squares` proves the same inequality, after rewriting with
  `finite_positive_inverse_squares_eq`, the identity that upstream writes as `he` inside the
  proof.  The rest is upstream's: `hasSum_zeta_two` and `Summable.sum_le_tsum`.
* `ordered_separated_inverse_squares` is now the case `C = π² / 6` of
  `ordered_separated_inverse_squares_of_bound`, whose proof is upstream's calc with `π² / 6`
  replaced by `C`.  The per-term bound that upstream writes as `hb` inside that calc is the new
  `one_div_sq_le_of_ordered_separated`; its proof is upstream's, minus two unused `have` lines.
* `positive_set_inverse_squares` is upstream's argument with its three inline steps named:
  the reindexing along `S.orderEmbOfFin` is `sum_orderEmbOfFin` (stated for any linear order and
  any commutative monoid), the lower bound for the embedded points is `orderEmbOfFin_first`, the
  gap is `orderEmbOfFin_gap` (upstream's `hg`).  The order embedding is applied directly instead
  of through a `let`.
* `separated_set_inverse_squares` is the case `C = π² / 6` of
  `separated_set_inverse_squares_of_bound`, whose proof is upstream's split into the positive
  part `P` and the reflected non-positive part `R`, with `positive_set_inverse_squares` replaced
  by `positive_set_inverse_squares_of_bound`.  The final arithmetic is upstream's.

Statements that are new, with proofs that are not upstream's:

| Declaration | Statement | Proof |
| --- | --- | --- |
| `finite_positive_inverse_squares_eq` | `∑_{i < n} 1 / (i + 1)² = ∑_{j < n + 1} 1 / j²` | upstream's identity `he` |
| `finite_positive_inverse_squares_le_two` (private) | `∑_{i < n} 1 / (i + 1)² ≤ 2` | `sum_Ioo_inv_sq_le 0 (n + 1)` and the vanishing `j = 0` term |
| `one_div_sq_le_of_ordered_separated` | `1 / x i² ≤ δ⁻² / (i + 1)²` | upstream's per-term bound `hb` |
| `ordered_separated_inverse_squares_of_bound` | any `C` bounding all incomplete sums gives `∑ 1 / x i² ≤ C / δ²` | upstream's calc with the constant abstracted |
| `ordered_separated_inverse_squares_le_two` | `∑ 1 / x i² ≤ 2 / δ²` | the previous two |
| `ordered_separated_inverse_squares_weighted` | weights `0 ≤ w i ≤ 1`: `∑ w i / x i² ≤ π² / (6 δ²)` | the per-term bound, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right` |
| `sum_orderEmbOfFin`, `orderEmbOfFin_first`, `orderEmbOfFin_gap` | the three steps of the set-level proof | upstream's inline steps |
| `positive_set_inverse_squares_of_bound`, `positive_set_inverse_squares_le_two`, `positive_set_inverse_squares_weighted` | the set-level constant-pluggable, elementary and weighted forms | `sum_orderEmbOfFin` and the ordered forms |
| `separated_set_inverse_squares_of_bound`, `separated_set_inverse_squares_le_four`, `separated_set_inverse_squares_weighted` | `∑_{x ∈ S} 1 / x² ≤ 2 C / δ²`, `≤ 4 / δ²`, and `∑_{x ∈ S} w x / x² ≤ π² / (3 δ²)` | upstream's split, with the reflected part weighted by `w (-x)` in the weighted case |

Nothing from upstream is left out: all five declarations of the two blocks are restated.

## How this module relates to what was already on main

I ran `scripts/lemma_index.py dupcheck` against `main` at `4f2fd13`.  Of the nineteen public
theorems, twelve have a theorem on `main` scoring 0.45 or more outside their module; the
highest score is 0.56 and none reaches 0.80.  I read each of the distinct theorems that
occur among those hits:

* `GoldbachCircleToolkit.DIProposition3Oscillatory.sum_range_shift_inv_sq_le_two` states
  `∑_{j < n} 1 / (j + 1)² ≤ 2` as a sum over `Finset.range n`.  It is the same bound as the
  auxiliary lemma `finite_positive_inverse_squares_le_two` (score 0.43, below the cutoff, which
  is why I looked it up by name).  I did not import it: its module replays 1.2 MB of source
  with 26 community imports, and this kit is meant to be a single Mathlib import.  The lemma is
  reproved here in two lines for the use of the elementary-constant forms, kept **private** so
  that the module does not publish a second name for an existing theorem, and the docstring
  names the existing one.
* `GoldbachCircleToolkit.Red2Tools.local_spacing_right_inv_sq_sum_le` and
  `GoldbachCircleToolkit.Red2Tools.local_spacing_weighted_diagonal_inv_sq_le_four` bound the
  sum of inverse squares of *differences* `x r - x s` against a fixed point, with locally varying
  gaps and constant `2`.  This kit bounds the sum against the origin with a global gap.  The
  first is named in the docstring of `separated_set_inverse_squares`.
* `GoldbachCircleToolkit.DIHybridLargeSieve.gaussian_separated_row_sum` (0.56, the highest
  score) bounds a Gaussian-weighted sum over a separated set by binning distances; the weight
  and the method differ.  Named in the docstring of `separated_set_inverse_squares`.
* `GoldbachCircleToolkit.TotientReciprocalTail.sum_inv_sq_filter_dvd_le` bounds the inverse
  squares of the multiples of a fixed integer in an interval.  Named in the docstring of
  `positive_set_inverse_squares`.
* `GoldbachCircleToolkit.EulerProductSecondOrder.sum_one_div_sq_le_one` bounds the inverse
  squares of a set of integers at least two.  Named in the same docstring.
* `GoldbachCircleToolkit.ElementaryWindowBounds.weighted_l2_triangle`,
  `GoldbachCircleToolkit.ChebyshevPositiveScalar.finiteTail`, the three
  `GoldbachCircleToolkit.TwistedFiberShiftsKit.TripleBoxCorrelation.bessel_of_…` theorems,
  `TwistedGRHResidue.mean_square_le` and `TwistedGRH.final_numeric` share only the shape
  `∑ … ^ 2 ≤ …`; none bounds an inverse-square sum over separated points, and none is restated.

A text search of the index for `zeta_two` and for `pi ^ 2 /` returns no theorem on `main`
that states a `π² / 6` bound, so the sharp forms are new to the repository.

## How often upstream re-proves these

A read-only scan of `lean/Conjectures` in `goldbach-proofs` at `1e0dc60e`.  Counting rule:
count the files that have a declaration line
`theorem NAME` at the start of a line (indentation allowed, the name followed by a separator or
the end of the line), outside `Cuts/` and the `Refuted*` files.  The scan matches the exact
name; variants with a suffix are not counted by it, so I also ran
`git grep -n -E "theorem (ordered_separated_inverse_squares|positive_set_inverse_squares|separated_set_inverse_squares)" -- lean/Conjectures/`:
it returns exactly the thirty lines of the ten files, with no suffixed variant, and nothing in
`Cuts/` or `Refuted*`.

`ordered_separated_inverse_squares` 10, `positive_set_inverse_squares` 10,
`separated_set_inverse_squares` 10.  The files: `Goldbach/CosetBdhCalibration.lean`,
`Goldbach/CosetBlockEnergyRate.lean`, `Goldbach/CosetBlockModelL1.lean`,
`Goldbach/CosetBlockMostPositive.lean`, `Goldbach/CosetMostWeighted.lean`,
`Goldbach/FrontierMedcoreBvBand.lean`, `Goldbach/FrontierMedcoreGallagherBand.lean`,
`Goldbach/FrontierMedcoreSiegelBand.lean`, `Goldbach/SelbergSharpLargeSieve.lean` and
`TwinPrimes/ChenTailGrh.lean`.  I compared the two blocks in the eight other `Goldbach/` files
with the source file after trimming trailing whitespace: identical.  In `ChenTailGrh.lean` the
three headline statements and the two auxiliary lemmas are the same text, indented one space and
without the `-- Upstream module` markers (the lemmas sit at lines 1183, 6353 and 6371, with
`ordered_separated_lower` and `finite_positive_inverse_squares` just before line 1183); that
file has no licence or attribution comment at all.  The scan matches text; it is a guide to
what recurs, not evidence of correctness.

## Key declarations

| Declaration | Content |
| --- | --- |
| `ordered_separated_lower` | `x i ≥ δ (i + 1)` for separated points starting at `δ` |
| `finite_positive_inverse_squares_eq`, `finite_positive_inverse_squares`, `finite_positive_inverse_squares_le_two` (private) | `∑_{i < n} 1 / (i + 1)²` reindexed, `≤ π² / 6`, `≤ 2` |
| `one_div_sq_le_of_ordered_separated` | per-term bound `1 / x i² ≤ δ⁻² / (i + 1)²` |
| `ordered_separated_inverse_squares_of_bound`, `ordered_separated_inverse_squares`, `ordered_separated_inverse_squares_le_two`, `ordered_separated_inverse_squares_weighted` | ordered points: `≤ C / δ²`, `≤ π² / (6 δ²)`, `≤ 2 / δ²`, weighted `≤ π² / (6 δ²)` |
| `sum_orderEmbOfFin`, `orderEmbOfFin_first`, `orderEmbOfFin_gap` | summing a finite set along its order embedding; the embedding keeps the lower bound and the gap |
| `positive_set_inverse_squares_of_bound`, `positive_set_inverse_squares`, `positive_set_inverse_squares_le_two`, `positive_set_inverse_squares_weighted` | set in `[δ, ∞)`: `≤ C / δ²`, `≤ π² / (6 δ²)`, `≤ 2 / δ²`, weighted `≤ π² / (6 δ²)` |
| `separated_set_inverse_squares_of_bound`, `separated_set_inverse_squares`, `separated_set_inverse_squares_le_four`, `separated_set_inverse_squares_weighted` | set avoiding `(-δ, δ)`: `≤ 2 C / δ²`, `≤ π² / (3 δ²)`, `≤ 4 / δ²`, weighted `≤ π² / (3 δ²)` |

## Axioms

Zero external axioms.  All nineteen public theorems depend on `propext`, `Classical.choice` and
`Quot.sound`, and on nothing else.  No `sorry`, `admit`, `axiom`, `unsafe`, `native_decide` or
`implemented_by` appears in the module or the demo, and neither file sets an option.

## Numerical evidence, and what it is not

Every statement is proved.  The demo applies the kit to concrete sets with `δ = 1`: the ordered
points `1, 2, 3, 4` (where the sum is `205 / 144`, checked by `norm_num`, and the kit's bound
`π² / 6` is confirmed to hold with room to spare through `π > 3`), the set `{10, 11}`, the
two-sided set `{-1, 1}`, and the weighted and elementary-constant variants on the same sets.
The separation hypotheses on these sets are discharged by `norm_num` case splits.  Nothing
larger is enumerated.

## Verification

All checks were run on `main` at `4f2fd13` with the four files of this kit added, against the
pinned toolchain (Lean 4.36.0, Mathlib as locked by `lean/lake-manifest.json`).  The module and
the demo compile with exit code 0 and no compiler warning; the research desk's word list finds
nothing in either file; `to_delivery_fragment.py` passes; through the delivery pipeline
(`plan_fragments`, `to_delivery_fragment`, `assemble_module`) the self-contained file with one
`#print axioms` line per declaration compiles once with `19/19 axiom lines, 0 non-standard,
0 missing, sorryAx absent`, and `verify_full_mathlib.py` passes on the first declaration.  The
commands and exit codes of the repository checks (guard, catalog, links, unit tests, and the
pull-request gate run locally) are in the pull request.

## Generation and review

Generated with GLM-5.4 inside DeepSeek Harness.  Review level: I compared every row of the
first table with the upstream file at `1e0dc60e`, compared the two upstream blocks across all
ten files, compiled the module and the demo with every warning removed rather than filtered,
and read the `#print axioms` line of each of the declarations.
