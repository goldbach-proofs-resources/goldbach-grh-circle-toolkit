# VaughanWeightedBoundKit — attribution

## Nature of the contribution

**Adapted.** All eight public theorems of this module carry the statements and proofs of
the upstream repository, in one namespace. The changes are two cosmetic ones in
`weightedPrefix_tail_bound` and one line in the proof of `first_typeI_sum_bound`, all listed
below. No statement here is new.

Source: `CGandGameEngineLearner/goldbach-proofs` at commit
`1e0dc60e5bc64dbdfb38f1774c72b0ea4f41ada8`, Apache-2.0 (the licence of this repository).
Two files were read, both outside `Cuts/` and not `Refuted*`:

* `lean/Conjectures/Goldbach/BulkDensityOne.lean`, lines 5752–5757 and 6047–6235, for
  eight theorems. They sit in the namespaces `OAI.Problem337`,
  `OAI.Problem337.ThreePrimeAnalysis` and `OAI.Problem337.Vaughan`, under three comments
  naming their own origin, reproduced verbatim:
  `Upstream module OAI.NumberTheory.EgyptianFractions.FirstDerivativeSum`,
  `Upstream module OAI.NumberTheory.EgyptianFractions.ThreePrimePartialSummation` and
  `Upstream module OAI.NumberTheory.EgyptianFractions.VaughanTypeI`.
* `lean/Conjectures/Goldbach/AgfImagQnegTwentythreeMitsuiTernaryTheorem/CosetLograngeAp.lean`,
  lines 1285–1310, in the namespace `OAI.LargePrimeGaps`, for `weightedPrefix_tail_bound`.

Neither file has a copyright line of its own. The licence notices at the top of the two
files are, verbatim:

> The general finite estimates below are from DFQDZZ, goldbach-proofs PR #316,
> revision e4ab24712555ae8c2c926adf19d368a9fb392c35 (Apache-2.0).
>
> The analytic material in the namespaces OAI.LargePrimeGaps is selected and adapted
> from OpenAI's openai/math, lean/OAI/NumberTheory/PrimeGaps, at revision
> f5702854040e97fa7675c21ba37a9608f5f92dd3, licensed under Apache 2.0 (see LICENSE).
> It is specialized to the declarations required for the small-modulus estimate and
> ported from toolchain 4.34.1 to the version locked by this repository.

and

> Apache-2.0. Adapted for the ternary theorem in discriminant -23.
> Regrouped from CosetLograngeAp (goldbach-proofs, revision 72323dcf46cb628720ed5f31cbeeb2a294885b2a).
> OpenAI, openai/math, lean/OAI/NumberTheory/PrimeGaps, f5702854040e97fa7675c21ba37a9608f5f92dd3.
> DFQDZZ, goldbach-proofs PR #316, e4ab24712555ae8c2c926adf19d368a9fb392c35.

I read only these two `goldbach-proofs` files. I did not open `openai/math` or the PR #316
history, so I cannot say what notices those carry; the text above is what
`goldbach-proofs` carries, and it is repeated in the module header.

### Declaration by declaration

| Upstream declaration (file:line) | Taken | Here | Differences |
| --- | --- | --- | --- |
| `weighted_difference_sum` (BulkDensityOne.lean:6055) | statement and proof | `weighted_difference_sum` | none |
| `sum_Ioc_zero_eq_sum_range_succ` (BulkDensityOne.lean:6121) | statement and proof | `sum_Ioc_zero_eq_sum_range_succ` | `lemma` became `theorem` |
| `weighted_sum_norm_le_partial_sum_bound` (BulkDensityOne.lean:6078) | statement and proof | `weighted_sum_norm_le_partial_sum_bound` | none |
| `log_weighted_sum_norm_le` (BulkDensityOne.lean:6131) | statement and proof | `log_weighted_sum_norm_le` | the reference to the upstream namespace is now local |
| `norm_log_bilinear_sum_le` (BulkDensityOne.lean:6166) | statement and proof | `norm_log_bilinear_sum_le` | none |
| `norm_bilinear_sum_le_log` (BulkDensityOne.lean:6202) | statement and proof | `norm_bilinear_sum_le_log` | none |
| `first_typeI_sum_bound` (BulkDensityOne.lean:6226) | statement and proof | `first_typeI_sum_bound` | the last line of the proof, see below |
| `weightedPrefix_tail_bound` (CosetLograngeAp.lean:1285) | statement and proof | `weightedPrefix_tail_bound` | `lemma` became `theorem`; see below |

One upstream declaration is not restated.  `abs_real_moebius_le_one` (BulkDensityOne.lean:5752),
`|(μ : ArithmeticFunction ℝ) n| ≤ 1`, is the theorem `SelbergApp.moebius_abs_le_one` of this
repository under another name: the repository's own gate confirms it in its local run
(`LEAN_CONFIRMED_RESTATEMENT … follows from GoldbachCircleToolkit.SelbergApp.moebius_abs_le_one
by exact`), and both come from Mathlib's `ArithmeticFunction.abs_moebius_le_one`.  Upstream
closes `first_typeI_sum_bound` with it; here that proof ends with the Mathlib lemma directly
(`exact_mod_cast`), so that the module needs neither the restatement nor
the import of `SelbergApp`.  The docstring of `first_typeI_sum_bound` names
`GoldbachCircleToolkit.SelbergApp.moebius_abs_le_one`.

The two changes in `weightedPrefix_tail_bound` are these.

* The weight is written `(((x + h - (n : ℝ)) : ℝ) : ℂ)` with explicit parentheses.
  Upstream writes `((x+h-(n:ℝ):ℝ):ℂ)`, the same term; the statement as handed to me,
  `((x + h - (n : ℝ)) : ℝ : ℂ)`, has one pair of parentheses fewer and is not
  syntactically valid (the compiler rejects it), so I restored the pair.
* Inside the proof, the bound variable of the local hypothesis named `hn` upstream is
  called `hmem`, so that it does not shadow the enclosing name. The tactic script is
  otherwise the same line by line.

The `μ` in `first_typeI_sum_bound` is `ArithmeticFunction.moebius`, through the scoped
notation of `ArithmeticFunction.Moebius`, exactly as upstream; `(μ a : ℝ)` is its value in
`ℤ` cast to `ℝ`, and the whole is then cast to `ℂ`.

## How this module relates to what was already on main

`scripts/lemma_index.py dupcheck` against `main` at `55e977b`: eight public theorems,
seven with a theorem on `main` scoring 0.45 or more outside this module, the highest score
0.67, and none at 0.80 or above. The pairs worth reading side by side are named in the
docstrings:

* `weighted_difference_sum` (0.62 against `TwistedGRH.sum_range_blocks`, which is a block
  decomposition of a range sum and unrelated). The genuine neighbours are
  `GoldbachCircleToolkit.MontgomeryPairCorrelation.abel_summation_Icc` and
  `GoldbachCircleToolkit.HardyLittlewoodPairCorrelation.abel_summation_Icc`: the real
  product form of the identity on `Finset.Icc 1 N`. This module's statement is the complex
  difference form on `Finset.range (n + 1)`, from which the norm bounds are proved.
  `GoldbachCircleToolkit.DigitalCentralArchive.PairedDigitLoss.OrbitBoundaryFlux.weighted_flux`
  is the constant-weight case.
* `weighted_sum_norm_le_partial_sum_bound` (0.67 against
  `GoldbachCircleToolkit.NormalisedExp.sum_e_mul_norm_le_two`, a geometric-series bound
  that is unrelated in content; 0.66 against `TwistedGRH.abel_antitone`), and
  `log_weighted_sum_norm_le` (0.60), `norm_bilinear_sum_le_log` (0.52) and
  `weightedPrefix_tail_bound` (0.46), all against `TwistedGRH.abel_antitone`. That theorem
  is in Tier 2 and is not imported. It bounds `∑ w i * a i` for a real nonincreasing `w`
  by `w 0 * B`, from a bound `B` on the initial sums of `a`. It does not cover the
  increasing weight `log`, nor complex weights of unrestricted variation, and it lives on
  a zero-based range rather than on `Ioc ⌊x⌋₊ ⌊x + h⌋₊`.
  `GoldbachCircleToolkit.OneSidedAbel.prefix_iff_weighted` is the real, one-sided
  statement for nonincreasing weights; it is the same kind of neighbour.
* `norm_log_bilinear_sum_le` (0.45 against `MajorArcGRH.norm_shift_combo`, a bound on the
  difference of two weighted sums over `Finset ℤ`, unrelated in content) and
  `sum_Ioc_zero_eq_sum_range_succ` (0.55 against `GoldbachCircleToolkit.CoveringSystem.sum_range_mul_bij`,
  a block bijection, unrelated).

The third-party PR #361 (`AbelSummationKit`) restates `sum_range_mul_sub`,
`sum_range_succ_mul_sub` and `sum_range_sub_mul_comm`; none of the three exists in the
Mathlib pinned here, so I could not compare against their statements. `weighted_difference_sum`
is the difference form on `range (n + 1)` with both sequences complex; if those three are the
product-form identities, the two do not overlap beyond being the same classical identity.

## How often upstream re-proves these

A read-only text scan of `lean/Conjectures` in `goldbach-proofs` at `1e0dc60e`.  Counting rule:
a line that starts, indentation allowed, with `theorem NAME` or `lemma NAME`, optionally
`private`, with the name followed by a non-identifier character or the end of the line; files
under `Cuts/` or `Refuted*` excluded.  The files defining each name:
`weighted_difference_sum` 14, `sum_Ioc_zero_eq_sum_range_succ` 14,
`log_weighted_sum_norm_le` 14, `weighted_sum_norm_le_partial_sum_bound` 13,
`norm_log_bilinear_sum_le` 13, `norm_bilinear_sum_le_log` 13, `first_typeI_sum_bound` 13,
`abs_real_moebius_le_one` 17 (not restated, see above), `weightedPrefix_tail_bound` 38. The scan matches names; it
is a guide to what recurs, not evidence of correctness.  (A first pattern of mine required a
separator right after the name and missed `weighted_sum_norm_le_partial_sum_bound`, which
upstream puts alone on its line; the count 13 was confirmed with `git grep` and with the
corrected pattern.)

## Key declarations

| Declaration | Content |
| --- | --- |
| `weighted_difference_sum` | exact summation by parts on `range (n + 1)`, complex, difference form |
| `sum_Ioc_zero_eq_sum_range_succ` | `∑ j ∈ Ioc 0 N, f j = ∑ j ∈ range N, f (j + 1)` |
| `weighted_sum_norm_le_partial_sum_bound` | `‖∑ b j * a j‖ ≤ B * (‖b n‖ + ∑ ‖b (j + 1) - b j‖)` from initial-sum bounds |
| `log_weighted_sum_norm_le` | logarithmic weight costs `2 * B * log N` |
| `norm_log_bilinear_sum_le` | Type I bilinear estimate, coefficients bounded by 1 |
| `norm_bilinear_sum_le_log` | Type I bilinear estimate, coefficients bounded by `log a` |
| `first_typeI_sum_bound` | the first Vaughan Type I term with the Moebius coefficient |
| `weightedPrefix_tail_bound` | triangular tail on `Ioc ⌊x⌋₊ ⌊x + h⌋₊` bounded by `(h + 1) * (h * L)` |

## Axioms

Eight public theorems.  Every one of them depends on `propext`, `Classical.choice`
and `Quot.sound` only. No `sorry`, `admit`, `axiom`, `unsafe`, `native_decide` or
`implemented_by` appears in the module or the demo, and neither file sets an option.

## Numerical evidence, and what it is not

The demo evaluates the identity `vaughanWeightedBoundDemo` on `j = 0, …, 4` with
`a j = j`, `b j = j + 1`: both sides are `15` by `norm_num`. It instantiates
`log_weighted_sum_norm_le` with `w = 1`, `N = 2`, `B = 2`, where the hypothesis reads
`‖k‖ ≤ 2` and the sum is `log 2`, and `weightedPrefix_tail_bound` with `x = 2`, `h = 3`,
`L = 1`, `a = 1`, where the interval is `{3, 4, 5}`, the sum is `3` and the bound is `12`.
These are checks that the statements have the intended meaning on small cases; the
theorems are proved, so nothing is being inferred from the numbers.

## Verification

Run on `55e977b` with the four files of this kit added, against the pinned toolchain and
Mathlib of `goldbach-proofs`: the module and the demo compile with zero warnings;
`to_delivery_fragment.py` gives `[PASS] VaughanWeightedBoundKit.lean`, `Summary: 1/1 passed`.
Through the delivery pipeline (`plan_fragments`, `to_delivery_fragment`, `assemble_module`),
the self-contained file with one `#print axioms` line per declaration compiles once with
`8/8 axiom lines, 0 non-standard, 0 missing, sorryAx absent` and no compiler warning, and the
repository's `verify_full_mathlib.py` on the first declaration ends
`PASS! Axioms verified for GoldbachCircleToolkit.VaughanWeightedBound.weighted_difference_sum`.
The commands and exit codes of the repository checks are in the pull request.

## Generation and review

Generated with GLM-5.4 inside DeepSeek Harness. Review level: I compared every row of the
table above with the two upstream files at the cited lines; I `#check`ed every Mathlib name
before using it, which caught three assumed names that do not exist in the pinned Mathlib
(`Finset.sum_Ioc_succ`, `Finset.sum_Ioc_eq_sum_range`, `Real.add_one_le_log`), replaced by ones
that do without changing any statement; I compiled the module and the demo with
every warning removed rather than filtered; and I read the `#print axioms` line of each of
the eight declarations.
