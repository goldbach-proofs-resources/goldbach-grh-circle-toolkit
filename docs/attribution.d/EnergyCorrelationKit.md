# EnergyCorrelationKit — attribution

## Nature of the contribution

**Adapted.**  All ten public statements, and the private energy identity, are those of the upstream repository,
and ten of their proofs are upstream's proofs.  What is not upstream's: the proof of
`symmetric_weighted_sum_le`, which is one line from `GoldbachCircleToolkit.CrossSchurKit.cross_nonneg`
instead of upstream's symmetrisation; the last step of `interval_correlation_neg`; two private
lemmas, one of which replaces an identity that upstream takes from another module; the
documentation.

Source A: `lean/Conjectures/Goldbach/BeaumontAlternateNormalShift.lean` in
`CGandGameEngineLearner/goldbach-proofs`, lines 6653–6856 at commit `1e0dc60e`, namespace
`OAI.Problem337.VaughanBilinear`.  The same block, verbatim, is in
`lean/Conjectures/Goldbach/BeaumontCentralGapDensity.lean` lines 6649–6852 and in fourteen further
non-cut files.  The block carries the comment `Upstream module
OAI.NumberTheory.EgyptianFractions.VaughanBilinear`.  The file header says, verbatim:

> Adapted from the Apache-2.0 proof of BeaumontCentralGapDensity:
> https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/29a85e9c23a2243976bc2f26ccf767b97705f00a/lean/Conjectures/Goldbach/BeaumontCentralGapDensity.lean

and `BeaumontCentralGapDensity.lean` opens its first section with, verbatim:

> The general finite estimates below are from DFQDZZ, goldbach-proofs PR #316,
> revision e4ab24712555ae8c2c926adf19d368a9fb392c35 (Apache-2.0).

Source B: `lean/Conjectures/EmberEdisonNumberTheory/OaiDickmanCharacterDistanceDivergence/EgyptianFractions/VanDerCorput.lean`
of the same repository at the same commit, lines 15–240, namespace `OAI.Problem337`.  Its
header says, verbatim:

> Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EgyptianFractions/VanDerCorput.lean
> Apache License 2.0.

The repository is Apache-2.0, the same licence as this one.  I read only the two
`goldbach-proofs` files named above and the `IntervalDifferencing.lean` file mentioned below: I
did not open `openai/math`, so I cannot say whether that repository carries a copyright line of
its own, and I reproduce the notice that `goldbach-proofs` carries.

| Upstream declaration | Source, line | What was taken | Here |
| --- | --- | --- | --- |
| `energy_identity` | A, 6663 | statement and proof | private `energy_identity` (the same identity is on `main` as `GoldbachCircleToolkit.LargeSieveDispersion.bilinear_dispersion_energy_eq`, read the other way round) |
| `energy_le_correlations` | A, 6694 | statement and proof | `energy_le_correlations` |
| `norm_bilinear_sq_le` | A, 6713 | statement and proof | `norm_bilinear_sq_le` |
| `symmetric_weighted_sum_le` | A, 6780 | statement; the proof is the case of a second weight equal to one in `CrossSchurKit.cross_nonneg` | `symmetric_weighted_sum_le` |
| `correlation_norm_symm` | A, 6812 | statement and proof | `correlation_norm_symm` |
| `norm_bilinear_sq_le_energy` | A, 6827 | statement and proof | not included: `GoldbachCircleToolkit.LargeValuesRankinSieve.halasz_montgomery_duality_sq` on `main` is the Cauchy--Schwarz expansion it starts from, with the two index sets exchanged |
| `norm_sum_sq_le_card_mul_sum_norm_sq` | B, 15 | statement and proof; kept private because main has a more general form (below) | `norm_sum_sq_le_card_mul_sum_norm_sq` (private) |
| `averaged_columns_correlation_bound` | B, 25 | statement and proof, except that the expansion of the column second moment uses the private `second_moment_as_correlations` instead of upstream's `finite_complex_second_moment_identity`, which upstream takes from another module | `averaged_columns_correlation_bound` |
| `sum_shift_supported` | B, 70 | statement and proof; the unused hypothesis names are underscores | `sum_shift_supported` |
| `van_der_corput_interval_exact` | B, 92 | statement and proof, except that the `let`-bound shift set is unfolded with `change` instead of upstream's `simp only [T, …]` | `van_der_corput_interval_exact` |
| `interval_correlation_neg` | B, 165 | statement and proof, except the last step: upstream closes the nonzero condition of the surjectivity argument with `simpa only [map_mul]`, which does not go through here; it is done by hand with `mul_ne_zero` on the two factors | `interval_correlation_neg` |
| `van_der_corput_interval` | B, 191 | statement and proof | `van_der_corput_interval` |
| `van_der_corput_interval_normalized` | B, 223 | statement and proof | `van_der_corput_interval_normalized` |

Other differences: `conj` is written for `starRingEnd ℂ`, which in this Mathlib is the same term
(the scoped notation `conj` is `starRingEnd _`); unused hypothesis names are underscores; the
two upstream files are not imported.

Private lemmas with proofs that are not upstream's:

| Declaration | Content | Proof |
| --- | --- | --- |
| `second_moment_as_correlations` | the real-part form of `energy_identity` with unit weights | `congrArg Complex.re` on `energy_identity` and `Complex.re_sum` |
| `norm_sum_sq_le_card_mul_sum_norm_sq` | `‖∑ f‖² ≤ card · ∑‖f‖²` | upstream's proof (source B, line 15) |

Not restated: upstream's `phase`, `norm_phase`, `phase_mul_conj`, `phase_nat_mul`,
`phase_sum_mul_bound`, `phase_sum_le_min`, `geometricBound`, `phase_sum_le_geometricBound`
(source A, lines 6730–6776), which are about a specific exponential phase rather than about
energies and correlations.  Not restated either: `fiber_sum_sq_le`, which upstream states in six
non-cut files; in the one I read, `lean/Conjectures/Goldbach/ChowlaMajorArcBilinearForm.lean`
line 1502 in the `CM55` namespace, it is a copy of `norm_sum_sq_le_card_mul_sum_norm_sq`, and it
is the private lemma above.  `interval_van_der_corput` and `correlation_norm_symm` in
`lean/Conjectures/EmberEdisonNumberTheory/OaiShortEgyptianAsymptotic/ShortEgyptian/IntervalDifferencing.lean`
(lines 113 and 123) are variants on a general interval `Icc p q` built on another upstream
module; they are not included, and the two-vector `correlation_norm_symm` there is not upstream
`VaughanBilinear.correlation_norm_symm` (which has a kernel and two indices).

## How this module relates to what was already on main

I ran `scripts/lemma_index.py dupcheck` against `main` at `cf8654a` before opening the pull
request.  Of the ten public theorems, eight have a theorem on `main` scoring 0.45 or more
outside their module, and the highest score is 0.90.  Two reach 0.80 and are named in their
docstrings with their relation:

* `norm_bilinear_sq_le` (0.90).  `GoldbachCircleToolkit.LargeSieveDispersion.bilinear_dispersion_bound`
  (0.90) is the same Type-II bound with the correlation double sum kept as a real part; this
  statement follows from it by pushing the real part through the sums and bounding each term by
  its norm, which is upstream's form.  `GoldbachCircleToolkit.uncentered_crossModulus_cauchy_schwarz`
  (0.84) is that real-part form over index sets of naturals.
  `GoldbachCircleToolkit.LargeValuesRankinSieve.halasz_montgomery_duality_sq` (0.79) is the same
  inequality with the two index sets exchanged.
* `symmetric_weighted_sum_le` (0.81).  Its proof is the case of a second weight equal to one of
  `GoldbachCircleToolkit.CrossSchurKit.cross_nonneg`, which is imported;
  `GoldbachCircleToolkit.TwistedFiberShiftsKit.TripleBoxCorrelation.weighted_quadratic_le_of_symmetric_row_cap`
  (0.81) and `GoldbachCircleToolkit.TwistedFiberShiftsKit.CrossLeafDivisorCharge.sum_mul_le_of_common_cap`
  (0.80) bound the same quadratic form by one common cap on every row sum.

Two declarations of the first draft are not public.  The energy identity `energy_identity`
(0.84 against `GoldbachCircleToolkit.LargeSieveDispersion.bilinear_dispersion_energy_eq`, which is
the same identity read the other way round) is a private lemma.  `norm_bilinear_sq_le_energy`
was removed: it restated, in the private part, the bound that
`GoldbachCircleToolkit.LargeValuesRankinSieve.halasz_montgomery_duality_sq` already provides.

The other pairs worth reading side by side, also named in the docstrings: `energy_le_correlations`
(0.69 against `boas_bellman_bessel_sq`); `correlation_norm_symm` (0.63 against
`GoldbachCircleToolkit.TwistedFiberShiftsKit.BilinearGridError.norm_sum_mul_conj_le`, a
Cauchy--Schwarz bound rather than the symmetry; the private `gram_symm` of
`LargeValuesRankinSieveKit` is the same statement); `averaged_columns_correlation_bound` (0.59
against `GoldbachCircleToolkit.LargeValuesRankinSieve.halasz_montgomery_card_le`);
`sum_shift_supported` (0.56); `van_der_corput_interval_exact` (0.48); `van_der_corput_interval`
(0.46).  Below 0.45: `interval_correlation_neg`, `van_der_corput_interval_normalized`.
The private energy identity is 0.84 against
`GoldbachCircleToolkit.LargeSieveDispersion.bilinear_dispersion_energy_eq` and 0.68 against
`GoldbachCircleToolkit.SwappedSquareAndCRT3.swapped_square_factorization`, the same identity for
a rank-one phase-difference kernel (`GoldbachCircleToolkit.CrossSchurKit` has it as a private
lemma, `gram_expansion`, in the same shape).

The bound `‖∑ f‖² ≤ card · ∑‖f‖²` is not restated as a public theorem:
`GoldbachCircleToolkit.SignedFoldedLagsKit.SparseRows.sq_norm_sum_le_card_mul_sum_sq_norm` on
`main` is the same inequality over any seminormed additive commutative group, so the complex
form upstream repeats in seven non-cut files is available from there.  The module header names
it.  Mathlib has it only as `Finset.sum_mul_sq_le_sq_mul_sq` with a constant weight; I checked
that `Finset.norm_sum_le_sqrt_card_mul_norm`, `Finset.inner_le_nnorm`,
`Finset.norm_sum_sq_le_card_mul_sum_norm_sq`, `Finset.sum_norm_sq_le_card` and
`Finset.sum_div_card_le_sum_div_card` are not constants of this Mathlib.

## How often upstream re-proves these

A read-only text scan of `lean/Conjectures` in `goldbach-proofs` at `1e0dc60e`, outside
`Cuts/` and the `Refuted*` files, counting the files that have a declaration line `theorem NAME`
at the start of a line (indentation allowed): `energy_identity` 16, `energy_le_correlations` 16,
`correlation_norm_symm` 16, `norm_bilinear_sq_le` 15, `symmetric_weighted_sum_le` 15,
`norm_bilinear_sq_le_energy` 13, `norm_sum_sq_le_card_mul_sum_norm_sq` 7,
`averaged_columns_correlation_bound` 3, `sum_shift_supported` 3, `van_der_corput_interval_exact` 3,
`interval_correlation_neg` 3, `van_der_corput_interval` 3, `van_der_corput_interval_normalized` 3.
The scan matches names; it is a guide to what recurs, not evidence of correctness.  The
`correlation_norm_symm` count includes one file, `IntervalDifferencing.lean`, that declares a
different two-vector statement under that name.  Suffixed variants, searched separately with a
text match on `theorem NAME`: `norm_bilinear_sq_le_energy` 13 (counted above),
`van_der_corput_interval_exact` and `van_der_corput_interval_normalized` 3 each (counted above);
no other variant of these names exists.

## Key declarations

| Declaration | Content |
| --- | --- |
| `energy_identity` (private) | exact expansion of a weighted bilinear energy into weighted correlations; on `main` as `bilinear_dispersion_energy_eq` |
| `energy_le_correlations` | the energy is at most the double sum of the absolute correlations with weights `‖b n‖ ‖b k‖` |
| `correlation_norm_symm` | the norm of a correlation is symmetric in its two indices |
| `norm_bilinear_sq_le` | Type-II Cauchy--Schwarz with the correlation sum explicit |
| `symmetric_weighted_sum_le` | real Schur bound `∑ f n f k K n k ≤ ∑ f n² ∑ K n k` for a nonnegative symmetric kernel |
| `averaged_columns_correlation_bound` | `(T.card)² ‖S‖² ≤ U.card · (T.card · D + T.card · (T.card − 1) · E)` |
| `sum_shift_supported` | a shift by at most `H` does not change the sum over `Icc (1 − H) N` of a sequence supported on `Icc 1 N` |
| `interval_correlation_neg` | the correlation at `−h` is the conjugate of the correlation at `h` |
| `van_der_corput_interval_exact` | `‖∑ a‖² ≤ (N + H)(N / H + E)`, valid at resonance |
| `van_der_corput_interval` | `‖∑ a‖² ≤ 2N² / H + 2NE` for `H ≤ N` |
| `van_der_corput_interval_normalized` | `‖∑ a‖² / N² ≤ 2 / H + 2E / N` |

## Axioms

Zero external axioms.  All ten public theorems and the private lemmas depend on `propext`, `Classical.choice` and
`Quot.sound`, and nothing else.  No `sorry`, `admit`, `axiom`, `unsafe`, `native_decide` or
`implemented_by` appears in the module or the demo, and neither file sets an option.

## Numerical evidence, and what it is not

Every statement is proved.  The demo instantiates five theorems on `Fin 2` and on `Icc 1 2` with
real data embedded in `ℂ` and evaluates both sides: `correlation_norm_symm` at `14 = 14`;
`energy_le_correlations` at `146 ≤ 146`; `norm_bilinear_sq_le` at
`256 ≤ 292`; `symmetric_weighted_sum_le` at `0 ≤ 8`; `van_der_corput_interval` at `4 ≤ 8`
with `N = 2`, `H = 1`, where the correlation hypothesis is void.  The evaluation is by the
norm numeral tactic, not by enumeration of anything larger.

## Verification

All checks were run on the final files against the pinned Lean 4.36.0 (commit
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and Mathlib `fc4f59e5…`.  The commands and exit codes
are in the pull request body.

## Generation and review

Generated with GLM-5.4 inside DeepSeek Harness.  Review level: I compared every row of the first
table with the two upstream files at the lines given; compiled the module and the demo with every
warning removed rather than filtered; read the `#print axioms` line of each public theorem
theorems; ran the duplicate check against `main` and read the statement of each existing
theorem scoring 0.45 or more.  Checked and found not to go through here: the last step of
upstream's proof of `interval_correlation_neg` (see the table).  Not checked: whether the
`openai/math` revision named in source B carries further notices, and whether the five other
upstream files that state `fiber_sum_sq_le` state it in the same form as the one I read.
