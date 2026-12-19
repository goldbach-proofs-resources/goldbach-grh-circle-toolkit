# DivisorHyperbolaKit — attribution

## Nature of the contribution

**Adapted, in part.**  Sixteen declarations (one definition and fifteen theorems) come from the
upstream repository, and for twelve of them the body is upstream's as well.  The other four
adapted theorems keep upstream's statement with a new proof, and seven further theorems are new,
among them the two strip lemmas through which the hyperbola method is proved.

Source: the repository `CGandGameEngineLearner/goldbach-proofs` at commit `1e0dc60e`
(`1e0dc60e5`, merge of PR #10893), licence Apache-2.0, directory `lean/Conjectures/`.  I read
only files outside `Cuts/` and the `Refuted*` files.  Every line number below is in that
revision.  The upstream repository is Apache-2.0, the same licence as this one.

### Upstream files and their notices, verbatim

| File | Lines read | Notice in the file |
| --- | --- | --- |
| `Goldbach/B12SecondaryVaughanMixed.lean` | 1870–1984 (`hyperbola`, `mem_hyperbola`, `sum_divisor_fibers`, `sum_hyperbola_eq_nested`) | file header, lines 11–19: `Source credits, Apache-2.0:` / `* mtrya, FrontierType2B2B3ShortStep, main 9b47a07a8;` / `* FrontierType2B2B4 and FrontierType2B3B4, same revision;` / `* muxkin's geometric estimates, PR 2468, 3d9be84b446f4e30f46b52e1c83dc7e49e4535d9;` / `* DFQDZZ's Ramanujan identities, PR 316, e4ab24712555ae8c2c926adf19d368a9fb392c35;` / `* B13BilateralVaughanReduction, exact convolution and Abel identities;` / `* BlueType2B2B3RootStep, divisor and logarithm envelopes.` — and, at line 1870, `-- Upstream module OAI.NumberTheory.EgyptianFractions.VaughanHyperbola` |
| `Goldbach/BeaumontCentralGapDensity.lean` | 5819–5948 (`hyperbola`, `sum_divisor_fibers`, `sum_hyperbola_eq_nested`, `sum_real_convolution_hyperbola`, `sum_real_convolution_eq_nested`) and 6502–6522 (`long_hyperbola_eq_filtered_product`) | file header, lines 15–20: `The general finite estimates below are from DFQDZZ, goldbach-proofs PR #316,` / `revision e4ab24712555ae8c2c926adf19d368a9fb392c35 (Apache-2.0).` / `The analytic material in the namespaces OAI.LargePrimeGaps is selected and adapted` / `from OpenAI's openai/math, lean/OAI/NumberTheory/PrimeGaps, at revision` / `f5702854040e97fa7675c21ba37a9608f5f92dd3, licensed under Apache 2.0 (see LICENSE).` — and, at line 5819, `-- Upstream module OAI.NumberTheory.EgyptianFractions.VaughanHyperbola`, at line 6502, `-- Upstream module OAI.NumberTheory.EgyptianFractions.VaughanDyadicDecomposition` |
| `Erdos/EpsMrtMajorArc/P001.lean` | 56–111 (`sum_divisorsAntidiagonal_le_rectangle`, `harmonic_convolution_le`) | **none**: the file begins with import lines and goes straight into `section U1_0`; it carries no licence, source or authorship notice |
| `EmberEdisonNumberTheory/OaiDickmanCharacterDistanceDivergence/PrimeGaps/VaughanIdentity.lean` | 313 (`sum_divisorsAntidiagonal_hyperbola`), statement only | lines 3–6: `/-` / `Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/PrimeGaps/VaughanIdentity.lean` / `Apache License 2.0.` / `-/` |
| `Goldbach/B13BilateralVaughanReduction.lean` | 6034–6037 (`finite_divisor_hyperbola`), statement only | file header, lines 6–11: `Part of the circle-method framework is adapted from goldbach-proofs #2489` / `(xuanyou-li, 653f53ba55eea5e3ce3bd067ece0d7e30e37cba2) and #2468` / `(3d9be84b446f4e30f46b52e1c83dc7e49e4535d9). The latter draws on` / `openai/math GeometricCharacterBound (3344da59991ed94f9ba711217b29c1d760badfa6).` / `Some arithmetic and character estimates draw on kimihiro64/bombieri-vinogradov` / `(7a1748306e026825ed6a5555516cc2f28989b2ac). These sources are under Apache-2.0.` |
| `TwinPrimes/LiouvilleShiftTwoMoments.lean` | 4569–4591 (`finite_hyperbola_comm`) | **none**: the file begins with import lines and goes straight into `section ScoringInlineTwinProgressionMoments`; it carries no licence, source or authorship notice |
| `Goldbach/Ingham1926FourthMomentRiemannZeta/DivisorProblemsDirichletHyperbola.lean` | 129–134 and 196–226 (`sum_Icc_convolution_add_rectangle`), 228–243 (`_ring`, `sum_Icc_convolution_hyperbola`), 320–331 (`sum_card_divisors_add_sqrt_sq`) | line 6: `/- Adapted from AnalyticNumberTheory.DivisorProblems.DirichletHyperbola, lixiang90 and contributors, Apache 2.0. -/` |

I reproduce the notices that the `goldbach-proofs` files carry.  I did not open the
repositories they name (`openai/math` in particular), so I cannot say whether those carry
copyright lines of their own.  Two of the source files carry no notice at all; for them the
licence is the one of the repository that contains them.

### What was taken from which declaration

| Upstream declaration (file, line) | Taken | Here |
| --- | --- | --- |
| `hyperbola` (B12…, 1887; 17 files define it) | definition, unchanged | `hyperbola` |
| `mem_hyperbola` (B12…, 1890; 17 files) | statement and proof; the simplifier tag is dropped because the research-desk guard forbids the syntax | `mem_hyperbola` |
| `sum_divisor_fibers` (B12…, 1909; 17 files) | statement and proof | `sum_divisor_fibers` |
| `sum_hyperbola_eq_nested` (B12…, 1946; 17 files) | statement and proof | `sum_hyperbola_eq_nested` |
| `sum_real_convolution_hyperbola` (Beaumont…, 5931; 14 files) | statement and proof | `sum_real_convolution_hyperbola` |
| `sum_real_convolution_eq_nested` (Beaumont…, 5939; 14 files) | statement and proof | `sum_real_convolution_eq_nested` |
| `long_hyperbola_eq_filtered_product` (Beaumont…, 6511; 13 files) | statement and proof | `long_hyperbola_eq_filtered_product` |
| `sum_divisorsAntidiagonal_le_rectangle` (P001, 59; 20 files) | statement and proof; made public (upstream: private) | `sum_divisorsAntidiagonal_le_rectangle` |
| `harmonic_convolution_le` (P001, 93; 20 files) | statement and proof | `harmonic_convolution_le` |
| `sum_Icc_convolution_hyperbola_ring` (DivisorProblems…, 228; 3 files) | statement and proof | `sum_Icc_convolution_hyperbola_ring` |
| `sum_Icc_convolution_hyperbola` (DivisorProblems…, 236; 3 files) | statement and proof | `sum_Icc_convolution_hyperbola` |
| `sum_card_divisors_add_sqrt_sq` (DivisorProblems…, 320; 3 files) | statement and proof (`#n.divisors` written `n.divisors.card`, the guard forbids `#` followed by a letter) | `sum_card_divisors_add_sqrt_sq` |
| `sum_divisorsAntidiagonal_hyperbola` (VaughanIdentity, 313; 8 files) | statement, generalised from complex `F` to any commutative additive monoid; different proof | `sum_divisorsAntidiagonal_hyperbola` |
| `finite_divisor_hyperbola` (B13…, 6034; 8 files) | statement; different proof | `finite_divisor_hyperbola` |
| `finite_hyperbola_comm` (LiouvilleShiftTwoMoments, 4569; 1 file) | statement; different proof | `finite_hyperbola_comm` |
| `sum_Icc_convolution_add_rectangle` (DivisorProblems…, 129; 3 files) | statement; different proof | `sum_Icc_convolution_add_rectangle` |

How the four proofs differ from upstream's:

* `sum_divisorsAntidiagonal_hyperbola`: upstream proves a bijection between two sigma sums.
  Here it is `sum_divisor_fibers` composed with `sum_hyperbola_eq_nested`.
* `finite_divisor_hyperbola`: upstream rewrites each fiber `m.divisors` as a filtered interval
  and swaps the sums.  Here it is `Nat.sum_divisorsAntidiagonal` followed by
  `sum_divisorsAntidiagonal_hyperbola`.
* `finite_hyperbola_comm`: upstream writes each inner interval as a filtered interval and uses
  `Finset.sum_comm`.  Here it goes through the hyperbola and `sum_hyperbola_swap`.
* `sum_Icc_convolution_add_rectangle`: upstream works with a locally defined set
  `(Icc 1 N ×ˢ Icc 1 N).filter (p.1 * p.2 ≤ N)` and repeats the bijection for the strip.  Here
  the set is `hyperbola N`, the convolution side comes from `sum_divisor_fibers`, and the two
  strips come from the new `sum_hyperbola_fst_le` and `sum_hyperbola_snd_le`.  The covering
  argument (two strips cover the hyperbola, they meet in the rectangle) and the use of
  `Finset.sum_union_inter` are upstream's.

### Statements that are new, with proofs that are not upstream's

| Declaration | Statement | Proof |
| --- | --- | --- |
| `hyperbola_zero` | `hyperbola 0` is empty | `Finset.subset_empty`, `mem_hyperbola` |
| `hyperbola_mono` | the hyperbola grows with the cutoff | `mem_hyperbola` |
| `sum_hyperbola_swap` | a sum over the hyperbola is unchanged on swapping the two coordinates | `Finset.sum_nbij'` with coordinate swap |
| `sum_convolution_hyperbola` | `∑_{n ≤ N} (f * g)(n) w(n) = ∑_{(a,b) ∈ hyperbola N} f(a) g(b) w(ab)` over any semiring; the real-coefficient identities of upstream are the case `R = ℝ` composed with the embedding into `ℂ` | `ArithmeticFunction.mul_apply`, `Finset.sum_mul`, `sum_divisor_fibers` |
| `sum_convolution_eq_nested` | the nested-interval form of the previous identity | `sum_convolution_hyperbola`, `sum_hyperbola_eq_nested` |
| `sum_hyperbola_fst_le` | the part of the hyperbola with first coordinate at most `u` is the nested sum with outer bound `u` | `Finset.sum_sigma'`, `Finset.sum_bij` |
| `sum_hyperbola_snd_le` | the same with the roles of the coordinates exchanged | `sum_hyperbola_swap`-style bijection, then `sum_hyperbola_fst_le` |

Motivation: the weighted convolution identity and the two strip lemmas are the shapes in which
the hyperbola method is applied (a weight on the product, and a cutoff on one coordinate).

## How this module relates to what was already on main

I ran `scripts/lemma_index.py dupcheck` against `main` at `55e977b`.  Of the 22 public
theorems, 12 have a theorem on `main` scoring 0.45 or more outside their module, and the
highest score is 0.77.  None reaches 0.80.  The pairs worth reading side by side are named in
the docstrings; the other hits are shape matches only.

* `GoldbachCircleToolkit.sum_Ico_divisorsAntidiagonal_tail` (`ComplementaryDivisorSumKit`; 0.71
  against `sum_divisorsAntidiagonal_hyperbola`, 0.50 against `sum_divisor_fibers`).  It groups
  the pairs of each divisor fiber with a lower cutoff `D` on the first coordinate by their
  second coordinate, over a half-open interval `[lo, hi)`.  It is a different re-indexing with
  a cutoff; this kit indexes all pairs of all fibers up to `N` by the hyperbola.  Neither
  implies the other.
* `GoldbachCircleToolkit.IntervalMultiplicativeEnergy.sum_card_divisors_eq` (0.54 against
  `sum_card_divisors_add_sqrt_sq`).  It is `∑_{n ≤ N} d(n) = ∑_{d ≤ N} N / d`, the unsplit
  form of the divisor identity; `sum_card_divisors_add_sqrt_sq` is the split form, and the
  unsplit form is the constant-weight case of `sum_divisor_fibers` and
  `sum_hyperbola_eq_nested`.
* `GoldbachCircleToolkit.harmonic_sum_le_one_add_log` (`WeylDifferencingHuaKit`; 0.49 against
  `harmonic_convolution_le`).  It bounds the harmonic number; combined with
  `harmonic_convolution_le` it bounds the truncated harmonic convolution by `(1 + log N) ^ 2`.
* `MontgomeryPairCorrelation.abel_summation_Icc` and `ZetaZeroDensityFoundation.abel_summation_Icc`
  (0.48–0.77 against six of the identities), `TwistedGRH.sum_range_blocks`,
  `GoldbachCircleToolkit.CoveringSystem.sum_range_mul_bij`, `DIProposition3TwoSided.sum_lt_eq_sum_shift`,
  `ProgressionThetaInterval.sum_Icc_filter_eq_sub`, `SquarefreeMobiusSieve.moebius_sq_eq_sum_sqrt`,
  `LinearProgramPackingDuality.lp_eq_primal_strong_duality`: Abel summation, additive
  re-indexings, interval differences, a squarefree identity and a duality statement.  They share
  the outer shape `∑ … ∈ Icc 1 N` and nothing else.

## How often upstream re-proves these

A read-only text scan of `lean/Conjectures` in `goldbach-proofs` at `1e0dc60e`, outside
`Cuts/` and the `Refuted*` files, counting the files that define each declaration name.  The
counting rule: a line that starts (after indentation) with `theorem NAME` or `lemma NAME`.
Two names are counted by hand because that rule misses them:
`hyperbola` is a `def` and `mem_hyperbola` carries a tag before `lemma`.

`harmonic_convolution_le` 20, `sum_divisorsAntidiagonal_le_rectangle` 20, `def hyperbola` 17,
`mem_hyperbola` 17, `sum_divisor_fibers` 17, `sum_hyperbola_eq_nested` 17,
`sum_real_convolution_hyperbola` 14, `sum_real_convolution_eq_nested` 14,
`long_hyperbola_eq_filtered_product` 13, `sum_divisorsAntidiagonal_hyperbola` 8,
`finite_divisor_hyperbola` 8, `sum_Icc_convolution_add_rectangle` 3,
`sum_Icc_convolution_hyperbola_ring` 3, `sum_Icc_convolution_hyperbola` 3,
`sum_card_divisors_add_sqrt_sq` 3, `finite_hyperbola_comm` 1.

The scan matches names; it is a guide to what recurs, not evidence of correctness.  I compared
the text of one file per declaration (the one in the table), not all of them.

## Not restated

Upstream's real-variable hyperbola method (`dirichlet_hyperbola`, `dirichlet_hyperbola_ring`,
`dirichlet_hyperbola_sqrt`, `dirichlet_hyperbola_arith`, `dirichlet_hyperbola_arith_sqrt`,
`dirichlet_hyperbola_self_sqrt`, `partialSum_convolution_eq_sum` in
`DivisorProblemsDirichletHyperbola.lean`, three files each) is built on a locally defined
`partialSum f x = ∑ n ∈ Icc 1 ⌊x⌋₊, f n`.  It is not in this kit; the natural-number form is.

## Axioms

All 22 public theorems depend on `propext`, `Classical.choice` and `Quot.sound`, and on nothing
else, and so does the definition `hyperbola` (`23/23 axiom lines, 0 non-standard, 0 missing,
sorryAx absent` on the assembled self-contained file).  No `sorry`,
`admit`, `axiom`, `unsafe`, `native_decide` or `implemented_by` appears in the module or the
demo, and neither file sets an option.  The definition is stated without a classical decidability
scope (upstream's file is inside one), which is what lets the demo evaluate `hyperbola 6` with
`decide`; I did not trace which standard library definition brings `Classical.choice` into
`hyperbola` itself.

## Numerical evidence, and what it is not

The demo evaluates both sides of every identity on `N = 6` with `decide` (natural-valued sums,
including `hyperbola 6` itself: 14 points) and with `norm_num` (the two real-valued sums:
`269 / 60` and `49 / 20`), and reads the harmonic bound and the hyperbola method with `u = v = 2`
on the same cutoff.  This is a check against transcription errors in the statements, not
evidence for anything; every statement is proved.

## Verification

All checks were run on `main` at `55e977b` with the four files of this kit added, against the
pinned toolchain and Mathlib of `goldbach-proofs`: the module and the demo compile with exit
code 0 and no compiler warning; `to_delivery_fragment.py` passes; through the delivery pipeline
(`plan_fragments`, `to_delivery_fragment`, `assemble_module`) the assembled self-contained file
with one `#print axioms` line per declaration compiles once (`23/23 axiom lines, 0 non-standard,
0 missing, sorryAx absent`), and `verify_full_mathlib.py` passes on the first declaration.  The
commands and exit codes of the repository checks are in the pull request.  The whole-tree
`verify.py` was not run locally.

## Generation and review

Generated with GLM-5.4 inside DeepSeek Harness.  Review level: I compared every row of the
attribution table with the upstream file at the cited line, compiled the module and the demo
with every warning removed rather than filtered, and read the axiom line of each of the 23
declarations of the module.
