# LogDerivAnalyticKit — attribution

## Nature of the contribution

**Adapted, in part.**  Three statements and the structure of their proofs are taken from the
upstream repository; two further statements are new, carved out of one of the upstream proofs.

Source: `lean/Conjectures/Goldbach/DeepThreeQuartersExceptionalZeroCriterion.lean` in
`CGandGameEngineLearner/goldbach-proofs`, in the namespace `Goldbach`, at commit `1e0dc60e`:

* lines 1807–1809: `analyticAt_logDeriv_of_ne_zero` (a private lemma upstream);
* lines 1814–1849: `logDeriv_mul_local_polar_part`;
* lines 1851–1855: `analyticAt_principal_term` (private);
* lines 1860–1914: `logDeriv_mul_exists_analytic_remainder`.

The same declarations recur, with the same statements, in 25 further files of
`lean/Conjectures/Goldbach/`.  The file header says, verbatim:

> The analytic growth, Jensen disk, logarithmic derivative and rectangle
> residue estimates are adapted from DNZJSJ, goldbach-proofs PR #2486,
> commit f3613cf846dfb3e7fe7d04fe6ce51c6ee25e7d4f (Apache-2.0).

The upstream repository is Apache-2.0, the same licence as this one.  I read only the
`goldbach-proofs` files; I did not open PR #2486, so I cannot say whether its author carries a
copyright line of their own, and I reproduce the notice that the file carries.

| Upstream declaration | What was taken | Here |
| --- | --- | --- |
| `analyticAt_logDeriv_of_ne_zero` (private) | statement and proof (one line) | `analyticAt_logDeriv_of_ne_zero` (public) |
| `logDeriv_mul_local_polar_part` | statement; proof, with its first half moved into `logDeriv_local_polar_part` | `logDeriv_mul_local_polar_part` |
| `logDeriv_mul_exists_analytic_remainder` | statement and proof (verbatim apart from the names it cites) | `logDeriv_mul_exists_analytic_remainder` |
| `analyticAt_principal_term` (private) | statement and proof | private, same name |

How the proofs differ from upstream's:

* Upstream proves `logDeriv_mul_local_polar_part` in one block: it factors `F` through
  `AnalyticAt.analyticOrderAt_ne_top`, derives on the way the identity
  `logDeriv F z = m / (z - w) + logDeriv A z` near `w`, and then multiplies by `K`.  Here that
  identity is the public theorem `logDeriv_local_polar_part`, the upstream proof of the weighted
  statement calls it, and the remaining steps are the same.
* `logDeriv_mul_exists_analytic_remainder` is proved as upstream: the local parts are chosen at
  the points of `S`, the remainder is glued with `if hz : z ∈ S then … else …`, and analyticity
  at a point of `S` and away from `S` is checked separately.  Upstream states the equality on
  `U \ (S : Set ℂ)` and so does this module.

Statements that are new, with proofs that are not upstream's:

| Declaration | Statement | Proof |
| --- | --- | --- |
| `logDeriv_local_polar_part` | near a zero of finite order `m` at `w`, `logDeriv F` equals `m / (z - w) + logDeriv A z` on a punctured neighbourhood of `w`, with `A` analytic at `w` and `A w ≠ 0` | the first half of the upstream proof of `logDeriv_mul_local_polar_part`, which derives this identity and uses it inline; it is not stated as a theorem upstream |
| `tendsto_mul_logDeriv_eq_order` | `(z - w) * logDeriv F z` tends to `m` as `z` tends to `w`, `z ≠ w` | `logDeriv_local_polar_part`, `Tendsto.congr'`, `field_simp`, and continuity of `logDeriv A` at `w` through `analyticAt_logDeriv_of_ne_zero`; not in upstream |

Mathlib's `AnalyticAt.tendsto_mul_logDeriv_simple_zero` is the case `m = 1` of
`tendsto_mul_logDeriv_eq_order`, under the stronger hypothesis `deriv f x ≠ 0`.

## Upstream declarations of the same files that are not restated

These were compared with `main` before this module was written and are already there:

| Upstream declaration | Already on `main` as |
| --- | --- |
| `logDeriv_finset_zeroFactors` | `GoldbachCircleToolkit.AnalyticDiskDivisor.logDeriv_divisorPoly` (same formula, stated for `divisorPoly Z m`) |
| `logDeriv_partial_fraction_unit` | `GoldbachCircleToolkit.AnalyticDiskDivisor.logDeriv_partial_fraction_unit` (same statement and constant `130200`; also `…_unit_quantitative` with `79344`) |
| `norm_logDeriv_of_zeroFree_ball` | `GoldbachCircleToolkit.ZeroFreeLogDerivBound.norm_logDeriv_le_of_zeroFree` (same radii `22/25` and `83/100`; bound `2736 * log (M / ‖g 0‖)` under `‖g z‖ ≤ M`, where upstream has `4200 * M` under a logarithmic bound) |
| `exists_normalizedLog_on_ball` | `GoldbachCircleToolkit.AnalyticLogOnBall.exists_normalizedLog_on_ball` |
| `factor_inner_divisor` | `GoldbachCircleToolkit.AnalyticDiskDivisor.factor_inner_divisor` (simple zeros) and `GoldbachCircleToolkit.DivisorMultiplicityFactor.exists_divisorPoly_factor` (with multiplicity) |

The quantitative disk statement `logDeriv_partial_fraction_disk` of upstream (the affine
rescaling of the unit-disk statement to a disk of radius `R` with a non-zero centre value) is not
on `main` as a statement; it is a rescaling of `logDeriv_partial_fraction_unit` and is not
restated here either.

The structures these upstream proofs use, `analyticOrderAt`, `analyticOrderNatAt`,
`meromorphicOrderAt`, `MeromorphicOn.divisor` and `toMeromorphicNFOn`, are all Mathlib names at
the pinned revision; the upstream files introduce no custom structure for them.

## How this module relates to what was already on main

I ran `scripts/lemma_index.py dupcheck` against `main` at `cf8654a` before opening the pull
request.  Of the five public theorems, two have a theorem on `main` scoring 0.45 or more
outside their module, and the highest score is 0.68.  None reaches 0.80.  The pairs worth
reading side by side are named in the docstrings:

* `GoldbachCircleToolkit.AnalyticDiskDivisor.logDeriv_mul_exists_analytic_remainder` (0.68
  against the theorem of the same name here).  That theorem assumes a factorization
  `f = divisorPoly Z m * g` on an open disk, has no weight, and concludes with a function that
  is `DifferentiableOn`.  The theorem here assumes only that the zeros of `F` in `U` lie in `S`,
  keeps the weight `K`, reads the orders off `analyticOrderNatAt`, and concludes `AnalyticOnNhd`
  on an arbitrary set `U`.  The two are not instances of one another in either direction without
  extra work: with `K = 1` and a disk `U`, the theorem here implies that one once
  `analyticOrderNatAt f ρ = m ρ` is read off the factorization.
* `GoldbachCircleToolkit.AnalyticEstimates.analyticAt_iteratedDeriv_local` (0.46 against
  `analyticAt_logDeriv_of_ne_zero`) is the analogous statement for iterated derivatives; the
  other 0.46 hit, `JunkValueKit.logDeriv_at_zero`, is the junk-value identity
  `f x = 0 → logDeriv f x = 0` on `ℝ`.
* `MontgomeryPairCorrelation.neg_logDeriv_riemannZeta_residue_one` and
  `neg_logDeriv_riemannZeta_sub_pole_tendsto` (0.28 against `tendsto_mul_logDeriv_eq_order`) are
  the concrete instances of these two statements for the simple pole of `-ζ'/ζ` at `s = 1`.

Before writing, each upstream statement was also compared with `main` through
`scripts/lemma_index.py related --statement`: the highest scores were 0.42
(`analyticAt_logDeriv_of_ne_zero`), 0.24 (`logDeriv_mul_local_polar_part`), 0.25
(`logDeriv_mul_exists_analytic_remainder`), and 0.61 (`logDeriv_finset_zeroFactors`), 0.87
(`norm_logDeriv_of_zeroFree_ball`), 0.91 (`logDeriv_partial_fraction_disk`), 0.97
(`logDeriv_partial_fraction_unit`), 0.94 (`exists_normalizedLog_on_ball`) and 0.45
(`factor_inner_divisor`) for the ones that are already on `main`.

## How often upstream re-proves these

A read-only text scan of `lean/Conjectures` in `goldbach-proofs` at `1e0dc60e`, outside
`Cuts/` and the `Refuted*` files, counting the files that have a declaration line
`theorem NAME` or `lemma NAME` at the start of a line (indentation and a leading `private`
allowed; the name is followed by a separator or the end of the line):
`analyticAt_logDeriv_of_ne_zero` 26, `logDeriv_mul_local_polar_part` 26,
`logDeriv_mul_exists_analytic_remainder` 26; for the declarations not restated,
`logDeriv_finset_zeroFactors` 26, `logDeriv_partial_fraction_disk` 26,
`logDeriv_partial_fraction_unit` 26, `norm_logDeriv_of_zeroFree_ball` 26,
`exists_normalizedLog_on_ball` 28, `factor_inner_divisor` 26.  The scan matches names; it is a
guide to what recurs, not evidence of correctness.

## Key declarations

| Declaration | Content |
| --- | --- |
| `analyticAt_logDeriv_of_ne_zero` | `logDeriv F` is analytic where `F` is analytic and non-zero |
| `logDeriv_local_polar_part` | near a zero of order `m` at `w`, `logDeriv F` is `m / (z - w)` plus `logDeriv A` for an analytic `A` with `A w ≠ 0` |
| `logDeriv_mul_local_polar_part` | the weighted expression `logDeriv F * K` minus `m * K w / (z - w)` is analytic at `w` |
| `tendsto_mul_logDeriv_eq_order` | `(z - w) * logDeriv F z` tends to the order `m` |
| `logDeriv_mul_exists_analytic_remainder` | `logDeriv F * K` minus all principal parts at the zeros in a finite set `S` is analytic on `U` |

## Axioms

Zero external axioms.  All five public theorems depend on `propext`, `Classical.choice` and
`Quot.sound`.  No `sorry`, `admit`, `axiom`, `unsafe`, `native_decide` or `implemented_by` appears
in the module or the demo, and the module sets no option.

## Numerical evidence, and what it is not

None is offered and none is needed: every statement is proved.  The demo reads the theorems on
`(z - 1) ^ 2` and `1 + z`, where the orders come from `analyticOrderAt_centeredMonomial` and the
remaining identity is closed by `field_simp` and `ring`.

## Verification

All checks were run on the final files; the commands and exit codes are in the pull request.

## Generation and review

Generated with GLM-5.4 inside DeepSeek Harness.  Review level: I compared each row of the first
table with the upstream file at the lines named above, compiled the module and the demo with
every warning removed rather than filtered, and read the `#print axioms` line of each of the five
declarations.  I did not verify that PR #2486 carries the notice quoted above; I only quote the
header of the file I read.
