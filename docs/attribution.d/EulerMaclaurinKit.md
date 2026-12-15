# EulerMaclaurinKit — attribution

## Nature of the contribution

**Adapted, in part.**  The definitions and the statements of this module are, with the exceptions
listed below, those of three files of the upstream repository `CGandGameEngineLearner/goldbach-proofs`
(commit `1e0dc60e`, Apache-2.0), under `lean/Conjectures/EmberEdisonNumberTheory/`.  The proofs of
the `B1` family and of the elementary properties of the kernels are upstream's proofs, ported.
The first-order formulas in sawtooth form and the integration by parts for the periodised
Bernoulli kernels carry upstream statements but new proofs.  The generalisations whose docstrings
say `New in this module` are new.

Source files, with the licence notice each carries in its header, quoted verbatim:

1. `OaiDickmanMertensInputs/PrimeNumberTheoremAnd/Erdos970/EulerMaclaurin.lean`, namespace
   `Erdos970`, lines 14–78 (the `B1` family).  Header:

   > Adapted from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/c39a751132c88b6e8080b74c74023fd95b3d8be0/PrimeNumberTheoremAnd/Erdos970/EulerMaclaurin.lean
   > Apache License 2.0.

2. `LixiangBombieriVinogradov/AnalyticNumberTheory/AnalyticTools/Summation/EulerMaclaurin.lean`,
   namespace `LixiangAnalyticNumberTheory.AnalyticTools.Summation`, lines 26–221 (the kernels and
   their properties) and 362–421, 524–536 (the real first-order formula, the integration by
   parts).  Header:

   > SPDX-License-Identifier: Apache-2.0
   > Copyright lixiang90 and contributors.
   > Upstream project AnalyticNumberTheory by lixiang90 (GitHub).
   > Source AnalyticNumberTheory.AnalyticTools.Summation.EulerMaclaurin (ee0c5f6412e1e6b564f60fda355415ff90173ee3).
   > Adapted for Goldbach Proofs.

3. `LixiangBombieriVinogradov/AnalyticNumberTheory/RiemannZeta/FunctionalEquation.lean`, namespace
   `LixiangAnalyticNumberTheory.RiemannZeta`, lines 134–247 (the complex first-order formula and
   the complex integration by parts with `j = 1`; all three are `private lemma`s there).  Header:

   > SPDX-License-Identifier: Apache-2.0
   > Copyright lixiang90 and contributors.
   > Upstream project AnalyticNumberTheory by lixiang90 (GitHub).
   > Source AnalyticNumberTheory.RiemannZeta.FunctionalEquation (ee0c5f6412e1e6b564f60fda355415ff90173ee3).
   > Adapted for Goldbach Proofs.

I did not open the `PrimeNumberTheoremAnd` or `AnalyticNumberTheory` repositories that these
headers name; I reproduce the notices that the `goldbach-proofs` files carry.  The upstream
repository is Apache-2.0, the same licence as this one.

### What was taken

Upstream line numbers refer to the files above at commit `1e0dc60e`.

| Upstream declaration (line) | Statement | Proof | Here |
| --- | --- | --- | --- |
| `B1` (1, 14) | verbatim | — | `B1` |
| `aestronglyMeasurable_B1` (1, 16) | verbatim | verbatim | same name |
| `abs_B1_le_half` (1, 20) | verbatim | different: upstream closes two side goals with `grind`; here `linarith` after `Nat.cast_succ` | same name |
| `integral_deriv_mul_add_const` (1, 26) | verbatim | verbatim | same name |
| `intervalIntegrable_deriv_mul_B1` (1, 39) | verbatim | verbatim | same name |
| `integral_deriv_mul_floor_add_one` (1, 50) | verbatim | verbatim | same name |
| `sum_eq_integral_add_integral_deriv` (1, 66) | verbatim | verbatim (Mathlib `sum_mul_eq_sub_sub_integral_mul` plus the two lemmas above; `Finset.sum_const` written in full) | same name |
| `sawtooth`, `periodicBernoulli`, `bernoulliKernel` (2, 28–35) | verbatim (`Nat.factorial k` instead of the scoped short factorial notation) | — | same names |
| `sawtooth_periodic`, `sawtooth_abs_le`, `sawtooth_intCast`, `sawtooth_natCast`, `sawtooth_eq_on_Ico` (2, 37–60) | verbatim | verbatim | same names |
| `periodicBernoulli_periodic`, `bernoulliKernel_periodic`, `periodicBernoulli_zero`, `bernoulliKernel_zero`, `periodicBernoulli_one`, `bernoulliKernel_one`, `periodicBernoulli_two`, `bernoulliKernel_two`, `bernoulliKernel_two_abs_le` (2, 62–107) | verbatim | verbatim | same names |
| `periodicBernoulli_intCast`, `bernoulliKernel_intCast`, `bernoulliKernel_two_intCast`, `bernoulliKernel_two_natCast`, `periodicBernoulli_eq_periodizedBernoulli`, `continuous_periodicBernoulli`, `continuous_bernoulliKernel`, `bernoulliKernel_eq_on_Icc`, `bernoulliKernel_eq_on_Ico`, `bernoulliKernel_bounded`, `intervalIntegrable_bernoulliKernel_mul`, `integral_sawtooth_unit` (2, 109–217) | verbatim | verbatim | same names |
| `euler_maclaurin_first_order_Ioc_nat` (2, 375) | verbatim (real-valued) | different: a special case of the new `euler_maclaurin_first_order_Ioc_nat_rclike`; upstream derives it from `euler_maclaurin_first_order_Ioc_int` | same name |
| `euler_maclaurin_first_order_Ioc` (2, 404) | verbatim (real-valued) | different: the case `ℝ` of the new `euler_maclaurin_first_order_Ioc_rclike`; upstream rewrites the previous one | same name |
| `euler_maclaurin_first_order_Icc` (2, 414) | verbatim (real-valued) | the case `ℝ` of the new `euler_maclaurin_first_order_Icc_rclike`, whose proof is upstream's two-line proof | same name |
| `integral_bernoulliKernel_mul_eq_sub` (2, 524) | verbatim (real-valued, any real end points) | different: upstream's private lemmas `…_subinterval` and `…_natSteps` (2, 427–536) induct over unit intervals; here Mathlib's `intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le` is applied to `bernoulliKernel (j + 1) • g`, whose right derivative at every interior point is the new `hasDerivWithinAt_bernoulliKernel_Ioi`.  The derivative computation inside that proof, `hasDerivAt_bernoulliFun_shift`, is the computation of upstream's `hu_deriv` (2, 437–448), isolated. | same name |
| `euler_maclaurin_first_order_Icc_complex` (3, 134) | verbatim | different: the case `ℂ` of `euler_maclaurin_first_order_Icc_rclike`; upstream splits real and imaginary parts of `euler_maclaurin_first_order_Icc` | same name (public here) |
| `euler_maclaurin_first_order_Ioc_complex` (3, 182) | verbatim | different: the case `ℂ` of `euler_maclaurin_first_order_Ioc_rclike`; upstream derives it from the closed form | same name (public here) |
| `integral_bernoulliKernel_one_mul_eq_sub_complex` (3, 193) | verbatim | different: the case `j = 1` of the new `integral_bernoulliKernel_mul_eq_sub_complex`; upstream splits real and imaginary parts of `integral_bernoulliKernel_mul_eq_sub (j := 1)`.  Upstream's integrability argument for the complex integrands reappears, for a general kernel, in the new `intervalIntegrable_bernoulliKernel_mul_complex`. | same name (public here) |

How the upstream proofs were ported: `lemma` became `theorem` (the audit only reads `theorem`),
nothing else changed in the ported proofs.  The upstream file opens `scoped Nat` for the
factorial notation; this module writes `Nat.factorial` in full.

### New statements (and new proofs)

| Declaration | Content |
| --- | --- |
| `measurable_bernoulliKernel` | the kernels are measurable |
| `intervalIntegrable_bernoulliKernel_mul_complex` | complex-valued form of `intervalIntegrable_bernoulliKernel_mul` |
| `intervalIntegrable_sawtooth`, `intervalIntegrable_sawtooth_complex` | the sawtooth is integrable on every interval |
| `integral_sawtooth_unit_nat`, `integral_bernoulliKernel_two_unit_nat` | the unit-interval integrals with a natural end point |
| `B1_natCast`, `B1_eq_sawtooth` | `B1` at integers; `B1 = sawtooth` on `[0, ∞)`, the bridge between the two upstream kernels |
| `euler_maclaurin_first_order_Ioc_nat_rclike` | the sawtooth form on `[a, b]`, `0 ≤ a ≤ b`, values in any `RCLike` field, read off `sum_eq_integral_add_integral_deriv` through `B1_eq_sawtooth` |
| `euler_maclaurin_first_order_Ioc_rclike`, `euler_maclaurin_first_order_Icc_rclike` | the same on `[M, N]` with natural end points |
| `hasDerivWithinAt_bernoulliKernel_Ioi` | the `(j + 1)`-th kernel has the `j`-th kernel as a right derivative at every point; with Mathlib's fundamental theorem for right derivatives this is what makes the integration by parts a two-line proof |
| `integral_bernoulliKernel_mul_eq_sub_complex` | complex-valued integration by parts, any `j ≥ 1`, any real end points |
| `integral_bernoulliKernel_two_unit` | the second kernel has zero mean over a unit interval |

Not restated from upstream: `euler_maclaurin_first_order_Ioc_int` (2, 362; arbitrary real end
points, negative ones included) and the private lemmas behind it, the higher-order formulas
`euler_maclaurin_higher_order_Ioc_int`, `_Ioc`, `_Icc` (2, 538–617), and the sections
`HarmonicAsymptotic` and `StirlingLogSum` (2, 621 to the end of the file), which are
applications.  No file outside the module copies uses `euler_maclaurin_first_order_Ioc_int`
(a text scan of `lean/Conjectures` finds it in 15 files, each defining it).

## How this module relates to what was already on main

`scripts/lemma_index.py dupcheck` against `main` at `4f2fd13`: of the 55 public theorems,
10 have a theorem outside the module scoring 0.45 or more; the highest score is 0.60.  None
reaches 0.80.  The hits, all of shape only:

* `integral_sawtooth_unit` 0.60 and `integral_sawtooth_unit_nat` 0.58 against
  `GoldbachCircleToolkit.ContinuousParseval.integral_eChar_int_shift` (a unit-interval integral of
  a character).
* `continuous_periodicBernoulli` 0.55 against `GoldbachCircleToolkit.FejerSpectralEnvelope.continuous_p`
  and `continuous_bernoulliKernel` 0.50 against the same theorem (continuity of another function).
* `sawtooth_abs_le` 0.54 and `bernoulliKernel_two_abs_le` 0.53 against
  `GoldbachCircleToolkit.SelbergSieve.rem_abs_le_one` (an absolute bound for a sieve remainder).
* `intervalIntegrable_sawtooth` 0.52 and `intervalIntegrable_sawtooth_complex` 0.52 against
  `MajorArcGRH.intervalIntegrable_sum` (integrability of a finite sum).
* `bernoulliKernel_bounded` 0.51 against `GoldbachCircleToolkit.PowerSumGrid.nearest_grid_point`.
* `hasDerivAt_bernoulliFun_shift` 0.51 against `TwistedGRH.hasDerivAt_S`.

A text search of the index for `sawtooth`, `bernoulliKernel`, `periodicBernoulli`, `bernoulliFun`
and `Maclaurin` finds nothing on `main`; the one statement mentioning `Int.fract`,
`GoldbachCircleToolkit.NormalisedExp.abs_sin_pi_mul_fract`, is unrelated.  Mathlib at `fc4f59e`
has no Euler–Maclaurin formula and no `sawtooth` or `bernoulliKernel`; what it has is the periodised
Bernoulli polynomials on the circle (`periodizedBernoulli`) and Abel's summation formula
(`sum_mul_eq_sub_sub_integral_mul`), which upstream's `sum_eq_integral_add_integral_deriv` and
therefore this module build on.

## How often upstream re-proves these

A read-only text scan of `lean/Conjectures` in `goldbach-proofs` at `1e0dc60e`, outside `Cuts/`
and the `Refuted*` files, counting the files that have a declaration line `theorem NAME` at the
start of a line (indentation allowed; the script matches the exact name, so variants with a suffix
are not counted): `sum_eq_integral_add_integral_deriv` 19, `integral_deriv_mul_floor_add_one` 19,
`euler_maclaurin_first_order_Ioc_complex` 7, `integral_bernoulliKernel_one_mul_eq_sub_complex` 7;
by the same scan `euler_maclaurin_first_order_Icc` 14, `euler_maclaurin_first_order_Ioc` 14,
`integral_bernoulliKernel_mul_eq_sub` 15, `euler_maclaurin_first_order_Ioc_nat` 15 (each one
more, 15, 15, 16 and 16, if `lemma` declaration lines are counted as well).  The scan matches
names; it is a guide to what recurs, not evidence of correctness.

## Key declarations

| Declaration | Content |
| --- | --- |
| `B1`, `sawtooth`, `periodicBernoulli`, `bernoulliKernel` | the kernels |
| `sum_eq_integral_add_integral_deriv`, `integral_deriv_mul_floor_add_one` | first-order formula with `B1`, nonnegative real end points, `RCLike` values |
| `euler_maclaurin_first_order_Ioc_nat`, `_Ioc`, `_Icc` | first-order formula with the sawtooth, real values |
| `euler_maclaurin_first_order_Icc_complex`, `_Ioc_complex` | the same, complex values |
| `*_rclike` | the general forms behind the last two rows |
| `integral_bernoulliKernel_mul_eq_sub`, `…_complex`, `…_one_…_complex` | integration by parts for the periodised Bernoulli kernels |

## Axioms

Zero external axioms.  Every one of the 55 public theorems and all 4 definitions depend on
`propext`, `Classical.choice` and `Quot.sound` only: the audit of the module, with one
`#print axioms` line per declaration, ends with `55 with standard axioms-or-other, 0 with none,
0 non-standard, 0 missing, sorryAx absent`, and the same run through the delivery pipeline, on
the assembled single file, prints `59/59 axiom lines, 0 non-standard, 0 missing, sorryAx absent`.
No `sorry`, `admit`, `axiom`, `unsafe`,
`native_decide` or `implemented_by` appears in the module or the demo, and neither file sets any
option.

## Numerical evidence, and what it is not

The demo evaluates both sides of three instances on the identity map: `sumEqIntegralDemo` on
`[1, 3]` (`2 + 3` and `-1 / 2 + 3 / 2 + 4 + 0`, both `5`), `eulerMaclaurinIocDemo` on `Ioc 1 3`
(`2 + 3` and `4 + 1 + 0`, both `5`), and `integralBernoulliKernelDemo` on `[1, 2]` (both sides
`1 / 12`, the left one through the fundamental theorem on `(1, 2)` where `sawtooth t = t - 3 / 2`).
Every statement is proved; the numbers are checks of the shapes, not evidence for the theorems.

## Verification

All checks were run on `main` at `4f2fd13` with the four files of this kit added, against the
pinned toolchain (Lean 4.36.0, Mathlib as locked by `lean/lake-manifest.json`).
The module and the demo compile with exit code 0 and no compiler warning; the research desk's word
list finds nothing in either file; `to_delivery_fragment.py` passes (`[PASS] EulerMaclaurinKit.lean`);
through the delivery pipeline (`plan_fragments`, `to_delivery_fragment`, `assemble_module`) the
self-contained file with one `#print axioms` line per declaration compiles once with
`59/59 axiom lines, 0 non-standard, 0 missing, sorryAx absent` and no warning, and
`scripts/verify_full_mathlib.py` on that file ends
`PASS! Axioms verified for GoldbachCircleToolkit.EulerMaclaurin.sum_eq_integral_add_integral_deriv`.
The commands and exit codes of the repository checks (guard, catalog, links, unit tests, and the
pull-request gate run locally) are in the pull request.

## Generation and review

Generated with GLM-5.4 inside DeepSeek Harness.  Review level: I compared every row of the first
table with the upstream files (open at the line numbers quoted), compiled the module and the demo
with every warning removed rather than filtered, read the axiom line of every public theorem in
the audit, and ran the delivery-pipeline audit on the assembled single file.
