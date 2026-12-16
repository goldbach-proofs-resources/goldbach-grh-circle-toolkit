# CoprimeExponentialSumKit — attribution

## Nature of the contribution

**Adapted.**  Six statements and most of their proofs are taken from the upstream repository;
the version of the Möbius divisor sum over an arbitrary commutative ring, the sum form of the
reindexing, the exponent bridge as a named theorem and the prime case are new.

Source: `lean/Conjectures/Goldbach/Cert15.lean` in `CGandGameEngineLearner/goldbach-proofs` at
commit `1e0dc60e`, namespace `Conjectures.Goldbach`, lines 8–155.  That file carries no licence
notice of its own: its header is the single line `import Mathlib`.  The repository's `LICENSE`
is the Apache License, Version 2.0, the same licence as this one, and that is the notice that
applies; I reproduce no file-level notice because the file has none.

The same five declarations appear, as private theorems with identical proofs, in
`lean/Conjectures/Goldbach/Cert119.lean` at the same commit, lines 19–167.  The header of that
file says, verbatim:

> SPDX-License-Identifier: Apache-2.0
>
> The five general Ramanujan-sum lemmas are by zhiyuan338, originally in Goldbach PR #476
> under the Apache License, Version 2.0 (repository LICENSE).
> Source: historical Goldbach proof revision fc0eaa440f6e25384268e2d5bfa341858b2d867f, L_goldbach_cert_9.lean
> The original was accepted in authoritative run 45534093631. Here 26day made the general
> lemmas private and replaced the modulus-9 specialization with the computation for
> 119 = 7 * 17 and normalization by 96.

I read the two files at the commit above.  I did not open the historical revision or the pull
request that this header names, so I cannot say what notice they carry, and I reproduce the
notice that the second file carries.

| Upstream declaration | What was taken | Here |
| --- | --- | --- |
| `LGoldbachCertMobiusDivisorSum` (`Cert15.lean`, line 8) | statement over `ℂ` and proof; the statement is generalised to any commutative ring | `sum_moebius_divisors` |
| `hind`, a local step of `LGoldbachCertUnitSum` | statement and proof, made a theorem | `coprime_indicator_eq_sum_moebius_dvd` |
| `hterm`, a local step of `LGoldbachCertGeomSum` | statement and proof, made a theorem | `exp_two_pi_phase_eq_pow` |
| `LGoldbachCertGeomSum` (line 16) | statement and proof | `geom_sum_coprime_eq_ite` |
| `LGoldbachCertMultiples` (line 36) | statement and proof | `range_filter_dvd_eq_image_range_mul` |
| `LGoldbachCertDivisorSlice` (line 54) | statement; proof, with the reindexing of the sum and the exponent bridge factored out | `divisor_slice_eq_ite` |
| `LGoldbachCertUnitSum` (line 80) | statement and proof, with the Möbius indicator factored out | `ramanujan_sum_coprime_eq_moebius` |
| `primeRamanujanSum` (`Cert101.lean`, line 13) | statement; different proof | `ramanujan_sum_prime_eq_neg_one` |
| `sum_moebius_divisors` (`AlpogeRouteRatiosDirectParityCoprimeProjection.lean`, line 7) | the statement over `ℝ` with hypothesis `1 ≤ M`; it is an instance of the general version | `sum_moebius_divisors` |

How the proofs differ from upstream's:

* `sum_moebius_divisors` is the three-line proof of `LGoldbachCertMobiusDivisorSum` (the
  identity `μ * ζ = 1` of `ArithmeticFunction` read at `n`) with `ℂ` replaced by an arbitrary
  commutative ring.  The upstream `sum_moebius_divisors` over `ℝ` proves the `ℤ` version first
  and casts; here the cast is never needed.
* `divisor_slice_eq_ite` and `ramanujan_sum_coprime_eq_moebius` are the upstream proofs with
  two steps named: the reindexing of the sum (`sum_range_filter_dvd`, which upstream inlines
  through `Finset.sum_image`) and the coprimality indicator (`coprime_indicator_eq_sum_moebius_dvd`,
  which upstream keeps as a local `have`).
* `ramanujan_sum_prime_eq_neg_one` is `ramanujan_sum_coprime_eq_moebius` and
  `ArithmeticFunction.moebius_apply_prime`.  Upstream proves it independently, by erasing `0`
  from `range p` and summing the geometric series.

Statements that are new, with proofs that are not upstream's:

| Declaration | Statement | Proof |
| --- | --- | --- |
| `sum_moebius_divisors` | the Möbius divisor sum over any commutative ring | `ArithmeticFunction.coe_moebius_mul_coe_zeta`, `ArithmeticFunction.coe_mul_zeta_apply`, `ArithmeticFunction.one_apply` |
| `sum_range_filter_dvd` | the sum over the multiples of `d` below `q`, for any function into an additive commutative monoid, as a sum over `range (q / d)` | `range_filter_dvd_eq_image_range_mul` and `Finset.sum_image` |

Not restated.  The upstream primitive-root route to the same Ramanujan identity
(`sumPrimitive`, `gb_sum_prim`, then `ramanujan` or `kluyver`) is on `main` as
`GoldbachCircleToolkit.PrimitiveRootsSum.sum_primitiveRoots_eq_moebius`; the module proves the
identity once, along the Möbius route.

## How this module relates to what was already on main

I ran `scripts/lemma_index.py dupcheck` against `main` at `4f2fd13`.  Of the seven public
theorems, four have a theorem on `main` scoring 0.45 or more outside their module; none reaches
0.80.

The two private lemmas are another matter, and that is why they are private:
`sum_moebius_divisors` scores 0.94 against `GoldbachCircleToolkit.Kuznetsov.Ramanujan.sum_moebius_divisors`
(over `ℂ`) and 0.89 against `GoldbachCircleToolkit.SelbergSieve.sum_moebius_divisors_eq_ite`
(over `ℝ`), and `coprime_indicator_eq_sum_moebius_dvd` 0.90 against
`GoldbachCircleToolkit.SelbergSieve.coprime_indicator` and 0.87 against
`GoldbachCircleToolkit.Kuznetsov.Ramanujan.sum_moebius_indicator`.  The existing forms are the
cases `R = ℂ` and `R = ℝ` of the first lemma; both live in heavier modules
(`KuznetsovHeckeAbstractKit`, `SelbergSieveKit`) that an upstream file cannot afford to export.
A first draft published the two lemmas; in review they were made private, so that the module
does not publish a second name for an identity that is on `main`, and the module header names
the existing forms.  They remain the two steps of the proof of the Ramanujan sum.

* `sum_range_filter_dvd` (0.89 against `TwistedGRHResidue.aux_sum_filter_dvd_range`, which is
  the same identity over `ℂ` in `lean/TwistedPrimeSumGRH/`).  That module is in the conditional
  tier and cannot be used from this one; the docstring names it and
  `GoldbachCircleToolkit.SelbergApp.sum_multiples_divisors` (the analogue for `Finset.divisors`).
* Below 0.80: `range_filter_dvd_eq_image_range_mul` (0.77 against
  `GoldbachCircleToolkit.SelbergSieve.divisors_filter_dvd_image`, a statement about
  `Finset.divisors` rather than `Finset.range`),
  `ramanujan_sum_coprime_eq_moebius` (0.58 against
  `GoldbachCircleToolkit.CoprimeRamanujan.ramanujanSum_coprime_eq_moebius`, which states the
  identity at an integer frequency with the exponent written in `ℂ`; the upstream form has a
  natural frequency and the exponent computed in `ℝ`, and is the one the certificates restate),
  `geom_sum_coprime_eq_ite` (0.52 against `SelbergSieve.sum_moebius_divisors_eq_ite`, a
  different identity; the related ones are `GoldbachCircleToolkit.CoprimeRamanujan.sum_exp_mod_eq`
  and `GoldbachCircleToolkit.Kuznetsov.Ramanujan.sum_E_range_mul`, which evaluate the full
  geometric sum at an integer frequency and are named in the docstring).

The character lemmas that were candidates for this module (a nonprincipal character sums to
zero over one period, the norm bound for its partial sums, the prime-power value of the
associated arithmetic function, nonnegativity of a convolution, and the three identities
between `LSeries` and `DirichletCharacter.LFunction`) are already on `main` in the same form:
`GoldbachCircleToolkit.RegularizedLSeriesMellin.dirichletCharacter_sum_range_eq_zero`,
`GoldbachCircleToolkit.RegularizedLSeriesMellin.norm_dirichletCharacter_sum_Icc_le` (with the
bound `q`, better than the upstream `q + 1`), and
`GoldbachCircleToolkit.DirichletCharacterArithmetic.primePower_character`,
`.arithmetic_convolution_nonneg`, `.arithmetic_convolution_re_nonneg`,
`.LSeries_character_summable`, `.LSeries_character_eq`, `.LSeries_zeta_complex_eq` and
`.LSeries_zetaMul_eq`.  They are not restated here, which is why the module holds exponential
sums only.

## How often upstream re-proves these

A read-only text scan of `lean/Conjectures` in `goldbach-proofs` at `1e0dc60e`, outside
`Cuts/` and the `Refuted*` files, counting the files that have a declaration line `theorem NAME`
or `lemma NAME` at the start of a line (indentation allowed, `private` allowed, the name
followed by a separator or the end of the line):
`sum_moebius_divisors` 65, `ramanujan` 27, `kluyver` 16, `LGoldbachCertMobiusDivisorSum` 16,
`LGoldbachCertGeomSum` 16, `LGoldbachCertMultiples` 16, `LGoldbachCertDivisorSlice` 16,
`LGoldbachCertUnitSum` 16, `gb_sum_cop` 13, `primeRamanujanSum` 13; the primitive-root lemmas
behind them, `sumPrimitive` 46 and `gb_sum_prim` 13.  The scan matches names; it is a guide to
what recurs, not evidence of correctness.  The exponent bridge and the coprimality indicator are
not declaration lines upstream, so the scan does not count them; they occur as local steps of
the sixteen files above.

## Key declarations

| Declaration | Content |
| --- | --- |
| `sum_moebius_divisors` (private) | `∑ d ∣ n, μ d = [n = 1]` over any commutative ring |
| `coprime_indicator_eq_sum_moebius_dvd` (private) | `[gcd(b, q) = 1] = ∑ d ∣ q, [d ∣ b] μ d` |
| `exp_two_pi_phase_eq_pow` | `exp (2πi a k / m)` as the `k`-th power of the `a`-th power of `exp (2πi / m)` |
| `geom_sum_coprime_eq_ite` | one period of a coprime phase: `1` if `m = 1`, else `0` |
| `range_filter_dvd_eq_image_range_mul`, `sum_range_filter_dvd` | the multiples of `d` below `q` reindexed by `range (q / d)` |
| `divisor_slice_eq_ite` | the exponential sum over the multiples of `d`: `1` if `d = q`, else `0` |
| `ramanujan_sum_coprime_eq_moebius` | `c_q(a) = μ q` for `(a, q) = 1`, in the upstream form |
| `ramanujan_sum_prime_eq_neg_one` | `c_p(a) = -1` for `p` prime and `(a, p) = 1` |

## Axioms

Zero external axioms.  All seven public theorems and the two private lemmas depend on `propext`, `Classical.choice` and
`Quot.sound`, and on nothing else.  No `sorry`, `admit`, `axiom`, `unsafe`, `native_decide` or
`implemented_by` appears in the module or the demo, and neither file sets any option.

## Numerical evidence, and what it is not

None is offered and none is needed: every statement is proved.  The demo reads the theorems on
small moduli: `μ 15 = 1` and `c₁₅(a) = 1` at a coprime frequency, `c₇(a) = -1`, one period of
`exp (2πi · 2k / 5)` adds up to `0`, the multiples of `3` below `15` are `0, 3, 6, 9, 12`, and
the divisor slice at `d = 15` is `1`.  The finite statements are closed by `decide` and
`norm_num`; the ones with a variable frequency are the kit's theorems read at the modulus.  It
does not enumerate anything larger.

## Verification

All checks were run on the final files against the pinned `Lean` 4.36.0 and `Mathlib`; the
commands and exit codes are in the pull request.

## Generation and review

Generated with GLM-5.4 inside DeepSeek Harness.  Review level: I compared every row of the
first table with the upstream files at the commit named above, compiled the module and the
demo with every warning removed rather than filtered, read the `#print axioms` line of each of
the nine declarations (seven public, two private), and read the statements of every theorem that `dupcheck` paired with
one of mine.
