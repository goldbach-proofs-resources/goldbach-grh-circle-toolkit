# PrimeFactorBoundsKit — attribution

## Nature of the contribution

**Adapted.**  All five public statements, and the one private step, are the statements of
upstream task files; no statement is new.  Two proofs are upstream's, changed only in tactic
details; one follows the upstream idea with other library lemmas; two follow the upstream proof
structure with changes; one proof is rewritten (see the table).  No file was ported wholesale, and
no definition comes from upstream.

Source: `CGandGameEngineLearner/goldbach-proofs` at commit
`1e0dc60e5bc64dbdfb38f1774c72b0ea4f41ada8`.  Every file involved lies under `lean/Conjectures/`,
outside `Cuts/`, and is not a `Refuted*` file.  The repository's root `LICENSE` is the Apache
License 2.0.  I read only that repository: the earlier sources named by those file headers
(`openai/math`, `PrimeNumberTheoremAnd`, `erdos-straus-lean` and others) I did not open.

## Declaration by declaration

| Upstream declaration | Upstream location (under `lean/Conjectures/`) | Taken | Here | How the proof differs from upstream's |
| --- | --- | --- | --- | --- |
| `two_pow_card_le (d) (hd : d ≠ 0) : 2 ^ d.primeFactors.card ≤ d` | `Goldbach/KcOmegaSatheShift/Prop118TypeIAux.lean:95`; the same statement and proof also in `Goldbach/KcShiftCor82ManyShiftsIntervals/P072.lean:81` | statement and proof | `two_pow_card_le` | Same three-step `calc`; only the name `Finset.prod_le_prod'`, deprecated in this version of the standard library, is replaced by `Finset.prod_le_prod` |
| `nat_log2_le_two_log {X} (hX : 1 ≤ X) : (Nat.log 2 X : ℝ) ≤ 2 * Real.log X` | `Goldbach/AgfRealQrealTwentyoneMitsuiTpTernaryTheorem/Q21MinorTypeI.lean:22` | statement | `nat_log2_le_two_log` (**private**) | Same idea: `Nat.pow_log_le_self`, `Real.log_le_log`, `Real.log_pow`, then `log 2 ≥ 1 / 2`.  Upstream proves `1 / 2 < log 2` from `Real.exp_bound` and closes with `nlinarith`; here `1 / 2 ≤ log 2` comes from the library's `Real.log_two_gt_d9`, and the proof closes with `mul_le_mul_of_nonneg_left` and `linarith` |
| `log2_le_four_log (n) (hn : 2 ≤ n) : (Nat.log 2 (n + 2) : ℝ) ≤ 4 * Real.log n` | `Goldbach/B13BilateralVaughanReduction.lean:5579` | statement | `log2_le_four_log` | **Proof rewritten.**  Upstream starts from `Real.natLog_le_logb` and compares directly; here the bound follows from the private `nat_log2_le_two_log` applied at `n + 2`, followed by `n + 2 ≤ n ^ 2` (that step's `nlinarith [mul_nonneg …]` is upstream's) |
| `sum_log_primeFactors_le (q) : ∑ p ∈ q.primeFactors, Real.log p ≤ Real.log q` | `EmberEdisonNumberTheory/OaiJacobsthalMain/Jacobsthal/Siegel/SumLogPrimeFactors.lean:28` | statement and proof | `sum_log_primeFactors_le` | Same: `simp` for `q = 0`, then `Real.log_prod`, `Real.log_le_log`, `Finset.prod_pos`, `Nat.le_of_dvd`, `Nat.prod_primeFactors_dvd` |
| `weighted_harmonic (y) (hy : 1 ≤ y) : (∑ p ∈ y.primesLE, Real.log p / p) ≤ 2 * Real.log y` | `Goldbach/BinaryShiftShortMixedEnergy.lean:2876` | statement | `weighted_harmonic` | Same structure: count the multiples in `1, …, y` of each `p ≤ y` (`Nat.Ioc_filter_dvd_card_eq_div`), interchange the order of summation, bound each row by the logarithm of its integer (upstream uses the same file's `prime_log_mass`, here `sum_log_primeFactors_le`), and compare term by term through `y ≤ 2 * (y / p) * p`.  Changes: no local definition `T`; the row bound is a separate `hrow`; `y ≤ 2 * (y / p) * p` is proved with `Nat.mul_le_mul` and `linarith` (upstream: `omega`); the row sum is evaluated by `simp [Nat.card_Ioc]` |
| `divisors_card_le_two_sqrt (q) (hq : 1 ≤ q) : (q.divisors.card : ℝ) ≤ 2 * Real.sqrt q` | `Goldbach/ChowlaReflectedTypeICancellation.lean:1261` (a `private lemma` upstream) | statement | `divisors_card_le_two_sqrt` | Adapted from that file's proof: the divisors are split at `√q`, the large ones are the image of `q / e` for `e ≤ √q`, then `Finset.card_union_le`, `Finset.card_image_le`, `Nat.card_Icc`, `Real.le_sqrt`, `Nat.sqrt_le`.  Change: no `set`; `q.sqrt` is written out |

In the six statements upstream writes `Real.log p`, `Real.log q`, `Real.log n`, relying on the
coercion of naturals into reals; this module writes `(p : ℝ)`, `(q : ℝ)`, `(n : ℝ)`.  The
statements are the same up to definitional equality.

**What I checked, and how far.**  Each statement in the first column is the one I read at the line
named for it in the second column, and for that one occurrence I read the whole proof.  For the
other occurrences of the same names (counted in the next section) I only saw, through a text
search, the declaration line and the first two or three lines of the statement; I did not open
them to compare proofs, except for `weighted_harmonic`, where I also opened
`Goldbach/Iwaniec1972PrimesSumTwoSquaresPlusOne/Selberg.lean:1381`,
`Goldbach/ThinPrimeReservoir.lean:16598` and
`Conjectures/TwinPrimes/WindowContaminationSquareRoot.lean:2315`, whose statements are the same
as in the table.  Two upstream declarations named `two_pow_card_le` have different statements
(`ConductorLeftEdge.lean:20`, `(2 : ℝ) ^ ω m ≤ 2 * m ^ (1 / 2 : ℝ)`, and
`AlpogeAquilaIntegratedHingeHighRankTail.lean:101`) and were not taken.

**Why `nat_log2_le_two_log` is private.**  The same statement is public as
`GoldbachCircleToolkit.RealProdSumBasic.nat_log_two_le` (pull request #771), which is not yet on
`main`; the duplicate check cannot see it until that pull request is merged.  The copy here is
kept only because the proof of `log2_le_four_log` uses it.

## Licence notices carried by the upstream files (verbatim)

Header of `Goldbach/KcShiftCor82ManyShiftsIntervals/P072.lean` (one source of `two_pow_card_le`):

> Original component Conjectures.Goldbach.KcOmegaSatheTarget.TypeIAux.
> Source SHA256 86a4e4fb864703e0864fdf0f237af9945c22a5be0353bd24033575de26ab96d7; Git blob 175cfd7d338d8b1d7415ab271d861981e51689f4.
> Original notices remain below; full upstream license accompanies provenance.

Header of `Goldbach/KcOmegaSatheShift/Prop118TypeIAux.lean` (the other source of `two_pow_card_le`):
only a doc comment describing the contents of the module; **no licence notice**.

Header of `Goldbach/AgfRealQrealTwentyoneMitsuiTpTernaryTheorem/Q21MinorTypeI.lean` (`nat_log2_le_two_log`):

> Apache-2.0. Adapted for the totally positive ternary theorem in discriminant 21.
> Adapted from jiazhenz026, goldbach-proofs, AntZsqrt3RademacherMitsuiTernary,
> revision b14ada53228d59e2661e74f85d35b9da774ed4db.
> Adapted from zc635, goldbach-proofs, AntQgold5RademacherMitsuiObstructionFreeTernary,
> revision af7eef3704114b0076e335a928102ff6200cab17.

Header of `Goldbach/B13BilateralVaughanReduction.lean` (`log2_le_four_log`):

> Part of the circle-method framework is adapted from goldbach-proofs #2489
> (xuanyou-li, 653f53ba55eea5e3ce3bd067ece0d7e30e37cba2) and #2468
> (3d9be84b446f4e30f46b52e1c83dc7e49e4535d9). The latter draws on
> openai/math GeometricCharacterBound (3344da59991ed94f9ba711217b29c1d760badfa6).
> Some arithmetic and character estimates draw on kimihiro64/bombieri-vinogradov
> (7a1748306e026825ed6a5555516cc2f28989b2ac). These sources are under Apache-2.0.

The doc comment on `log2_le_four_log` in the same file:

> The logarithm comparison adapts the corresponding estimate in
> goldbach-proofs PR #2468, revision 3d9be84b446f4e30f46b52e1c83dc7e49e4535d9 (Apache-2.0).

Header of `Goldbach/BinaryShiftShortMixedEnergy.lean` (`weighted_harmonic`):

> Weighted prime sum from the Goldbach project, revision 5a7853e, adapted there from
> PrimeNumberTheoremAnd, IEANTN/Mertens.lean, c39a751132c88b6e8080b74c74023fd95b3d8be0 (Apache-2.0).
> The reciprocal sum and prime product arguments are excerpted from Sushaan Kandukoori,
> erdos-straus-lean, revision f6c99eaaca6ec7a7226a7a16bef1cd2b09e36660 (Apache-2.0).

That notice refers to other lemmas in the same file.  The doc comment on `weighted_harmonic`
itself reads only “An elementary upper bound for the weighted prime harmonic sum via counting
multiples”, and its proof uses nothing from `Mertens.lean`.

Header of `EmberEdisonNumberTheory/OaiJacobsthalMain/Jacobsthal/Siegel/SumLogPrimeFactors.lean`
(`sum_log_primeFactors_le`):

> SPDX-License-Identifier: Apache-2.0
> Adapted from openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
> https://github.com/openai/math
> Source OAI.NumberTheory.Jacobsthal.Siegel.SumLogPrimeFactors

Header of `Goldbach/ChowlaReflectedTypeICancellation.lean` (`divisors_card_le_two_sqrt`): only
`import` lines and a namespace declaration, **no licence notice**; the same holds for the other
source of that statement, `Goldbach/Estermann1931Mirsky1949SquarefreeQuadraticAndShiftedPrimes/Estermann1931.lean`.
For that declaration the only licence I can rely on is the repository's root Apache-2.0 `LICENSE`.

All of these notices are reproduced in the doc comment at the top of the module.

## How this module relates to what is already on main

`scripts/lemma_index.py dupcheck` was run against `main` at `cf8654a` before delivery.  Of the
five public theorems, each has a theorem on `main` scoring 0.45 or more outside this module, and
the highest score is 0.82.  I read every one of those existing statements; none of them is a
restatement of a theorem here.  The closest pairs are named in the docstrings:

* `log2_le_four_log` scores 0.82 against `GoldbachCircleToolkit.ChebyshevKernelSieve.log_le_tangent`.
  That theorem is the tangent bound `log n ≤ log mid + (n - mid) / mid` for the real logarithm
  and does not involve `Nat.log`; the two statements do not imply one another.  Upstream re-proves
  `log2_le_four_log` in eleven files; it is the comparison `Nat.log 2 X ≤ 2 * log X` (the private
  step, public in pull request #771) shifted to `n + 2` and composed with `log (n + 2) ≤ 2 * log n`
  for `2 ≤ n`.  `TwistedGRHResidue.log_ge_18` (0.79) compares real logarithms only.
* `two_pow_card_le` scores 0.68 against `GoldbachCircleToolkit.DIZeroFrequencyEps.two_pow_card_primeFactors_le_rpow_of_threshold`
  (0.57 against `…exists_two_pow_card_primeFactors_le_rpow`).  Those bound `(2 : ℝ) ^ ω n` by
  `2 ^ (y + 1) * n ^ ε`; I read that proof: it splits the prime factors of `n` at a threshold `y`.
  The theorem here is the exact inequality `2 ^ ω d ≤ d` over the naturals, proved from the fact
  that the product of the prime factors divides `d`; neither implies the other.  With
  `GoldbachCircleToolkit.SelbergApp.card_divisors_of_squarefree` it gives `d(M) ≤ M` for
  squarefree `M`.
* `sum_log_primeFactors_le` scores 0.59 against `TwistedGRHResidue.card_primeFactors_le`
  (`ω q ≤ log q / log 2`): the same subject, a different statement (the sum of the logarithms of
  the prime factors, not their number).  That theorem lives in the conditional module
  `TwistedPrimeSumGRH.TwistedPrimeSumGRH`, which this module does not use.
* `divisors_card_le_two_sqrt` scores 0.58 against `GoldbachCircleToolkit.IntervalMultiplicativeEnergy.card_divisors_mul_le`;
  `GoldbachCircleToolkit.divisor_card_le_rpow` (`d(n) ≤ C * n ^ ε`) is another upper bound for
  the divisor function on `main`.  Neither gives the square-root bound.
* `weighted_harmonic` scores 0.50 against `GoldbachCircleToolkit.harmonic_sum_le_one_add_log`;
  only the shape of the sum is similar.  `main` has no bound for the prime sum with the weight
  `log p / p`.

Two theorems in pull requests that are not yet on `main` are also close to this module, and the
duplicate check cannot see them:

* `GoldbachCircleToolkit.RealProdSumBasic.nat_log_two_le` (pull request #771) is the same
  statement as `nat_log2_le_two_log`; for that reason the theorem here is private.
* `GoldbachCircleToolkit.MertensElementary.sum_log_prime_div_le` (pull request #767) bounds the
  prime sum `∑_{p ≤ x} log p / p` by `log x + log 4 + 4`, through Chebyshev's bound on `ψ`.
  `weighted_harmonic` bounds the same sum by `2 * log y`, with a smaller constant and a proof
  that counts multiples only; the two can coexist.

Upstream declarations with the same purpose that are **not** in this module, because `main`
already has an equivalent or stronger result: `primeFactors_card_le_two_log` (`ω N ≤ 2 * log N`,
18 upstream files) is covered with a better constant by `TwistedGRHResidue.card_primeFactors_le`;
`primeFactors_card_le_log2` (the natural-number form `ω W ≤ Nat.log 2 W`, 10 files) scores 0.88
against that theorem and is `two_pow_card_le` followed by `Nat.le_log_of_pow_le`;
`card_divisors_le_rpow` (30 files) is `GoldbachCircleToolkit.divisor_card_le_rpow`;
`card_divisors_mul_le` (18 files) is `GoldbachCircleToolkit.IntervalMultiplicativeEnergy.card_divisors_mul_le`;
`nat_le_card_divisors_mul_totient` (8 files) is `GoldbachCircleToolkit.TotientReciprocalSum.le_divisorCount_mul_totient`;
`sum_divisors_card_le` (7 files) is `GoldbachCircleToolkit.IntervalMultiplicativeEnergy.sum_card_divisors_le`;
`harmonic_sum_le_log_add_one` (13 files) is `GoldbachCircleToolkit.harmonic_sum_le_one_add_log`
and the library's `harmonic_le_one_add_log`; `primeFactors_prod_primes` and
`primeFactors_prod_eq_self` are the library's `Nat.primeFactors_prod`.

## How often upstream re-proves these

A read-only text scan of `lean/Conjectures` in `goldbach-proofs` at `1e0dc60e`, outside `Cuts/`
and the `Refuted*` files, counting the files that have a declaration line `theorem NAME` or
`lemma NAME` at the start of a line (indentation allowed, `private` allowed, the name followed by
a separator or the end of the line; both `theorem` and `lemma` count; the scan matches the exact
name, so variants with a suffix are not counted):
`two_pow_card_le` 6 (four of them with the statement of the table), `nat_log2_le_two_log` 6,
`natLog_two` 6 (the same statement under another name), `log2_le_four_log` 11,
`sum_log_primeFactors_le` 7, `weighted_harmonic` 16, `divisors_card_le_two_sqrt` 6.  The
declarations not taken up: `primeFactors_card_le_two_log` 18, `primeFactors_card_le_log2` 10,
`card_divisors_le_rpow` 30, `card_divisors_mul_le` 18, `nat_le_card_divisors_mul_totient` 8,
`sum_divisors_card_le` 7, `harmonic_sum_le_log_add_one` 13.  The scan matches names; it is a
guide to what recurs, not evidence of correctness.

## Axioms

The five public theorems depend on `propext`, `Classical.choice` and `Quot.sound` only, as the
`#print axioms` line of each shows.  The private `nat_log2_le_two_log` cannot be named from
outside the module; it is used by `log2_le_four_log`, so its axiom set is contained in that of
the latter.  No other axiom and no `sorry`.  Neither the module nor the demo contains `axiom`,
`admit`, `native_decide` or `set_option`, and no option is set.

## Numerical evidence, and what it is not

The demo takes one small integer for each of the five public bounds: the primes up to `10` are
`2, 3, 5, 7`; the prime factors of `30` are `2, 3, 5`; `12` has `6` divisors; `Nat.log 2 9 = 3`.
These are checked with `decide` and the library's lemmas on prime factors, and each bound is then
applied to those integers.  The real side (the values of the logarithms) is not checked
numerically, and need not be: every statement is proved.

## Verification

All checks were run on the final files, with the four files of this kit added, against the pinned
compiler version and the locked standard library.  The commands and exit codes are in the pull
request body.

## Generation and review

Generated with GLM-5.4 inside DeepSeek Harness.  Review level: I compared every row of the first
table with the upstream file at the line named for it and read the six source proofs in full;
the module and the demo compile with every warning removed rather than filtered; I read the
`#print axioms` line of each declaration; I read the statement of every existing theorem that the
duplicate check reported at 0.45 or more.  Not checked: whether the proofs at the other upstream
occurrences of the same names agree with the source file; the licence and copyright lines of the
earlier sources named in the upstream file headers.
