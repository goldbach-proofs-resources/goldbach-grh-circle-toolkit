# MertensElementaryKit — attribution

## Nature of the contribution

**Adapted.**  The statements and the proofs are taken from the upstream repository.  What is
new is the packaging: the error terms `E₁Λ` and `E₁p`, which upstream introduces as
abbreviations, are inlined into the statements, so that the three bounds on `∑ Λ d / d` and the
three on `∑ log p / p` are stated directly; and the proofs that upstream closes with `grind`
through the abbreviations close here with a `calc` chain and `linarith`.

Source: `lean/Conjectures/EmberEdisonNumberTheory/OaiDickmanMertensInputs/PrimeNumberTheoremAnd/Erdos970/MertensClassical.lean`
in `CGandGameEngineLearner/goldbach-proofs`, lines 287–826 at commit `1e0dc60e`, in the
namespace `Erdos970.Mertens`.  The file header says, verbatim:

> Adapted from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/c39a751132c88b6e8080b74c74023fd95b3d8be0/PrimeNumberTheoremAnd/Erdos970/MertensClassical.lean
> Apache License 2.0.

The upstream repository is Apache-2.0, the same licence as this one.  I read only the
`goldbach-proofs` file: I did not open `PrimeNumberTheoremAnd`, so I cannot say whether that
repository carries a copyright line of its own, and I reproduce the notice that `goldbach-proofs`
carries.

| Upstream declaration | Line | What was taken | Here |
| --- | --- | --- | --- |
| `sum_Ioc_one_eq_sum_Ioc_zero` | 292 | statement and proof | private `sum_Ioc_one_eq_sum_Ioc_zero` |
| `integral_log_le` | 327 | statement and proof | `integral_log_le` |
| `sum_log_eq_sum_mangoldt` | 374 | statement and proof | `sum_log_eq_sum_mangoldt` |
| `E₁Λ.ge` | 384 | statement with `E₁Λ` inlined; the same chain, closed by `le_of_mul_le_mul_left` instead of `linarith` | `sum_mangoldt_div_ge` |
| `E₁Λ.le` | 400 | statement with `E₁Λ` inlined; the same chain, closed by `le_of_mul_le_mul_left` | `sum_mangoldt_div_le` |
| `sum_mangoldt_div_eq_log` | 421 | statement; proof by `linarith` from the two one-sided bounds instead of `grind` | `sum_mangoldt_div_eq_log` |
| `E₁p.le_E₁Λ` | 447 | statement with `E₁Λ` and `E₁p` inlined; proof | `sum_log_prime_div_le_vonMangoldt` |
| `E₁p.le` | 456 | statement with `E₁p` inlined; proof | `sum_log_prime_div_le` |
| `E₁` | 460 | the definition, as a `def` instead of an `abbrev` | `E₁` |
| `E₁.summand_nonneg` | 462 | statement and proof | `E₁_summand_nonneg` |
| `E₁.summable` | 469 | statement and proof | `E₁_summable` |
| `antitoneOn_log_div_sq` | 493 | statement and proof | private `antitoneOn_log_div_sq` |
| `log_div_sq_nonneg` | 514 | statement and proof | private `log_div_sq_nonneg` |
| `log_div_sq_is_deriv` | 518 | statement and proof | private `log_div_sq_is_deriv` |
| `tendsto_antideriv_log_div_sq` | 531 | statement and proof | private `tendsto_antideriv_log_div_sq` |
| `integrableOn_log_div_sq` | 541 | statement and proof | private `integrableOn_log_div_sq` |
| `integral_log_div_sq` | 545 | statement and proof | private `integral_log_div_sq` |
| `summable_log_div_sq` | 550 | statement and proof | private `summable_log_div_sq` |
| `sum_log_div_sq_le` | 560 | statement and proof | private `sum_log_div_sq_le` |
| `E₁.le` | 574 | statement and proof | `E₁_le` |
| `E₁.nonneg` | 600 | statement and proof | `E₁_nonneg` |
| `E₁Λ.le_E₁p_add_E₁` | 603 | statement with `E₁Λ` and `E₁p` inlined; proof | `sum_mangoldt_div_le_sum_log_prime_div_add_E₁` |
| `E₁p.ge` | 646 | statement with `E₁p` inlined; proof | `sum_log_prime_div_ge` |
| `sum_log_prime_div_eq_log` | 650 | statement; proof by `linarith` from `E₁_le` and the lower bound instead of `grind` | `sum_log_prime_div_eq_log` |
| `sum_Ioc_one_eq_sum_Icc_zero` | 674 | statement and proof | private `sum_Ioc_one_eq_sum_Icc_zero` |
| `sum_div_log_eq` | 679 | statement and proof | `sum_div_log_eq` |
| `integrable_const_div_mul_log_sq` | 719 | statement and proof | `integrable_const_div_mul_log_sq` |
| `deriv_log_log` | 758 | statement and proof | `deriv_log_log` |
| `integral_one_div_mul_log` | 763 | statement and proof | `integral_one_div_mul_log` |
| `integ_div_mul_log_sq` | 816 | statement and proof | `integ_div_mul_log_sq` |

How the proofs differ from upstream's:

* `sum_mangoldt_div_ge` and `sum_mangoldt_div_le`: upstream states them as bounds on the
  abbreviation `E₁Λ x = ∑ Λ d / d - log x`, multiplies by `x` inside a `suffices`, and hands the
  cancellation of `x` to `linarith`.  Here the chain `x * (log x - 2) ≤ x * ∑ Λ d / d` (resp.
  `x * ∑ Λ d / d ≤ x * (log x + log 4 + 4)`) is the `calc`, and `le_of_mul_le_mul_left` removes the
  factor.  The two algebraic steps `∑ Λ d * (x / d) = x * ∑ Λ d / d` are closed by
  `Finset.sum_congr rfl fun d _ => ring` instead of `ring_nf`.
* `sum_mangoldt_div_eq_log` and `sum_log_prime_div_eq_log`: `rw [abs_le']` then `linarith` with the
  two one-sided bounds (and, for the prime version, `E₁_le`, `log 4 = 2 * log 2` and
  `0 < log 2`) in place of upstream's `grind`.
* Everywhere else the proof is upstream's, with the dotted names `E₁.summable` etc. replaced by
  the underscored names and the statements written with `Real.log` in full.

Upstream declarations of the same file that are not restated:

* `sum_log_le`, `sum_log_ge` and `sum_log_eq_log_factorial`: the standard library already has
  them, as `Real.sum_log_le'`, `Real.le_sum_log'` (and the sharper `Real.sum_log_le`,
  `Real.le_sum_log`) and `Real.sum_log_eq_log_factorial`; the module uses those directly.
* `E₁Λ` and `E₁p`: inlined, see above.
* `E₁Λ.bounded'`, `E₁Λ.bounded`, `sum_mangoldt_div_eq_log'`, `E₁p.bounded`,
  `sum_log_prime_div_eq_log'`, `sum_log_prime_div_eq_log''`: the asymptotic readings of the
  explicit bounds as `O(1)`, `~`; not included.
* `sum_log_eq` (an Euler–Maclaurin formula), and the whole second-order part of the file (`γ`,
  `E₂Λ`, `E₂Λ.eq`, `E₂Λ.abs_le`, `E₂Λ.bound`, `M`, `E₂p`, `E₃`): not included.

## How this module relates to what was already on main

I ran `scripts/lemma_index.py dupcheck` against `main` at `4f2fd13` before opening the pull
request.  Of the nineteen public theorems, eleven have a theorem on `main` scoring 0.45 or more
outside their module, and the highest score is 0.61.  None reaches 0.80.  I read each of those
pairs; none is a restatement:

* `TwistedGRHResidue.vonMangoldt_sum_le`, `MontgomeryPairCorrelation.vonMangoldt_l1_sum_le`,
  `GoldbachCircleToolkit.sum_even_vonMangoldt_le_log` and
  `GoldbachCircleToolkit.ChebyshevKernelSieve.sum_vonMangoldt_not_rough_le` bound `∑ Λ n` over a
  range (unweighted, weighted by `√n`, over even `n`, over non-rough `n`); `sum_mangoldt_div_ge`
  and `sum_mangoldt_div_le` bound `∑ Λ n / n`.
* `GoldbachCircleToolkit.LogAbelEndpoints.weighted` and `.signedRows` are Abel-summation
  templates that take `|count c t - ρ t| ≤ E` as a hypothesis; `sum_mangoldt_div_eq_log` and
  `sum_log_prime_div_eq_log` are the concrete estimates `|∑ Λ d / d - log x| ≤ log 4 + 4` and
  `|∑ log p / p - log x| ≤ log 4 + 4`, which the templates do not supply.
* `ZetaZeroDensityFoundation.summable_rvM_inv_sq_majorant` is the summability of another series,
  `log (132 (k + 4)) / ((k + 4)² log (31/30))`; `GoldbachCircleToolkit.mertensPrimeSeries_summable`
  (found by a search on content) is that of `∑ (log (1 - 1 / p) + 1 / p)`.  `E₁_summable` is
  that of `∑ log p / (p (p - 1))`.
* `GoldbachCircleToolkit.BuchstabK2.integral_rat` and
  `GoldbachCircleToolkit.mertens_smooth_baseline_eq` are interval integrals of `(s + 1) / s²` and
  of `t (log t + 1) / (t² log²t)` over `a..b`; `integ_div_mul_log_sq` and
  `integrable_const_div_mul_log_sq` are about the improper integral of `c / (t log²t)` over `Ioi x`.
* `GoldbachCircleToolkit.ResidueClassMangoldt.sum_vonMangoldt_modEq_eq_sum_prime_powers`
  decomposes `∑ Λ n` over a residue class into prime powers; `sum_log_eq_sum_mangoldt` is the
  divisor-average identity `∑ log n = ∑ Λ d ⌊x / d⌋`.

Three further estimates that recur in the same upstream files are already on main and are not
restated: the divisor bound `τ(n)^K ≤ C n` is
`GoldbachCircleToolkit.ArithmeticDivisorConstantsKit.divisor_card_pow_le_rpow` at `δ = 1` (which
gives `C > 0`; the upstream `C ≥ 1` is `max C 1`); `harmonic_convolution_le` is
`GoldbachCircleToolkit.DivisorHyperbolaKit.harmonic_convolution_le` with the same statement; and
`vonMangoldt_noncoprime_sum_le` is
`GoldbachCircleToolkit.VonMangoldtLogSeries.vonMangoldt_noncoprime_sum_le_nat`, over `Icc 1 N`
instead of `Ioc 0 X`, which is the same finite set.

## How often upstream re-proves these

A read-only text scan of `lean/Conjectures` in `goldbach-proofs` at `1e0dc60e`, outside
`Cuts/` and the `Refuted*` files, counting the files that have a declaration line `theorem NAME`
or `lemma NAME` at the start of a line (indentation and `private` allowed), the name followed by
a separator or the end of the line; the scan matches exact names, so suffixed variants are not
counted: `integral_log_le` 31, `sum_log_eq_sum_mangoldt` 31, `E₁Λ.ge` 30, `E₁Λ.le` 30,
`E₁.summand_nonneg` 30, `E₁Λ.le_E₁p_add_E₁` 30, `E₁p.le_E₁Λ` 30, `E₁.summable` 29,
`E₁.nonneg` 27, `sum_log_div_sq_le` 21, `integral_log_div_sq` 20, `summable_log_div_sq` 20,
`sum_mangoldt_div_eq_log` 19, `sum_Ioc_one_eq_sum_Ioc_zero` 19, `sum_Ioc_one_eq_sum_Icc_zero` 19,
`sum_div_log_eq` 19, `integrable_const_div_mul_log_sq` 19, `integrableOn_log_div_sq` 19,
`integral_one_div_mul_log` 19, `antitoneOn_log_div_sq` 18, `log_div_sq_nonneg` 18,
`log_div_sq_is_deriv` 18, `tendsto_antideriv_log_div_sq` 18, `integ_div_mul_log_sq` 18,
`deriv_log_log` 18, `E₁p.le` 18, `E₁p.ge` 18, `E₁.le` 17, `sum_log_prime_div_eq_log` 16.
The scan matches names; it is a guide to what recurs, not evidence of correctness.

## Key declarations

| Declaration | Content |
| --- | --- |
| `integral_log_le` | `∫ t in a..b, log t ≤ log b * (b - a)` for `1 ≤ a ≤ b` |
| `sum_log_eq_sum_mangoldt` | `∑_{n ≤ x} log n = ∑_{d ≤ x} Λ d ⌊x / d⌋` |
| `sum_mangoldt_div_ge`, `sum_mangoldt_div_le`, `sum_mangoldt_div_eq_log` | `log x - 2 ≤ ∑_{d ≤ x} Λ d / d ≤ log x + log 4 + 4` and `|∑ Λ d / d - log x| ≤ log 4 + 4` |
| `E₁`, `E₁_summand_nonneg`, `E₁_summable`, `E₁_nonneg`, `E₁_le` | the prime series `E₁ = ∑' log p / (p (p - 1))`: convergence, nonnegativity, `E₁ ≤ (5 log 2 + 3) / 4` |
| `sum_mangoldt_div_le_sum_log_prime_div_add_E₁` | `∑ Λ d / d ≤ ∑_{p ≤ x} log p / p + E₁` |
| `sum_log_prime_div_le_vonMangoldt`, `sum_log_prime_div_le`, `sum_log_prime_div_ge`, `sum_log_prime_div_eq_log` | `log x - 2 - E₁ ≤ ∑_{p ≤ x} log p / p ≤ log x + log 4 + 4` and `|∑ log p / p - log x| ≤ log 4 + 4` |
| `deriv_log_log`, `integral_one_div_mul_log` | `deriv (log ∘ log) x = 1 / (x log x)` and `∫ t in 2..x, 1 / (t log t) = log log x - log log 2` |
| `sum_div_log_eq` | partial summation of `∑ f n / log n` against the initial segment sums of `f` |
| `integrable_const_div_mul_log_sq`, `integ_div_mul_log_sq` | `c / (t log²t)` integrable on `Ioi x`, with integral `c / log x` |

## Axioms

Zero external axioms.  All nineteen public theorems depend on `propext`, `Classical.choice` and
`Quot.sound`.  No `sorry`, `admit`, `axiom`, `unsafe`, `native_decide` or `implemented_by` appears
in the module or the demo, and the module sets no option.

## Numerical evidence, and what it is not

The demo reads the kit on small cases: it evaluates the von Mangoldt average at `x = 6` to
`log 720 = log (6!)` through `sum_log_eq_sum_mangoldt` and the standard library's
`Real.sum_log_eq_log_factorial`, checks `log 2 / 2 ≤ E₁` through `E₁_summable`, and instantiates
`sum_mangoldt_div_eq_log`, `sum_log_prime_div_eq_log` and `integ_div_mul_log_sq` at `x = 10`,
`x = 100` and `x = 2`.  It does not evaluate any floating-point approximation, and every statement
of the module is proved.

## Verification

All checks were run on the final files against the pinned Lean 4.36.0 and Mathlib of this
repository; the commands and exit codes are in the pull request.

## Generation and review

Generated with GLM-5.4 inside DeepSeek Harness.  Review level: I compared every row of the first
table with the upstream file at `1e0dc60e`, read the statement of every theorem that the duplicate
check scored 0.45 or more, compiled the module and the demo with every warning removed rather than
filtered, and read the `#print axioms` line of each of the nineteen declarations.
