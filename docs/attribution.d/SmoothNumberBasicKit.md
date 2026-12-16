# SmoothNumberBasicKit — attribution

## Nature of the contribution

**Adapted.**  The definition and the seven public statements are taken from the upstream
repository, and so are the proofs of six of the seven; the one proof that differs does so by
calling an earlier kit of this repository instead of two upstream lemmas.  Nothing in the
module is new mathematics.

Source: `lean/Conjectures/Goldbach/CentralPositiveDensity.lean` in
`CGandGameEngineLearner/goldbach-proofs` at commit `1e0dc60e`, namespaces
`OAI.Problem337.SelbergError` (lines 626–808) and `OAI.Problem337` (lines 1740–1766), and
`lean/Conjectures/Goldbach/ChowlaHadicBadStateRemoval.lean` at the same commit, namespace
`ChowlaBSR` (lines 62–73 and 121–147).  The first file carries the comments
`Upstream module OAI.NumberTheory.EgyptianFractions.DivisorTupleBounds` (line 626) and
`Upstream module OAI.NumberTheory.EgyptianFractions.SmoothRankin` (line 1740), and its header
says, verbatim:

> The finite Goldbach Selberg sieve and smooth-number Euler product bounds below are adapted
> from OpenAI, openai/math (Apache License 2.0), revision 3344da59991ed94f9ba711217b29c1d760badfa6.
> https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/NumberTheory/EgyptianFractions
> The modules are combined for verification with the pinned toolchain. The cutoff and denominator estimates are derived here.

The second file carries no licence notice; it begins with its two imports and opens the
namespace `ChowlaBSR`.  The upstream repository is Apache-2.0, the same licence as this one.
I read only the two `goldbach-proofs` files: I did not open `openai/math`, so I cannot say
whether that repository carries a copyright line of its own, and I reproduce the notice that
`goldbach-proofs` carries.

| Upstream declaration | File, line | What was taken | Here |
| --- | --- | --- | --- |
| `prime_dvd_finset_prod` | `ChowlaHadicBadStateRemoval.lean`, 62 | statement and proof; private there, private here | `prime_dvd_finset_prod` (private) |
| `squarefree_prod_distinct_primes` | `ChowlaHadicBadStateRemoval.lean`, 121 | statement and proof; a private lemma there | `squarefree_prod_distinct_primes` |
| `smooth_sum_le_euler_product` | `CentralPositiveDensity.lean`, 1751 | statement and proof | `smooth_sum_le_euler_product` |
| `divisorTupleCount` | `CentralPositiveDensity.lean`, 642 | definition | `divisorTupleCount` |
| `zeta_harmonic_sum` | `CentralPositiveDensity.lean`, 701 | statement and proof; private here | `zeta_harmonic_sum` (private) |
| `divisorTuple_harmonic_le` | `CentralPositiveDensity.lean`, 712 | statement and proof, one step replaced | `divisorTuple_harmonic_le` |
| `divisorTuple_sum_le` | `CentralPositiveDensity.lean`, 736 | statement and proof | `divisorTuple_sum_le` |
| `divisorTupleCount_prime` | `CentralPositiveDensity.lean`, 752 | statement and proof; private here | `divisorTupleCount_prime` (private) |
| `divisorTupleCount_squarefree` | `CentralPositiveDensity.lean`, 766 | statement and proof | `divisorTupleCount_squarefree` |
| `divisorTuple_sum_le_log` | `CentralPositiveDensity.lean`, 780 | statement and proof | `divisorTuple_sum_le_log` |
| `sum_squarefree_pow_le` | `CentralPositiveDensity.lean`, 790 | statement and proof | `sum_squarefree_pow_le` |

How the proofs differ from upstream's:

* `divisorTuple_harmonic_le` takes its induction step from
  `GoldbachCircleToolkit.DivisorHyperbola.harmonic_convolution_le`, which is
  `DivisorHyperbolaKit` on `main`.  Upstream proves the same step inline from its public
  `harmonic_convolution_le` (line 681) and its private `sum_divisorsAntidiagonal_le_rectangle`
  (line 645).  Those two upstream lemmas are not repeated here; the rest of the induction is
  upstream's.
* `divisorTupleCount_prime` and `zeta_harmonic_sum` are upstream's public lemmas made private
  here, because they are steps towards the public bounds rather than statements a task file
  would call on their own.  Upstream's `sum_squarefree_pow_le` and `divisorTuple_sum_le_log`
  are also public here, as upstream's are.
* `ArithmeticFunction.zeta` is spelled out where upstream relies on `open ArithmeticFunction`
  for it; otherwise the proofs are verbatim.

The demo is new.  It reads each main statement on one small instance (`30 = 2 · 3 · 5`;
`d_2(6) = 4 = 2 ^ ω(6)`; the sum `1 + 2 + 2 + 4 = 9` over the divisors of `6`; the weight
`1 / n` on the `3`-smooth numbers `1` and `2`), evaluating natural-valued finite sums with
`decide`.

## How this module relates to what was already on main

I ran `scripts/lemma_index.py dupcheck` against `main` at `4f2fd13` before opening the pull
request.  Of the seven public theorems, four have a theorem on `main` scoring 0.45 or more
outside their module, and the highest score is 0.61.  None reaches 0.80.  I read each of the
pairs; the ones worth reading side by side are named in the docstrings:

* `divisorTupleCount_squarefree` (0.61) against `SelbergApp.card_divisors_of_squarefree`
  (`SelbergApp`): that theorem is the case `k = 2`, read through the divisor count; here `k` is
  general and the count is the Dirichlet power `zeta ^ k`.
* `divisorTuple_harmonic_le` (0.59) and `divisorTuple_sum_le` (0.53) against
  `RamanujanModelTransfer.sum_le_harmonic_of_weighted_prefix` (`RamanujanModelTransferKit`):
  that is Abel summation from a linear hypothesis on a general weight; these are the concrete
  bounds for `zeta ^ k`, one with the harmonic weight and one without, and their proofs do not
  go through it.
* `divisorTuple_sum_le_log` (0.54) against `harmonic_sum_le_one_add_log`
  (`WeylDifferencingHuaKit`): that is the harmonic bound `H_N ≤ 1 + log N` over `Icc 1 N`, the
  last step of this proof, where Mathlib's `harmonic_le_one_add_log` is used directly.  The
  same file's `IntervalMultiplicativeEnergy.sum_card_divisors_le` is the case `k = 1` for the
  divisor count.
* Below the cutoff, `smooth_sum_le_euler_product` (0.28) is next to
  `LargeValuesRankinSieve.smooth_rpow_inv_sum_le_euler_prod` and
  `LargeValuesRankinSieve.smooth_euler_prod_le_exp_sum` (`LargeValuesRankinSieveKit`): those
  evaluate the Euler product for the single weight `n ^ (-σ)`; here the local series are only
  assumed summable.  `squarefree_prod_distinct_primes` (0.43) is next to
  `MajorArcGRH.squarefree_prod_primes` (`TwistedPrimeSumGRH`, conditional), which is the first
  half for the identity family only.
* `DivisorHyperbolaKit` is taken, not repeated: its `harmonic_convolution_le` and
  `sum_divisorsAntidiagonal_le_rectangle` are the upstream lemmas of the same names.

## How often upstream re-proves these

A read-only text scan of `lean/Conjectures` in `goldbach-proofs` at `1e0dc60e`, outside
`Cuts/` and the `Refuted*` files, counting the files that have a declaration line
`(private )?(theorem|lemma) NAME` at the start of a line (indentation allowed, the name
followed by a separator or the end of the line); after the slash, the stricter count of files
whose line starts with `theorem NAME` alone:
`squarefree_prod_distinct_primes` 16/0 (there it is a private lemma, with one public variant
`G6_squarefree_prod_distinct_primes`), `smooth_sum_le_euler_product` 17/17,
`divisorTuple_harmonic_le` 20/20, `divisorTuple_sum_le` 17/17,
`divisorTupleCount_squarefree` 17/17, `divisorTuple_sum_le_log` 17/17,
`sum_squarefree_pow_le` 17/17; `def divisorTupleCount` in 17 files.  Of the private helpers,
`divisorTupleCount_prime` 17/17, `zeta_harmonic_sum` 20/0 and `prime_dvd_finset_prod` 68/6.
The scan matches names; it is a guide to what recurs, not evidence of correctness.

## Key declarations

| Declaration | Content |
| --- | --- |
| `squarefree_prod_distinct_primes` | a product of pairwise distinct primes is squarefree, with exactly those prime factors |
| `smooth_sum_le_euler_product` | a nonnegative sum over a finite set of `N`-smooth numbers is at most the finite Euler product over the primes below `N` |
| `divisorTupleCount` | the ordered `k`-tuple divisor count, as the `k`-th Dirichlet power of `zeta` |
| `divisorTupleCount_squarefree` | `d_k(n) = k ^ ω(n)` on squarefree `n` |
| `divisorTuple_harmonic_le` | `∑_{n ≤ N} d_k(n) / n ≤ H_N ^ k` |
| `divisorTuple_sum_le` | `∑_{n ≤ N} d_k(n) ≤ N · H_N ^ k` |
| `divisorTuple_sum_le_log` | `∑_{n ≤ N} d_k(n) ≤ N · (1 + log N) ^ k` |
| `sum_squarefree_pow_le` | `∑_{n ∈ S} k ^ ω(n) ≤ N · (1 + log N) ^ k` for squarefree `n ∈ S ⊆ [1, N]` |

## Axioms

Zero external axioms.  All seven public theorems depend on `propext`, `Classical.choice` and
`Quot.sound`, and on nothing else.  No `sorry`, `admit`, `axiom`, `unsafe`, `native_decide` or
`implemented_by` appears in the module or the demo, and the module sets no option.

## Numerical evidence, and what it is not

The demo evaluates small cases only (`d_2` on `1 ≤ n ≤ 6`, `∑ 2 ^ ω(n)` over the divisors of
`6`, the prime factors of `30`); it is a check that the statements say what the docstrings
claim, not evidence for anything.  Every statement is proved.

## Verification

All checks were run on the final files against the pinned toolchain and Mathlib; the commands
and exit codes are in the pull request.

## Generation and review

Generated with GLM-5.4 inside DeepSeek Harness. Review level: I compared every row of the
first table with the two upstream files, compiled the module and the demo with every warning
removed rather than filtered, and read the `#print axioms` line of each public theorem.
