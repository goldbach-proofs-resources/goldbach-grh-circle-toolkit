# TotientReciprocalSumKit — attribution

## Nature of the contribution

**Adapted in part**, plus new statements.

| Declaration | Statement | Proof |
| --- | --- | --- |
| `unitsBelow` | upstream (`RamCrt.lean`), unchanged | — |
| `unitsBelow_card` | upstream | same as upstream |
| `inv_totient_le_pairs` | upstream (`AlpogeWangPrimeBoxWholeFactorFourBoundsTransfer.lean`) | **rewritten**: proved through `div_totient_le_divisorCount` rather than directly from `div_le_div_iff₀` |
| `sum_inv_totient_le` | upstream (same file) | same as upstream: reindex by pairs, open the product, use the harmonic bound |
| `mem_unitsBelow` | new | — |
| `totient_le_of_dvd` | new (upstream inlines it) | `Nat.le_of_dvd`, `Nat.totient_dvd_of_dvd` |
| `le_divisorCount_mul_totient` | new (upstream has it as a local `have`) | `Nat.sum_totient` |
| `div_totient_le_divisorCount` | new | from the previous one |
| `sum_inv_totient_le_of_subset` | new | `sum_le_sum_of_subset_of_nonneg`, `sum_inv_totient_le` |

Upstream is `CGandGameEngineLearner/goldbach-proofs` (Apache-2.0, the same licence as this
repository); the two files are `lean/Conjectures/Goldbach/RamCrt.lean` and
`lean/Conjectures/Goldbach/AlpogeWangPrimeBoxWholeFactorFourBoundsTransfer.lean` at `909c90c7`.
The upstream repository carries no separate copyright or notice line for either file.

## How the recurrence counts were obtained

A read-only text scan of `lean/Conjectures` in the upstream repository at `909c90c7`, counting
*tasks* (`Conjectures/<Problem>/<TaskName>`, certificate packages excluded) that define each
declaration name:

| Declaration | Tasks |
| --- | --- |
| `unitsBelow` | 38 |
| `unitsBelow_card` | 36 |
| `sum_inv_totient_le` | 31 |
| `inv_totient_le_pairs` | 18 |

The scan matches names; it is a guide to what recurs, not evidence of correctness.

## Relation to `TotientReciprocalTailKit`

That kit bounds tails of sums weighted by `1 / (d · φ d)` (`sum_inv_mul_totient_le_four`,
`sum_inv_mul_totient_tail`) and states `d / φ d ≤ ∑_{j ∣ d} 1 / φ j`.  It has no statement about
`∑_{q ≤ Q} 1 / φ q`, and this kit has none about tails; the two do not overlap.

## Key declarations

| Declaration | Content |
| --- | --- |
| `unitsBelow`, `mem_unitsBelow`, `unitsBelow_card` | the numbers below `m` coprime to `m`; there are `φ m` |
| `totient_le_of_dvd` | `φ` is monotone along divisibility |
| `le_divisorCount_mul_totient`, `div_totient_le_divisorCount` | Gauss: `q ≤ d (q) φ (q)`, and `q / φ q ≤ d (q)` |
| `inv_totient_le_pairs` | `1 / φ q ≤ ∑_{a b = q} 1 / (a b)` |
| `sum_inv_totient_le`, `sum_inv_totient_le_of_subset` | `∑_{q ≤ Q} 1 / φ q ≤ (1 + log Q) ^ 2`, and the same for a subset |

## Axioms

Zero external axioms.  All eight public theorems depend only on `propext`, `Classical.choice` and
`Quot.sound`.  No `sorry`, `admit`, `axiom`, `unsafe`, `native_decide` or `implemented_by` appears
in the code of the module or the demo, and the module sets no option.

## Numerical evidence, and what it is not

The demo is machine-checked, not numerical: the kernel decides `unitsBelow 10 = {1, 3, 7, 9}` and
`Nat.totient 10 = 4`, and turns the bound at `Q = 10` into `≤ 100` from `log 10 ≤ 9`.

## Two process notes for the reviewer

**1. A statement in the first draft was false.**  `totient_le_of_dvd` was first stated without
`0 < b`; for `b = 0` every `a` divides `b` while `φ 0 = 0`, so the claim fails.  The compiler
rejected the proof, which is what exposed it; the hypothesis is now there and the two uses pass it.

**2. Names were checked, not assumed.**  `Nat.pos_of_dvd`, `card_smul`, `card_ssmul_eq_sum_const`
and `harmonic_le` do not exist in this Mathlib and are not used; `sum_le_sum_of_subset` does not
apply over `ℝ` (it needs a canonically ordered add monoid), so the subset bound uses
`sum_le_sum_of_subset_of_nonneg`.

## Generation and review

Generated with GLM-5.4 inside DeepSeek Harness, compiled against the pinned Lean 4.36.0
(commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and Mathlib `fc4f59e5…`.  Review level: every
proof term was written against the compiler's own output, and the `#print axioms` line of each of
the eight declarations was read.
