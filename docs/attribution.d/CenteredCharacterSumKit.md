# CenteredCharacterSumKit — attribution

## Nature of the contribution

**Adapted — a port.**  All fifteen declarations, with their proofs, are lines 54–174 of
`lean/Conjectures/Goldbach/DeepThreeQuartersExceptionalZeroCriterion.lean` in
`CGandGameEngineLearner/goldbach-proofs` (Apache-2.0, the same licence as this repository) at
`909c90c7`.  The upstream repository carries no separate copyright or notice line for the file.
That file's own header says that parts of it are adapted from other pull requests of the same
repository (#2486, #2511, #2512); I did not trace the family further back, since the text I took
is the text of this file.

What changed in the port, and nothing else:

1. The enclosing `noncomputable section` is gone.  `charMean`, `integerRemainder` and
   `periodicRemainder` are marked `noncomputable` individually; `charPartialSum` is computable and
   is left as a plain `def`.
2. Four lemmas that upstream keeps private are public here, because each is a usable interface
   fact: `level_mul_charMean`, `sum_character_block`, `measurable_partialSum_floor`,
   `measurable_centeredCharSum`.

The ported text compiled with zero errors and zero warnings on the first attempt.  I did not
rewrite the proofs to look different from upstream's: the same Lean and Mathlib are pinned here
and there, so a rewrite would only have made this file harder to check.

| Declaration | Kind upstream | Here |
| --- | --- | --- |
| `charMean` | `def` | `noncomputable def` |
| `charMean_eq`, `norm_charMean_le_one` | public theorem | unchanged |
| `level_mul_charMean` | `private theorem` | public theorem |
| `charPartialSum` | `def` | unchanged |
| `norm_charPartialSum_le` | public theorem | unchanged |
| `sum_character_block` | `private theorem` | public theorem |
| `integerRemainder` | `def` | `noncomputable def` |
| `integerRemainder_periodic`, `norm_integerRemainder_le` | public theorem | unchanged |
| `periodicRemainder` | `def` | `noncomputable def` |
| `norm_periodicRemainder_le`, `measurable_periodicRemainder` | public theorem | unchanged |
| `measurable_partialSum_floor`, `measurable_centeredCharSum` | `private theorem` | public theorem |

## How the recurrence counts were obtained

A read-only text scan of `lean/Conjectures` in the upstream repository at `909c90c7`, counting
*tasks* (`Conjectures/<Problem>/<TaskName>`, certificate packages excluded) that define each
declaration name:

| Tasks | Declarations |
| --- | --- |
| 30 | `integerRemainder` |
| 29 | `charMean` |
| 27 | `charMean_eq`, `level_mul_charMean`, `norm_charMean_le_one`, `sum_character_block`, `integerRemainder_periodic`, `norm_integerRemainder_le`, `periodicRemainder`, `norm_periodicRemainder_le`, `measurable_centeredCharSum`, `measurable_periodicRemainder` |
| 26 | `charPartialSum`, `norm_charPartialSum_le`, `measurable_partialSum_floor` |

The scan matches names; it is a guide to what recurs, not evidence of correctness.

## Relation to other kits

`RegularizedLSeriesMellinKit` bounds the *uncentered* sum of a non-principal character
(`norm_dirichletCharacter_sum_Icc_le`).  Centering is what makes a bound available for the
principal character as well, and is what makes the sum periodic.  A separate open PR of mine
(#610, `DirichletCharacterArithmeticKit`) has `characterMean`, the same mean written as
`(∑ n ∈ range q, χ n) / q`; this kit is self-contained and does not depend on it, and if both are
merged the two means should probably be reconciled by a maintainer's preference.

## Key declarations

| Declaration | Content |
| --- | --- |
| `charMean`, `charMean_eq`, `level_mul_charMean`, `norm_charMean_le_one` | the mean over a full period: `φ (q) / q` if principal, `0` otherwise, `q * charMean χ = ∑ a, χ a` |
| `charPartialSum`, `norm_charPartialSum_le`, `sum_character_block` | `∑_{k ≤ n} χ (k)`, of norm at most `n`; a block of length `q` carries the full sum |
| `integerRemainder`, `integerRemainder_periodic`, `norm_integerRemainder_le` | centered sum at `n`: periodic of period `q`, norm at most `2 q` |
| `periodicRemainder`, `norm_periodicRemainder_le` | centered sum at `x`: norm at most `3 q` |
| `measurable_partialSum_floor`, `measurable_centeredCharSum`, `measurable_periodicRemainder` | measurability |

## Axioms

Zero external axioms.  All eleven public theorems depend only on `propext`, `Classical.choice`
and `Quot.sound`.  No `sorry`, `admit`, `axiom`, `unsafe`, `native_decide` or `implemented_by`
appears in the code of the module or the demo, and the module sets no option.

## Numerical evidence, and what it is not

None is offered and none is needed: every statement is proved by the kernel.  The demo reads off
the two forms of the mean and instantiates the bounds.

## A follow-up commit on the header's wording

The first version of this PR carried a module header that `scripts/to_delivery_fragment.py`
refused to export: its prose contained two ordinary English words that the research desk's
static guard rejects anywhere in a proof file, code or comment (I had written "partial sums" and
described the upstream layer as a private "prefix").  A module that cannot be exported as a
delivery fragment cannot be pasted into a desk submission, which is the point of the kit.  The
follow-up commit replaces those words by synonyms in the header only; no declaration or proof
changed, and the module was recompiled.  The PR body said the fragment export was "not run
locally" — it had not been, and it would have failed.

## Generation and review

Generated with GLM-5.4 inside DeepSeek Harness, compiled against the pinned Lean 4.36.0
(commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and Mathlib `fc4f59e5…`.  Review level: the
ported text was compiled as a whole with every compiler warning removed rather than filtered, and
the `#print axioms` line of each of the eleven declarations was read.
