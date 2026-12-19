# GeometricSumBoundKit — attribution

## Nature of the contribution

**Adapted.**  The four public statements and their proofs, and one private lemma with its proof,
are taken from the upstream repository.  Nothing is new.

Source: `lean/Conjectures/Erdos/P148.lean`, lines 19506–19559, in the namespace `OAI.Problem337`,
and `lean/Conjectures/Goldbach/ArcMajorFloor.lean`, lines 236–250, in the namespace
`OAI.LargePrimeGaps`, both in `CGAndGameEngineLearner/goldbach-proofs` at commit `1e0dc60e`.
The first header says, verbatim:

> OpenAI, Short Egyptian fractions, September 25, 2026.
> Original mathematics and formalization by OpenAI, Apache License 2.0.
> Source is github.com/openai/math at adc7f1241b42e322a6451854ab7e4b4c146bf78a.
> MiniMax-M78 adapted the counting consumer and proof for the frozen Erdős problem 148.
> Changes include the counting-only entry, the frozen statement bridge and compatible source layout.

The second header says, verbatim, about the namespaces `OAI.LargePrimeGaps`:

> The analytic material in the namespaces OAI.LargePrimeGaps is selected and adapted
> from OpenAI's openai/math, lean/OAI/NumberTheory/PrimeGaps, at revision
> f5702854040e97fa7675c21ba37a9608f5f92dd3, licensed under Apache 2.0 (see LICENSE).
> It is specialized to the declarations required for the small-modulus estimate and
> ported from toolchain 4.34.1 to the version locked by this repository.

The upstream repository is Apache-2.0, the same licence as this one.  I read only the two
`goldbach-proofs` files: I did not open `openai/math`, so I cannot say whether that repository
carries a copyright line of its own, and I reproduce the notices that `goldbach-proofs` carries.
Dozens of other files of `lean/Conjectures` declare the same names (the counts are below).  I
compared one of them, `lean/Conjectures/Goldbach/B13BilateralVaughanReduction.lean` (lines 28–60),
with the first source: its `norm_geometric_sum_le_two_div`, `norm_exp_phase_sub_one` and
`norm_geometric_phase_sum_le` have the same statements as `P148.lean`, and proofs that differ
only in the spelling of one tactic (the last step of `norm_geometric_sum_le_two_div` is
`norm_num [norm_pow, hz]` in `P148.lean` and `rw [norm_pow, hz]; norm_num` there); that file
does not have `norm_geometric_sum_le_card`.  I did not compare the remaining files.

| Upstream declaration | What was taken | Here |
| --- | --- | --- |
| `norm_geometric_sum_le_two_div` | statement and proof | `norm_geometric_sum_le_two_div` |
| `norm_geometric_sum_le_card` | statement and proof | `norm_geometric_sum_le_card` |
| `norm_exp_phase_sub_one` | statement and proof | `norm_exp_phase_sub_one` (private) |
| `norm_geometric_phase_sum_le` | statement and proof | `norm_geometric_phase_sum_le` |
| `periodic_sum_norm_le` | statement and proof | `periodic_sum_norm_le` |

The proofs are upstream's.  The only differences are notational: `abs_pos.mpr` for `abs_pos.2`
in `norm_geometric_phase_sum_le`, line breaks in three statements, the last step of
`norm_geometric_sum_le_two_div` spelled `rw [norm_pow, hz]; norm_num` as in
`B13BilateralVaughanReduction.lean` rather than `norm_num [norm_pow, hz]`, and `lemma` replaced
by `theorem` for `periodic_sum_norm_le`, which changes nothing but the keyword.

Upstream declarations that are not restated:

* `periodic_sum_norm_le_mul`, the same bound with a bound `D` on the terms.  Its upstream proof
  is a second copy of the same induction with a factor `D`; `RegularizedLSeriesMellin.norm_sum_range_le_of_periodic`
  on `main` already is that statement, in any seminormed commutative group.
* `geometric_fejer_le`, `geometric_phase_fejer_le_middle` and `norm_geometric_phase_sum_le_middle`
  (the squared bounds divided by `N`, and the bound `1 / (2 δ)` on a middle arc), each of which
  occurs in one file only; `sin_pi_mul_lower_on_middle`, which occurs in 28, is
  `NormalisedExp.sin_pi_mul_lower_on_middle`.

## How this module relates to what was already on main

The same facts are on `main` in other shapes.  This module depends on none of them: its value is
the shape the upstream task files cite, so that a task file can cite one of the theorems without
rewriting its sum.

* `NormalisedExpKit`.  Its phase `e x` is `exp (2 π i x)` with the argument and `i` in the other
  order.  `NormalisedExp.norm_e_sub_one` is the private `norm_exp_phase_sub_one` here;
  `NormalisedExp.sum_e_le_card`, `NormalisedExp.sum_e_mul_norm_le_two` and `NormalisedExp.sum_e_le_min`
  are the geometric bounds for `e`, the last two with the bound `2 / ‖z - 1‖` multiplied through.
  The public theorems here are stated for an arbitrary point `z` of the unit circle.
* `RegularizedLSeriesMellinKit`.  `norm_sum_range_le_of_periodic` is the periodic bound in any
  seminormed commutative group, for `Function.Periodic f q`.  `periodic_sum_norm_le` is its case
  `ℂ`, `C = 1`, with the periodicity hypothesis `∀ n, f (q + n) = f n` that the upstream files
  state, and is proved by upstream's induction rather than from that theorem.
* `TwistedGRHResidue.exp_eq_ex` bridges another normalised exponential of this repository;
  `ZetaZeroDensityFoundation.norm_sq_exp_I_sub_one_eq` is the squared form of the chord identity.

I ran `scripts/lemma_index.py dupcheck` against `main` at `4f2fd13`.  Of the four public
theorems, three have a theorem on `main` scoring 0.45 or more outside their module, and the
highest score is 0.79; none reaches 0.80.  `periodic_sum_norm_le` scores 0.79 against
`NormalisedExp.sum_e_le_card`, 0.76 against `norm_sum_range_le_of_periodic` and 0.69 against
`NormalisedExp.sum_e_mul_norm_le_two`; the first is a shape match on `‖∑ _‖ ≤ _`, the second is
the theorem named above.  `norm_geometric_sum_le_card` scores at most 0.59 and
`norm_geometric_sum_le_two_div` at most 0.51, against `DirichletAbelTail.sum_cpow_norm_le` and
`VaughanWeightedBound.weighted_sum_norm_le_partial_sum_bound`, which bound other sums.
`norm_geometric_phase_sum_le` stays below the cutoff (0.43).

## How often upstream re-proves these

A read-only text scan of `lean/Conjectures` in `goldbach-proofs` at `1e0dc60e`, outside
`Cuts/` and the `Refuted*` files, counting the files that have a declaration line
`(private)? theorem NAME` or `(private)? lemma NAME` at the start of a line (indentation
allowed, the name followed by a separator or the end of the line):
`norm_geometric_phase_sum_le` 33, `norm_geometric_sum_le_two_div` 33, `norm_geometric_sum_le_card`
28, `periodic_sum_norm_le` 40, `norm_exp_phase_sub_one` 36, `periodic_sum_norm_le_mul` 39.
`periodic_sum_norm_le` is declared with `lemma` upstream, so a scan for `theorem` alone does not
find it.  The scan matches names; it is a guide to what recurs, not evidence of correctness.

## Key declarations

| Declaration | Content |
| --- | --- |
| `norm_geometric_sum_le_card` | geometric sum of a point of the unit circle at most `N` |
| `norm_geometric_sum_le_two_div` | geometric sum of `z` on the unit circle, `z ≠ 1`, at most `2 / ‖z - 1‖` |
| `norm_geometric_phase_sum_le` | geometric sum of `exp (2 π i x)`, `sin πx ≠ 0`, at most `1 / |sin πx|` |
| `periodic_sum_norm_le` | `q`-periodic, zero sum over a period, `‖f n‖ ≤ 1`: at most `q` |

## Axioms

Zero external axioms.  All four public theorems depend on `propext`, `Classical.choice` and
`Quot.sound`.  No `sorry`, `admit`, `axiom`, `unsafe`, `native_decide` or `implemented_by` appears
in the module or the demo, and the module sets no option.

## Numerical evidence, and what it is not

Every statement is proved; the demo only instantiates them.  At the half period the phase is
`-1`, so the geometric sum over five terms is `1`, and `norm_geometric_sum_le_two_div` and
`norm_geometric_phase_sum_le` both give the bound `1` there: they are attained.  The alternating
sequence, with period `2` and zero sum over a period, is the example for the periodic bound.

## Verification

All checks were run on the final files; the commands and exit codes are in the pull request.

## Generation and review

Generated with GLM-5.4 inside DeepSeek Harness.  Review level: I compared every row of the first
table with the two upstream files, compiled the module and the demo with every warning removed
rather than filtered, read the `#print axioms` line of each of the four declarations, and read
the source of `NormalisedExpKit` and `RegularizedLSeriesMellinKit` for the relations claimed
above.
