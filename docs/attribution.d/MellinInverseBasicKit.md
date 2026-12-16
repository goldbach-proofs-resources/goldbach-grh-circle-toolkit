# MellinInverseBasicKit — attribution

## Nature of the contribution

**Adapted, in part.**  One definition, five statements about the pole Riesz kernel and one
real-exponent integrability statement are taken from the upstream repository, with two of the
seven proofs rewritten; one statement, the complex-exponent integrability criterion, is new.

Source: `lean/Conjectures/EmberEdisonNumberTheory/OaiLargePrimeGapDensity/PrimeGaps/MellinSmoothing.lean`
in `CGAndGameEngineLearner/goldbach-proofs` at commit `1e0dc60e5bc64dbdfb38f1774c72b0ea4f41ada8`,
lines 391–475, namespace `OAI.LargePrimeGaps`; and
`lean/Conjectures/EmberEdisonNumberTheory/OaiDickmanMertensInputs/PrimeNumberTheoremAnd/Erdos970/MertensClassical.lean`
in the same repository and commit, lines 1193–1207 (a private theorem there).  Both files are
outside `Cuts/` and are not `Refuted*` files.  The first file header says, verbatim:

> SPDX-License-Identifier: Apache-2.0
> Adapted from openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
> https://github.com/openai/math
> Source OAI.NumberTheory.PrimeGaps.MellinSmoothing

The second file header says, verbatim:

> Adapted from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/c39a751132c88b6e8080b74c74023fd95b3d8be0/PrimeNumberTheoremAnd/Erdos970/MertensClassical.lean
> Apache License 2.0.

The upstream repository is Apache-2.0, the same licence as this one.  I read only the two
`goldbach-proofs` files; I did not open `openai/math` or `AlexKontorovich/PrimeNumberTheoremAnd`,
so I cannot say whether those repositories carry a copyright line of their own, and I reproduce
the notices that `goldbach-proofs` carries.  The same real-exponent statement also appears, with
the same proof, at line 1185 of
`lean/Conjectures/EmberEdisonNumberTheory/MarscarponeMidpointMarkedSharp/WorkbenchThirdMertens.lean`
(header: `SPDX-License-Identifier: Apache-2.0`, source `Marscarponetomako/goldbach-chen-window`
at `cb9da13f0af6d4e7a08c658a022ef6ef2ed5363d`); I took the statement from the first copy I read
and did not compare the two copies line by line.

### The two definitions are Mathlib's

Upstream does not define `VerticalIntegrable` or `mellinInv`.  A search of the whole `lean/`
tree of `goldbach-proofs` at `1e0dc60e` finds exactly one `def mellinInv` and no `def
VerticalIntegrable` outside Mathlib: the proof files `open Complex` and use
`Complex.VerticalIntegrable` and `mellinInv` from `Mathlib/Analysis/MellinTransform.lean`
(lines 85 and 95 in the pinned Mathlib), then re-prove a layer of basic lemmas about them, each
in 16 to 41 files.  This module therefore defines neither name and restates neither definition.

| Upstream declaration | What was taken | Here |
| --- | --- | --- |
| `poleRieszKernel` (definition) | the definition; `rieszKernel` is `rieszMeanKernel` of `RegularizedLSeriesMellinKit`, which is the same function | `poleRieszKernel` |
| `hasMellin_poleRieszKernel` | statement and proof | `hasMellin_poleRieszKernel` |
| `poleRieszKernel_continuousAt` | statement; proof, with the rewrite `(y : ℂ) ^ (-1) = y⁻¹` done by a `funext` identity instead of a simplifier step | `poleRieszKernel_continuousAt` |
| `poleRiesz_verticalIntegrable` | statement; **different proof**, see below | `poleRiesz_verticalIntegrable` |
| `poleRiesz_mellinInv` | statement and proof | `poleRiesz_mellinInv` |
| `poleRieszKernel_inv` | statement and proof | `poleRieszKernel_inv` |
| `integrableOn_Ioi_mul_rpow_neg_of_abs_le` | statement; **different proof**, see below | `integrableOn_Ioi_mul_rpow_neg_of_abs_le` |

How the two proofs differ from upstream's:

* `poleRiesz_verticalIntegrable`.  Upstream multiplies `rieszDenominator_verticalIntegrable`
  (the two-factor statement) by `1 / (σ - 1)` and transfers with `Integrable.mono'` through a
  chain of norm identities; that script needs `maxHeartbeats 2000000`, which this repository
  does not allow.  Here the integrand is written as `1 / (s - 1)` times `1 / (s (s + 1))`: the
  second factor is integrable by
  `GoldbachCircleToolkit.RegularizedLSeriesMellin.verticalIntegrable_one_div_mul_add_one`, the
  first is continuous with modulus at most `1 / (σ - 1)` on the line, and `Integrable.bdd_mul`
  finishes.  No option is set.
* `integrableOn_Ioi_mul_rpow_neg_of_abs_le`.  Upstream proves it directly from
  `integrableOn_Ioi_rpow_of_lt`.  Here it is the real part of the new complex-exponent
  criterion applied to `(f x : ℂ)`.

Statements that are new, with proofs that are not upstream's:

| Declaration | Statement | Proof |
| --- | --- | --- |
| `integrableOn_Ioi_mul_cpow_of_norm_le` | for complex `s`, measurable `f : ℝ → ℂ` with `‖f x‖ ≤ B x ^ a` on `Ioi c` and `a + 1 < Re s`, the function `x ↦ f x * x ^ (-s)` is integrable on `Ioi c` | dominating function `B x ^ (a - Re s)` via `integrableOn_Ioi_rpow_of_lt`, then `Integrable.mono'`; this is the upstream real-exponent proof with the complex modulus identity `Complex.norm_cpow_eq_rpow_re_of_pos` in place of `abs_of_pos` |

Upstream declarations about the same layer that are **not** restated, because `main` already
had them (the docstrings of this module name the first two):

| Upstream name (files) | Already on `main` as |
| --- | --- |
| `mellinInv_integrable` (38) | `GoldbachCircleToolkit.MellinInvVertical.integrable_mellinInv_integrand` (written with `•`; the two are the same statement on `ℂ`) |
| `mellinInv_add_of_verticalIntegrable` (38) | `GoldbachCircleToolkit.MellinInvVertical.mellinInv_add` |
| `mellinInv_const_mul` (38) | `GoldbachCircleToolkit.MellinInvVertical.mellinInv_const_smul` |
| `rieszDenominator_verticalIntegrable` (41) | `GoldbachCircleToolkit.RegularizedLSeriesMellin.verticalIntegrable_one_div_mul_add_one` |
| `rieszDenominator_bound` (41) | `GoldbachCircleToolkit.RegularizedLSeriesMellin.norm_one_div_mul_add_one_le` |
| `rieszKernel_mellinInv` (41) | `GoldbachCircleToolkit.RegularizedLSeriesMellin.mellinInv_rieszMeanKernel` |
| `mellinInv_term_riesz` (41) | `GoldbachCircleToolkit.RegularizedLSeriesMellin.mellinInv_LSeries_term_riesz` |
| `mellinInv_LSeries_riesz` (41) | `GoldbachCircleToolkit.RegularizedLSeriesMellin.mellinInv_LSeries_div_riesz` |
| `rieszSum_mellinInv` (38) | `GoldbachCircleToolkit.RegularizedLSeriesMellin.mellinInv_LSeries_eq_rieszMeanSum` |
| `riesz_inverse_integrand_summable` (41) | `GoldbachCircleToolkit.RegularizedLSeriesMellin.rieszInverseIntegrand_integrable_summable` |
| `discrepancyTail_integrable` (41) | `GoldbachCircleToolkit.RegularizedLSeriesMellin.cpowTailIntegral_integrableOn`, the same statement (upstream carries one more hypothesis `0 ≤ D`); `GoldbachCircleToolkit.DirichletSeriesAbelTail.discrepancyTail_integrable` is a different generalization (`Ici 1`, bound `C u ^ α`) |
| `term_norm_vertical` (31), `term_continuous_vertical` (30) | `GoldbachCircleToolkit.LSeriesTerm.term_norm_vertical`, `GoldbachCircleToolkit.LSeriesTerm.term_continuous_vertical` |

`GoldbachCircleToolkit.RieszLinnikGRH.mellinInv_pole_term` is the case `σ = 2`, `y = 1 / x` of
`poleRiesz_mellinInv` followed by `poleRieszKernel_inv`; the general form is new here.

## How this module relates to what was already on main

I ran `scripts/lemma_index.py dupcheck` against `main` at `4f2fd13` before opening the pull
request.  All seven public theorems have a theorem on `main` scoring 0.45 or more outside their
module; two reach 0.80, and both are named in their docstrings with the relation stated:

* `poleRiesz_verticalIntegrable` (0.87 against
  `RegularizedLSeriesMellin.verticalIntegrable_one_div_mul_add_one`).  The statement is
  different (three factors `1 / ((s - 1) s (s + 1))` and `σ > 1`, against two factors and
  `σ ≥ 1`) and is proved from that theorem by multiplying with the bounded factor `1 / (s - 1)`;
  it is a consequence, not a restatement.
* `integrableOn_Ioi_mul_cpow_of_norm_le` (0.88 against
  `RegularizedLSeriesMellin.cpowTailIntegral_integrableOn`).  The new statement generalizes
  the existing one: the existing theorem is the case `a = 0` (a bound `D` by a constant) with
  exponent `s + 1`, where `0 + 1 < Re (s + 1)` is `0 < Re s`.

The other pairs are the two-factor Riesz kernel against the pole Riesz kernel
(`hasMellin_rieszMeanKernel` 0.74 for `hasMellin_poleRieszKernel`, `mellinInv_rieszMeanKernel`
0.71 for `poleRiesz_mellinInv`, `rieszMeanKernel_continuousAt` 0.70 for
`poleRieszKernel_continuousAt`), the `σ = 2` special case `RieszLinnikGRH.mellinInv_pole_term`
(0.57 and 0.64 against `poleRiesz_mellinInv` and `poleRieszKernel_inv`), and
`cpowTailIntegral_integrableOn` again (0.59) against the real-exponent form.  In each of those
the new statement has one more pole, or one more parameter, than the existing one.

## How often upstream re-proves these

A read-only scan of `lean/Conjectures` in `goldbach-proofs` at `1e0dc60e`, outside `Cuts/` and
the `Refuted*` files, counting the files that have a declaration line `theorem NAME` or
`lemma NAME` at the start of a line (indentation and `private` allowed, the name followed by a
separator or the end of the line):
`hasMellin_poleRieszKernel` 38, `poleRieszKernel_continuousAt` 38, `poleRiesz_verticalIntegrable` 38,
`poleRiesz_mellinInv` 38, `poleRieszKernel_inv` 38, `integrableOn_Ioi_mul_rpow_neg_of_abs_le` 16.
`poleRieszKernel` is a definition and is counted as 0 by that scan; the 38 files that prove
`hasMellin_poleRieszKernel` each define it.  A count that matches only `theorem NAME` gives 0 for
the five `poleRiesz` names, because upstream declares them with `lemma`.  The scan matches
names; it is a guide to what recurs, not evidence of correctness.  I did not check for
suffixed variants of these names.

## Key declarations

| Declaration | Content |
| --- | --- |
| `poleRieszKernel` | `(1 / 2) * (y⁻¹ - 1) * rieszMeanKernel y` |
| `hasMellin_poleRieszKernel` | its Mellin transform is `1 / ((s - 1) s (s + 1))` for `Re s > 1` |
| `poleRiesz_verticalIntegrable` | `1 / ((s - 1) s (s + 1))` is integrable on `Re s = σ` for `σ > 1` |
| `poleRiesz_mellinInv` | the inverse Mellin transform of `1 / ((s - 1) s (s + 1))` on `Re s = σ > 1` is `poleRieszKernel`, at every `y > 0` |
| `poleRieszKernel_continuousAt` | continuity at `y > 0` |
| `poleRieszKernel_inv` | closed form `x / 2 - 1 + 1 / (2 x)` at `y = 1 / x`, `x ≥ 1` |
| `integrableOn_Ioi_mul_cpow_of_norm_le` | new: complex-exponent integrability criterion on `Ioi c` under power growth |
| `integrableOn_Ioi_mul_rpow_neg_of_abs_le` | real-exponent form of the same criterion |

## Axioms

Zero external axioms.  All seven public theorems depend on `propext`, `Classical.choice` and
`Quot.sound`, and on nothing else; the audit of the module reports 0 declarations with
non-standard axioms, 0 missing, and no `sorryAx`.  No `sorry`, `admit`, `axiom`, `unsafe`,
`native_decide` or `implemented_by` appears in the module or the demo, and neither file sets
any option.  The module compiles within the default heartbeat limit; the upstream proof of
`poleRiesz_verticalIntegrable` does not, which is why its proof was replaced.

## Numerical evidence, and what it is not

The demo evaluates the inverse Mellin transform of `1 / ((s - 1) s (s + 1))` at `σ = 2`,
`y = 1 / 10` to `81 / 20` by `norm_num`, instantiates the vertical integrability at `σ = 2`,
and instantiates both integrability criteria on `Ioi 1` and `Ioi 2`.  Nothing is enumerated;
every statement is proved.

## Verification

All checks were run on the final files against the pinned toolchain and Mathlib; the commands
and exit codes are in the pull request.

## Generation and review

Generated with GLM-5.4 inside DeepSeek Harness.  Review level: I compared every row of the
first table with the upstream file `MellinSmoothing.lean` lines 391–475 and
`MertensClassical.lean` lines 1193–1207, compiled the module and the demo with every warning
removed rather than filtered, read the `#print axioms` line of each of the seven public
theorems, and read every pair of the deduplication report.  I did not open `openai/math` or
`AlexKontorovich/PrimeNumberTheoremAnd`; I did not compare the two upstream copies of
`integrableOn_Ioi_mul_rpow_neg_of_abs_le` line by line; and I did not search for suffixed
variants of the upstream names.
