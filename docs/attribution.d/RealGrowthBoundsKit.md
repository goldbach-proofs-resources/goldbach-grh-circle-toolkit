# RealGrowthBoundsKit — attribution

## Nature of the contribution

**Adapted.** Every public theorem of this module carries the statement and the proof of an
upstream file. I changed no proof beyond the choice of the upstream shape of `log_le_two_sqrt`
and writing two subscripts in ASCII; one bound variable was renamed (`y` to `x`). No statement
or proof here is new, and no definition is introduced. One further upstream helper is a
standard-library theorem and is only recorded in the module header (name map); it is not
restated.

Source repository: `CGandGameEngineLearner/goldbach-proofs` at commit `1e0dc60e`
(Apache-2.0, the repository licence). All files are under `lean/Conjectures/`. I read no file
under `Cuts/` and no file named `Refuted*`.

| Upstream declaration | Upstream file and lines | What was taken | Here |
| --- | --- | --- | --- |
| `rpow_one_add_inv_log` | `Goldbach/AgfImagQnegTwentythreeMitsuiTernaryTheorem/CosetLograngeAp.lean` 1358–1364 | statement and proof | `rpow_one_add_inv_log` |
| `log_le_two_sqrt` | `Erdos/P1221.lean` 83–86 | statement and proof; upstream has two shapes, `0 < x` (most files) and `0 ≤ y` (this file only); the `0 ≤` one is kept because it subsumes the other, so every upstream use is recovered by `hx.le` | `log_le_two_sqrt` |
| `log_le_four_rpow_quarter` | `Goldbach/F2tAllSignPatternsEquidist/Part24b2CRegimeBounds.lean` 415–419 | statement and proof | `log_le_four_rpow_quarter` |
| `exists_pow_le_exp_linear` | same file, 421–439 | statement and proof | `exists_pow_le_exp_linear` |
| `summable_log_rpow_div_rpow` | `Erdos/EpsMrtMajorArc/P008.lean` 1009–1023 (the same proof text in `Goldbach/KawadaWooley2001WaringGoldbachFourthAndFifthPowers/Library/Mertens.lean` 1070–1084, declared `private` there; I compared the two line by line and did not compare the remaining copies) | statement and proof | `summable_log_rpow_div_rpow` |
| `rpow_le_const_mul_exp` | `Goldbach/ChowlaHadicBadStateRemoval.lean` 15–30 | statement and proof | `rpow_le_const_mul_exp` |
| `exists_rpow_le_exp_rpow` | same file, 32–60 | statement and proof | `exists_rpow_le_exp_rpow` |
| `summable_inv_sq_shift` | `Goldbach/DeepThreeQuartersExceptionalZeroCriterion.lean` 470–473 | statement and proof | `summable_inv_sq_shift` |
| `inv_sq_tail_le_three_fourths` | same file, 475–504 | statement and proof (subscripts `hm₂`, `hm₃` written `hm2`, `hm3`) | `inv_sq_tail_le_three_fourths` |
| `log_le_rpow_div` | `Erdos/P374/Arithmetic.lean` 74–79 (shape `0 < x`); `Goldbach/BudgetLittleO.lean` 12–21 (shape `1 ≤ x`) | nothing restated: both shapes are instances of `Real.log_le_rpow_div` (`0 ≤ x`) | name map in the module header |

## Upstream notices, verbatim

Which notice belongs to which statement. Where a source file carries no notice, I say so.

* `rpow_one_add_inv_log` comes from
  `lean/Conjectures/Goldbach/AgfImagQnegTwentythreeMitsuiTernaryTheorem/CosetLograngeAp.lean`.
  The header of that file (lines 4–7), verbatim:

  ```
  -- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
  -- Regrouped from CosetLograngeAp (goldbach-proofs, revision 72323dcf46cb628720ed5f31cbeeb2a294885b2a).
  -- OpenAI, openai/math, lean/OAI/NumberTheory/PrimeGaps, f5702854040e97fa7675c21ba37a9608f5f92dd3.
  -- DFQDZZ, goldbach-proofs PR #316, e4ab24712555ae8c2c926adf19d368a9fb392c35.
  ```

  The notice covers the whole file; no separate notice sits next to lines 1358–1364. I did not
  open `openai/math` and cannot say what notice that repository carries.

* `log_le_two_sqrt` comes from `lean/Conjectures/Erdos/P1221.lean`. The header of that file
  (lines 3–15), verbatim:

  ```
  /-!
  # Erdos Problem 1221

  Adapted from lefttosolve2/open-math-agents
  (proofs/Erdos1221.erdos_1221.parts.i.lean,
  proofs/Erdos1221.erdos_1221.parts.ii.lean, and
  proofs/Erdos1221.erdos_1221.parts.iii.lean, Apache License 2.0)
  for standalone Mathlib verification.
  Upstream statement definitions (pts, sortedPoint, unrolled, rSpan, maxSpan,
  minSpan, bigLambda, smallLambda, mu) are inlined from
  google-deepmind/formal-conjectures
  (FormalConjectures/ErdosProblems/1221.lean, Apache License 2.0).
  -/
  ```

  The notice covers the whole file; no separate notice sits next to lines 83–86.

* `log_le_four_rpow_quarter` and `exists_pow_le_exp_linear` come from
  `lean/Conjectures/Goldbach/F2tAllSignPatternsEquidist/Part24b2CRegimeBounds.lean`. The header
  of that file (lines 3–8), verbatim:

  ```
  -- Copyright (c) 2026 CappuChira. MIT License.
  /-
  Copyright (c) 2026. All rights reserved.
  Released under Apache 2.0 license as described in the file LICENSE.
  -/
  -- Adapted from Char2Chowla.Part24b2CRegimeBounds.
  ```

  This file carries two licence lines (MIT and Apache 2.0); I reproduce both as found and
  do not decide between them. The notice covers the whole file; no separate notice sits next
  to lines 415–439.

* `summable_log_rpow_div_rpow` is taken from `lean/Conjectures/Erdos/EpsMrtMajorArc/P008.lean`
  (lines 1009–1023). That file has no licence notice at all: it begins with its imports and
  a section. The copy with the same proof text in
  `lean/Conjectures/Goldbach/KawadaWooley2001WaringGoldbachFourthAndFifthPowers/Library/Mertens.lean`
  (lines 1070–1084) sits in a file whose header (lines 3–9), verbatim, is:

  ```
  /- Source from the Goldbach proofs repository, Apache-2.0.
     lean/Conjectures/Goldbach/KcOmegaMertensSmooth/MertensB.lean at 2968202bc5fa.
     Local module paths have been adapted for this submission bundle. -/

  /- Mertens block adapted from accepted Erdos P12 at commit8224e049f.
  Original Mertens material: AlexKontorovich/PrimeNumberTheoremAnd and
  lixiang90/chen_theorem, Apache-2.0; P12 port JENW1N/erdos12-proof. -/
  ```

  That header names the Mertens block of the file generally; it does not name this lemma.

* `rpow_le_const_mul_exp` and `exists_rpow_le_exp_rpow` come from
  `lean/Conjectures/Goldbach/ChowlaHadicBadStateRemoval.lean` (lines 15–60). That file carries
  no licence notice at all: it begins with its imports and a namespace.

* `summable_inv_sq_shift` and `inv_sq_tail_le_three_fourths` come from
  `lean/Conjectures/Goldbach/DeepThreeQuartersExceptionalZeroCriterion.lean` (lines 470–504,
  namespace `Goldbach`). The file header (lines 3–21) credits, under Apache-2.0, the analytic
  growth, Jensen disk, logarithmic derivative and rectangle residue estimates (DNZJSJ, PR
  #2486), the Mellin window and inversion, the per-ordinate oscillatory bounds (34245621,
  PR #2511) and the rational-approximation and main-term estimates (Esythium, PR #2512); later
  comments credit the arithmetic foundation (muxkin, PR #2458) and the finite CRT and
  prime-power calculations (PRs #207 and #203). None of these credits names lines 470–504,
  and no notice sits next to them.

## What each proof is built from

| Here | Built from | Nature |
| --- | --- | --- |
| `rpow_one_add_inv_log` | `Real.rpow_add`, `Real.rpow_one`, `Real.rpow_def_of_pos`, `mul_one_div_cancel`, `ring` | upstream proof |
| `log_le_two_sqrt` | `Real.log_le_rpow_div` (ε = 1/2), `Real.sqrt_eq_rpow`, `linarith` | upstream proof; two-line consequence of Mathlib |
| `log_le_four_rpow_quarter` | `Real.log_le_sub_one_of_pos`, `Real.log_rpow`, `linarith` | upstream proof; two-line consequence of Mathlib |
| `summable_log_rpow_div_rpow` | `isLittleO_log_rpow_rpow_atTop`, `Real.summable_nat_rpow`, `summable_of_isBigO_nat` | upstream proof |
| `exists_pow_le_exp_linear` | `Real.pow_div_factorial_le_exp` with the explicit threshold `max 1 ⌈(a+1)! / c^(a+1)⌉` | upstream proof; the integer-threshold form of `Real.isLittleO_pow_exp_atTop` |
| `rpow_le_const_mul_exp` | `Real.rpow_le_one`, `Real.rpow_le_rpow_of_exponent_le`, `Real.rpow_natCast`, `Real.pow_div_factorial_le_exp` | upstream proof |
| `exists_rpow_le_exp_rpow` | `rpow_le_const_mul_exp` applied to `L ^ α` with exponent `P / α + 1`, `Real.rpow_mul`, `Real.rpow_add` | upstream proof |
| `summable_inv_sq_shift` | `summable_nat_add_iff`, `Real.summable_nat_pow_inv` | upstream proof; two-lemma consequence of Mathlib |
| `inv_sq_tail_le_three_fourths` | `summable_inv_sq_shift`, `Summable.hasSum`, `HasSum.tendsto_sum_nat`, `Finset.sum_range_sub'`, `Summable.sum_add_tsum_nat_add`, telescoping `1/(m+3)² ≤ 1/(m+2) − 1/(m+3)` | upstream proof |

The Mathlib names above were each confirmed with `#check` in the pinned Mathlib
(`fc4f59e5…`) before use. `Real.log_le_rpow_div` is in
`Mathlib/Analysis/SpecialFunctions/Pow/Real.lean` and `Real.summable_nat_pow_inv` in
`Mathlib/Analysis/PSeries.lean`.

## How this module relates to what was already on main

Before writing, I ran the lemma index of toolkit `main` (`55e977b`) on each drafted statement
(`related --statement`, then `search --text` and `search --name` on the key constants). No
theorem on `main` restates any statement here; the module imports nothing but Mathlib. The
results of `scripts/lemma_index.py dupcheck` against `main` are summarised in the delivery
report: nine public theorems, seven with a theorem on `main` scoring 0.45 or more outside
their module, highest score 0.78, none at 0.80. Each pair was read; the relationships:

* `log_le_two_sqrt` vs `TwistedGRHResidue.sqrt_mul_log_mono` (0.78), `GoldbachCircleToolkit.hstat_sup_bound`
  and `hstat_sup_crude` (0.75): the first is monotonicity of `√x * log x` on the naturals, the
  other two are concrete numerical bounds; none is an upper bound of `log x` by `c * √x`.
* `exists_rpow_le_exp_rpow`, `exists_pow_le_exp_linear` vs `GoldbachCircleToolkit.HadicTaperedSlot.rpow_exp_upper_bound`
  (0.71, 0.58): that is the maximum bound `x ^ a * exp (−b x) ≤ (a / (b e)) ^ a`, a different
  statement (it does not drop the exponential factor and has no threshold).
* `summable_log_rpow_div_rpow`, `summable_inv_sq_shift` vs `ZetaZeroDensityFoundation.summable_rvM_inv_sq_majorant`
  (0.67, 0.50): that is one concrete summable sequence; this module states the general criterion.
* `summable_inv_sq_shift` vs `ZetaZeroDensityFoundation.summable_nontrivialZetaZeros_inv_norm_sq`
  (0.49): summable over the zeros of zeta, a different index set.
* `log_le_four_rpow_quarter` vs `GoldbachCircleToolkit.ElementaryWindowBounds.rpow_le_rpow_of_log_le`
  (0.56) and `GoldbachCircleToolkit.DIProposition3RowSumEpsilon.one_add_log_floor_le_rpow` (0.55):
  the first compares two negative powers, the second bounds `1 + log ⌊N⌋` by `(1 + 1/δ) N ^ δ`.
* `rpow_one_add_inv_log` vs `JunkValueKit.rpow_zero_zero` (0.46): unrelated (`0 ^ 0 = 1`).
* Below the cutoff but worth naming: `TwistedGRH.sum_inv_succ_sq_le` (0.43 against
  `inv_sq_tail_le_three_fourths`) bounds the finite sums `∑_{j < J} (j+1)⁻²` by `2`.

## How often upstream re-proves these

A read-only text scan of `lean/Conjectures` in `goldbach-proofs` at `1e0dc60e`, outside
`Cuts/` and the `Refuted*` files, counting the files that have a declaration line
`theorem NAME` or `lemma NAME` at the start of a line (indentation allowed, the name followed
by a separator or the end of the line); suffixed variants (`NAME_K`, `NAME_29d`) are not
counted:

`rpow_one_add_inv_log` 39, `log_le_two_sqrt` 28, `summable_inv_sq_shift` 26,
`inv_sq_tail_le_three_fourths` 26, `log_le_rpow_div` 17, `summable_log_rpow_div_rpow` 16,
`log_le_four_rpow_quarter` 14, `rpow_le_const_mul_exp` 14, `exists_rpow_le_exp_rpow` 14,
`exists_pow_le_exp_linear` 5. The scan matches names; it is a guide to what recurs, not
evidence of correctness.

Suffixed variants, outside `Cuts/` and `Refuted*`, found with a text search for
`theorem NAME_…` and `lemma NAME_…`: `log_le_rpow_div_of_pos` (same statement as
`log_le_rpow_div`), `log_le_four_rpow_quarter_29d` and `exists_pow_le_exp_linear_29d` (same statements as their
unsuffixed names), and two different statements that are not in this
kit, `log_le_two_sqrt_div_e` (`log t ≤ 2 * √t / e`) and `log_le_rpow_div_exp`.

## Axioms

Each of the nine public theorems depends on `propext`, `Classical.choice` and `Quot.sound`,
and on nothing else. The audit of the module (one `#print axioms` line per public theorem)
ends with `9 with standard axioms-or-other, 0 with none, 0 non-standard, 0 missing, sorryAx
absent`, exit 0. No `sorry`, `admit`, `axiom`, `native_decide` or option setting appears in
the module or the demo, and both compile with zero warning lines.

## Verification

All checks were run on `main` at `4f2fd13` with the four files of this kit added, against the
pinned toolchain (Lean 4.36.0, Mathlib as locked by `lean/lake-manifest.json`).  Module and demo
compile with exit code 0 and no warning line.  The research desk's word list finds nothing in
either file.  The delivery fragment export passes.  Through the delivery pipeline (fragment
plan, export, assembly) the assembled file with one `#print axioms` line per declaration compiles
once with `9/9 axiom lines, 0 non-standard, 0 missing, sorryAx absent` and no warning line, and
`scripts/verify_full_mathlib.py` on the first declaration passes.  The commands and exit codes
of the repository checks (guard, catalog, links, unit tests, and the pull-request gate run
locally) are in the pull request.

## Generation and review

Generated with GLM-5.4 inside DeepSeek Harness. Review level: I compared every row of the
first table with the upstream files at `1e0dc60e`, confirmed every Mathlib name used with
`#check` in the pinned Mathlib, compiled the module and the demo, and read the axiom line of
every public theorem.
