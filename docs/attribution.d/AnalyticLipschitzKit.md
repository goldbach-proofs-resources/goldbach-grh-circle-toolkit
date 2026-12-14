# AnalyticLipschitzKit — attribution

## Nature of the contribution

**Adapted, in part.**  Four statements and their proofs are taken from the upstream repository;
the four remaining statements are new corollaries of, or parametrised forms of, those four.

Upstream repository: `CGAndGameEngineLearner/goldbach-proofs` at commit `1e0dc60e`
(`1e0dc60e5bc64dbdfb38f1774c72b0ea4f41ada8`), licensed under Apache-2.0, the same licence as
this repository.  All files read are under `lean/Conjectures/`, outside `Cuts/` and the
`Refuted*` files.  I did not open `openai/math`; I reproduce the notices that the
`goldbach-proofs` files carry, and I cannot say whether `openai/math` carries a copyright line
of its own.

## Sources and licence notices

The four upstream declarations, with the file each was read from and that file's header,
verbatim.  Every one of them is re-proved, with the same statement, in many other upstream
files (counts below); the file named is the one I compared against.

| Upstream declaration | File and line | Header of that file |
| --- | --- | --- |
| `line_growth_lipschitz` | `lean/Conjectures/EmberEdisonNumberTheory/OaiDickmanSquarefreeCharacterEstimate/PrimeGaps/ZeroFreeBounds.lean`, line 158 | see (1) |
| `horizontal_growth_lipschitz` | `lean/Conjectures/EmberEdisonNumberTheory/OaiLargePrimeGapDensity/PrimeGaps/PrincipalGrowth.lean`, line 58 | see (2) |
| `horizontal_growth_lipschitz` (second copy read) | `lean/Conjectures/Goldbach/AgfImagQnegTwentythreeMitsuiTernaryTheorem/CosetLograngeAp.lean`, line 55 | see (3) |
| `half_plane_lipschitz` | `lean/Conjectures/EmberEdisonNumberTheory/OaiDickmanSquarefreeCharacterEstimate/JointDickman/CharacterZeroFreeStrip.lean`, line 15 | see (4) |
| `eq_on_right_halfPlane` | `lean/Conjectures/Goldbach/DeepThreeQuartersExceptionalZeroCriterion.lean`, line 360 | see (5) |

(1) `ZeroFreeBounds.lean`, lines 3–6:

> ```
> /-
> Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/PrimeGaps/ZeroFreeBounds.lean
> Apache License 2.0.
> -/
> ```

(2) `PrincipalGrowth.lean`, lines 3–9:

> ```
> /-
> SPDX-License-Identifier: Apache-2.0
> Adapted from openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
> https://github.com/openai/math
> Source OAI.NumberTheory.PrimeGaps.PrincipalGrowth
>
> -/
> ```

(3) `CosetLograngeAp.lean`, lines 4–7:

> ```
> -- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
> -- Regrouped from CosetLograngeAp (goldbach-proofs, revision 72323dcf46cb628720ed5f31cbeeb2a294885b2a).
> -- OpenAI, openai/math, lean/OAI/NumberTheory/PrimeGaps, f5702854040e97fa7675c21ba37a9608f5f92dd3.
> -- DFQDZZ, goldbach-proofs PR #316, e4ab24712555ae8c2c926adf19d368a9fb392c35.
> ```

(4) `CharacterZeroFreeStrip.lean`, lines 3–6:

> ```
> /-
> Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/CharacterZeroFreeStrip.lean
> Apache License 2.0.
> -/
> ```

(5) `DeepThreeQuartersExceptionalZeroCriterion.lean`, lines 3–21, the whole module
documentation.  It does not name a source for `eq_on_right_halfPlane` in particular; the licence
of the file is that of the repository, Apache-2.0.

> ```
> /-!
> Criterion for the frozen pointwise three-quarters bound on deep arcs.
> No hypothesis on the real parts of the zeros is used. The formula keeps the
> signed multiplicities of the enclosed zeros. An average over contour abscissae
> bounds the left edge using local zero counts and an integrable product kernel.
> At polynomial height the entire error is bounded at the oscillatory window scale.
> Local Jensen bounds then fix the cutoff at the critical line, strictly excluding
> zeros on the line itself. Finite character inversion recovers the prime sum.
>
> The analytic growth, Jensen disk, logarithmic derivative and rectangle
> residue estimates are adapted from DNZJSJ, goldbach-proofs PR #2486,
> commit f3613cf846dfb3e7fe7d04fe6ce51c6ee25e7d4f (Apache-2.0).
> The Mellin window and inversion use the same integer endpoints as the
> conditional three-quarters proof. The right-half count, shared edge
> selection and two-sided truncation estimate below do not use Dirichlet GRH.
> The per-ordinate oscillatory bounds are from 34245621, PR #2511, at
> cba708bd00210b8e17a7f7f9d5e48b74599f48c5. The rational-approximation and main-term estimates
> are adapted from Esythium, PR #2512 at 9117b0e8465c7323ed09c4673b5ceac9a7ef8118.
> -/
> ```

The notices name two different revisions of `openai/math` (`0a7d702b…` in (1), (2), (4);
`f5702854…` in (3)).  I reproduce each as written and did not try to reconcile them.

## Declaration by declaration

| Upstream declaration | What was taken | Here |
| --- | --- | --- |
| `line_growth_lipschitz` | statement and proof | `line_growth_lipschitz` |
| `horizontal_growth_lipschitz` | statement and proof | `horizontal_growth_lipschitz` |
| `half_plane_lipschitz` (upstream `private theorem`) | statement and proof | `half_plane_lipschitz` |
| `eq_on_right_halfPlane` (upstream `private theorem`) | statement and proof | `eq_on_right_halfPlane` |

The four statements are the upstream statements token for token, with spacing normalised.  The
four proofs are the upstream proofs with spacing normalised and nothing else; `open Complex
Metric Topology` replaces the upstream `open Complex Filter Topology` (the third and fourth
files open other namespaces again).  No tactic was replaced and no new mathematical argument was
added.  I compared each of the four with the upstream file line by line, and I collected the
statement of every definition of each of the three names under `lean/Conjectures` (whitespace
normalised): each name has exactly one statement across all its definitions, 39, 38 and 27
files respectively outside `Cuts/`, and it is the one restated here.

The task description says that the set `{s | ‖s‖ + 2 ≤ 4 * (|t| + 2)}` is not convex in
general.  It is: the condition is `‖s‖ ≤ 4 * (|t| + 2) - 2`, and `4 * (|t| + 2) - 2 ≥ 6`, so
the set is a closed ball, intersected with a closed half-plane (and, in the horizontal
statement, with a line).  That is why both Lipschitz statements are a direct application of
`Convex.norm_image_sub_le_of_norm_deriv_le` on a convex set, as in the upstream proofs, and no
bootstrapping from a cruder bound is needed.

## Statements that are new, with proofs that are not upstream's

| Declaration | Statement | Proof |
| --- | --- | --- |
| `half_plane_lipschitz_of_differentiableAt` | `half_plane_lipschitz` without the global hypothesis: `f` differentiable only at the points `s` with `a ≤ s.re` and `‖s‖ ≤ R` | the upstream proof of `half_plane_lipschitz`, passing the weaker hypothesis straight to `Convex.norm_image_sub_le_of_norm_deriv_le`, which over `ℂ` needs differentiability at the points of the convex set only |
| `horizontal_line_lipschitz` | `horizontal_growth_lipschitz` with the abscissa, the ordinate and the radius as parameters | the upstream proof of `horizontal_growth_lipschitz` with `1` and `4 * (|t| + 2) - 2` replaced by `a` and `R` |
| `eqOn_right_halfPlane` | `eq_on_right_halfPlane` with the conclusion `Set.EqOn f g {z | 0 < z.re}` | `fun z hz => eq_on_right_halfPlane hf hg hfg hz` |
| `eq_on_halfPlane_re_gt` | `eq_on_right_halfPlane` with both abscissae as parameters: differentiable on `a < re`, equal on `c < re`, `a ≤ c`, hence equal on `a < re` | the upstream proof of `eq_on_right_halfPlane` with `0` and `1` replaced by `a` and `c` and the anchor `2 : ℂ` by `c + 1 : ℂ` |

Motivation for the new statements: `half_plane_lipschitz_of_differentiableAt` and
`horizontal_line_lipschitz` are the forms in which the two upstream shapes are the same
statement, and they remove the global hypothesis of `line_growth_lipschitz`, which the
convex-set lemma does not need.  `eq_on_halfPlane_re_gt` covers, in one statement, the uses in
which the two abscissae are not `0` and `1`.  None of them is used by the demo in place of the
upstream statements.

## How this module relates to what was already on main

I ran `scripts/lemma_index.py dupcheck` against `main` at `55e977b`.  Of the eight public
theorems, one has a theorem on `main` scoring 0.45 or more outside its module, and nothing
reaches 0.80.  The full output is in the kit report, not repeated here.

* `half_plane_lipschitz`, 0.47 against `ZetaZeroDensityFoundation.borel_caratheodory_ball`
  (`ZetaHadamardClosureKit`).  I read both: that theorem is the Borel–Carathéodory inequality
  (a bound on `Re h` on a disk gives a bound on `‖h‖` on the half-radius disk) and has nothing
  to do with a Lipschitz bound; the score comes from shared tokens (`Differentiable ℂ`,
  `closedBall`, `‖·‖ ≤`).  Not a restatement.
* Below the cutoff, the closest neighbours are all norm bounds on specific functions
  (`riemannZeta_norm_le_of_re_pos`, `zeta1_norm_bound`, `norm_ramare_weight_le`), not
  Lipschitz statements.

A text search of the `main` index for `lipschitz`, `convex`, `analyticOnNhd`, `preconnected`,
`eventuallyEq`, `halfPlane` returns nothing.  Several kits on `main` use
`Convex.norm_image_sub_le_of_norm_deriv_le` and `AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`
inside their own proofs (`KuznetsovJTransformRZeroKit`, `DirichletLRealNonvanishingKit`,
`ZetaZeroDensityKit`, `RieszLinnikGRHKit`, `PlancherelMellinPrimeKit`, among others); none
offers the generic statement.  The generic statements that this module rests on are in Mathlib
itself and are cited in the docstrings; the module adds the half-plane and disk shapes only.

## How often upstream re-proves these

A read-only scan of `lean/Conjectures` in `goldbach-proofs` at `1e0dc60e`, outside `Cuts/` and
the `Refuted*` files, counting the files that have a declaration line `theorem NAME` at the
start of a line (indentation allowed):
`line_growth_lipschitz` 39, `horizontal_growth_lipschitz` 38, `eq_on_right_halfPlane` 27,
`half_plane_lipschitz` 1.  The scan matches names; it is a guide to what recurs, not evidence
of correctness.

## Key declarations

| Declaration | Content |
| --- | --- |
| `line_growth_lipschitz` | `‖deriv f s‖ ≤ D` on `1 ≤ s.re`, `‖s‖ + 2 ≤ 4 * (|t| + 2)`, `f` differentiable, gives `‖f z - f w‖ ≤ D * ‖z - w‖` there |
| `half_plane_lipschitz` | the same with `a ≤ s.re` and `‖s‖ ≤ R` |
| `half_plane_lipschitz_of_differentiableAt` | `half_plane_lipschitz` with differentiability only on the set |
| `horizontal_growth_lipschitz` | `‖deriv f s‖ ≤ D` on the line `1 ≤ s.re`, `s.im = t`, inside the disk, `f` differentiable on the line, gives the Lipschitz bound on the line |
| `horizontal_line_lipschitz` | the same with `a`, `t`, `R` as parameters |
| `eq_on_right_halfPlane` | differentiable on `0 < re`, equal on `1 < re`, gives equal on `0 < re` |
| `eqOn_right_halfPlane` | the same with a set-level conclusion |
| `eq_on_halfPlane_re_gt` | the same with both abscissae as parameters |

## Axioms

Zero external axioms.  All eight public theorems depend on `propext`, `Classical.choice` and
`Quot.sound` only.  No `sorry`, `admit`, `axiom`, `unsafe`, `native_decide` or
`implemented_by` appears in the module or the demo, and neither file sets an option.

## Numerical evidence, and what it is not

The demo computes one instance of each Lipschitz statement and one value of the uniqueness
statement; none of it is evidence for the general statements, which are proved.  For
`line_growth_lipschitz` applied to `z ↦ z ^ 2` the demo reads the bound at `t = 0`, `z = 1`,
`w = 2`, where the two sides are `3` and `16`.  For `eq_on_right_halfPlane` it evaluates the
conclusion at `1/2 + I/4`.  The second demo function, `z ↦ z + ((z.im - t) : ℂ) ^ 2`, is used
to show that `horizontal_growth_lipschitz` only needs differentiability on the line: its square
term is little-o of `z - s` at each point of the line.  The demo does not prove that this
function fails to be differentiable off the line, and the docstring does not claim it.

## Verification

All checks were run on `main` at `55e977b` with the four files of this kit added, against the
pinned toolchain (Lean 4.36.0, Mathlib as locked by `lean/lake-manifest.json`).  The module and
the demo compile with exit code 0 and no warning line; `to_delivery_fragment.py` passes; through
the delivery pipeline (`plan_fragments`, `to_delivery_fragment`, `assemble_module`) the
assembled self-contained file with one `#print axioms` line per declaration compiles once with
`8/8 axiom lines, 0 non-standard, 0 missing, sorryAx absent`, and `verify_full_mathlib.py`
passes on its first declaration.  The commands and exit codes of the repository checks (guard,
catalog, links, unit tests, the research desk's word list, and the pull-request gate run
locally) are in the pull request.  The whole-tree `verify.py` was not run locally.

## Generation and review

Generated with GLM-5.4 inside DeepSeek Harness.  Review level: I compared each of the four
adapted declarations and proofs with the upstream file line by line, copied the five licence
notices from the files themselves, compiled the module and the demo with every warning removed
rather than filtered, read the `#print axioms` line of each of the eight declarations twice
(module and assembled fragment), read the one theorem on `main` that scores 0.45 or more, and
checked that every Mathlib name used exists by `#check` before writing it.
