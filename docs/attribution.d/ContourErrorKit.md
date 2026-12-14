# ContourErrorKit — attribution

## Nature of the contribution

**Adapted.**  The two main statements, their docstrings and their proofs are taken verbatim
(whitespace apart) from the upstream repository.  The unit-scale corollary `contour_error_le` is
new.

Source: the namespace `Goldbach` of two files of `CGAndGameEngineLearner/goldbach-proofs` at commit
`1e0dc60e`, each carrying an identical copy:

* `lean/Conjectures/Goldbach/GrhProgressionError.lean`, lines 3326–3365;
* `lean/Conjectures/Goldbach/BlueLinnikSubpowerTripleVariance/ArcMellinBase.lean`, lines 1268–1307.

The upstream repository is Apache-2.0 (the file `LICENSE` at its root).  Neither copy carries a
licence or source notice of its own; neither file contains a notice about `openai/math` or an
`Upstream module OAI.…` comment, so there is none to reproduce here.  The nearest notices are the
following.

The header of the `ArcResidues` section of `ArcMellinBase.lean` (lines 931–934), which contains
the second copy, says, verbatim:

> Portions of GrhProgressionError by subfish-zhou, commit
> bda6b09d27a8fb11511be83d7b648d1b9a91e6c5. The common contour results
> and the GRH definition come from DeepThreeQuartersExceptionalZeroCriterion,
> avoiding duplicate declarations when this is combined with LinnikTripleCenteredEnergy.

The copy in `GrhProgressionError.lean` sits in its own `namespace Goldbach` block (lines 3324–3367)
without a notice.  Earlier in that file, lines 2915–2917 point to PrimeNumberTheoremAnd's
`ResidueCalcOnRectangles.lean` (commit `2c476fa6441c607096d93c8fc7ac0a227a655dae`, Apache 2.0),
but that notice introduces `rectBoundaryIntegral` and the logarithm argument on a rectangle, not
the two theorems taken here.

What I checked, and what I could not:

* I compared both theorems, docstrings included, with both upstream copies after collapsing
  whitespace: all four texts agree.
* `DeepThreeQuartersExceptionalZeroCriterion.lean`, which the header above names, defines neither
  theorem (a text search for `contour_error`, `scaled_contour` and `vertical_contour` finds nothing
  in it).  Which results that header means by the common contour results, I cannot say.
* Commit `bda6b09d…` is not reachable in the clone I read, so I could not check it.  The author
  attribution above is the header's, not mine: `git blame` on lines 3329–3365 of
  `GrhProgressionError.lean` names only the merge-train commit of pull request #10079.

What was taken, theorem by theorem:

| Upstream declaration | What was taken | Here |
| --- | --- | --- |
| `Goldbach.scaled_contour_error_le` | docstring, statement and proof, verbatim | `GoldbachCircleToolkit.ContourError.scaled_contour_error_le` |
| `Goldbach.vertical_contour_error_le` | docstring, statement and proof, verbatim | `GoldbachCircleToolkit.ContourError.vertical_contour_error_le` |

One difference from the automated scan that produced this candidate, not from upstream.  The scan
listed `scaled_contour_error_le` with an additional binder `[IsCountablyGenerated l]`.  Upstream
has no such binder on that theorem (I read the header of each of its 26 definitions in the
non-cut files; none has it) and the proof needs none (it uses `le_of_tendsto` and `filter_upwards`
only), so the stronger upstream form is the one shipped; it applies wherever the scanned form
would.  The binder belongs on
`vertical_contour_error_le`, where each of its 26 upstream definitions has it and
`MeasureTheory.intervalIntegral_tendsto_integral` in Mathlib requires it, and that theorem keeps it.

Statements that are new, with proofs that are not upstream's:

| Declaration | Statement | Proof |
| --- | --- | --- |
| `contour_error_le` | the case `scale = 1` of `scaled_contour_error_le`, with `1 • (main - Z i)` already folded to `main - Z i` | `scaled_contour_error_le` at `scale = 1`, after rewriting the identities with `one_smul`; `simpa` folds `1 / 1`, `1 • _` and `1 * _` |

## How this module relates to what was already on main

I ran `scripts/lemma_index.py dupcheck` against `main` at `55e977b`.  Of the three public theorems,
one has a theorem on `main` scoring 0.45 or more outside its module, and the highest score is 0.45.
None reaches 0.80.

* `contour_error_le` (0.45 against `GoldbachCircleToolkit.LowDegreeMajorant.two_block_direct_sum`).
  That theorem is the eventual triangle inequality for a decomposition `P = L + H` along `𝓝 0`: no
  limit, no main term.  `contour_error_le` bounds the limit of a family along any filter `l`;
  neither statement implies the other.  The relation is named in the docstring.
* `scaled_contour_error_le` scores at most 0.30 and `vertical_contour_error_le` at most 0.27, the
  latter against `MontgomeryPairCorrelation.vertical_contour_shift_of_differentiableOn` and
  `vertical_contour_shift_finite_poles`, which state a shift of a vertical integral across a strip,
  not a bound obtained from a limit of identities.

Before writing, I ran `lemma_index.py related --statement` on both statements: the closest hits
scored 0.42 and 0.24, and a text search for `intervalIntegral_tendsto_integral` over the statements
on `main` returned nothing.  That Mathlib theorem is used inside proofs of `MontgomeryContourKit`,
`MontgomeryCoreKit` and `RieszLinnikGRHKit` (a text search of the sources; I read the passage in
`MontgomeryContourKit`, which serves a concrete kernel), and no statement on `main` carries the
abstract passage from a limit of identities to a bound on the main term.

## How often upstream re-proves these

A read-only text scan of `lean/Conjectures` in `goldbach-proofs` at `1e0dc60e`, outside `Cuts/` and
the `Refuted*` files, counting the files that define each declaration name:
`scaled_contour_error_le` 25, `vertical_contour_error_le` 25.  The scan matches names; it is a guide
to what recurs, not evidence of correctness.

## Key declarations

| Declaration | Content |
| --- | --- |
| `scaled_contour_error_le` | from `R i = L i + scale • (main - Z i) + H i` eventually along `l`, `R` tending to `fullRight` and `H` to `0`: `‖(1 / scale) • fullRight - main‖ ≤ (1 / scale) * Lbound + Zbound` |
| `vertical_contour_error_le` | the same for `R i = ∫ t in lower i..upper i, f t` with `f` Bochner integrable and the endpoints diverging, at scale `2 * Real.pi` |
| `contour_error_le` | the unit-scale case: `‖fullRight - main‖ ≤ Lbound + Zbound` |

## Axioms

Zero external axioms.  All three public theorems depend on `propext`, `Classical.choice` and
`Quot.sound`.  No `sorry`, `admit`, `axiom`, `unsafe`, `native_decide` or `implemented_by` appears in
the module or the demo, and the module sets no option.

## Numerical evidence, and what it is not

None is offered and none is needed: every statement is proved.  The demo instantiates both main
theorems on small concrete data and evaluates the resulting bounds.  In the real line, along `𝓝 0`,
the identities `3 = 1 + 2 • (1 - t) + 2 * t` give the bound `‖(1 / 2) • 3 - 1‖ ≤ 3 / 2`, and the demo
also proves that the left side is `1 / 2`.  In the complex plane, with `f` the indicator of `[-1, 1]`
(integral `2`) and the rectangles `[-n - 2, n + 2]`, the kit gives the bound
`‖(1 / (2π)) • 2 - (1 / (2π))‖ ≤ 1 / (2π) + 1`, and the demo also proves that the left side is
`1 / (2π)`.  The demo proves these equalities; it does not evaluate anything numerically.

## Verification

All checks were run on `main` at `55e977b` with the four files of this kit added, against the
pinned toolchain (Lean 4.36.0, Mathlib as locked by `lean/lake-manifest.json`): the module and the
demo compile with exit code 0 and no compiler warning; `to_delivery_fragment.py` passes; through
the delivery pipeline (`plan_fragments`, `to_delivery_fragment`, `assemble_module`) the assembled
self-contained file with one `#print axioms` line per declaration compiles once with
`3/3 axiom lines, 0 non-standard, 0 missing, sorryAx absent`, and `verify_full_mathlib.py` passes
on the first declaration.  The commands and exit codes of the repository checks (guard, catalog,
links, unit tests, the research desk's word list, and the pull-request gate run locally) are in
the pull request.  The whole-tree `verify.py` was not run locally.

## Generation and review

Generated with GLM-5.4 inside DeepSeek Harness.  Review level: I compared both theorems with both
upstream copies after collapsing whitespace, read the section structure and every notice of both
upstream files, compiled the module and the demo with every warning removed rather than filtered,
and read the `#print axioms` line of each of the three declarations.
