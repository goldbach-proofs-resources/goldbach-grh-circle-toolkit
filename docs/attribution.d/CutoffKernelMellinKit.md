# CutoffKernelMellinKit — attribution

## Nature of the contribution

**Adapted, wholesale.**  All sixteen public statements, the three public definitions and their
proofs are taken from the upstream repository.  The only change in a proof is that one continuity
step is now a call to `LSeriesTermKit`, which isolates that same step from the proof of upstream.
Nothing in this module is new.

Source: `lean/Conjectures/Goldbach/BlueLinnikSubpowerTripleVariance/ArcMellinBase.lean` in
`CGandGameEngineLearner/goldbach-proofs`, lines 21 to 394 at commit `1e0dc60e`, namespace
`GoldbachSmoothing`.  The repository is Apache-2.0 (its `LICENSE` file), the same licence as this
one.  The file header says, verbatim:

> Portions of GrhProgressionError by subfish-zhou, commit
> bda6b09d27a8fb11511be83d7b648d1b9a91e6c5. The common contour results
> and the GRH definition come from DeepThreeQuartersExceptionalZeroCriterion,
> avoiding duplicate declarations when this is combined with LinnikTripleCenteredEnergy.

The header names `GrhProgressionError` by subfish-zhou as the origin of the block.  That file,
`lean/Conjectures/Goldbach/GrhProgressionError.lean` at the same commit, carries the same three
definitions (lines 63 to 70) and the same statements (lines 72 to 312).  I took the block from
`ArcMellinBase.lean` and compared the names; I did not compare the two files proof by proof.

| Upstream declaration | Lines | What was taken | Here |
| --- | --- | --- | --- |
| `triangle` | 28 | definition | `triangle` |
| `cutoff` | 31 | definition | `cutoff` |
| `kernel` | 34–35 | definition | `kernel` |
| `shift_nonzero` (private) | 37–41 | statement and proof | `shift_nonzero` (private) |
| `triangle_one_hasMellin` (private) | 43–68 | statement and proof | `triangle_one_hasMellin` (private) |
| `triangle_hasMellin` | 71–87 | statement and proof | `triangle_hasMellin` |
| `cutoff_hasMellin` | 90–99 | statement and proof | `cutoff_hasMellin` |
| `kernel_eq_interval` | 102–106 | statement and proof | `kernel_eq_interval` |
| `norm_kernel_le` | 109–124 | statement and proof | `norm_kernel_le` |
| `norm_kernel_le_tail` | 127–134 | statement and proof | `norm_kernel_le_tail` |
| `cutoff_continuous` | 136–138 | statement and proof | `cutoff_continuous` |
| `kernel_verticalIntegrable` | 140–192 | statement and proof | `kernel_verticalIntegrable` |
| `mellinInv_kernel_eq` | 195–206 | statement and proof | `mellinInv_kernel_eq` |
| `cutoff_eq_one` | 208–212 | statement and proof | `cutoff_eq_one` |
| `cutoff_eq_zero` | 214–217 | statement and proof | `cutoff_eq_zero` |
| `norm_cutoff_le_one` | 219–228 | statement and proof | `norm_cutoff_le_one` |
| `kernel_at_one` | 230–235 | statement and proof | `kernel_at_one` |
| `kernel_analytic` | 237–248 | statement and proof | `kernel_analytic` |
| `norm_cutoff_sub_sharp` | 260–297 | statement and proof | `norm_cutoff_sub_sharp` |
| `term_norm_vertical` (private) | 308–315 | nothing | `GoldbachCircleToolkit.LSeriesTerm.term_norm_vertical` on main |
| `term_continuous_vertical` (private) | 317–327 | nothing | `GoldbachCircleToolkit.LSeriesTerm.term_continuous_vertical` on main |
| `integrable_LSeries_mul_kernel` | 329–345 | statement; proof with one step replaced | `integrable_LSeries_mul_kernel` |
| `cutoff_tsum_eq_vertical` | 348–390 | statement; proof with the two private calls redirected | `cutoff_tsum_eq_vertical` |

How the two proofs differ from upstream's:

* `integrable_LSeries_mul_kernel`: upstream proves the continuity of `t ↦ LSeries a (σ + ti)`
  inline (lines 335 to 337), with Mathlib's `continuous_tsum` fed with its two private lemmas.
  Here that step is `GoldbachCircleToolkit.LSeriesTerm.continuous_LSeries_vertical`, which is the
  same three-line argument isolated in `LSeriesTermKit`, fed with `Summable.of_norm`.  The rest
  of the proof is upstream's.
* `cutoff_tsum_eq_vertical`: the proof is upstream's, with `term_norm_vertical` and
  `term_continuous_vertical` now the public copies of `LSeriesTermKit` instead of the private
  lemmas.  The statements are unchanged.

The upstream module also uses `open Complex` to write `VerticalIntegrable` for Mathlib's
`Complex.VerticalIntegrable`, and `Real.pi` for `π` in the inverse transform; both are kept, so
the statements read exactly as upstream's under a change of namespace.

What is not taken from the same file: the twisted versions of the last two theorems
(`smoothed_twist_eq_vertical`, `integrable_twist_vertical`, `norm_twisted_smoothing_error`,
lines 404 to 453), which depend on the upstream vocabulary `LFunction`, `logDeriv` and
`twistedCoefficient`; and everything from line 496 on (the horizontal-line bounds of the kernel,
the smoothed contour error and the height sequences).

## How this module relates to what was already on main

I ran `scripts/lemma_index.py dupcheck` against `main` at `cf8654a` before opening the pull
request.  Of the sixteen public theorems, four have a theorem on `main` scoring 0.45 or more
outside their module, and the highest score is 0.54.  None reaches 0.80.  The pairs worth
reading side by side are named in the docstrings:

* `RegularizedLSeriesMellinKit` (not a dependency: this module then needs only the 123 lines
  of `LSeriesTermKit`, and deriving `triangle_hasMellin` from that kit would first need
  `triangle 1` and `rieszMeanKernel` to be equal on `Ioi 0` and `HasMellin` to be transported
  along that equality, which is not shorter than upstream's ten lines from Mathlib's
  `hasMellin_one_Ioc` and `hasMellin_cpow_Ioc`).  On `Ioi 0` the function `triangle 1` is
  its `rieszMeanKernel`, so `triangle_hasMellin` at `x = 1` is
  `GoldbachCircleToolkit.RegularizedLSeriesMellin.hasMellin_rieszMeanKernel` (0.42, under the
  cutoff), and the general case is that theorem through `mellin_comp_mul_left`, which is what
  upstream's proof is.  `kernel_eq_interval` (0.45) and
  `cpow_one_sub_sub_one_eq_mul_integral` are both readings of Mathlib's `integral_cpow`, for
  different intervals and different exponents.  `kernel_verticalIntegrable` (0.53) and
  `verticalIntegrable_one_div_mul_add_one` are the vertical integrability of two different
  kernels, `kernel x h` for `0 < σ` and `1 / (s (s + 1))` for `1 ≤ σ`; neither implies the
  other.  `norm_kernel_le` (0.41) and `norm_cpowTailIntegral_le` bound different integrals.
* `SmoothCompactMellinKit`.
  `GoldbachCircleToolkit.SmoothCompactMellin.mellin_eq_intervalIntegral` (0.54 against
  `kernel_eq_interval`) writes the Mellin transform of a function supported in `[a, b]` as an
  integral over `[a, b]`; `kernel_eq_interval` evaluates one such integral in closed form.
  Neither implies the other.
* Shape and name matches only.  `norm_cutoff_le_one` scores 0.46 against
  `TwistedGRH.abs_hth_le` and
  `GoldbachCircleToolkit.DirichletLRightHalfPlane.dirichletChar_norm_le_one`, which bound other
  functions and share the shape `‖ _ ‖ ≤ 1`; `kernel_at_one` scores 0.47 against
  `GoldbachCircleToolkit.FejerSpectralEnvelope.kernel_nonneg`, whose `kernel` is the Fejér
  kernel.
* `LSeriesTermKit` (imported).  `term_norm_vertical` and `term_continuous_vertical` are the
  public copies of the two private lemmas of the upstream block, and
  `continuous_LSeries_vertical` is the continuity step that upstream inlines in
  `integrable_LSeries_mul_kernel`; its own attribution card already says so.

## How often upstream re-proves these

A read-only text scan of `lean/Conjectures` in `goldbach-proofs` at `1e0dc60e`, outside `Cuts/`
and the `Refuted*` files, counting the files that have a declaration line `theorem NAME` at the
start of a line (indentation allowed, `private` allowed, the name followed by a separator or the
end of the line), restricted to the 26 files that also contain the definition
`def cutoff (x h t : ℝ) : ℂ := (triangle (x + h) t - triangle x t) / (h : ℂ)` of this block:
`shift_nonzero`, `triangle_one_hasMellin`, `triangle_hasMellin`, `cutoff_hasMellin`,
`kernel_eq_interval`, `norm_kernel_le`, `norm_kernel_le_tail`, `cutoff_continuous`,
`kernel_verticalIntegrable`, `mellinInv_kernel_eq`, `cutoff_eq_one`, `cutoff_eq_zero` in 26 files
each; `norm_cutoff_le_one`, `kernel_at_one`, `kernel_analytic`, `norm_cutoff_sub_sharp`,
`integrable_LSeries_mul_kernel`, `cutoff_tsum_eq_vertical` in 25 files each.  Without the
restriction, the names `norm_kernel_le` (37 files), `cutoff_eq_one` (28), `cutoff_eq_zero` (27)
and `kernel_analytic` (26) also count lemmas of the same name about other kernels and other
cutoffs (for instance `Erdos/P653.lean` and the private `norm_kernel_le` of
`EmberEdisonNumberTheory/LixiangBombieriVinogradovZeroDensity/AnalyticNumberTheory/AnalyticTools/OscillatoryGamma.lean`),
which are not this block.  The scan matches names; it is a guide to what recurs, not evidence of
correctness.

## Key declarations

| Declaration | Content |
| --- | --- |
| `triangle_hasMellin`, `cutoff_hasMellin` | the Mellin transform of `triangle x` and of `cutoff x h`, with convergence, for `0 < re s` |
| `kernel_eq_interval`, `kernel_at_one` | the kernel as the mean of `y ^ s / s` over `[x, x + h]`; its value `x + h / 2` at `s = 1` |
| `norm_kernel_le`, `norm_kernel_le_tail` | `‖kernel x h s‖ ≤ (x + h) ^ re s / ‖s‖` and the bound in `1 / (‖s‖ ‖s + 1‖)` |
| `kernel_verticalIntegrable`, `kernel_analytic` | integrability on `re s = σ > 0`, analyticity on `re s > 0` |
| `mellinInv_kernel_eq` | `mellinInv σ (kernel x h) y = cutoff x h y` |
| `cutoff_eq_one`, `cutoff_eq_zero`, `cutoff_continuous`, `norm_cutoff_le_one` | the cutoff is `1` up to `x`, `0` from `x + h`, continuous, of norm at most `1` |
| `norm_cutoff_sub_sharp` | the smoothed and the sharp sum differ by at most `h M` |
| `integrable_LSeries_mul_kernel`, `cutoff_tsum_eq_vertical` | the smoothed sum as an inverse Mellin integral of `LSeries a s * kernel x h s` |

## Axioms

Zero external axioms.  All sixteen public theorems depend on `propext`, `Classical.choice` and
`Quot.sound`, and on nothing else; the three definitions depend on no axiom.  This was read off
the `#print axioms` line of each of the sixteen declarations, both for the module as compiled
with its dependency and for the single assembled file that the delivery pipeline produces, on
which `scripts/verify_full_mathlib.py` was also run for `triangle_hasMellin`.  No `sorry`,
`admit`, `axiom`, `unsafe`, `native_decide` or `implemented_by` appears in the module or the
demo, and the module sets no option.

## Numerical evidence, and what it is not

None is offered and none is needed: every statement is proved.  The demo reads the kit on two
small cutoffs (`cutoff 10 3` and `cutoff 2 1`) and checks the values `1`, `2 / 3` and `0` of the
cutoff, the values `23 / 2`, `2` and `5 / 2` of the kernel and of the triangle transform at
`s = 1`, the recovery of the cutoff by the inverse Mellin integral at one point, and the bound
`h M` for the constant sequence `1` up to `5`.  It does not enumerate anything larger.

## Verification

All checks were run on the final files against the pinned Lean 4.36.0 and Mathlib `fc4f59e5…`;
the commands and exit codes are in the pull request.

## Generation and review

Generated with GLM-5.4 inside DeepSeek Harness.  Review level: I transcribed every row of the
first table from the upstream file line by line and compiled the module on the first attempt
without a change; I compiled the module and the demo with every warning removed rather than
filtered; I read the `#print axioms` line of each of the sixteen declarations in both audits
named under Axioms; and I read the four flagged pairs of `scripts/lemma_index.py dupcheck` side
by side with the main-side statements.  I did not compare the proofs of `ArcMellinBase.lean`
with those of `GrhProgressionError.lean` line by line, only the three definitions and the
statement signatures.
