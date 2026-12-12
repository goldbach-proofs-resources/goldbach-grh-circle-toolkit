# AnalyticEstimatesKit — attribution

## Nature of the contribution

**Adapted.**  The seven statements are those of `lean/Conjectures/Goldbach/VinogradovThreePrimes.lean`
in `CGandGameEngineLearner/goldbach-proofs` (Apache-2.0, the same licence as this repository) at
`909c90c7`; that repository carries no separate copyright or notice line for the file.  Six of the
proofs are upstream's.  `finite_positive_lower` is proved here through `Finset.exists_min_image`
instead of by induction on the set; upstream's induction is the same argument spelled out.

| Declaration | Statement | Proof |
| --- | --- | --- |
| `eventually_log_rpow_le_rpow` | upstream | same as upstream (from `isLittleO_log_rpow_rpow_atTop`) |
| `finite_positive_lower` | upstream | rewritten (`Finset.exists_min_image`) |
| `power_series_tail_bound` | upstream | same as upstream |
| `analyticAt_iteratedDeriv_local` | upstream | same as upstream |
| `vertical_contDiff` | upstream | same as upstream |
| `vertical_iteratedDeriv` | upstream | same as upstream |
| `fourierInv_decay` | upstream | same as upstream (from `Real.fourier_iteratedDeriv`) |

## Why a mixed bag

These seven have nothing to do with each other mathematically.  What they share is that each is
a few lines long, sits behind Mathlib lemmas that are not easy to find by name, and is re-proved
in dozens of independent tasks.  A per-task scan of `lean/Conjectures` in the upstream repository
(one task = `Conjectures/<Problem>/<TaskName>`, certificate packages excluded) finds
`eventually_log_rpow_le_rpow` defined in 41 tasks and each of the other six in 31.  The scan
matches names; it is a guide to what recurs, not evidence of correctness.

Before writing it I checked two things: that the repository has no declaration of these names,
and — by searching for the statements rather than the names — that no existing kit states them.
The nearest miss was in the other direction: a family of Abel-summation lemmas next to these in
the upstream file (`cpow_sub_eq_mul_intervalIntegral`, `norm_intervalIntegral_cpow_le`) turned out
to be already in `RegularizedLSeriesMellinKit` as `cpow_one_sub_sub_one_eq_mul_integral` and
`norm_integral_cpow_neg_le`, so they are not in this kit.

## Key declarations

| Declaration | Content |
| --- | --- |
| `eventually_log_rpow_le_rpow` | `(log x) ^ a ≤ x ^ s` eventually, for `s > 0` |
| `finite_positive_lower` | a positive lower bound on a finite set |
| `power_series_tail_bound` | the tail of a power series with `abs (a n) ≤ M / r ^ n` |
| `analyticAt_iteratedDeriv_local`, `vertical_contDiff`, `vertical_iteratedDeriv` | an analytic function along `t ↦ z + a * t` |
| `fourierInv_decay` | `abs (𝓕⁻ g u) ≤ M / abs u ^ n` when the `n`-th derivative has `L ^ 1`-norm at most `M` |

## Axioms

Zero external axioms.  All seven public theorems depend only on `propext`, `Classical.choice` and
`Quot.sound`.  No `sorry`, `admit`, `axiom`, `unsafe`, `native_decide` or `implemented_by` appears
in the code of the module or the demo, and the module sets no option.

## Numerical evidence, and what it is not

None is offered and none is needed.  The demo instantiates each estimate once; the one numerical
claim it makes, that the tail bound at `r = 1`, `z = 1 / 2`, `N = 3` is `1 / 4`, is computed by
`norm_num` from the kit's bound.

## Two process notes for the reviewer

**1. A wrong example.**  A first draft of the demo instantiated `power_series_tail_bound` with
coefficients `a n = 1`, `M = 1` and `r = 2`, which requires `abs 1 ≤ 1 / 2 ^ n` and is false.  The
compiler refused the side condition.  The kit was right and the example was wrong; the example now
has `r = 1`.

**2. The demo needs `simpa`, not `exact`.**  Stating the kit's bound at `r = 1` leaves a factor
`z / 1` on the right, and asking the elaborator to unfold division on `ℝ` to match the two sides
runs past the default heartbeat limit.  `simpa` closes it.

## Generation and review

Generated with GLM-5.4 inside DeepSeek Harness, compiled against the pinned Lean 4.36.0
(commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and Mathlib `fc4f59e5…`.  Review level: the
module was compiled as a whole with every compiler warning removed rather than filtered, and the
`#print axioms` line of each of the seven declarations was read.
