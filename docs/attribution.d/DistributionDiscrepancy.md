# Comparing measures using cumulative counts

[Lean module](../../lean/GoldbachCircleToolkit/DistributionDiscrepancy.lean) · [Examples](../../lean/Examples/DistributionDiscrepancyDemo.lean)

Suppose two finite positive measures $\mu,\nu$ are supported on $[l,h]$ and
their masses on every interval $(-\infty,t]$ differ by at most $\delta$.
For a real function $f$ of bounded variation, `integral_bound` gives

$$
\left|\int f\,d\mu-\int f\,d\nu\right|
\le |f(h)|\,|\mu(\mathbb R)-\nu(\mathbb R)|
    + V_{[l,h]}(f)\,\delta.
$$

The first term matters even for a constant function. For equal masses it drops out.
The example with point masses at zero and one and a unit jump at one half attains
the coefficient one on the variation term.

## Why it works

Control of closed lower rays extends to open rays by monotone convergence.
Layer cake then controls the integral of any bounded, nonnegative decreasing function.
For $x\in[l,h]$, let $v(x)$ be the variation of $f$ on $[x,h]$. The two functions

$$
g(x)=\tfrac12(v(x)+f(x)-f(h)),\qquad
k(x)=\tfrac12(v(x)-f(x)+f(h))
$$

are decreasing and nonnegative, with $g(l)+k(l)=V_{[l,h]}(f)$.
Clamp their arguments to the interval so that the comparison works on the whole line.
Use $f(h)+g-k$ on the support. No continuity or choice of one-sided values at atoms is required.

## Products

For each coordinate $j$, supply a marginal discrepancy bound $\delta_j$ and a
bound $V_j$ on the variation of the corresponding one-variable section, uniform
over all settings of the other coordinates in the box. For product probability
measures, `probability_bound` bounds the integral discrepancy by

$$
\sum_j V_j\,\delta_j.
$$

The function must be measurable. A path along the edges of a coordinate rectangle
bounds its size by the value at the lower corner in absolute value plus the sum
of the variation bounds. The result needs only variation along the individual axes.

For general finite product measures, `product_bound` takes a bound $B$ on
the absolute value of the function on the box and upper bounds $M_i$ on both
marginal masses. Its estimate is

$$
\sum_j \left(\prod_{i\ne j}M_i\right)
  \left(B\,|\mu_j(\mathbb R)-\nu_j(\mathbb R)|+V_j\delta_j\right).
$$

Replacing one marginal at a time gives the product factor directly, including
when a marginal has mass zero.

## Attribution

Adapted by @allezgavin with OpenAI GPT-6.3 Astra in Codex CLI 0.179.0 from the
author's [published cumulative estimates](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/8539acdd5242fba985133def60b8c476862336a8/lean/Conjectures/Goldbach/RoughProfileMajorApproximation/Cumulative.lean).
The original file carries no separate copyright or license notice. The source
repository uses the [Apache License, Version 2.0](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/8539acdd5242fba985133def60b8c476862336a8/LICENSE).
The comparison on lower rays, the variation inequality on final intervals and
the Fubini argument are adapted from that file.
The new implementation anchors the decomposition at the right endpoint,
distinguishes mass error from variation, and permits a different bound in every
coordinate. The Lean arguments use Mathlib, Jordan decomposition, layer cake
and Fubini's theorem. The examples and module are provided under Apache-2.0.
No mathematical priority or independent human review is claimed.
