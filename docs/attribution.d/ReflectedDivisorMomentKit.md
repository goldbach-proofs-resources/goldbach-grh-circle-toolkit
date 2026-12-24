# Reflected divisor moments

Author: hongwei-2026, with Warp assistance (OpenAI gpt-6.1-sol).
License: Apache-2.0.

[Module](../../lean/GoldbachCircleToolkit/ReflectedDivisorMomentKit.lean)
and [examples](../../lean/Examples/ReflectedDivisorMomentKitDemo.lean).

This formalization uses standard divisor convolution, multiplicativity,
binomial coefficient identities, and the finite Cauchy inequality.
It imports and reuses `DivisorResidueBudget.harmonicCutoff` from
[DivisorResidueBudgetKit](../../lean/GoldbachCircleToolkit/DivisorResidueBudgetKit.lean)
and `DivisorHyperbola.harmonic_convolution_le` from
[DivisorHyperbolaKit](../../lean/GoldbachCircleToolkit/DivisorHyperbolaKit.lean).
The module keeps only its nonnegativity and monotonicity lemmas about that shared
cutoff; it defines no separate harmonic sum and copies no convolution proof.
No mathematical novelty is claimed.
The finite estimates were extracted from local source-moment work;
the public statements are independent of any platform task.

Write d_k(n) for the number of ordered positive k-factor decompositions of n,
defined by the k-th Dirichlet convolution power of zeta, and
H_N = `DivisorResidueBudget.harmonicCutoff N` = sum_(1<=d<=N) 1/d.
The module proves d_k(n)^2 <= d_(k^2)(n) for k >= 1 and hence
sum_(1<=n<=N) d_k(n)^2 <= N H_N^(k^2-1). All statements include N = 0.

For an injection f from a finite subset of [1,X] into [1,Y], it bounds
the square of sum d_k(n)d_l(f(n)) by
(X H_X^(k^2-1))(Y H_Y^(l^2-1)). In particular, the map m -> N-a*m
on a*m < N gives a reflected d_4 correlation <= sqrt(X*N) H_N^15
for X <= N and a >= 1. Positive offsets and injectivity are explicit;
natural subtraction is never used as a substitute for an integer reflection.

Triple-source fibers cost at most d_3(q). Including a positive dyadic outer
variable in the product gives d_4(m), so the complete reflected squared-divisor
weight averages to at most N H_N^15 without an extra dyadic-length factor.
Mathlib's `harmonic_le_one_add_log`, after rewriting its rational harmonic sum,
gives H_N <= 1 + log N when a logarithmic form is needed; this module does not
restate that bound.
The stronger bound sqrt(floor(N/a)*N) H_N^15 retains the support saving
from the affine slope a throughout the complete dyadic average.

These are magnitude estimates. They do not establish signed prime correlations,
either final Goldbach core, a complete platform proof, or Jenkins acceptance.
They have no GRH or other analytic hypothesis.
