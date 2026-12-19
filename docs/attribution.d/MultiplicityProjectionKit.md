# Weighted projections for multiaffine vanishing

ZanyDReam, Apache-2.0. New Lean implementation prepared with OpenAI Codex
(GPT-6 family) assistance. Automated verification and model review.
No claim of mathematical priority or independent human proof review.

## Using the formal results

The [module](../../lean/GoldbachCircleToolkit/MultiplicityProjectionKit.lean)
uses only Mathlib. Let $P=\sum_{A\in S}c_A\prod_{i\in A}X_i$ over a field.
For any finite sample $X$ and nonnegative weights $w$, let $M_I$ sum the
**maximum** sample weight in each fiber after erasing the coordinates $I$.
Fix a set $J$ with $\partial_J P(x)\ne0$ throughout the sample. A maximal
nonzero monomial support works by `mixed_maximal`, without homogeneity.
Supply a nonnegative integer $\nu(x)$ such that all mixed partials indexed
by subsets of $J$ of size below $\nu(x)$ vanish at $x$. Then for any $k$,
`mixedMoment_le` proves
$$
 \sum_{x\in X} w(x)\binom{\nu(x)}k
 \le \sum_{I\subseteq J,\ |I|=k} M_I .
$$
For a maximal support, `mixedTail_le` bounds the mass with $\nu(x)\ge r$
by the same right side divided by $\binom rk$ for $k\le r$.
See the [monomial examples](../../lean/Examples/MultiplicityProjectionKitDemo.lean)
for the order certificate and the unit-weight projection count.
The estimate is sharp on a product grid containing zero in each coordinate
for a single monomial with its actual vanishing order. If each projection
is already injective on the sample, no improvement from fiber maxima is
possible.

Two types of recovery have different guarantees.

* `le_card_hits` and `hits_injective` give one assignment of successful
  positions to all points. At least $\nu(x)$ positions are successful. For
  any prescribed $I$, projection is injective on the points where all
  positions in $I$ succeed. The proof inducts on the undifferentiated
  coordinates, retaining a nonzero partial of order at most the current
  hit count. Comparing two points uses the smaller of the two counts.
  `hitMoment_le` turns this property alone into a weighted estimate.
* `simultaneous_decode` instead chooses a minimum-order nonzero partial
  within $J$. A possibly larger set of erased positions is recovered at
  once with a common nonzero denominator. The conclusion persists for
  every completion of the erased coordinates.

## Relation to prior work

The starting point is the leading coefficient argument for Schwartz–Zippel.
The [coordinate list module](../../lean/GoldbachCircleToolkit/PolynomialCoordinateListKit.lean)
by catouse (Apache-2.0) was a mathematical reference for projecting an
arbitrary sample. Its list theorem works for general polynomial zeros.
The present Lean code uses squarefree monomials, an intrinsic mixed-partial
recursion and a separate weighted double count. No source from that module
is incorporated. For earlier work on multiplicities see
[Geil and Thomsen](https://arxiv.org/abs/0912.1436) and
[the Hasse derivative grid bounds](https://arxiv.org/abs/1707.01354).

## General polynomials and conditional hits

[PolynomialMultiplicityKit](PolynomialMultiplicityKit.md) proves the following extension and its sharpness on grids. [ProjectionPredictionKit](ProjectionPredictionKit.md) supplies conditional laws and relative perturbations for the multiaffine setting.
 For a general nonzero
polynomial with lexicographic leading exponent $d$ (first variable first),
let $\nu(x)$ be the least total degree in $P(x+Z)$. Then
$$
 \sum_{x\in X} w(x)\binom{\nu(x)}k
 \le
 \sum_{0\le h_i\le d_i,\ \sum h_i=k}
 \left(\prod_i\binom{d_i}{h_i}\right) M_{\{i:h_i>0\}} .
$$
To see this, put $P_1=P$ and let $P_{i+1}$ be the leading coefficient of
$P_i$ in $X_i$. Write $\nu_i$ for its order at the corresponding suffix,
with $\nu_{n+1}=0$ for the final nonzero constant. Fix the suffix after $i$.
Pick a multi-index $F$ of degree $\nu_{i+1}$ giving a nonzero coefficient
of $P_{i+1}(x_{>i}+Z)$. Break ties by a fixed order. The polynomial
$L_i(T)=[Z^F]P_i(T,x_{>i}+Z)$ has degree $d_i$ and depends only on this suffix.
If $\lambda_i$ is the multiplicity of $x_i$ in $L_i$ (zero for a nonroot),
the coefficient of $Z_i^{\lambda_i} Z^F$ gives
$\nu_i\le\lambda_i+\nu_{i+1}$. Expand $\binom{\sum_i\lambda_i}k$ by the
binomial convolution. For fixed $h$, majorize the weights by their fiber
maxima and sum the erased coordinates in increasing order. Later factors
do not depend on the coordinate being summed. Each step with $h_i>0$ costs
at most $\sum_{x_i}\binom{\lambda_i}{h_i}\le\binom{d_i}{h_i}$ by the
univariate root multiplicity bound. This also explains why no independence
of the sample coordinates is required.
