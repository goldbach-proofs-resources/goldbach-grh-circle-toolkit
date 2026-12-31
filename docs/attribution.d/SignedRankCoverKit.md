# SignedRankCoverKit

[Lean module](../../lean/GoldbachCircleToolkit/SignedRankCoverKit.lean) · [Worked examples](../../lean/Examples/SignedRankCoverKitDemo.lean)

## When to use it

Fix an orthonormal basis $b$ in a finite-dimensional real inner product space
and a finite family $A_s$ of symmetric contractions. Join $i$ and $j$ whenever
$A_s b_i = b_j$ for some $s$. This includes unions of partial matchings whose
operators swap the matched basis vectors and vanish on the unmatched ones.
A nonzero matrix coefficient alone does not certify an edge.

Write $P_\varepsilon = \sum_s \varepsilon_s A_s$ for the uniformly signed sum,
with one independent sign per **index**, even if two operators coincide. Let
$r$ be its mean rank. Import `GoldbachCircleToolkit.SignedRankCoverKit` and
open `GoldbachCircleToolkit.SignedRankCover`.

- `exists_cover b A hs hc` returns a single finite set meeting every represented
  edge and having cardinality at most $2r$. Here `hs` proves symmetry of each
  operator and `hc` proves pointwise norm contraction.
- `matching_le_mean_rank b A hs hc v h` bounds the size of a matching by $r$.
  The embedding `v : M ⊕ M ↪ ι` lists all endpoints without repetitions, and
  `h` supplies an operator for each pair. This bound has no factor of two.
- For fractional covers, use `weight (signedSum A) (b i)`.
  `weight_mem_unitInterval`, `edge_weight` and `sum_weight` give values in
  $[0,1]$, endpoint sums at least one and total weight exactly $r$.
  The endpoint inequality counts both occurrences of a loop.

## Why the weights work

For one signing, the contribution of $x$ is the squared norm of its projection
onto $(\ker P_\varepsilon)^\perp$. Parseval and rank-nullity give its sum
over the basis. To test an edge, pair each signing with the one that flips
its witnessing index. Write $P,Q$ for the paired sums. Since $P-Q$ is a
nonzero scalar multiple of the contraction $A_s$, it follows that
$A_s(\ker P)$ is perpendicular to $\ker Q$. The projection of $b_j$ onto
$\ker Q$ therefore has norm at most that of the projection of $b_i$ onto
$(\ker P)^\perp$. Pythagoras gives the endpoint inequality. The flip is a
permutation, so the two marginal averages agree. Keeping all vertices of
weight at least $1/2$ covers every edge.

The helper `edge_weight_of_perm` works for any uniformly sampled finite family
of symmetric operators and any permutation witnessing the required differences.
The scalar may depend on the sample. A separate permutation can be used for
each edge.

## Equality examples and scope

- `duplicateRankDemo` evaluates the average for two copies of any operator.
  Opposite signs give zero, equal signs preserve rank, so the average is half
  the original rank.
- `swapDemo` takes two copies of the transposition on two coordinates.
  A matching of size one and the dimension bound force $r=1$.
- `loopDemo` takes two copies of the identity in dimension one. Its sole
  vertex is forced, and $r=1/2$. This proves sharpness of the factor two
  **when loops are allowed**. It makes no sharpness claim for simple graphs.

[TwoSidedSpectralCoverKit](../../lean/GoldbachCircleToolkit/TwoSidedSpectralCoverKit.lean)
supplies `paid` for the last counting step. It takes weights as inputs.
This module derives the weights and the edge inequalities from the operators.
[FiniteMatrixSignsKit](../../lean/GoldbachCircleToolkit/FiniteMatrixSignsKit.lean)
selects one signing to control row sums, a different conclusion from an
average rank bound. [TripleCompressionKit](../../lean/GoldbachCircleToolkit/TripleCompressionKit.lean)
optimizes projections for complex matrix families without these edge constraints.
In [WeightedScoreCoverKit](../../lean/GoldbachCircleToolkit/WeightedScoreCoverKit.lean),
`LocalGram.projection` bounds a sum of squared inner products from above, and
`ScoreGreedy.exists_cover` selects sets to limit uncovered weight. Here the
projection inequality is a lower bound on each pair of endpoints, and the
selected vertices meet all edges.

## Attribution

The mathematical argument comes from JasperHuwww, [*A single sign flip for occupied crossing rank*, §1](https://github.com/JasperHuwww/Jasper-Math-Notes/blob/65b6db0812da3b6c82cce089ec9d1dd3491e2fe306c4097ccd4720f0ddca1e80/L-erdos-p1157/ramsey/paired-sign-rank.md#L5-L30)
in [Jasper-Math-Notes](https://github.com/JasperHuwww/Jasper-Math-Notes), at
threshold zero. The source discusses an application without loops.
This module proves the finite operator statements above. It supplies neither
the positive spectral cutoff estimate nor any density-to-rank lower bound
or solution of a conjecture.

YiMing-N8S, Apache-2.0. Original formalization and examples, developed with
OpenAI Codex (GPT-6, Codex CLI 0.180.0-alpha.5.1), building on the contributor's
earlier formalization of the zero-threshold argument. No third-party proof code
was copied or adapted. The imported toolkit lemma retains its own attribution.
The module and examples add no axioms. All public declarations were checked
against the standard allowance of `propext`, `Classical.choice` and `Quot.sound`.
No independent human review is claimed.
