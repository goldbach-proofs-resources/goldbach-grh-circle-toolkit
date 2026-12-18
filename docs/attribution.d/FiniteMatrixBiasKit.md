# FiniteMatrixBiasKit

[Module](../../lean/GoldbachCircleToolkit/FiniteMatrixBiasKit.lean) · [Worked examples](../../lean/Examples/FiniteMatrixBiasKitDemo.lean)

TBBnozomi contributed the original finite-matrix formalization and generalized its
index sets to finite subsets of arbitrary types. The module and examples are released
under [Apache-2.0](../../LICENSE). They use Mathlib and the standard axioms
`propext`, `Classical.choice` and `Quot.sound`. No additional axioms are needed.

## Weighted cut bounds

In `GoldbachCircleToolkit.FiniteMatrixBias`, `smallCut I D δ` tests the matrix against
products of two real functions bounded by one in absolute value. The bilinear sum
is normalized by the area of the square. For `small_bias`, each factor in the
mixture has an atom cap and the mixture has a bound on `jointCost`. This cost
measures squared joint weights on pairs of ordered tuples. Each tuple is injective,
but the two tuples may intersect. The conclusion is an upper bound for the
unnormalized sum `avgEdge`. The threshold for the cut tests can depend on the
tuple length.

The proof counts complete bipartite patterns by resampling their endpoints.
Jensen's inequality bounds the pattern sum from below. Removing tuples with
collisions accounts for the size condition on the index set. Cauchy–Schwarz
separates the joint weights from the remaining matrix estimate.
`normalizedBiasDemo` applies the result to both signs of the matrix to bound
absolute bias by `4 * t` when both masses equal one.

## Column moments

For a nonnegative rectangular matrix with a common row weight, `moment_lift`
controls the mean square of the deviation from total row mass for products
along ordered column tuples. Here columns can repeat. The hypotheses include
a lower bound on the average column sum, an upper bound on the mean square
of pairwise column inner products, and a uniform mean-square bound at twice
the requested order. Expanding the squares turns the estimates into powers
of row inner products. The higher moment controls the contribution of large
inner products. `exceptionalTuplesDemo` gives a bound on the fraction of tuples
whose absolute deviation is at least the specified threshold.

## Tooling

The proofs, examples and documentation were developed with OpenAI Codex.
The console model was configured as `gpt-6.3-astra`. The session reported Codex
version `0.177.4` and the installed `codex --version` reported `codex-cli 0.177.3`.
