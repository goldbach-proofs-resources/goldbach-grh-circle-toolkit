# PrimeProductRatioFibersKit

Original formalization contributed by hongwei-2026 under Apache-2.0.
OpenAI GPT-6 in Codex assisted with the Lean implementation and example.

The module counts prime tuples `q` for which positive integers `m,n ≤ M`
satisfy `|m*p - n*∏ i, q i| ≤ W`, with `W < p`. After fixing `m` and
the error, each coordinate divides the same shifted integer. If that
integer is at most `Y i ^ d i`, the coordinate has at most `d i` possible
prime values at least `Y i`. The theorem bounds the fiber by
`2*M*(W+1)*(∏ i, d i)`.

The proof uses the product of distinct prime divisors and finite product
cardinalities from Mathlib. The [three-coordinate example](../../lean/Examples/PrimeProductRatioFibersKitDemo.lean)
uses distinct thresholds in the three divisor lists.
